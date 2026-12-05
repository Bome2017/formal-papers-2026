module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunsong Yang, Simon Guilloud, Viktor
   Kunčak, "Are Dependent Types in Set Theory Feasible?", arXiv:2603.12827,
   https://arxiv.org/abs/2603.12827. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Papers.arxiv_2603_12827.DependentProduct

import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.Rank
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Set.Finite.Powerset

/-!
# Universe Management for Dependent Types in Set Theory

Formalizes Section 3 (`Universe Management`, `main.tex:213-274`) of
*Are Dependent Types in Set Theory Feasible?* (`arXiv:2603.12827`) on Mathlib's `ZFSet`.

## Main definitions

* `Papers.arxiv_2603_12827.funcRange`: Range of a set-theoretic function `f`.
* `Papers.arxiv_2603_12827.relImage`: Image of a set `A` under a functional relation `G`.
* `Papers.arxiv_2603_12827.IsGrothendieckUniverse`: Grothendieck universe predicate
  (Definition `def:Grothendieck`, `main.tex:217-222`).
* `Papers.arxiv_2603_12827.TarskiAxiom`: Tarski's universe axiom (`main.tex:224-226`).
* `Papers.arxiv_2603_12827.IsUniverseLiteral`: Literal printed `isUniverse` predicate with
  bounded `∀ f ∈ U` (`main.tex:231-240`), retained for the counterexample to
  `lem:universePiClosure`.
* `Papers.arxiv_2603_12827.IsUniverse`: Repaired `isUniverse` predicate with unbounded `∀ f`
  matching the prose in `main.tex:229-241` ("closure under images of functions `f : A → U`").
* `Papers.arxiv_2603_12827.universeOf`: Hilbert-epsilon universe selector (`main.tex:247-250`).
* `Papers.arxiv_2603_12827.typeUniverse`: Iterated universe hierarchy `Type_n := universeOf^n(∅)`
  (`main.tex:252`).
* `Papers.arxiv_2603_12827.universeJoin`: Binary universe join `U₁ ⊔ U₂ := U₁ ∪ U₂`
  (`main.tex:266-273`).
* `Papers.arxiv_2603_12827.liftZFSet` and `Papers.arxiv_2603_12827.embeddedUniverse`:
  Canonical universe-level embedding of `ZFSet.{u}` as a Grothendieck universe inside `ZFSet.{u+1}`
  for concrete non-vacuity witnesses under standard Lean axioms.

## Main results

* `Papers.arxiv_2603_12827.grothendieck_implies_isUniverse`: Lemma
  `lem:GrothendieckImpliesIsUniverse` (`main.tex:243-246`), together with the equivalence
  `isUniverse_iff_isGrothendieckUniverse`.
* `Papers.arxiv_2603_12827.universePiClosure_literal_false`: Counterexample on `V_{ω + ω}`
  showing that `lem:universePiClosure` fails under the literal bounded quantifier `∀ f ∈ U`
  in `main.tex:237`.
* `Papers.arxiv_2603_12827.IsUniverse.pi_mem`: Repaired Lemma `lem:universePiClosure`
  (`main.tex:256-259`).
* `Papers.arxiv_2603_12827.IsUniverse.eq_vonNeumann_rank` and
  `Papers.arxiv_2603_12827.isUniverse_subset_total`: Every universe equals `V_{rank U}`, so
  the class of universes is totally ordered by `⊆` (`main.tex:273`).
* `Papers.arxiv_2603_12827.tSort`: Theorem `thm:T_sort` (`main.tex:262-264`).
* `Papers.arxiv_2603_12827.tForm_pi`, `Papers.arxiv_2603_12827.tForm_join_iterate`, and
  `Papers.arxiv_2603_12827.tForm`: Theorem `thm:T_form` (`main.tex:266-272`).
* `Papers.arxiv_2603_12827.isGrothendieckUniverse_vonNeumann_omega` and
  `Papers.arxiv_2603_12827.isGrothendieckUniverse_embeddedUniverse`: Concrete infinite
  Grothendieck universe witnesses under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_12827

universe u v

open ZFSet

/-- Range `{b | ∃ a, ⟨a, b⟩ ∈ f}` of a set-theoretic function `f`, carved out of `⋃₀ (⋃₀ f)`. -/
def funcRange (f : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ f)).sep (fun b ↦ ∃ a : ZFSet.{u}, ZFSet.pair a b ∈ f)

/-- Image `{b | ∃ a ∈ A, G a b}` of a set `A` under a functional relation `G`. -/
noncomputable def relImage (A : ZFSet.{u}) (G : ZFSet.{u} → ZFSet.{u} → Prop) : ZFSet.{u} :=
  ZFSet.range (fun a : A ↦ Classical.epsilon (G a.1))

/-- Membership characterization for `funcRange f`. -/
theorem mem_funcRange {f b : ZFSet.{u}} :
    b ∈ funcRange f ↔ ∃ a : ZFSet.{u}, ZFSet.pair a b ∈ f := by
  rw [funcRange, ZFSet.mem_sep]
  refine ⟨And.right, fun ⟨a, ha⟩ ↦ ⟨?_, a, ha⟩⟩
  have h1 : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by
    simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_true]
  have h2 : ({a, b} : ZFSet.{u}) ∈ ⋃₀ f := ZFSet.mem_sUnion_of_mem h1 ha
  have h3 : b ∈ ({a, b} : ZFSet.{u}) := by
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_true]
  exact ZFSet.mem_sUnion_of_mem h3 h2

/-- `funcRange f` is always a subset of `⋃₀ (⋃₀ f)`. -/
theorem funcRange_subset_sUnion_sUnion (f : ZFSet.{u}) : funcRange f ⊆ ⋃₀ (⋃₀ f) :=
  ZFSet.sep_subset

/-- The range of an abstraction `abs A g` equals `ZFSet.range (fun a : A ↦ g a.1)`. -/
theorem funcRange_abs (A : ZFSet.{u}) (g : ZFSet.{u} → ZFSet.{u}) :
    funcRange (abs A g) = ZFSet.range (fun a : A ↦ g a.1) := by
  ext b
  simp only [mem_funcRange, pair_mem_abs, ZFSet.mem_range, Subtype.exists, exists_prop]

/-- Membership characterization for `relImage A G` when `G` is functional on `A`. -/
theorem mem_relImage_of_functional {A b : ZFSet.{u}} {G : ZFSet.{u} → ZFSet.{u} → Prop}
    (hG : ∀ a ∈ A, ∃! y : ZFSet.{u}, G a y) :
    b ∈ relImage A G ↔ ∃ a ∈ A, G a b := by
  simp only [relImage, ZFSet.mem_range, Subtype.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y₀, hy₀, _⟩ := hG a ha
    exact ⟨a, ha, Classical.epsilon_spec (p := G a) ⟨y₀, hy₀⟩⟩
  · rintro ⟨a, ha, hab⟩
    obtain ⟨y₀, hy₀, huniq⟩ := hG a ha
    have heps : G a (Classical.epsilon (G a)) := Classical.epsilon_spec (p := G a) ⟨y₀, hy₀⟩
    refine ⟨a, ha, (huniq _ heps).trans (huniq _ hab).symm⟩

/-- Definition `def:Grothendieck` (`main.tex:217-222`):
a set `U` is a Grothendieck universe if it is transitive and closed under pairing, union,
powerset, and replacement along functional relations on sets in `U` with values in `U`. -/
structure IsGrothendieckUniverse (U : ZFSet.{u}) : Prop where
  /-- Transitivity: if `y ∈ U`, then `y ⊆ U`. -/
  trans : ∀ y ∈ U, y ⊆ U
  /-- Pairing closure: if `y, z ∈ U`, then `{y, z} ∈ U`. -/
  pair_mem : ∀ y ∈ U, ∀ z ∈ U, ({y, z} : ZFSet.{u}) ∈ U
  /-- Union closure: if `y ∈ U`, then `⋃₀ y ∈ U`. -/
  sUnion_mem : ∀ y ∈ U, ⋃₀ y ∈ U
  /-- Powerset closure: if `y ∈ U`, then `𝒫(y) ∈ U`. -/
  powerset_mem : ∀ y ∈ U, y.powerset ∈ U
  /-- Replacement closure: the image of `A ∈ U` under any functional relation into `U` is in `U`. -/
  replacement : ∀ A ∈ U, ∀ G : ZFSet.{u} → ZFSet.{u} → Prop,
    (∀ a ∈ A, ∃! b : ZFSet.{u}, G a b) →
    (∀ a ∈ A, ∀ b : ZFSet.{u}, G a b → b ∈ U) →
    relImage A G ∈ U

/-- Tarski's axiom (`main.tex:224-226`): every set belongs to some Grothendieck universe.
This is an independent large-cardinal axiom beyond ZFC, kept as an explicit `Prop` hypothesis. -/
def TarskiAxiom : Prop :=
  ∀ x : ZFSet.{u}, ∃ U : ZFSet.{u}, IsGrothendieckUniverse U ∧ x ∈ U

/-- Literal printed `isUniverse` predicate from `main.tex:231-240`, with the bounded quantifier
`∀ f ∈ U` in the replacement clause. Retained to establish `universePiClosure_literal_false`. -/
def IsUniverseLiteral (U : ZFSet.{u}) : Prop :=
  (∀ x ∈ U, x ⊆ U ∧ ⋃₀ x ∈ U ∧ x.powerset ∈ U) ∧
  (∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{u}) ∈ U) ∧
  (∀ A ∈ U, ∀ f ∈ U, ZFSet.IsFunc A U f → funcRange f ∈ U)

/-- Repaired `isUniverse` predicate (`main.tex:229-241`), quantifying over all set functions
`f : A → U` (dropping the spurious `f ∈ U` bound in `main.tex:237` to match the prose
"closure under images of functions `f : A → U`" at `main.tex:229`). -/
def IsUniverse (U : ZFSet.{u}) : Prop :=
  (∀ x ∈ U, x ⊆ U ∧ ⋃₀ x ∈ U ∧ x.powerset ∈ U) ∧
  (∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{u}) ∈ U) ∧
  (∀ A ∈ U, ∀ f : ZFSet.{u}, ZFSet.IsFunc A U f → funcRange f ∈ U)

/-- Hilbert-epsilon universe selector `universeOf(x) := ε U. x ∈ U ∧ IsUniverse U`
(`main.tex:247-250`). -/
noncomputable def universeOf (x : ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon (fun U : ZFSet.{u} ↦ x ∈ U ∧ IsUniverse U)

/-- Iterated universe hierarchy `Type_n := universeOf^n(∅)` (`main.tex:252`). -/
noncomputable def typeUniverse (n : ℕ) : ZFSet.{u} :=
  universeOf^[n] ∅

/-- Binary universe join `U₁ ⊔ U₂ := U₁ ∪ U₂` (`main.tex:266-273`). -/
def universeJoin (U₁ U₂ : ZFSet.{u}) : ZFSet.{u} :=
  U₁ ∪ U₂

/-- Lemma `lem:GrothendieckImpliesIsUniverse` (`main.tex:243-246`):
every Grothendieck universe satisfies `IsUniverse`. -/
theorem grothendieck_implies_isUniverse {U : ZFSet.{u}}
    (hU : IsGrothendieckUniverse U) : IsUniverse U := by
  refine ⟨fun x hx ↦ ⟨hU.trans x hx, hU.sUnion_mem x hx, hU.powerset_mem x hx⟩,
    hU.pair_mem, ?_⟩
  intro A hA f hf
  let G : ZFSet.{u} → ZFSet.{u} → Prop := fun a b ↦ ZFSet.pair a b ∈ f
  have hfunc : ∀ a ∈ A, ∃! b : ZFSet.{u}, G a b := hf.2
  have hval : ∀ a ∈ A, ∀ b : ZFSet.{u}, G a b → b ∈ U :=
    fun _ _ _ hab ↦ (ZFSet.pair_mem_prod.mp (hf.1 hab)).2
  have himg : relImage A G ∈ U := hU.replacement A hA G hfunc hval
  have heq : funcRange f = relImage A G := by
    ext b
    rw [mem_funcRange, mem_relImage_of_functional hfunc]
    constructor
    · rintro ⟨a, hab⟩
      exact ⟨a, (ZFSet.pair_mem_prod.mp (hf.1 hab)).1, hab⟩
    · rintro ⟨a, _, hab⟩
      exact ⟨a, hab⟩
  exact heq ▸ himg

/-- Every Grothendieck universe also satisfies `IsUniverseLiteral`. -/
theorem grothendieck_implies_isUniverseLiteral {U : ZFSet.{u}}
    (hU : IsGrothendieckUniverse U) : IsUniverseLiteral U := by
  have h := grothendieck_implies_isUniverse hU
  exact ⟨h.1, h.2.1, fun A hA f _ hf ↦ h.2.2 A hA f hf⟩

/-- Converse of Lemma `lem:GrothendieckImpliesIsUniverse`: in ZFC, `IsUniverse` is equivalent
to `IsGrothendieckUniverse`. -/
theorem isUniverse_implies_grothendieck {U : ZFSet.{u}}
    (hU : IsUniverse U) : IsGrothendieckUniverse U where
  trans x hx := (hU.1 x hx).1
  pair_mem := hU.2.1
  sUnion_mem x hx := (hU.1 x hx).2.1
  powerset_mem x hx := (hU.1 x hx).2.2
  replacement A hA G hfunc hval := by
    let g : ZFSet.{u} → ZFSet.{u} := fun a ↦ Classical.epsilon (G a)
    let f : ZFSet.{u} := abs A g
    have hf : ZFSet.IsFunc A U f := by
      refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
      · obtain ⟨a, ha, rfl⟩ := mem_abs.mp hz
        obtain ⟨b₀, hb₀, _⟩ := hfunc a ha
        have hg : G a (g a) := Classical.epsilon_spec (p := G a) ⟨b₀, hb₀⟩
        exact ZFSet.pair_mem_prod.mpr ⟨ha, hval a ha (g a) hg⟩
      · refine ⟨g a, pair_mem_abs.mpr ⟨ha, rfl⟩, fun y hy ↦ (pair_mem_abs.mp hy).2.symm⟩
    have hrange : funcRange f ∈ U := hU.2.2 A hA f hf
    have heq : relImage A G = funcRange f := (funcRange_abs A g).symm
    exact heq ▸ hrange

/-- Equivalence between `IsUniverse` and `IsGrothendieckUniverse`. -/
theorem isUniverse_iff_isGrothendieckUniverse {U : ZFSet.{u}} :
    IsUniverse U ↔ IsGrothendieckUniverse U :=
  ⟨isUniverse_implies_grothendieck, grothendieck_implies_isUniverse⟩

/-- The third conjunct of `IsUniverseLiteral` (bounded `∀ f ∈ U`) is redundant with transitivity
and closure under union and powerset. -/
theorem isUniverseLiteral_iff_no_replacement {U : ZFSet.{u}} :
    IsUniverseLiteral U ↔
      (∀ x ∈ U, x ⊆ U ∧ ⋃₀ x ∈ U ∧ x.powerset ∈ U) ∧
      (∀ x ∈ U, ∀ y ∈ U, ({x, y} : ZFSet.{u}) ∈ U) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  intro _ _ f hf _
  have hsf : ⋃₀ f ∈ U := (h1 f hf).2.1
  have hssf : ⋃₀ (⋃₀ f) ∈ U := (h1 _ hsf).2.1
  have hpow : (⋃₀ (⋃₀ f)).powerset ∈ U := (h1 _ hssf).2.2
  exact (h1 _ hpow).1 (ZFSet.mem_powerset.mpr (funcRange_subset_sUnion_sUnion f))

/-- Any von Neumann stage `V_o` at a limit ordinal `o` satisfies `IsUniverseLiteral`. -/
theorem isUniverseLiteral_vonNeumann_of_isSuccPrelimit {o : Ordinal.{u}}
    (ho : Order.IsSuccPrelimit o) : IsUniverseLiteral (ZFSet.vonNeumann o) := by
  rw [isUniverseLiteral_iff_no_replacement]
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hrank : x.rank < o := ZFSet.mem_vonNeumann.mp hx
    refine ⟨ZFSet.isTransitive_vonNeumann o x hx, ?_, ?_⟩
    · exact ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_sUnion_le x).trans_lt hrank)
    · rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
      exact ho.succ_lt hrank
  · rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
    exact max_lt (ho.succ_lt (ZFSet.mem_vonNeumann.mp hx))
      (ho.succ_lt (ZFSet.mem_vonNeumann.mp hy))

/-- The stage `V_{ω + ω}` satisfies the literal printed predicate `IsUniverseLiteral`. -/
theorem isUniverseLiteral_vonNeumann_omega_add_omega :
    IsUniverseLiteral (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0 : Ordinal.{u})) := by
  refine isUniverseLiteral_vonNeumann_of_isSuccPrelimit ?_
  rw [Ordinal.isSuccPrelimit_iff_omega0_dvd]
  exact ⟨1 + 1, by rw [mul_add, mul_one]⟩

/-- Counterexample to Lemma `lem:universePiClosure` (`main.tex:256-259`) under the literal
printed `isUniverse` predicate (`main.tex:231-240`): on `U = V_{ω + ω}`, `T₁ = ω.toZFSet ∈ U`,
and `T₂(x) = V_{ω + rank(x) + 1} ∈ U` for all `x ∈ T₁`, yet `pi T₁ T₂ ∉ U`. -/
theorem universePiClosure_literal_false :
    ∃ (U T₁ : ZFSet.{u}) (T₂ : ZFSet.{u} → ZFSet.{u}),
      IsUniverseLiteral U ∧ T₁ ∈ U ∧ (∀ x ∈ T₁, T₂ x ∈ U) ∧ pi T₁ T₂ ∉ U := by
  let o : Ordinal.{u} := Ordinal.omega0 + Ordinal.omega0
  let U : ZFSet.{u} := ZFSet.vonNeumann o
  let T₁ : ZFSet.{u} := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  let T₂ : ZFSet.{u} → ZFSet.{u} := fun x ↦ ZFSet.vonNeumann (Ordinal.omega0 + x.rank + 1)
  have hU : IsUniverseLiteral U := isUniverseLiteral_vonNeumann_omega_add_omega
  have hT₁ : T₁ ∈ U := by
    rw [ZFSet.mem_vonNeumann]
    simp only [T₁, Ordinal.rank_toZFSet, o]
    exact lt_add_of_pos_right Ordinal.omega0 Ordinal.omega0_pos
  have hT₂ : ∀ x ∈ T₁, T₂ x ∈ U := by
    intro x hx
    rw [ZFSet.mem_vonNeumann]
    simp only [T₂, ZFSet.rank_vonNeumann, o, add_assoc]
    have hx_lt : x.rank < Ordinal.omega0 := by
      have := ZFSet.rank_lt_of_mem hx
      simpa only [T₁, Ordinal.rank_toZFSet] using this
    exact (add_lt_add_iff_left Ordinal.omega0).mpr (Ordinal.isSuccLimit_omega0.succ_lt hx_lt)
  refine ⟨U, T₁, T₂, hU, hT₁, hT₂, ?_⟩
  intro hpi
  let F : ZFSet.{u} → ZFSet.{u} := fun x ↦ ZFSet.vonNeumann (Ordinal.omega0 + x.rank)
  have hF : ∀ x ∈ T₁, F x ∈ T₂ x := fun x _ ↦ by
    rw [ZFSet.mem_vonNeumann]
    simp only [F, ZFSet.rank_vonNeumann]
    exact Order.lt_succ (Ordinal.omega0 + x.rank)
  have habs_mem : abs T₁ F ∈ pi T₁ T₂ := tAbs hF
  have habs_U : abs T₁ F ∈ U := ZFSet.isTransitive_vonNeumann o _ hpi habs_mem
  have hrank_lt : (abs T₁ F).rank < Ordinal.omega0 + Ordinal.omega0 :=
    ZFSet.mem_vonNeumann.mp habs_U
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (abs T₁ F).rank < Ordinal.omega0 + (n : Ordinal.{u}) := by
    rcases lt_or_ge (abs T₁ F).rank Ordinal.omega0 with hlt | hge
    · exact ⟨0, by simpa only [Nat.cast_zero, add_zero] using hlt⟩
    · have hsub : (abs T₁ F).rank - Ordinal.omega0 < Ordinal.omega0 := by
        rw [Ordinal.sub_lt_of_le hge]
        exact hrank_lt
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub
      refine ⟨n + 1, ?_⟩
      have heq : (abs T₁ F).rank = Ordinal.omega0 + (n : Ordinal.{u}) := by
        rw [← hn, Ordinal.add_sub_cancel_of_le hge]
      rw [heq, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Order.lt_succ _
  let x : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
  have hxT₁ : x ∈ T₁ := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
  have hpair : ZFSet.pair x (F x) ∈ abs T₁ F := pair_mem_abs.mpr ⟨hxT₁, rfl⟩
  have hFx_lt : (F x).rank < (abs T₁ F).rank := by
    have h1 : F x ∈ ({x, F x} : ZFSet.{u}) := by
      simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_true]
    have h2 : ({x, F x} : ZFSet.{u}) ∈ ZFSet.pair x (F x) := by
      simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_true]
    exact (ZFSet.rank_lt_of_mem h1).trans
      ((ZFSet.rank_lt_of_mem h2).trans (ZFSet.rank_lt_of_mem hpair))
  have hFx_rank : (F x).rank = Ordinal.omega0 + (n : Ordinal.{u}) := by
    simp only [F, x, ZFSet.rank_vonNeumann, Ordinal.rank_toZFSet]
  rw [hFx_rank] at hFx_lt
  exact lt_irrefl _ (hFx_lt.trans hn)

/-! ### Closure properties of `IsUniverse` -/

namespace IsUniverse

variable {U : ZFSet.{u}}

/-- A universe is transitive (`ZFSet.IsTransitive`). -/
theorem isTransitive (hU : IsUniverse U) : U.IsTransitive :=
  fun x hx ↦ (hU.1 x hx).1

/-- A universe is closed under subsets of its elements. -/
theorem subset_mem (hU : IsUniverse U) {x y : ZFSet.{u}} (hy : y ∈ U) (hxy : x ⊆ y) : x ∈ U :=
  (hU.1 _ (hU.1 y hy).2.2).1 (ZFSet.mem_powerset.mpr hxy)

/-- A universe is closed under union `⋃₀`. -/
theorem sUnion_mem (hU : IsUniverse U) {x : ZFSet.{u}} (hx : x ∈ U) : ⋃₀ x ∈ U :=
  (hU.1 x hx).2.1

/-- A universe is closed under powersets. -/
theorem powerset_mem (hU : IsUniverse U) {x : ZFSet.{u}} (hx : x ∈ U) : x.powerset ∈ U :=
  (hU.1 x hx).2.2

/-- A universe is closed under unordered pairs. -/
theorem pair_mem (hU : IsUniverse U) {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) :
    ({x, y} : ZFSet.{u}) ∈ U :=
  hU.2.1 x hx y hy

/-- A universe is closed under singletons. -/
theorem singleton_mem (hU : IsUniverse U) {x : ZFSet.{u}} (hx : x ∈ U) : ({x} : ZFSet.{u}) ∈ U := by
  rw [← ZFSet.pair_eq_singleton]
  exact hU.pair_mem hx hx

/-- A universe is closed under binary unions. -/
theorem union_mem (hU : IsUniverse U) {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) : x ∪ y ∈ U := by
  rw [← ZFSet.sUnion_pair]
  exact hU.sUnion_mem (hU.pair_mem hx hy)

/-- A universe is closed under insertion. -/
theorem insert_mem (hU : IsUniverse U) {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) :
    insert x y ∈ U := by
  rw [ZFSet.insert_eq]
  exact hU.union_mem (hU.singleton_mem hx) hy

/-- A universe is closed under Kuratowski ordered pairs. -/
theorem orderedPair_mem (hU : IsUniverse U) {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) :
    ZFSet.pair x y ∈ U :=
  hU.pair_mem (hU.singleton_mem hx) (hU.pair_mem hx hy)

/-- A universe is closed under Cartesian products. -/
theorem prod_mem (hU : IsUniverse U) {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) :
    ZFSet.prod x y ∈ U := by
  have hpp : (x ∪ y).powerset.powerset ∈ U :=
    hU.powerset_mem (hU.powerset_mem (hU.union_mem hx hy))
  refine hU.subset_mem hpp fun z hz ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
  rw [ZFSet.mem_powerset]
  intro w hw
  rw [ZFSet.mem_powerset]
  simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
  rcases hw with rfl | rfl
  · intro t ht
    rw [ZFSet.mem_singleton] at ht
    subst ht
    exact ZFSet.mem_union.mpr (Or.inl ha)
  · intro t ht
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ZFSet.mem_union.mpr (Or.inl ha)
    · exact ZFSet.mem_union.mpr (Or.inr hb)

/-- A universe is closed under separation. -/
theorem sep_mem (hU : IsUniverse U) {x : ZFSet.{u}} (hx : x ∈ U) (p : ZFSet.{u} → Prop) :
    x.sep p ∈ U :=
  hU.subset_mem hx ZFSet.sep_subset

/-- A universe is closed under images of families indexed by an element `A ∈ U`. -/
theorem range_mem (hU : IsUniverse U) {A : ZFSet.{u}} (hA : A ∈ U)
    {g : ZFSet.{u} → ZFSet.{u}} (hg : ∀ a ∈ A, g a ∈ U) :
    ZFSet.range (fun a : A ↦ g a.1) ∈ U := by
  have hf : ZFSet.IsFunc A U (abs A g) := by
    refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha, rfl⟩ := mem_abs.mp hz
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hg a ha⟩
    · exact ⟨g a, pair_mem_abs.mpr ⟨ha, rfl⟩, fun y hy ↦ (pair_mem_abs.mp hy).2.symm⟩
  rw [← funcRange_abs A g]
  exact hU.2.2 A hA (abs A g) hf

/-- A universe is closed under indexed unions over an element `A ∈ U`. -/
theorem iUnion_mem (hU : IsUniverse U) {A : ZFSet.{u}} (hA : A ∈ U)
    {g : ZFSet.{u} → ZFSet.{u}} (hg : ∀ a ∈ A, g a ∈ U) :
    ZFSet.iUnion (fun a : A ↦ g a.1) ∈ U :=
  hU.sUnion_mem (hU.range_mem hA hg)

/-- Lemma `lem:universePiClosure` (`main.tex:256-259`):
every universe `U` is closed under dependent products `pi T₁ T₂`. -/
theorem pi_mem (hU : IsUniverse U) {T₁ : ZFSet.{u}} {T₂ : ZFSet.{u} → ZFSet.{u}}
    (hT₁ : T₁ ∈ U) (hT₂ : ∀ x ∈ T₁, T₂ x ∈ U) : pi T₁ T₂ ∈ U := by
  have hunion : ZFSet.iUnion (fun x : T₁ ↦ T₂ x.1) ∈ U := hU.iUnion_mem hT₁ hT₂
  have hpow : (ZFSet.prod T₁ (ZFSet.iUnion (fun x : T₁ ↦ T₂ x.1))).powerset ∈ U :=
    hU.powerset_mem (hU.prod_mem hT₁ hunion)
  exact hU.subset_mem hpow (pi_subset_powerset_prod T₁ T₂)

/-- Every universe is closed under non-dependent function spaces `arrow A B`. -/
theorem arrow_mem (hU : IsUniverse U) {A B : ZFSet.{u}} (hA : A ∈ U) (hB : B ∈ U) :
    arrow A B ∈ U := by
  rw [← pi_const]
  exact hU.pi_mem hA (fun _ _ ↦ hB)

/-- For every element `y` of a universe `U`, the von Neumann ordinal `(rank y).toZFSet`
belongs to `U`. -/
theorem rank_toZFSet_mem (hU : IsUniverse U) : ∀ y ∈ U, y.rank.toZFSet ∈ U := by
  intro y
  induction y using ZFSet.inductionOn with
  | h y ih =>
    intro hy
    have hsucc : ∀ z ∈ y, (z.rank + 1).toZFSet ∈ U := by
      intro z hz
      have hzU : z ∈ U := hU.isTransitive y hy hz
      have hr : z.rank.toZFSet ∈ U := ih z hz hzU
      rw [Ordinal.toZFSet_add_one]
      exact hU.insert_mem hr hr
    have hu : ZFSet.iUnion (fun z : y ↦ (z.1.rank + 1).toZFSet) ∈ U := hU.iUnion_mem hy hsucc
    have heq : ZFSet.iUnion (fun z : y ↦ (z.1.rank + 1).toZFSet) = y.rank.toZFSet := by
      ext w
      simp only [ZFSet.mem_iUnion, Subtype.exists, Ordinal.mem_toZFSet_iff]
      constructor
      · rintro ⟨z, hz, a, ha, rfl⟩
        refine ⟨a, ?_, rfl⟩
        rw [ZFSet.lt_rank_iff]
        exact ⟨z, hz, Order.lt_add_one_iff.mp ha⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨z, hz, haz⟩ := ZFSet.lt_rank_iff.mp ha
        exact ⟨z, hz, a, Order.lt_add_one_iff.mpr haz, rfl⟩
    exact heq ▸ hu

/-- Every ordinal `α < rank U` has its von Neumann ordinal `α.toZFSet` in `U`. -/
theorem toZFSet_mem_of_lt_rank (hU : IsUniverse U) {α : Ordinal.{u}} (hα : α < U.rank) :
    α.toZFSet ∈ U := by
  obtain ⟨y, hy, hay⟩ := ZFSet.lt_rank_iff.mp hα
  have hyr : y.rank.toZFSet ∈ U := hU.rank_toZFSet_mem y hy
  rcases hay.eq_or_lt with rfl | hlt
  · exact hyr
  · exact hU.isTransitive _ hyr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

/-- Every von Neumann stage `V_α` with `α < rank U` belongs to `U`. -/
theorem vonNeumann_mem_of_lt_rank (hU : IsUniverse U) :
    ∀ {α : Ordinal.{u}}, α < U.rank → ZFSet.vonNeumann α ∈ U := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    have hαU : α.toZFSet ∈ U := hU.toZFSet_mem_of_lt_rank hα
    have hstep : ∀ z ∈ α.toZFSet, (ZFSet.vonNeumann z.rank).powerset ∈ U := by
      intro z hz
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [Ordinal.rank_toZFSet]
      exact hU.powerset_mem (ih β hβ (hβ.trans hα))
    have hu : ZFSet.iUnion (fun z : α.toZFSet ↦ (ZFSet.vonNeumann z.1.rank).powerset) ∈ U :=
      hU.iUnion_mem hαU hstep
    have heq :
        ZFSet.iUnion (fun z : α.toZFSet ↦ (ZFSet.vonNeumann z.1.rank).powerset) =
          ZFSet.vonNeumann α := by
      ext x
      simp only [ZFSet.mem_iUnion, Subtype.exists, ZFSet.mem_powerset, ZFSet.mem_vonNeumann']
      constructor
      · rintro ⟨z, hz, hx⟩
        obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
        rw [Ordinal.rank_toZFSet] at hx
        exact ⟨β, hβ, hx⟩
      · rintro ⟨β, hβ, hx⟩
        refine ⟨β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, ?_⟩
        rwa [Ordinal.rank_toZFSet]
    exact heq ▸ hu

/-- Structure theorem: every universe `U` equals the von Neumann stage `V_{rank U}`. -/
theorem eq_vonNeumann_rank (hU : IsUniverse U) : U = ZFSet.vonNeumann U.rank := by
  ext x
  rw [ZFSet.mem_vonNeumann]
  refine ⟨ZFSet.rank_lt_of_mem, fun hx ↦ ?_⟩
  exact hU.subset_mem (hU.vonNeumann_mem_of_lt_rank hx) (ZFSet.subset_vonNeumann_self x)

end IsUniverse

/-- Total ordering of universes by inclusion (`main.tex:273`). -/
theorem isUniverse_subset_total {U₁ U₂ : ZFSet.{u}}
    (hU₁ : IsUniverse U₁) (hU₂ : IsUniverse U₂) : U₁ ⊆ U₂ ∨ U₂ ⊆ U₁ := by
  rw [hU₁.eq_vonNeumann_rank, hU₂.eq_vonNeumann_rank,
    ZFSet.vonNeumann_subset_vonNeumann_iff, ZFSet.vonNeumann_subset_vonNeumann_iff]
  exact le_total U₁.rank U₂.rank

/-- Trichotomy of universes under membership (`∈`, `=`, `∋`). -/
theorem isUniverse_mem_trichotomous {U₁ U₂ : ZFSet.{u}}
    (hU₁ : IsUniverse U₁) (hU₂ : IsUniverse U₂) : U₁ ∈ U₂ ∨ U₁ = U₂ ∨ U₂ ∈ U₁ := by
  rw [hU₁.eq_vonNeumann_rank, hU₂.eq_vonNeumann_rank,
    ZFSet.vonNeumann_mem_vonNeumann_iff, ZFSet.vonNeumann_mem_vonNeumann_iff,
    ZFSet.vonNeumann_inj]
  exact lt_trichotomy U₁.rank U₂.rank

/-- The join `universeJoin U₁ U₂ = U₁ ∪ U₂` of two universes is a universe. -/
theorem IsUniverse.join {U₁ U₂ : ZFSet.{u}}
    (hU₁ : IsUniverse U₁) (hU₂ : IsUniverse U₂) : IsUniverse (universeJoin U₁ U₂) := by
  rcases isUniverse_subset_total hU₁ hU₂ with h12 | h21
  · have heq : universeJoin U₁ U₂ = U₂ := by
      ext x
      simp only [universeJoin, ZFSet.mem_union]
      exact ⟨fun h ↦ h.elim (fun hx ↦ h12 hx) id, Or.inr⟩
    rw [heq]
    exact hU₂
  · have heq : universeJoin U₁ U₂ = U₁ := by
      ext x
      simp only [universeJoin, ZFSet.mem_union]
      exact ⟨fun h ↦ h.elim id (fun hx ↦ h21 hx), Or.inl⟩
    rw [heq]
    exact hU₁

/-- Local specification of `universeOf x` whenever a universe containing `x` exists
(requires no global Tarski axiom). -/
theorem universeOf_spec_of_exists {x : ZFSet.{u}} (h : ∃ U : ZFSet.{u}, x ∈ U ∧ IsUniverse U) :
    x ∈ universeOf x ∧ IsUniverse (universeOf x) :=
  Classical.epsilon_spec h

/-- Under Tarski's axiom, every set `x` belongs to `universeOf x` and `universeOf x` is a
universe. -/
theorem universeOf_spec (hT : TarskiAxiom.{u}) (x : ZFSet.{u}) :
    x ∈ universeOf x ∧ IsUniverse (universeOf x) := by
  obtain ⟨U, hU, hxU⟩ := hT x
  exact universeOf_spec_of_exists ⟨U, hxU, grothendieck_implies_isUniverse hU⟩

/-- Under Tarski's axiom, `universeOf x` is a universe for every `x`. -/
theorem isUniverse_universeOf (hT : TarskiAxiom.{u}) (x : ZFSet.{u}) :
    IsUniverse (universeOf x) :=
  (universeOf_spec hT x).2

/-- Under Tarski's axiom, every set `x` satisfies `x ∈ universeOf x`. -/
theorem mem_universeOf (hT : TarskiAxiom.{u}) (x : ZFSet.{u}) : x ∈ universeOf x :=
  (universeOf_spec hT x).1

/-- Under Tarski's axiom, `x ⊆ universeOf x` for every set `x` (cumulativity step). -/
theorem subset_universeOf (hT : TarskiAxiom.{u}) (x : ZFSet.{u}) : x ⊆ universeOf x :=
  (isUniverse_universeOf hT x).isTransitive x (mem_universeOf hT x)

/-- Theorem `thm:T_sort` (`main.tex:262-264`):
under Tarski's axiom, every set (and in particular every universe `U`) satisfies
`U ∈ universeOf U`. -/
theorem tSort (hT : TarskiAxiom.{u}) (U : ZFSet.{u}) :
    U ∈ universeOf U :=
  mem_universeOf hT U

/-- Iterated `universeOf^[n] x` is a universe for all `n ≥ 1` (under Tarski's axiom). -/
theorem isUniverse_universeOf_iterate (hT : TarskiAxiom.{u}) (x : ZFSet.{u})
    {n : ℕ} (hn : 0 < n) : IsUniverse (universeOf^[n] x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Function.iterate_succ_apply']
  exact isUniverse_universeOf hT (universeOf^[k] x)

/-- Iterated `universeOf^[n] U` is a universe for all `n : ℕ` when `U` is a universe. -/
theorem isUniverse_universeOf_iterate_of_isUniverse (hT : TarskiAxiom.{u}) {U : ZFSet.{u}}
    (hU : IsUniverse U) (n : ℕ) : IsUniverse (universeOf^[n] U) := by
  cases n with
  | zero => exact hU
  | succ k => exact isUniverse_universeOf_iterate hT U (Nat.succ_pos k)

/-- Cumulativity along iterated `universeOf`:
if `m ≤ n`, then `universeOf^[m] x ⊆ universeOf^[n] x`. -/
theorem universeOf_iterate_subset (hT : TarskiAxiom.{u}) (x : ZFSet.{u})
    {m n : ℕ} (hmn : m ≤ n) : universeOf^[m] x ⊆ universeOf^[n] x := by
  induction hmn with
  | refl => exact fun _ h ↦ h
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_universeOf hT _)

/-- Membership monotonicity along iterated `universeOf`: if `m < n`, then
`universeOf^[m] x ∈ universeOf^[n] x`. -/
theorem universeOf_iterate_mem (hT : TarskiAxiom.{u}) (x : ZFSet.{u})
    {m n : ℕ} (hmn : m < n) : universeOf^[m] x ∈ universeOf^[n] x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
  rw [hk, Function.iterate_succ_apply']
  have hsub : universeOf^[m] x ⊆ universeOf^[m + k] x :=
    universeOf_iterate_subset hT x (Nat.le_add_right m k)
  exact (isUniverse_universeOf hT _).subset_mem (mem_universeOf hT _) hsub

/-- First part of Theorem `thm:T_form` (`main.tex:266-270`, unconditional in ZFC):
for any two universes `U₁, U₂`, their join `U₁ ⊔ U₂ := U₁ ∪ U₂` is a universe containing
`pi T₁ T₂` whenever `T₁ ∈ U₁` and `∀ x ∈ T₁, T₂ x ∈ U₂`. -/
theorem tForm_pi {U₁ U₂ : ZFSet.{u}} (hU₁ : IsUniverse U₁) (hU₂ : IsUniverse U₂) :
    IsUniverse (universeJoin U₁ U₂) ∧
      ∀ (T₁ : ZFSet.{u}) (T₂ : ZFSet.{u} → ZFSet.{u}),
        T₁ ∈ U₁ → (∀ x ∈ T₁, T₂ x ∈ U₂) → pi T₁ T₂ ∈ universeJoin U₁ U₂ := by
  refine ⟨hU₁.join hU₂, fun T₁ T₂ hT₁ hT₂ ↦ ?_⟩
  have hsub₁ : U₁ ⊆ universeJoin U₁ U₂ := fun z hz ↦ ZFSet.mem_union.mpr (Or.inl hz)
  have hsub₂ : U₂ ⊆ universeJoin U₁ U₂ := fun z hz ↦ ZFSet.mem_union.mpr (Or.inr hz)
  exact (hU₁.join hU₂).pi_mem (hsub₁ hT₁) (fun x hx ↦ hsub₂ (hT₂ x hx))

/-- Second part of Theorem `thm:T_form` (`main.tex:271`):
under Tarski's axiom, `universeOf^[m] x ⊔ universeOf^[n] x = universeOf^[max m n] x`. -/
theorem tForm_join_iterate (hT : TarskiAxiom.{u}) (x : ZFSet.{u}) (m n : ℕ) :
    universeJoin (universeOf^[m] x) (universeOf^[n] x) = universeOf^[max m n] x := by
  rcases le_total m n with hmn | hnm
  · rw [max_eq_right hmn]
    have hsub := universeOf_iterate_subset hT x hmn
    ext z
    simp only [universeJoin, ZFSet.mem_union]
    exact ⟨fun h ↦ h.elim (fun hz ↦ hsub hz) id, Or.inr⟩
  · rw [max_eq_left hnm]
    have hsub := universeOf_iterate_subset hT x hnm
    ext z
    simp only [universeJoin, ZFSet.mem_union]
    exact ⟨fun h ↦ h.elim id (fun hz ↦ hsub hz), Or.inl⟩

/-- Theorem `thm:T_form` (`main.tex:266-272`, combined statement):
`universeJoin` is a universe closure operation for dependent products satisfying
`universeOf^[m] x ⊔ universeOf^[n] x = universeOf^[max m n] x`. -/
theorem tForm (hT : TarskiAxiom.{u}) {U₁ U₂ : ZFSet.{u}}
    (hU₁ : IsUniverse U₁) (hU₂ : IsUniverse U₂) :
    (IsUniverse (universeJoin U₁ U₂) ∧
      ∀ (T₁ : ZFSet.{u}) (T₂ : ZFSet.{u} → ZFSet.{u}),
        T₁ ∈ U₁ → (∀ x ∈ T₁, T₂ x ∈ U₂) → pi T₁ T₂ ∈ universeJoin U₁ U₂) ∧
    ∀ (x : ZFSet.{u}) (m n : ℕ),
      universeJoin (universeOf^[m] x) (universeOf^[n] x) = universeOf^[max m n] x :=
  ⟨tForm_pi hU₁ hU₂, tForm_join_iterate hT⟩

/-! ### Concrete Grothendieck universes under standard Lean axioms -/

/-- The empty set `∅` is a Grothendieck universe (`V_0`). -/
theorem isGrothendieckUniverse_empty : IsGrothendieckUniverse (∅ : ZFSet.{u}) where
  trans _ h := (ZFSet.notMem_empty _ h).elim
  pair_mem _ h := (ZFSet.notMem_empty _ h).elim
  sUnion_mem _ h := (ZFSet.notMem_empty _ h).elim
  powerset_mem _ h := (ZFSet.notMem_empty _ h).elim
  replacement _ h := (ZFSet.notMem_empty _ h).elim

private theorem finite_vonNeumann_nat (n : ℕ) :
    ((ZFSet.vonNeumann (n : Ordinal.{u}) : ZFSet.{u}) : Set ZFSet.{u}).Finite := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, ZFSet.vonNeumann_zero, ZFSet.coe_empty, Set.finite_empty]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, ZFSet.vonNeumann_add_one]
    have hpow : (𝒫 ((ZFSet.vonNeumann (n : Ordinal.{u}) : ZFSet.{u}) : Set ZFSet.{u})).Finite :=
      Set.Finite.powerset ih
    have _ : Finite (ZFSet.vonNeumann (n : Ordinal.{u})).powerset :=
      (Equiv.finite_iff (ZFSet.powersetEquiv _)).mpr hpow.to_subtype
    exact Set.toFinite _

private theorem exists_nat_rank_lt_of_finite {S : Set ZFSet.{u}} (hS : S.Finite)
    (h : ∀ x ∈ S, x.rank < Ordinal.omega0) :
    ∃ m : ℕ, ∀ x ∈ S, x.rank < (m : Ordinal.{u}) := by
  revert h
  refine Set.Finite.induction_on S hS ?_ ?_
  · intro _
    exact ⟨0, fun _ hx ↦ hx.elim⟩
  · intro a s _ _ ih h'
    obtain ⟨m, hm⟩ := ih (fun x hx ↦ h' x (Set.mem_insert_of_mem a hx))
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (h' a (Set.mem_insert a s))
    refine ⟨max (k + 1) m, fun x hx ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxs
    · rw [hk]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k))
        (Nat.cast_le.mpr (le_max_left _ _))
    · exact lt_of_lt_of_le (hm x hxs) (Nat.cast_le.mpr (le_max_right _ _))

/-- The set `V_ω` of hereditarily finite sets is an infinite Grothendieck universe in ZFC
(under standard Lean axioms). -/
theorem isGrothendieckUniverse_vonNeumann_omega :
    IsGrothendieckUniverse (ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) where
  trans x hx := ZFSet.isTransitive_vonNeumann Ordinal.omega0 x hx
  pair_mem x hx y hy := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
    exact max_lt (Ordinal.isSuccLimit_omega0.succ_lt (ZFSet.mem_vonNeumann.mp hx))
      (Ordinal.isSuccLimit_omega0.succ_lt (ZFSet.mem_vonNeumann.mp hy))
  sUnion_mem x hx :=
    ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_sUnion_le x).trans_lt (ZFSet.mem_vonNeumann.mp hx))
  powerset_mem x hx := by
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
    exact Ordinal.isSuccLimit_omega0.succ_lt (ZFSet.mem_vonNeumann.mp hx)
  replacement A hA G hfunc hval := by
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (ZFSet.mem_vonNeumann.mp hA)
    have hAsub : (A : Set ZFSet.{u}) ⊆ (ZFSet.vonNeumann (n : Ordinal.{u}) : Set ZFSet.{u}) :=
      ZFSet.coe_subset_coe.mpr (ZFSet.subset_vonNeumann.mpr hn.le)
    have hAfin : (A : Set ZFSet.{u}).Finite := (finite_vonNeumann_nat n).subset hAsub
    have himgFin : (relImage A G : Set ZFSet.{u}).Finite := by
      have hsub : (relImage A G : Set ZFSet.{u}) ⊆
          (fun a : ZFSet.{u} ↦ Classical.epsilon (G a)) '' (A : Set ZFSet.{u}) := by
        intro b hb
        simp only [SetLike.mem_coe, relImage, ZFSet.mem_range, Subtype.exists] at hb
        obtain ⟨a, ha, rfl⟩ := hb
        exact ⟨a, ha, rfl⟩
      exact (hAfin.image _).subset hsub
    have hlt : ∀ b ∈ (relImage A G : Set ZFSet.{u}), b.rank < Ordinal.omega0 := by
      intro b hb
      obtain ⟨a, ha, hab⟩ := (mem_relImage_of_functional hfunc).mp hb
      exact ZFSet.mem_vonNeumann.mp (hval a ha b hab)
    obtain ⟨m, hm⟩ := exists_nat_rank_lt_of_finite himgFin hlt
    rw [ZFSet.mem_vonNeumann]
    have hle : (relImage A G).rank ≤ (m : Ordinal.{u}) :=
      ZFSet.rank_le_iff.mpr fun b hb ↦ hm b hb
    exact hle.trans_lt (Ordinal.natCast_lt_omega0 m)

private theorem pset_lift_equiv_iff :
    ∀ {x y : PSet.{u}}, PSet.Equiv (PSet.Lift.{u, v} x) (PSet.Lift.{u, v} y) ↔ PSet.Equiv x y
  | ⟨α, A⟩, ⟨β, B⟩ => by
    constructor
    · intro h
      rw [PSet.equiv_iff] at h ⊢
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · obtain ⟨⟨b⟩, hb⟩ := h.1 ⟨a⟩
        exact ⟨b, (pset_lift_equiv_iff (x := A a) (y := B b)).mp hb⟩
      · obtain ⟨⟨a⟩, ha⟩ := h.2 ⟨b⟩
        exact ⟨a, (pset_lift_equiv_iff (x := A a) (y := B b)).mp ha⟩
    · intro h
      rw [PSet.equiv_iff] at h ⊢
      refine ⟨fun ⟨a⟩ ↦ ?_, fun ⟨b⟩ ↦ ?_⟩
      · obtain ⟨b, hb⟩ := h.1 a
        exact ⟨⟨b⟩, (pset_lift_equiv_iff (x := A a) (y := B b)).mpr hb⟩
      · obtain ⟨a, ha⟩ := h.2 b
        exact ⟨⟨a⟩, (pset_lift_equiv_iff (x := A a) (y := B b)).mpr ha⟩

/-- Canonical universe-level lifting `ZFSet.{u} → ZFSet.{max u v}` induced by `PSet.Lift`. -/
def liftZFSet : ZFSet.{u} → ZFSet.{max u v} :=
  Quotient.map PSet.Lift.{u, v} (fun _ _ h ↦ pset_lift_equiv_iff.mpr h)

/-- Injectivity of `liftZFSet`. -/
theorem liftZFSet_injective : Function.Injective liftZFSet.{u, v} := by
  intro x y h
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  exact Quotient.sound (pset_lift_equiv_iff.mp (Quotient.exact h))

/-- Membership characterization for `liftZFSet x`. -/
theorem mem_liftZFSet {x : ZFSet.{u}} {y : ZFSet.{max u v}} :
    y ∈ liftZFSet.{u, v} x ↔ ∃ z ∈ x, liftZFSet.{u, v} z = y := by
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  cases x with | mk α A =>
  change y ∈ PSet.Lift.{u, v} (PSet.mk α A) ↔
    ∃ z ∈ ZFSet.mk (PSet.mk α A), liftZFSet.{u, v} z = ZFSet.mk y
  constructor
  · rintro ⟨⟨a⟩, ha⟩
    refine ⟨ZFSet.mk (A a), ZFSet.mk_mem_iff.mpr ⟨a, PSet.Equiv.rfl⟩, ?_⟩
    exact Quotient.sound ha.symm
  · rintro ⟨z, hz, hzy⟩
    induction z using Quotient.inductionOn with | _ z =>
    obtain ⟨a, ha⟩ := ZFSet.mk_mem_iff.mp hz
    refine ⟨⟨a⟩, (Quotient.exact hzy).symm.trans (pset_lift_equiv_iff.mpr ha)⟩

/-- `liftZFSet` preserves membership. -/
theorem liftZFSet_mem_liftZFSet {x y : ZFSet.{u}} :
    liftZFSet.{u, v} x ∈ liftZFSet.{u, v} y ↔ x ∈ y := by
  rw [mem_liftZFSet]
  exact ⟨fun ⟨z, hz, heq⟩ ↦ liftZFSet_injective heq ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `liftZFSet` preserves `⊆`. -/
theorem liftZFSet_subset_liftZFSet {x y : ZFSet.{u}} :
    liftZFSet.{u, v} x ⊆ liftZFSet.{u, v} y ↔ x ⊆ y := by
  constructor
  · intro h z hz
    exact liftZFSet_mem_liftZFSet.mp (h (liftZFSet_mem_liftZFSet.mpr hz))
  · intro h z hz
    obtain ⟨w, hw, rfl⟩ := mem_liftZFSet.mp hz
    exact liftZFSet_mem_liftZFSet.mpr (h hw)

/-- `liftZFSet` preserves `∅`. -/
theorem liftZFSet_empty : liftZFSet.{u, v} (∅ : ZFSet.{u}) = ∅ := by
  ext y
  simp only [mem_liftZFSet, ZFSet.notMem_empty, false_and, exists_false]

/-- `liftZFSet` preserves unordered pairs. -/
theorem liftZFSet_pair (x y : ZFSet.{u}) :
    liftZFSet.{u, v} ({x, y} : ZFSet.{u}) = {liftZFSet.{u, v} x, liftZFSet.{u, v} y} := by
  ext z
  simp only [mem_liftZFSet, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨w, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, rfl⟩

/-- `liftZFSet` preserves `⋃₀`. -/
theorem liftZFSet_sUnion (x : ZFSet.{u}) :
    liftZFSet.{u, v} (⋃₀ x) = ⋃₀ (liftZFSet.{u, v} x) := by
  ext z
  rw [mem_liftZFSet, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨s, hs, hws⟩ := ZFSet.mem_sUnion.mp hw
    exact ⟨liftZFSet.{u, v} s, liftZFSet_mem_liftZFSet.mpr hs, liftZFSet_mem_liftZFSet.mpr hws⟩
  · rintro ⟨s', hs', hzs'⟩
    obtain ⟨s, hs, rfl⟩ := mem_liftZFSet.mp hs'
    obtain ⟨w, hws, rfl⟩ := mem_liftZFSet.mp hzs'
    exact ⟨w, ZFSet.mem_sUnion.mpr ⟨s, hs, hws⟩, rfl⟩

/-- `liftZFSet` preserves powersets. -/
theorem liftZFSet_powerset (x : ZFSet.{u}) :
    liftZFSet.{u, v} x.powerset = (liftZFSet.{u, v} x).powerset := by
  ext w
  rw [mem_liftZFSet, ZFSet.mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact liftZFSet_subset_liftZFSet.mpr (ZFSet.mem_powerset.mp hs)
  · intro hw
    let s : ZFSet.{u} := x.sep (fun a ↦ liftZFSet.{u, v} a ∈ w)
    refine ⟨s, ZFSet.mem_powerset.mpr ZFSet.sep_subset, ?_⟩
    ext t
    rw [mem_liftZFSet]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (ZFSet.mem_sep.mp ha).2
    · intro ht
      obtain ⟨a, ha, rfl⟩ := mem_liftZFSet.mp (hw ht)
      exact ⟨a, ZFSet.mem_sep.mpr ⟨ha, ht⟩, rfl⟩

/-- `liftZFSet` preserves Grothendieck universes across Lean universe levels. -/
theorem isGrothendieckUniverse_liftZFSet {U : ZFSet.{u}} (hU : IsGrothendieckUniverse U) :
    IsGrothendieckUniverse (liftZFSet.{u, v} U) where
  trans y hy z hz := by
    obtain ⟨y₀, hy₀, rfl⟩ := mem_liftZFSet.mp hy
    obtain ⟨z₀, hz₀, rfl⟩ := mem_liftZFSet.mp hz
    exact liftZFSet_mem_liftZFSet.mpr (hU.trans y₀ hy₀ hz₀)
  pair_mem y hy z hz := by
    obtain ⟨y₀, hy₀, rfl⟩ := mem_liftZFSet.mp hy
    obtain ⟨z₀, hz₀, rfl⟩ := mem_liftZFSet.mp hz
    rw [← liftZFSet_pair]
    exact liftZFSet_mem_liftZFSet.mpr (hU.pair_mem y₀ hy₀ z₀ hz₀)
  sUnion_mem y hy := by
    obtain ⟨y₀, hy₀, rfl⟩ := mem_liftZFSet.mp hy
    rw [← liftZFSet_sUnion]
    exact liftZFSet_mem_liftZFSet.mpr (hU.sUnion_mem y₀ hy₀)
  powerset_mem y hy := by
    obtain ⟨y₀, hy₀, rfl⟩ := mem_liftZFSet.mp hy
    rw [← liftZFSet_powerset]
    exact liftZFSet_mem_liftZFSet.mpr (hU.powerset_mem y₀ hy₀)
  replacement A hA G hfunc hval := by
    obtain ⟨A₀, hA₀, rfl⟩ := mem_liftZFSet.mp hA
    let G₀ : ZFSet.{u} → ZFSet.{u} → Prop :=
      fun a₀ b₀ ↦ G (liftZFSet.{u, v} a₀) (liftZFSet.{u, v} b₀)
    have hfunc₀ : ∀ a₀ ∈ A₀, ∃! b₀ : ZFSet.{u}, G₀ a₀ b₀ := by
      intro a₀ ha₀
      obtain ⟨b, hb, huniq⟩ := hfunc _ (liftZFSet_mem_liftZFSet.mpr ha₀)
      obtain ⟨b₀, _, rfl⟩ := mem_liftZFSet.mp (hval _ (liftZFSet_mem_liftZFSet.mpr ha₀) b hb)
      exact ⟨b₀, hb, fun b' hb' ↦ liftZFSet_injective (huniq _ hb')⟩
    have hval₀ : ∀ a₀ ∈ A₀, ∀ b₀ : ZFSet.{u}, G₀ a₀ b₀ → b₀ ∈ U := fun a₀ ha₀ b₀ hb₀ ↦
      liftZFSet_mem_liftZFSet.mp (hval _ (liftZFSet_mem_liftZFSet.mpr ha₀) _ hb₀)
    have himg₀ : relImage A₀ G₀ ∈ U := hU.replacement A₀ hA₀ G₀ hfunc₀ hval₀
    have heq : relImage (liftZFSet.{u, v} A₀) G = liftZFSet.{u, v} (relImage A₀ G₀) := by
      ext b
      rw [mem_relImage_of_functional hfunc, mem_liftZFSet]
      constructor
      · rintro ⟨a, ha, hab⟩
        obtain ⟨a₀, ha₀, rfl⟩ := mem_liftZFSet.mp ha
        obtain ⟨b₀, _, rfl⟩ := mem_liftZFSet.mp (hval _ ha b hab)
        exact ⟨b₀, (mem_relImage_of_functional hfunc₀).mpr ⟨a₀, ha₀, hab⟩, rfl⟩
      · rintro ⟨b₀, hb₀, rfl⟩
        obtain ⟨a₀, ha₀, hab⟩ := (mem_relImage_of_functional hfunc₀).mp hb₀
        exact ⟨liftZFSet.{u, v} a₀, liftZFSet_mem_liftZFSet.mpr ha₀, hab⟩
    rw [heq]
    exact liftZFSet_mem_liftZFSet.mpr himg₀

/-- The embedded universe of all `ZFSet.{u}` sets inside `ZFSet.{u + 1}`, built from Mathlib's
`PSet.embed`. -/
def embeddedUniverse : ZFSet.{u + 1} :=
  ZFSet.mk (PSet.embed.{u, u + 1})

/-- Membership characterization for `embeddedUniverse.{u}`: its elements are precisely the
lifted sets `liftZFSet.{u, u + 1} x`. -/
theorem mem_embeddedUniverse {y : ZFSet.{u + 1}} :
    y ∈ embeddedUniverse.{u} ↔ ∃ x : ZFSet.{u}, liftZFSet.{u, u + 1} x = y := by
  induction y using Quotient.inductionOn with | _ y =>
  change y ∈ PSet.embed.{u, u + 1} ↔ ∃ x : ZFSet.{u}, liftZFSet.{u, u + 1} x = ZFSet.mk y
  constructor
  · rintro ⟨⟨x⟩, hx⟩
    exact ⟨ZFSet.mk x, Quotient.sound hx.symm⟩
  · rintro ⟨x, hx⟩
    induction x using Quotient.inductionOn with | _ x =>
    exact ⟨⟨x⟩, (Quotient.exact hx).symm⟩

/-- `embeddedUniverse.{u}` is an uncountable Grothendieck universe in `ZFSet.{u + 1}`
(proved unconditionally under standard Lean axioms). -/
theorem isGrothendieckUniverse_embeddedUniverse :
    IsGrothendieckUniverse embeddedUniverse.{u} where
  trans y hy z hz := by
    obtain ⟨x, rfl⟩ := mem_embeddedUniverse.mp hy
    obtain ⟨w, _, rfl⟩ := mem_liftZFSet.mp hz
    exact mem_embeddedUniverse.mpr ⟨w, rfl⟩
  pair_mem y hy z hz := by
    obtain ⟨x₁, rfl⟩ := mem_embeddedUniverse.mp hy
    obtain ⟨x₂, rfl⟩ := mem_embeddedUniverse.mp hz
    exact mem_embeddedUniverse.mpr ⟨{x₁, x₂}, liftZFSet_pair x₁ x₂⟩
  sUnion_mem y hy := by
    obtain ⟨x, rfl⟩ := mem_embeddedUniverse.mp hy
    exact mem_embeddedUniverse.mpr ⟨⋃₀ x, liftZFSet_sUnion x⟩
  powerset_mem y hy := by
    obtain ⟨x, rfl⟩ := mem_embeddedUniverse.mp hy
    exact mem_embeddedUniverse.mpr ⟨x.powerset, liftZFSet_powerset x⟩
  replacement A hA G hfunc hval := by
    obtain ⟨A₀, rfl⟩ := mem_embeddedUniverse.mp hA
    let g : ZFSet.{u} → ZFSet.{u} :=
      fun a₀ ↦ Classical.epsilon (fun b₀ : ZFSet.{u} ↦ G (liftZFSet.{u, u + 1} a₀)
        (liftZFSet.{u, u + 1} b₀))
    have hg : ∀ a₀ ∈ A₀, G (liftZFSet.{u, u + 1} a₀) (liftZFSet.{u, u + 1} (g a₀)) := by
      intro a₀ ha₀
      obtain ⟨b, hb, _⟩ := hfunc _ (liftZFSet_mem_liftZFSet.mpr ha₀)
      obtain ⟨b₀, rfl⟩ := mem_embeddedUniverse.mp (hval _ (liftZFSet_mem_liftZFSet.mpr ha₀) b hb)
      exact Classical.epsilon_spec (p := fun b₀ ↦ G (liftZFSet.{u, u + 1} a₀)
        (liftZFSet.{u, u + 1} b₀)) ⟨b₀, hb⟩
    refine mem_embeddedUniverse.mpr ⟨ZFSet.range (fun a₀ : A₀ ↦ g a₀.1), ?_⟩
    ext b
    rw [mem_liftZFSet, mem_relImage_of_functional hfunc]
    constructor
    · rintro ⟨b₀, hb₀, rfl⟩
      obtain ⟨⟨a₀, ha₀⟩, rfl⟩ := ZFSet.mem_range.mp hb₀
      exact ⟨liftZFSet.{u, u + 1} a₀, liftZFSet_mem_liftZFSet.mpr ha₀, hg a₀ ha₀⟩
    · rintro ⟨a, ha, hab⟩
      obtain ⟨a₀, ha₀, rfl⟩ := mem_liftZFSet.mp ha
      obtain ⟨_, _, huniq⟩ := hfunc _ ha
      have heq : b = liftZFSet.{u, u + 1} (g a₀) :=
        (huniq b hab).trans (huniq _ (hg a₀ ha₀)).symm
      exact ⟨g a₀, ZFSet.mem_range.mpr ⟨⟨a₀, ha₀⟩, rfl⟩, heq.symm⟩

/-- Every lifted universe `liftZFSet U` lies strictly inside `embeddedUniverse`. -/
theorem liftZFSet_mem_embeddedUniverse (x : ZFSet.{u}) :
    liftZFSet.{u, u + 1} x ∈ embeddedUniverse.{u} :=
  mem_embeddedUniverse.mpr ⟨x, rfl⟩

/-- Non-degenerate joint-hypothesis witness for `grothendieck_implies_isUniverse`,
`IsUniverse.pi_mem`, and `tForm_pi` using two strictly nested concrete infinite Grothendieck
universes `liftZFSet V_ω ∈ embeddedUniverse` in `ZFSet.{u + 1}` under standard Lean axioms. -/
theorem universes_nonvacuity :
    ∃ (U₁ U₂ T₁ : ZFSet.{u + 1}) (T₂ : ZFSet.{u + 1} → ZFSet.{u + 1}),
      IsGrothendieckUniverse U₁ ∧
      IsGrothendieckUniverse U₂ ∧
      U₁ ∈ U₂ ∧
      T₁ ∈ U₁ ∧
      (∀ x ∈ T₁, T₂ x ∈ U₂) ∧
      pi T₁ T₂ ∈ universeJoin U₁ U₂ := by
  let U₁ : ZFSet.{u + 1} := liftZFSet.{u, u + 1} (ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u}))
  let U₂ : ZFSet.{u + 1} := embeddedUniverse.{u}
  let T₁ : ZFSet.{u + 1} := {∅, {∅}}
  let T₂ : ZFSet.{u + 1} → ZFSet.{u + 1} := fun _ ↦ U₁
  have hG₁ : IsGrothendieckUniverse U₁ :=
    isGrothendieckUniverse_liftZFSet isGrothendieckUniverse_vonNeumann_omega
  have hG₂ : IsGrothendieckUniverse U₂ := isGrothendieckUniverse_embeddedUniverse
  have hU₁₂ : U₁ ∈ U₂ := liftZFSet_mem_embeddedUniverse _
  have hU₁ : IsUniverse U₁ := grothendieck_implies_isUniverse hG₁
  have hU₂ : IsUniverse U₂ := grothendieck_implies_isUniverse hG₂
  have hemp : (∅ : ZFSet.{u + 1}) ∈ U₁ := by
    rw [← liftZFSet_empty.{u, u + 1}]
    exact liftZFSet_mem_liftZFSet.mpr (ZFSet.mem_vonNeumann.mpr
      (by simpa only [ZFSet.rank_empty] using Ordinal.omega0_pos))
  have hT₁ : T₁ ∈ U₁ := hU₁.pair_mem hemp (hU₁.singleton_mem hemp)
  have hT₂ : ∀ x ∈ T₁, T₂ x ∈ U₂ := fun _ _ ↦ hU₁₂
  exact ⟨U₁, U₂, T₁, T₂, hG₁, hG₂, hU₁₂, hT₁, hT₂, (tForm_pi hU₁ hU₂).2 T₁ T₂ hT₁ hT₂⟩

end Papers.arxiv_2603_12827
