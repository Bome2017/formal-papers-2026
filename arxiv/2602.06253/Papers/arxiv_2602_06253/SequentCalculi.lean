module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.Syntax
import Mathlib.Data.Finset.Union

/-!
# Labelled Sequent Calculi for Second-Order Tense Logic

Formalizes Section 4.1 of `arXiv:2602.06253v1`: world symbols, relational atoms, labelled
formulas, relational contexts, cedents, the labelled calculi `LabKt2`, `LabIKt2`, `MLabIKt2`,
and `LabIKt2DNE`, closedness invariants, cut monotonicity, and inter-calculus embeddings.
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### World Symbols, Relational Atoms, Labelled Formulas, and Sequent Components -/

/-- World symbols `Wl` (labels for worlds in labelled sequents). -/
abbrev WorldSym : Type := ℕ

/-- A relational atom `v R w` asserting accessibility from `src` to `dst`. -/
@[ext] structure RelAtom where
  /-- Source world symbol. -/
  src : WorldSym
  /-- Destination world symbol. -/
  dst : WorldSym
  deriving DecidableEq, Repr

namespace RelAtom

/-- Computable injective encoding of `RelAtom` into `ℕ`. -/
def encode (a : RelAtom) : ℕ :=
  Nat.pair a.src a.dst

theorem encode_injective : Function.Injective encode := by
  intro a b h
  have h' := Nat.pair_eq_pair.mp h
  ext <;> simp [h']

instance instCountableRelAtom : Countable RelAtom :=
  Function.Injective.countable encode_injective

instance instLinearOrderRelAtom : LinearOrder RelAtom :=
  LinearOrder.lift' encode encode_injective

/-- Rename the world symbols occurring in a relational atom by `f`. -/
@[expose] public def renameWorld (f : WorldSym → WorldSym) (a : RelAtom) : RelAtom :=
  ⟨f a.src, f a.dst⟩

@[simp] theorem renameWorld_mk (f : WorldSym → WorldSym) (u v : WorldSym) :
    renameWorld f ⟨u, v⟩ = ⟨f u, f v⟩ := rfl

@[simp] theorem renameWorld_id (a : RelAtom) : renameWorld id a = a := rfl

theorem renameWorld_comp (g f : WorldSym → WorldSym) (a : RelAtom) :
    renameWorld g (renameWorld f a) = renameWorld (fun x => g (f x)) a := rfl

end RelAtom

/-- A labelled formula `v : A` consisting of a world symbol and a formula. -/
@[ext] structure LabFormula where
  /-- World label of the formula occurrence. -/
  world : WorldSym
  /-- Underlying second-order tense formula. -/
  formula : Formula
  deriving DecidableEq, Repr

namespace LabFormula

/-- Computable injective encoding of `LabFormula` into `ℕ`. -/
def encode (lf : LabFormula) : ℕ :=
  Nat.pair lf.world lf.formula.encode

theorem encode_injective : Function.Injective encode := by
  intro a b h
  have h' := Nat.pair_eq_pair.mp h
  ext
  · exact h'.1
  · exact Formula.encode_injective h'.2

instance instCountableLabFormula : Countable LabFormula :=
  Function.Injective.countable encode_injective

instance instLinearOrderLabFormula : LinearOrder LabFormula :=
  LinearOrder.lift' encode encode_injective

/-- Rename the world label of a labelled formula by `f`. -/
@[expose] public def renameWorld (f : WorldSym → WorldSym) (lf : LabFormula) : LabFormula :=
  ⟨f lf.world, lf.formula⟩

@[simp] theorem renameWorld_mk (f : WorldSym → WorldSym) (v : WorldSym) (A : Formula) :
    renameWorld f ⟨v, A⟩ = ⟨f v, A⟩ := rfl

@[simp] theorem renameWorld_id (lf : LabFormula) : renameWorld id lf = lf := rfl

theorem renameWorld_comp (g f : WorldSym → WorldSym) (lf : LabFormula) :
    renameWorld g (renameWorld f lf) = renameWorld (fun x => g (f x)) lf := rfl

/-- Rename all propositional symbols in a labelled formula by `f`. -/
@[expose] public def renameProp (f : ℕ → ℕ) (lf : LabFormula) : LabFormula :=
  ⟨lf.world, lf.formula.renameProp f⟩

@[simp] theorem renameProp_mk (f : ℕ → ℕ) (v : WorldSym) (A : Formula) :
    renameProp f ⟨v, A⟩ = ⟨v, A.renameProp f⟩ := rfl

@[simp] theorem renameProp_id (lf : LabFormula) : renameProp id lf = lf := by
  cases lf; simp [Formula.renameProp_id]

theorem renameProp_comp (g f : ℕ → ℕ) (lf : LabFormula) :
    renameProp g (renameProp f lf) = renameProp (fun P => g (f P)) lf := by
  rcases lf with ⟨v, A⟩
  simp only [renameProp_mk, LabFormula.ext_iff, true_and]
  induction A with
  | prop _ => rfl
  | bvar _ => rfl
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih => simp [ih]
  | bbox A ih => simp [ih]
  | all A ih => simp [ih]

end LabFormula

/-- Relational context `R`, a finite set of relational atoms. -/
abbrev RelCtx : Type := Finset RelAtom

/-- Sequent cedent `Γ` or `Δ`, a finite multiset of labelled formulas. -/
abbrev Cedent : Type := Multiset LabFormula

/-- Finite set of propositional symbols occurring in a cedent. -/
def propSymsCedent (Γ : Cedent) : Finset ℕ :=
  Γ.toFinset.biUnion fun lf => lf.formula.propSyms

theorem mem_propSymsCedent {P : ℕ} {Γ : Cedent} :
    P ∈ propSymsCedent Γ ↔ ∃ lf ∈ Γ, P ∈ lf.formula.propSyms := by
  simp [propSymsCedent]

@[simp] theorem propSymsCedent_zero : propSymsCedent 0 = ∅ := by
  simp [propSymsCedent]

@[simp] theorem propSymsCedent_cons (lf : LabFormula) (Γ : Cedent) :
    propSymsCedent (lf ::ₘ Γ) = lf.formula.propSyms ∪ propSymsCedent Γ := by
  ext P; simp [mem_propSymsCedent]

@[simp] theorem propSymsCedent_add (Γ₁ Γ₂ : Cedent) :
    propSymsCedent (Γ₁ + Γ₂) = propSymsCedent Γ₁ ∪ propSymsCedent Γ₂ := by
  ext P; simp [mem_propSymsCedent, or_and_right, exists_or]

theorem propSymsCedent_singleton (lf : LabFormula) :
    propSymsCedent {lf} = lf.formula.propSyms := by
  simp [propSymsCedent]

theorem propSymsCedent_subset_of_subset {Γ Δ : Cedent} (h : ∀ x ∈ Γ, x ∈ Δ) :
    propSymsCedent Γ ⊆ propSymsCedent Δ := by
  intro P hP
  rcases mem_propSymsCedent.mp hP with ⟨lf, hlf, hPlf⟩
  exact mem_propSymsCedent.mpr ⟨lf, h lf hlf, hPlf⟩

/-- Finite set of world symbols occurring in a relational context. -/
def worldSymsRel (R : RelCtx) : Finset WorldSym :=
  R.biUnion fun a => {a.src, a.dst}

theorem mem_worldSymsRel {w : WorldSym} {R : RelCtx} :
    w ∈ worldSymsRel R ↔ ∃ a ∈ R, w = a.src ∨ w = a.dst := by
  simp [worldSymsRel]

@[simp] theorem worldSymsRel_empty : worldSymsRel ∅ = ∅ := by
  simp [worldSymsRel]

@[simp] theorem worldSymsRel_insert (a : RelAtom) (R : RelCtx) :
    worldSymsRel (insert a R) = {a.src, a.dst} ∪ worldSymsRel R := by
  ext w; simp only [mem_worldSymsRel, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨b, rfl | hb, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, h⟩
  · rintro (h | ⟨b, hb, h⟩)
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr hb, h⟩

@[simp] theorem worldSymsRel_union (R₁ R₂ : RelCtx) :
    worldSymsRel (R₁ ∪ R₂) = worldSymsRel R₁ ∪ worldSymsRel R₂ := by
  ext w; simp [mem_worldSymsRel, or_and_right, exists_or]

theorem worldSymsRel_singleton (a : RelAtom) :
    worldSymsRel {a} = {a.src, a.dst} := by
  simp [worldSymsRel]

theorem src_mem_worldSymsRel {a : RelAtom} {R : RelCtx} (h : a ∈ R) :
    a.src ∈ worldSymsRel R :=
  mem_worldSymsRel.mpr ⟨a, h, Or.inl rfl⟩

theorem dst_mem_worldSymsRel {a : RelAtom} {R : RelCtx} (h : a ∈ R) :
    a.dst ∈ worldSymsRel R :=
  mem_worldSymsRel.mpr ⟨a, h, Or.inr rfl⟩

theorem worldSymsRel_mono {R₁ R₂ : RelCtx} (h : R₁ ⊆ R₂) :
    worldSymsRel R₁ ⊆ worldSymsRel R₂ := by
  intro w hw
  rcases mem_worldSymsRel.mp hw with ⟨a, ha, hwa⟩
  exact mem_worldSymsRel.mpr ⟨a, h ha, hwa⟩

/-- Finite set of world symbols occurring in a cedent. -/
def worldSymsCedent (Γ : Cedent) : Finset WorldSym :=
  Γ.toFinset.image LabFormula.world

theorem mem_worldSymsCedent {w : WorldSym} {Γ : Cedent} :
    w ∈ worldSymsCedent Γ ↔ ∃ lf ∈ Γ, lf.world = w := by
  simp [worldSymsCedent]

@[simp] theorem worldSymsCedent_zero : worldSymsCedent 0 = ∅ := by
  simp [worldSymsCedent]

@[simp] theorem worldSymsCedent_cons (lf : LabFormula) (Γ : Cedent) :
    worldSymsCedent (lf ::ₘ Γ) = insert lf.world (worldSymsCedent Γ) := by
  ext w; simp [mem_worldSymsCedent, eq_comm]

@[simp] theorem worldSymsCedent_add (Γ₁ Γ₂ : Cedent) :
    worldSymsCedent (Γ₁ + Γ₂) = worldSymsCedent Γ₁ ∪ worldSymsCedent Γ₂ := by
  ext w; simp [mem_worldSymsCedent, or_and_right, exists_or]

theorem worldSymsCedent_singleton (lf : LabFormula) :
    worldSymsCedent {lf} = {lf.world} := by
  simp [worldSymsCedent]

theorem world_mem_worldSymsCedent {lf : LabFormula} {Γ : Cedent} (h : lf ∈ Γ) :
    lf.world ∈ worldSymsCedent Γ :=
  mem_worldSymsCedent.mpr ⟨lf, h, rfl⟩

theorem worldSymsCedent_subset_of_subset {Γ Δ : Cedent} (h : ∀ x ∈ Γ, x ∈ Δ) :
    worldSymsCedent Γ ⊆ worldSymsCedent Δ := by
  intro w hw
  rcases mem_worldSymsCedent.mp hw with ⟨lf, hlf, rfl⟩
  exact world_mem_worldSymsCedent (h lf hlf)

/-- A cedent is closed if every labelled formula in it has a closed formula. -/
@[expose] public def IsClosedCedent (Γ : Cedent) : Prop :=
  ∀ lf ∈ Γ, lf.formula.IsClosed

theorem isClosedCedent_iff {Γ : Cedent} :
    IsClosedCedent Γ ↔ ∀ lf ∈ Γ, lf.formula.IsClosed := Iff.rfl

@[simp] theorem isClosedCedent_zero : IsClosedCedent 0 := by
  intro _ h; exact absurd h (Multiset.notMem_zero _)

@[simp] theorem isClosedCedent_cons {lf : LabFormula} {Γ : Cedent} :
    IsClosedCedent (lf ::ₘ Γ) ↔ lf.formula.IsClosed ∧ IsClosedCedent Γ := by
  simp [IsClosedCedent]

@[simp] theorem isClosedCedent_add {Γ₁ Γ₂ : Cedent} :
    IsClosedCedent (Γ₁ + Γ₂) ↔ IsClosedCedent Γ₁ ∧ IsClosedCedent Γ₂ := by
  simp [IsClosedCedent, or_imp, forall_and]

theorem isClosedCedent_singleton {lf : LabFormula} :
    IsClosedCedent {lf} ↔ lf.formula.IsClosed := by
  simp [IsClosedCedent]

theorem isClosedCedent_mem {Γ : Cedent} {lf : LabFormula}
    (hΓ : IsClosedCedent Γ) (hlf : lf ∈ Γ) : lf.formula.IsClosed :=
  hΓ lf hlf

theorem isClosedCedent_of_subset {Γ Δ : Cedent}
    (hΔ : IsClosedCedent Δ) (hsub : ∀ x ∈ Γ, x ∈ Δ) : IsClosedCedent Γ :=
  fun lf hlf => hΔ lf (hsub lf hlf)

/-- Rename all world symbols in a relational context by `f`. -/
def renameWorldRel (f : WorldSym → WorldSym) (R : RelCtx) : RelCtx :=
  R.image (RelAtom.renameWorld f)

theorem mem_renameWorldRel {f : WorldSym → WorldSym} {R : RelCtx} {a : RelAtom} :
    a ∈ renameWorldRel f R ↔ ∃ b ∈ R, b.renameWorld f = a := by
  simp [renameWorldRel]

theorem renameWorldRel_mem {f : WorldSym → WorldSym} {R : RelCtx} {a : RelAtom}
    (h : a ∈ R) : a.renameWorld f ∈ renameWorldRel f R :=
  mem_renameWorldRel.mpr ⟨a, h, rfl⟩

@[simp] theorem renameWorldRel_empty (f : WorldSym → WorldSym) :
    renameWorldRel f ∅ = ∅ := by
  simp [renameWorldRel]

@[simp] theorem renameWorldRel_insert (f : WorldSym → WorldSym) (a : RelAtom) (R : RelCtx) :
    renameWorldRel f (insert a R) = insert (a.renameWorld f) (renameWorldRel f R) := by
  simp [renameWorldRel]

@[simp] theorem renameWorldRel_union (f : WorldSym → WorldSym) (R₁ R₂ : RelCtx) :
    renameWorldRel f (R₁ ∪ R₂) = renameWorldRel f R₁ ∪ renameWorldRel f R₂ := by
  simp [renameWorldRel, Finset.image_union]

@[simp] theorem renameWorldRel_id (R : RelCtx) : renameWorldRel id R = R := by
  ext a; simp [mem_renameWorldRel]

theorem renameWorldRel_mono {f : WorldSym → WorldSym} {R₁ R₂ : RelCtx} (h : R₁ ⊆ R₂) :
    renameWorldRel f R₁ ⊆ renameWorldRel f R₂ := by
  intro a ha
  rcases mem_renameWorldRel.mp ha with ⟨b, hb, rfl⟩
  exact renameWorldRel_mem (h hb)

theorem renameWorldRel_congr {f g : WorldSym → WorldSym} {R : RelCtx}
    (h : ∀ w ∈ worldSymsRel R, f w = g w) :
    renameWorldRel f R = renameWorldRel g R := by
  ext a; simp only [mem_renameWorldRel]
  constructor <;> rintro ⟨b, hb, rfl⟩ <;> refine ⟨b, hb, ?_⟩ <;> ext
  · exact (h b.src (src_mem_worldSymsRel hb)).symm
  · exact (h b.dst (dst_mem_worldSymsRel hb)).symm
  · exact h b.src (src_mem_worldSymsRel hb)
  · exact h b.dst (dst_mem_worldSymsRel hb)

/-- Rename all world labels in a cedent by `f`. -/
def renameWorldCedent (f : WorldSym → WorldSym) (Γ : Cedent) : Cedent :=
  Γ.map (LabFormula.renameWorld f)

theorem mem_renameWorldCedent {f : WorldSym → WorldSym} {Γ : Cedent} {lf : LabFormula} :
    lf ∈ renameWorldCedent f Γ ↔ ∃ lf₀ ∈ Γ, lf₀.renameWorld f = lf := by
  simp [renameWorldCedent]

@[simp] theorem renameWorldCedent_zero (f : WorldSym → WorldSym) :
    renameWorldCedent f 0 = 0 := by
  simp [renameWorldCedent]

@[simp] theorem renameWorldCedent_cons (f : WorldSym → WorldSym)
    (lf : LabFormula) (Γ : Cedent) :
    renameWorldCedent f (lf ::ₘ Γ) = lf.renameWorld f ::ₘ renameWorldCedent f Γ := by
  simp [renameWorldCedent]

@[simp] theorem renameWorldCedent_add (f : WorldSym → WorldSym) (Γ₁ Γ₂ : Cedent) :
    renameWorldCedent f (Γ₁ + Γ₂) = renameWorldCedent f Γ₁ + renameWorldCedent f Γ₂ := by
  simp [renameWorldCedent]

theorem renameWorldCedent_singleton (f : WorldSym → WorldSym) (lf : LabFormula) :
    renameWorldCedent f {lf} = {lf.renameWorld f} := by
  simp [renameWorldCedent]

@[simp] theorem renameWorldCedent_id (Γ : Cedent) : renameWorldCedent id Γ = Γ := by
  have hfun : LabFormula.renameWorld id = id := funext fun x => by cases x; rfl
  rw [renameWorldCedent, hfun, Multiset.map_id]

theorem renameWorldCedent_congr {f g : WorldSym → WorldSym} {Γ : Cedent}
    (h : ∀ w ∈ worldSymsCedent Γ, f w = g w) :
    renameWorldCedent f Γ = renameWorldCedent g Γ := by
  simp only [renameWorldCedent]
  apply Multiset.map_congr rfl
  intro lf hlf
  ext
  · exact h lf.world (world_mem_worldSymsCedent hlf)
  · rfl

@[simp] theorem propSymsCedent_renameWorldCedent (f : WorldSym → WorldSym) (Γ : Cedent) :
    propSymsCedent (renameWorldCedent f Γ) = propSymsCedent Γ := by
  ext P; simp [mem_propSymsCedent, mem_renameWorldCedent, LabFormula.renameWorld]

@[simp] theorem isClosedCedent_renameWorldCedent (f : WorldSym → WorldSym) {Γ : Cedent} :
    IsClosedCedent (renameWorldCedent f Γ) ↔ IsClosedCedent Γ := by
  simp [IsClosedCedent, mem_renameWorldCedent, LabFormula.renameWorld]

/-- Rename all propositional symbols in a cedent by `f`. -/
def renamePropCedent (f : ℕ → ℕ) (Γ : Cedent) : Cedent :=
  Γ.map (LabFormula.renameProp f)

theorem mem_renamePropCedent {f : ℕ → ℕ} {Γ : Cedent} {lf : LabFormula} :
    lf ∈ renamePropCedent f Γ ↔ ∃ lf₀ ∈ Γ, lf₀.renameProp f = lf := by
  simp [renamePropCedent]

@[simp] theorem renamePropCedent_zero (f : ℕ → ℕ) :
    renamePropCedent f 0 = 0 := by
  simp [renamePropCedent]

@[simp] theorem renamePropCedent_cons (f : ℕ → ℕ) (lf : LabFormula) (Γ : Cedent) :
    renamePropCedent f (lf ::ₘ Γ) = lf.renameProp f ::ₘ renamePropCedent f Γ := by
  simp [renamePropCedent]

@[simp] theorem renamePropCedent_add (f : ℕ → ℕ) (Γ₁ Γ₂ : Cedent) :
    renamePropCedent f (Γ₁ + Γ₂) = renamePropCedent f Γ₁ + renamePropCedent f Γ₂ := by
  simp [renamePropCedent]

theorem renamePropCedent_singleton (f : ℕ → ℕ) (lf : LabFormula) :
    renamePropCedent f {lf} = {lf.renameProp f} := by
  simp [renamePropCedent]

@[simp] theorem renamePropCedent_id (Γ : Cedent) : renamePropCedent id Γ = Γ := by
  simp [renamePropCedent]

theorem renamePropCedent_congr {f g : ℕ → ℕ} {Γ : Cedent}
    (h : ∀ P ∈ propSymsCedent Γ, f P = g P) :
    renamePropCedent f Γ = renamePropCedent g Γ := by
  simp only [renamePropCedent]
  apply Multiset.map_congr rfl
  intro lf hlf
  ext
  · rfl
  · exact Formula.renameProp_congr fun P hP =>
      h P (mem_propSymsCedent.mpr ⟨lf, hlf, hP⟩)

@[simp] theorem worldSymsCedent_renamePropCedent (f : ℕ → ℕ) (Γ : Cedent) :
    worldSymsCedent (renamePropCedent f Γ) = worldSymsCedent Γ := by
  ext w; simp [mem_worldSymsCedent, mem_renamePropCedent, LabFormula.renameProp]

theorem isClosedCedent_renamePropCedent (f : ℕ → ℕ) {Γ : Cedent}
    (h : IsClosedCedent Γ) : IsClosedCedent (renamePropCedent f Γ) := by
  intro lf hlf
  rcases mem_renamePropCedent.mp hlf with ⟨lf₀, hlf₀, rfl⟩
  exact Formula.closedAt_renameProp f (h lf₀ hlf₀)

/-! ### Labelled Sequent Calculi (Figure 2 and Section 4.1) -/

/-- Classical labelled sequent calculus `ℓKt2` (with cut when `cut = true`). -/
inductive LabKt2 (cut : Bool) : RelCtx → Cedent → Cedent → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → LabKt2 cut R {⟨v, A⟩} {⟨v, A⟩}
  | cut {R : RelCtx} {Γ Γ' Δ Δ' : Cedent} {v : WorldSym} {A : Formula} :
      cut = true → LabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ) → LabKt2 cut R (⟨v, A⟩ ::ₘ Γ') Δ' →
      LabKt2 cut R (Γ + Γ') (Δ + Δ')
  | wkL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → LabKt2 cut R Γ Δ → LabKt2 cut R (⟨v, A⟩ ::ₘ Γ) Δ
  | wkR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → LabKt2 cut R Γ Δ → LabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ)
  | cntrL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      LabKt2 cut R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) Δ → LabKt2 cut R (⟨v, A⟩ ::ₘ Γ) Δ
  | cntrR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      LabKt2 cut R Γ (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Δ) → LabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ)
  | impL {R : RelCtx} {Γ Γ' Δ Δ' : Cedent} {v : WorldSym} {A B : Formula} :
      LabKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ) → LabKt2 cut R (⟨v, B⟩ ::ₘ Γ') Δ' →
      LabKt2 cut R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) (Δ + Δ')
  | impR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A B : Formula} :
      LabKt2 cut R (⟨v, A⟩ ::ₘ Γ) (⟨v, B⟩ ::ₘ Δ) → LabKt2 cut R Γ (⟨v, .imp A B⟩ ::ₘ Δ)
  | allL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A C : Formula} :
      A.ClosedAt 1 → C.IsClosed →
      LabKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) Δ → LabKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) Δ
  | allR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ propSymsCedent Δ → P ∉ A.propSyms →
      LabKt2 cut R Γ (⟨v, A.subst0 (.prop P)⟩ ::ₘ Δ) → LabKt2 cut R Γ (⟨v, .all A⟩ ::ₘ Δ)
  | boxL {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym} {A : Formula} :
      ⟨v, w⟩ ∈ R → LabKt2 cut R (⟨w, A⟩ ::ₘ Γ) Δ → LabKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) Δ
  | boxR {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ∉ worldSymsCedent Δ → w ≠ v →
      LabKt2 cut (insert ⟨v, w⟩ R) Γ (⟨w, A⟩ ::ₘ Δ) → LabKt2 cut R Γ (⟨v, .box A⟩ ::ₘ Δ)
  | bboxL {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym} {A : Formula} :
      ⟨u, v⟩ ∈ R → LabKt2 cut R (⟨u, A⟩ ::ₘ Γ) Δ → LabKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) Δ
  | bboxR {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ∉ worldSymsCedent Δ → u ≠ v →
      LabKt2 cut (insert ⟨u, v⟩ R) Γ (⟨u, A⟩ ::ₘ Δ) → LabKt2 cut R Γ (⟨v, .bbox A⟩ ::ₘ Δ)

/-- Single-succedent intuitionistic labelled calculus `ℓIKt2`. -/
inductive LabIKt2 (cut : Bool) : RelCtx → Cedent → LabFormula → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → LabIKt2 cut R {⟨v, A⟩} ⟨v, A⟩
  | cut {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      cut = true → LabIKt2 cut R Γ ⟨v, A⟩ → LabIKt2 cut R (⟨v, A⟩ ::ₘ Γ') lf →
      LabIKt2 cut R (Γ + Γ') lf
  | wkL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      A.IsClosed → LabIKt2 cut R Γ lf → LabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) lf
  | cntrL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      LabIKt2 cut R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) lf → LabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) lf
  | impL {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A B : Formula} {lf : LabFormula} :
      LabIKt2 cut R Γ ⟨v, A⟩ → LabIKt2 cut R (⟨v, B⟩ ::ₘ Γ') lf →
      LabIKt2 cut R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) lf
  | impR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A B : Formula} :
      LabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) ⟨v, B⟩ → LabIKt2 cut R Γ ⟨v, .imp A B⟩
  | allL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A C : Formula} {lf : LabFormula} :
      A.ClosedAt 1 → C.IsClosed →
      LabIKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) lf → LabIKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) lf
  | allR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ A.propSyms →
      LabIKt2 cut R Γ ⟨v, A.subst0 (.prop P)⟩ → LabIKt2 cut R Γ ⟨v, .all A⟩
  | boxL {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨v, w⟩ ∈ R → LabIKt2 cut R (⟨w, A⟩ ::ₘ Γ) lf → LabIKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) lf
  | boxR {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ≠ v →
      LabIKt2 cut (insert ⟨v, w⟩ R) Γ ⟨w, A⟩ → LabIKt2 cut R Γ ⟨v, .box A⟩
  | bboxL {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨u, v⟩ ∈ R → LabIKt2 cut R (⟨u, A⟩ ::ₘ Γ) lf → LabIKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) lf
  | bboxR {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ≠ v →
      LabIKt2 cut (insert ⟨u, v⟩ R) Γ ⟨u, A⟩ → LabIKt2 cut R Γ ⟨v, .bbox A⟩

/-- Maehara-style multi-succedent intuitionistic labelled calculus `mℓIKt2`. -/
inductive MLabIKt2 (cut : Bool) : RelCtx → Cedent → Cedent → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → MLabIKt2 cut R {⟨v, A⟩} {⟨v, A⟩}
  | cut {R : RelCtx} {Γ Γ' Δ Δ' : Cedent} {v : WorldSym} {A : Formula} :
      cut = true → MLabIKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ) → MLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ') Δ' →
      MLabIKt2 cut R (Γ + Γ') (Δ + Δ')
  | wkL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → MLabIKt2 cut R Γ Δ → MLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) Δ
  | wkR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → MLabIKt2 cut R Γ Δ → MLabIKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ)
  | cntrL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      MLabIKt2 cut R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) Δ → MLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) Δ
  | cntrR {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A : Formula} :
      MLabIKt2 cut R Γ (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Δ) → MLabIKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ)
  | impL {R : RelCtx} {Γ Γ' Δ Δ' : Cedent} {v : WorldSym} {A B : Formula} :
      MLabIKt2 cut R Γ (⟨v, A⟩ ::ₘ Δ) → MLabIKt2 cut R (⟨v, B⟩ ::ₘ Γ') Δ' →
      MLabIKt2 cut R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) (Δ + Δ')
  | impR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A B : Formula} :
      MLabIKt2 cut R (⟨v, A⟩ ::ₘ Γ) {⟨v, B⟩} → MLabIKt2 cut R Γ {⟨v, .imp A B⟩}
  | allL {R : RelCtx} {Γ Δ : Cedent} {v : WorldSym} {A C : Formula} :
      A.ClosedAt 1 → C.IsClosed →
      MLabIKt2 cut R (⟨v, A.subst0 C⟩ ::ₘ Γ) Δ → MLabIKt2 cut R (⟨v, .all A⟩ ::ₘ Γ) Δ
  | allR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ A.propSyms →
      MLabIKt2 cut R Γ {⟨v, A.subst0 (.prop P)⟩} → MLabIKt2 cut R Γ {⟨v, .all A⟩}
  | boxL {R : RelCtx} {Γ Δ : Cedent} {v w : WorldSym} {A : Formula} :
      ⟨v, w⟩ ∈ R → MLabIKt2 cut R (⟨w, A⟩ ::ₘ Γ) Δ → MLabIKt2 cut R (⟨v, .box A⟩ ::ₘ Γ) Δ
  | boxR {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ≠ v →
      MLabIKt2 cut (insert ⟨v, w⟩ R) Γ {⟨w, A⟩} → MLabIKt2 cut R Γ {⟨v, .box A⟩}
  | bboxL {R : RelCtx} {Γ Δ : Cedent} {u v : WorldSym} {A : Formula} :
      ⟨u, v⟩ ∈ R → MLabIKt2 cut R (⟨u, A⟩ ::ₘ Γ) Δ → MLabIKt2 cut R (⟨v, .bbox A⟩ ::ₘ Γ) Δ
  | bboxR {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ≠ v →
      MLabIKt2 cut (insert ⟨u, v⟩ R) Γ {⟨u, A⟩} → MLabIKt2 cut R Γ {⟨v, .bbox A⟩}

/-- Intuitionistic labelled calculus extended with double-negation elimination `ℓIKt2 + (¬¬)`. -/
inductive LabIKt2DNE : RelCtx → Cedent → LabFormula → Prop
  | id {R : RelCtx} {v : WorldSym} {A : Formula} :
      A.IsClosed → LabIKt2DNE R {⟨v, A⟩} ⟨v, A⟩
  | cut {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      LabIKt2DNE R Γ ⟨v, A⟩ → LabIKt2DNE R (⟨v, A⟩ ::ₘ Γ') lf → LabIKt2DNE R (Γ + Γ') lf
  | wkL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      A.IsClosed → LabIKt2DNE R Γ lf → LabIKt2DNE R (⟨v, A⟩ ::ₘ Γ) lf
  | cntrL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {lf : LabFormula} :
      LabIKt2DNE R (⟨v, A⟩ ::ₘ ⟨v, A⟩ ::ₘ Γ) lf → LabIKt2DNE R (⟨v, A⟩ ::ₘ Γ) lf
  | impL {R : RelCtx} {Γ Γ' : Cedent} {v : WorldSym} {A B : Formula} {lf : LabFormula} :
      LabIKt2DNE R Γ ⟨v, A⟩ → LabIKt2DNE R (⟨v, B⟩ ::ₘ Γ') lf →
      LabIKt2DNE R (⟨v, .imp A B⟩ ::ₘ (Γ + Γ')) lf
  | impR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A B : Formula} :
      LabIKt2DNE R (⟨v, A⟩ ::ₘ Γ) ⟨v, B⟩ → LabIKt2DNE R Γ ⟨v, .imp A B⟩
  | allL {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A C : Formula} {lf : LabFormula} :
      A.ClosedAt 1 → C.IsClosed →
      LabIKt2DNE R (⟨v, A.subst0 C⟩ ::ₘ Γ) lf → LabIKt2DNE R (⟨v, .all A⟩ ::ₘ Γ) lf
  | allR {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} {P : ℕ} :
      A.ClosedAt 1 → P ∉ propSymsCedent Γ → P ∉ A.propSyms →
      LabIKt2DNE R Γ ⟨v, A.subst0 (.prop P)⟩ → LabIKt2DNE R Γ ⟨v, .all A⟩
  | boxL {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨v, w⟩ ∈ R → LabIKt2DNE R (⟨w, A⟩ ::ₘ Γ) lf → LabIKt2DNE R (⟨v, .box A⟩ ::ₘ Γ) lf
  | boxR {R : RelCtx} {Γ : Cedent} {v w : WorldSym} {A : Formula} :
      w ∉ worldSymsRel R → w ∉ worldSymsCedent Γ → w ≠ v →
      LabIKt2DNE (insert ⟨v, w⟩ R) Γ ⟨w, A⟩ → LabIKt2DNE R Γ ⟨v, .box A⟩
  | bboxL {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} {lf : LabFormula} :
      ⟨u, v⟩ ∈ R → LabIKt2DNE R (⟨u, A⟩ ::ₘ Γ) lf → LabIKt2DNE R (⟨v, .bbox A⟩ ::ₘ Γ) lf
  | bboxR {R : RelCtx} {Γ : Cedent} {u v : WorldSym} {A : Formula} :
      u ∉ worldSymsRel R → u ∉ worldSymsCedent Γ → u ≠ v →
      LabIKt2DNE (insert ⟨u, v⟩ R) Γ ⟨u, A⟩ → LabIKt2DNE R Γ ⟨v, .bbox A⟩
  | dne {R : RelCtx} {Γ : Cedent} {v : WorldSym} {A : Formula} :
      A.IsClosed → LabIKt2DNE R Γ ⟨v, A.neg.neg⟩ → LabIKt2DNE R Γ ⟨v, A⟩

/-- Provability of a closed formula in `LabKt2` (at root world `0`). -/
abbrev LabKt2.ProvableFormula (cut : Bool) (A : Formula) : Prop := LabKt2 cut ∅ 0 {⟨0, A⟩}

/-- Provability of a closed formula in `LabIKt2` (at root world `0`). -/
abbrev LabIKt2.ProvableFormula (cut : Bool) (A : Formula) : Prop := LabIKt2 cut ∅ 0 ⟨0, A⟩

/-- Provability of a closed formula in `MLabIKt2` (at root world `0`). -/
abbrev MLabIKt2.ProvableFormula (cut : Bool) (A : Formula) : Prop := MLabIKt2 cut ∅ 0 {⟨0, A⟩}

/-! ### Closedness Invariants, Cut Monotonicity, and Embeddings -/

theorem LabKt2.isClosed {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} (h : LabKt2 cut R Γ Δ) :
    IsClosedCedent Γ ∧ IsClosedCedent Δ := by
  induction h with
  | id hA => simp [isClosedCedent_singleton, hA]
  | cut _ _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨ih1.1, ih2.1.2⟩, ⟨ih1.2.2, ih2.2⟩⟩
  | wkL hA _ ih => simp [ih, hA]
  | wkR hA _ ih => simp [ih, hA]
  | cntrL _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨ih.1.1, ih.1.2.2⟩, ih.2⟩
  | cntrR _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨ih.1, ⟨ih.2.1, ih.2.2.2⟩⟩
  | impL _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨⟨ih1.2.1, ih2.1.1⟩, ih1.1, ih2.1.2⟩, ⟨ih1.2.2, ih2.2⟩⟩
  | impR _ ih =>
    simp only [isClosedCedent_cons] at ih ⊢; exact ⟨ih.1.2, ⟨ih.1.1, ih.2.1⟩, ih.2.2⟩
  | allL hA _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨hA, ih.1.2⟩, ih.2⟩
  | allR hA _ _ _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨ih.1, ⟨hA, ih.2.2⟩⟩
  | boxL _ _ ih | boxR _ _ _ _ _ ih | bboxL _ _ ih | bboxR _ _ _ _ _ ih =>
    simp only [isClosedCedent_cons] at ih ⊢; exact ih

theorem LabKt2.isClosed_left {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} (h : LabKt2 cut R Γ Δ) :
    IsClosedCedent Γ := h.isClosed.1

theorem LabKt2.isClosed_right {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} (h : LabKt2 cut R Γ Δ) :
    IsClosedCedent Δ := h.isClosed.2

theorem LabIKt2.isClosed {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) : IsClosedCedent Γ ∧ lf.formula.IsClosed := by
  induction h with
  | id hA => simp [isClosedCedent_singleton, hA]
  | cut _ _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨ih1.1, ih2.1.2⟩, ih2.2⟩
  | wkL hA _ ih => simp [ih, hA]
  | cntrL _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨ih.1.1, ih.1.2.2⟩, ih.2⟩
  | impL _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨⟨ih1.2, ih2.1.1⟩, ih1.1, ih2.1.2⟩, ih2.2⟩
  | impR _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨ih.1.2, ⟨ih.1.1, ih.2⟩⟩
  | allL hA _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨hA, ih.1.2⟩, ih.2⟩
  | allR hA _ _ _ ih => exact ⟨ih.1, hA⟩
  | boxL _ _ ih | bboxL _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ih
  | boxR _ _ _ _ ih | bboxR _ _ _ _ ih => exact ih

theorem LabIKt2.isClosed_left {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) : IsClosedCedent Γ := h.isClosed.1

theorem LabIKt2.isClosed_right {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) : lf.formula.IsClosed := h.isClosed.2

theorem MLabIKt2.isClosed {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} (h : MLabIKt2 cut R Γ Δ) :
    IsClosedCedent Γ ∧ IsClosedCedent Δ := by
  induction h with
  | id hA => simp [isClosedCedent_singleton, hA]
  | cut _ _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨ih1.1, ih2.1.2⟩, ⟨ih1.2.2, ih2.2⟩⟩
  | wkL hA _ ih => simp [ih, hA]
  | wkR hA _ ih => simp [ih, hA]
  | cntrL _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨ih.1.1, ih.1.2.2⟩, ih.2⟩
  | cntrR _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨ih.1, ⟨ih.2.1, ih.2.2.2⟩⟩
  | impL _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨⟨ih1.2.1, ih2.1.1⟩, ih1.1, ih2.1.2⟩, ⟨ih1.2.2, ih2.2⟩⟩
  | impR _ ih =>
    simp only [isClosedCedent_cons, isClosedCedent_singleton] at ih ⊢
    exact ⟨ih.1.2, ⟨ih.1.1, ih.2⟩⟩
  | allL hA _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨hA, ih.1.2⟩, ih.2⟩
  | allR hA _ _ _ ih =>
    simp only [isClosedCedent_singleton] at ih ⊢; exact ⟨ih.1, hA⟩
  | boxL _ _ ih | bboxL _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ih
  | boxR _ _ _ _ ih | bboxR _ _ _ _ ih =>
    simp only [isClosedCedent_singleton] at ih ⊢; exact ih

theorem MLabIKt2.isClosed_left {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} (h : MLabIKt2 cut R Γ Δ) :
    IsClosedCedent Γ := h.isClosed.1

theorem MLabIKt2.isClosed_right {cut : Bool} {R : RelCtx} {Γ Δ : Cedent} (h : MLabIKt2 cut R Γ Δ) :
    IsClosedCedent Δ := h.isClosed.2

theorem LabIKt2DNE.isClosed {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2DNE R Γ lf) : IsClosedCedent Γ ∧ lf.formula.IsClosed := by
  induction h with
  | id hA => simp [isClosedCedent_singleton, hA]
  | cut _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨ih1.1, ih2.1.2⟩, ih2.2⟩
  | wkL hA _ ih => simp [ih, hA]
  | cntrL _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨ih.1.1, ih.1.2.2⟩, ih.2⟩
  | impL _ _ ih1 ih2 =>
    simp only [isClosedCedent_cons, isClosedCedent_add] at ih1 ih2 ⊢
    exact ⟨⟨⟨ih1.2, ih2.1.1⟩, ih1.1, ih2.1.2⟩, ih2.2⟩
  | impR _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨ih.1.2, ⟨ih.1.1, ih.2⟩⟩
  | allL hA _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ⟨⟨hA, ih.1.2⟩, ih.2⟩
  | allR hA _ _ _ ih => exact ⟨ih.1, hA⟩
  | boxL _ _ ih | bboxL _ _ ih => simp only [isClosedCedent_cons] at ih ⊢; exact ih
  | boxR _ _ _ _ ih | bboxR _ _ _ _ ih => exact ih
  | dne hA _ ih => exact ⟨ih.1, hA⟩

theorem LabIKt2DNE.isClosed_left {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2DNE R Γ lf) : IsClosedCedent Γ := h.isClosed.1

theorem LabIKt2DNE.isClosed_right {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2DNE R Γ lf) : lf.formula.IsClosed := h.isClosed.2

theorem LabKt2.mono_cut {cut₁ cut₂ : Bool} (hcut : cut₁ = true → cut₂ = true)
    {R : RelCtx} {Γ Δ : Cedent} (h : LabKt2 cut₁ R Γ Δ) : LabKt2 cut₂ R Γ Δ := by
  induction h with
  | id hA => exact .id hA
  | cut hc _ _ ih1 ih2 => exact .cut (hcut hc) ih1 ih2
  | wkL hA _ ih => exact .wkL hA ih
  | wkR hA _ ih => exact .wkR hA ih
  | cntrL _ ih => exact .cntrL ih
  | cntrR _ ih => exact .cntrR ih
  | impL _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ ih => exact .impR ih
  | allL hA hC _ ih => exact .allL hA hC ih
  | allR hA hΓ hΔ hA' _ ih => exact .allR hA hΓ hΔ hA' ih
  | boxL hr _ ih => exact .boxL hr ih
  | boxR hR hΓ hΔ hv _ ih => exact .boxR hR hΓ hΔ hv ih
  | bboxL hr _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hΔ hv _ ih => exact .bboxR hR hΓ hΔ hv ih

theorem LabIKt2.mono_cut {cut₁ cut₂ : Bool} (hcut : cut₁ = true → cut₂ = true)
    {R : RelCtx} {Γ : Cedent} {lf : LabFormula} (h : LabIKt2 cut₁ R Γ lf) :
    LabIKt2 cut₂ R Γ lf := by
  induction h with
  | id hA => exact .id hA
  | cut hc _ _ ih1 ih2 => exact .cut (hcut hc) ih1 ih2
  | wkL hA _ ih => exact .wkL hA ih
  | cntrL _ ih => exact .cntrL ih
  | impL _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ ih => exact .impR ih
  | allL hA hC _ ih => exact .allL hA hC ih
  | allR hA hΓ hA' _ ih => exact .allR hA hΓ hA' ih
  | boxL hr _ ih => exact .boxL hr ih
  | boxR hR hΓ hv _ ih => exact .boxR hR hΓ hv ih
  | bboxL hr _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hv _ ih => exact .bboxR hR hΓ hv ih

theorem MLabIKt2.mono_cut {cut₁ cut₂ : Bool} (hcut : cut₁ = true → cut₂ = true)
    {R : RelCtx} {Γ Δ : Cedent} (h : MLabIKt2 cut₁ R Γ Δ) : MLabIKt2 cut₂ R Γ Δ := by
  induction h with
  | id hA => exact .id hA
  | cut hc _ _ ih1 ih2 => exact .cut (hcut hc) ih1 ih2
  | wkL hA _ ih => exact .wkL hA ih
  | wkR hA _ ih => exact .wkR hA ih
  | cntrL _ ih => exact .cntrL ih
  | cntrR _ ih => exact .cntrR ih
  | impL _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ ih => exact .impR ih
  | allL hA hC _ ih => exact .allL hA hC ih
  | allR hA hΓ hA' _ ih => exact .allR hA hΓ hA' ih
  | boxL hr _ ih => exact .boxL hr ih
  | boxR hR hΓ hv _ ih => exact .boxR hR hΓ hv ih
  | bboxL hr _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hv _ ih => exact .bboxR hR hΓ hv ih

theorem LabIKt2.toDNE {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) : LabIKt2DNE R Γ lf := by
  induction h with
  | id hA => exact .id hA
  | cut _ _ _ ih1 ih2 => exact .cut ih1 ih2
  | wkL hA _ ih => exact .wkL hA ih
  | cntrL _ ih => exact .cntrL ih
  | impL _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ ih => exact .impR ih
  | allL hA hC _ ih => exact .allL hA hC ih
  | allR hA hΓ hA' _ ih => exact .allR hA hΓ hA' ih
  | boxL hr _ ih => exact .boxL hr ih
  | boxR hR hΓ hv _ ih => exact .boxR hR hΓ hv ih
  | bboxL hr _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hv _ ih => exact .bboxR hR hΓ hv ih

theorem LabIKt2.toMLabIKt2 {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) : MLabIKt2 cut R Γ {lf} := by
  induction h with
  | id hA => exact .id hA
  | cut hc _ _ ih1 ih2 =>
    simpa only [Multiset.singleton_add, zero_add] using .cut hc ih1 ih2
  | wkL hA _ ih => exact .wkL hA ih
  | cntrL _ ih => exact .cntrL ih
  | impL _ _ ih1 ih2 =>
    simpa only [Multiset.singleton_add, zero_add] using .impL ih1 ih2
  | impR _ ih => exact .impR ih
  | allL hA hC _ ih => exact .allL hA hC ih
  | allR hA hΓ hA' _ ih => exact .allR hA hΓ hA' ih
  | boxL hr _ ih => exact .boxL hr ih
  | boxR hR hΓ hv _ ih => exact .boxR hR hΓ hv ih
  | bboxL hr _ ih => exact .bboxL hr ih
  | bboxR hR hΓ hv _ ih => exact .bboxR hR hΓ hv ih

theorem MLabIKt2.toLabKt2 {cut : Bool} {R : RelCtx} {Γ Δ : Cedent}
    (h : MLabIKt2 cut R Γ Δ) : LabKt2 cut R Γ Δ := by
  induction h with
  | id hA => exact .id hA
  | cut hc _ _ ih1 ih2 => exact .cut hc ih1 ih2
  | wkL hA _ ih => exact .wkL hA ih
  | wkR hA _ ih => exact .wkR hA ih
  | cntrL _ ih => exact .cntrL ih
  | cntrR _ ih => exact .cntrR ih
  | impL _ _ ih1 ih2 => exact .impL ih1 ih2
  | impR _ ih => exact .impR ih
  | allL hA hC _ ih => exact .allL hA hC ih
  | @allR _ _ v _ P hA hΓ hA' _ ih => exact .allR hA hΓ (by simp) hA' ih
  | boxL hr _ ih => exact .boxL hr ih
  | @boxR _ _ v w _ hR hΓ hv _ ih => exact .boxR hR hΓ (by simp) hv ih
  | bboxL hr _ ih => exact .bboxL hr ih
  | @bboxR _ _ u v _ hR hΓ hu _ ih => exact .bboxR hR hΓ (by simp) hu ih

theorem LabIKt2.toLabKt2 {cut : Bool} {R : RelCtx} {Γ : Cedent} {lf : LabFormula}
    (h : LabIKt2 cut R Γ lf) : LabKt2 cut R Γ {lf} :=
  h.toMLabIKt2.toLabKt2


end

end Papers.arxiv_2602_06253
