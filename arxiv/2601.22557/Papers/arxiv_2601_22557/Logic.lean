module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Du, William Mansky, Paolo G. Giarrusso,
   Gregory Malecha, "Recursive Mutexes in Separation Logic", arXiv:2601.22557,
   https://arxiv.org/abs/2601.22557. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2601_22557.Resource
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Erase

/-!
# Step-Indexed Impredicative Separation Logic (`IProp`)

This module constructs the affine step-indexed impredicative separation logic (BI algebra with
ghost ownership and impredicative invariants) used to state and prove the specifications of
`arXiv:2601.22557` ("Recursive Mutexes in Separation Logic").

## Main definitions

* `Pred`, `World`, `worldTruncOne`, `worldDrop`, `WorldExt`, `WorldWF`, `ValidWorld`:
  Structurally recursive step-indexed impredicative invariant worlds with invariant opening and
  fresh allocation.
* `IProp`: Step-, world-, and resource-monotone separation logic assertions.
* `Entails`, `BiEntails`: Separation logic entailment (`⊢`) and bi-entailment (`⊣⊢`).
* `IProp.pure`, `IProp.emp`, `IProp.sep`, `IProp.wand`, `IProp.and`, `IProp.or`, `IProp.ex`,
  `IProp.all`, `IProp.ownRes`, `IProp.pointsTo`, `IProp.knowInv`: Core BI connectives, resource
  ownership, fractional heap points-to, and invariant knowledge.

## Main results

* Standard BI laws: reflexivity, transitivity, commutativity, associativity, unit laws, affine
  weakening, wand adjunction, framing, and quantifier introduction/elimination.
* `IProp.pointsTo_add`, `IProp.pointsTo_agree`: Fractional points-to splitting/combining and
  agreement.
* `IProp.knowInv_dup`: Persistence (duplicability) of invariant assertions.
* `ValidWorld.openInv`, `ValidWorld.allocInv`: Sound invariant opening/closing and fresh
  invariant allocation.
-/

public section

namespace Papers.arxiv_2601_22557

/-- Structurally recursive step-indexed predicate towers: `Pred n` stores a predicate at step `n`
    together with its downward truncations for all steps `k < n`. -/
@[expose] def Pred : ℕ → Type
  | 0 => Unit → Resource → Prop
  | n + 1 => ((GName → Option (Pred n)) → Resource → Prop) × Pred n

/-- Step-indexed impredicative invariant worlds: trivial at step `0`, and a map from invariant
    names to `Pred n` at step `n + 1`. -/
@[expose] def World : ℕ → Type
  | 0 => Unit
  | n + 1 => GName → Option (Pred n)

/-- Top-level satisfaction predicate extracted from `Pred n`. -/
def predHead : {n : ℕ} → Pred n → World n → Resource → Prop
  | 0, Q => Q
  | _ + 1, Q => Q.1

/-- The empty world with no allocated invariants at step `n`. -/
def worldEmpty : (n : ℕ) → World n
  | 0 => ()
  | _ + 1 => fun _ ↦ none

/-- Truncate a world by one step from `n + 1` down to `n`. -/
def worldTruncOne : {n : ℕ} → World (n + 1) → World n
  | 0, _ => ()
  | _ + 1, w => fun γ ↦ (w γ).map Prod.snd

/-- Truncate a world by `k` steps from `n + k` down to `n`. -/
def worldDrop : {n : ℕ} → (k : ℕ) → World (n + k) → World n
  | _, 0, w => w
  | _, k + 1, w => worldDrop k (worldTruncOne w)

/-- Dropping `0` steps is the identity. -/
@[simp]
theorem worldDrop_zero {n : ℕ} (w : World n) : worldDrop 0 w = w := by
  simp [worldDrop]

/-- Dropping `k + 1` steps peels off `worldTruncOne` first. -/
theorem worldDrop_succ {n k : ℕ} (w : World (n + (k + 1))) :
    worldDrop (k + 1) w = worldDrop k (worldTruncOne w) := by
  simp [worldDrop]

/-- World extension: `w'` extends `w` by possibly allocating fresh invariants while preserving all
    previously allocated invariants identically. -/
def WorldExt : {n : ℕ} → World n → World n → Prop
  | 0, _, _ => True
  | _ + 1, w, w' => ∀ γ Q, w γ = some Q → w' γ = some Q

/-- Reflexivity of world extension. -/
theorem WorldExt.refl : {n : ℕ} → (w : World n) → WorldExt w w
  | 0, _ => trivial
  | _ + 1, _ => fun _ _ h ↦ h

/-- Transitivity of world extension. -/
theorem WorldExt.trans : {n : ℕ} → {w₁ w₂ w₃ : World n} →
    WorldExt w₁ w₂ → WorldExt w₂ w₃ → WorldExt w₁ w₃
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, h₁₂, h₂₃ => fun γ Q h ↦ h₂₃ γ Q (h₁₂ γ Q h)

/-- One-step truncation preserves world extension. -/
theorem WorldExt.truncOne : {n : ℕ} → {w₁ w₂ : World (n + 1)} →
    WorldExt w₁ w₂ → WorldExt (worldTruncOne w₁) (worldTruncOne w₂)
  | 0, _, _, _ => trivial
  | _ + 1, w₁, w₂, hext => by
    intro γ Q hQ
    cases hw : w₁ γ with
    | none =>
      simp only [worldTruncOne, hw] at hQ
      cases hQ
    | some Q₀ =>
      simp only [worldTruncOne, hw] at hQ
      cases hQ
      have h2 := hext γ Q₀ hw
      simp only [worldTruncOne, h2]
      rfl

/-- `k`-step truncation preserves world extension. -/
theorem WorldExt.drop : {n : ℕ} → (k : ℕ) → {w₁ w₂ : World (n + k)} →
    WorldExt w₁ w₂ → WorldExt (worldDrop k w₁) (worldDrop k w₂)
  | _, 0, _, _, hext => hext
  | _, k + 1, _, _, hext => WorldExt.drop k hext.truncOne

/-- Well-formedness of a step-indexed predicate tower `Q : Pred n`: step-monotone, world-monotone,
    and upward-closed under valid resource composition at every level. -/
def PredWF : {n : ℕ} → Pred n → Prop
  | 0, Q =>
    ∀ (w : World 0) (r₁ r₂ : Resource), URA.Valid (r₁ * r₂) → Q w r₁ → Q w (r₁ * r₂)
  | n + 1, Q =>
    (∀ (w : World (n + 1)) (r : Resource), Q.1 w r → predHead Q.2 (worldTruncOne w) r) ∧
    (∀ (w₁ w₂ : World (n + 1)) (r : Resource), WorldExt w₁ w₂ → Q.1 w₁ r → Q.1 w₂ r) ∧
    (∀ (w : World (n + 1)) (r₁ r₂ : Resource),
      URA.Valid (r₁ * r₂) → Q.1 w r₁ → Q.1 w (r₁ * r₂)) ∧
    PredWF Q.2

/-- World-extension monotonicity of `predHead` for any well-formed predicate tower. -/
theorem PredWF.world_mono : {n : ℕ} → {Q : Pred n} → PredWF Q →
    ∀ {w₁ w₂ : World n} (r : Resource), WorldExt w₁ w₂ → predHead Q w₁ r → predHead Q w₂ r
  | 0, _, _, _, _, _, _, h => h
  | _ + 1, _, hwf, w₁, w₂, r, hext, h => hwf.2.1 w₁ w₂ r hext h

/-- Well-formedness of a world: every allocated invariant stores a well-formed predicate tower. -/
def WorldWF : {n : ℕ} → World n → Prop
  | 0, _ => True
  | _ + 1, w => ∀ γ Q, w γ = some Q → PredWF Q

/-- The empty world is well-formed at every step index. -/
theorem worldWF_empty : (n : ℕ) → WorldWF (worldEmpty n)
  | 0 => trivial
  | _ + 1 => fun _ _ h ↦ by cases h

/-- One-step truncation preserves world well-formedness. -/
theorem WorldWF.truncOne : {n : ℕ} → {w : World (n + 1)} →
    WorldWF w → WorldWF (worldTruncOne w)
  | 0, _, _ => trivial
  | _ + 1, w, hwf => by
    intro γ Q hQ
    cases hw : w γ with
    | none =>
      simp only [worldTruncOne, hw] at hQ
      cases hQ
    | some Q₀ =>
      simp only [worldTruncOne, hw] at hQ
      cases hQ
      exact (hwf γ Q₀ hw).2.2.2

/-- `k`-step truncation preserves world well-formedness. -/
theorem WorldWF.drop : {n : ℕ} → (k : ℕ) → {w : World (n + k)} →
    WorldWF w → WorldWF (worldDrop k w)
  | _, 0, _, hwf => hwf
  | _, k + 1, _, hwf => WorldWF.drop k hwf.truncOne

/-- Step-indexed affine separation logic propositions (`IProp`): monotone under step truncation,
    world extension, and resource composition (preserving validity). -/
@[ext]
structure IProp : Type where
  /-- Semantic satisfaction predicate at step `n`, world `w`, and resource `r`. -/
  holds : (n : ℕ) → World n → Resource → Prop
  /-- Downward closure under one-step world truncation. -/
  step_mono : ∀ {n : ℕ} (w : World (n + 1)) (r : Resource),
    holds (n + 1) w r → holds n (worldTruncOne w) r
  /-- Upward closure under world extension. -/
  world_mono : ∀ {n : ℕ} {w₁ w₂ : World n} (r : Resource),
    WorldExt w₁ w₂ → holds n w₁ r → holds n w₂ r
  /-- Upward closure under valid resource framing (affinity). -/
  res_mono : ∀ {n : ℕ} {r₁ r₂ : Resource} (w : World n),
    URA.Valid (r₁ * r₂) → holds n w r₁ → holds n w (r₁ * r₂)

/-- `k`-step downward closure for any `IProp`. -/
theorem IProp.step_drop (P : IProp) : {n : ℕ} → (k : ℕ) → (w : World (n + k)) → (r : Resource) →
    P.holds (n + k) w r → P.holds n (worldDrop k w) r
  | _, 0, _, _, h => h
  | _, k + 1, w, r, h => P.step_drop k (worldTruncOne w) r (P.step_mono w r h)

/-- Convert an `IProp` into a step-indexed predicate tower `Pred n`. -/
def predOfIProp (P : IProp) : (n : ℕ) → Pred n
  | 0 => P.holds 0
  | n + 1 => (P.holds (n + 1), predOfIProp P n)

/-- Head of `predOfIProp P n` is `P.holds n`. -/
theorem predHead_predOfIProp (P : IProp) : (n : ℕ) → predHead (predOfIProp P n) = P.holds n
  | 0 => rfl
  | _ + 1 => rfl

/-- Tail of `predOfIProp P (n + 1)` is `predOfIProp P n`. -/
theorem snd_predOfIProp (P : IProp) (n : ℕ) : (predOfIProp P (n + 1)).2 = predOfIProp P n := by
  simp [predOfIProp]

/-- Every predicate tower built from an `IProp` is well-formed. -/
theorem predWF_predOfIProp (P : IProp) : (n : ℕ) → PredWF (predOfIProp P n)
  | 0 => by
    intro w r₁ r₂ hv h
    exact P.res_mono w hv h
  | n + 1 =>
    ⟨fun w r h ↦ by rw [snd_predOfIProp, predHead_predOfIProp]; exact P.step_mono w r h,
     fun _ _ r hext h ↦ P.world_mono r hext h,
     fun w _ _ hv h ↦ P.res_mono w hv h,
     predWF_predOfIProp P n⟩

/-- Extending a world `w : World (n + 1)` at invariant name `γ` with invariant `P`. -/
def worldExtend {n : ℕ} (w : World (n + 1)) (γ : GName) (P : IProp) : World (n + 1) :=
  fun γ' ↦ if γ' = γ then some (predOfIProp P n) else w γ'

/-- Lookup at the newly allocated name `γ` in `worldExtend`. -/
theorem worldExtend_self {n : ℕ} (w : World (n + 1)) (γ : GName) (P : IProp) :
    worldExtend w γ P γ = some (predOfIProp P n) := by
  simp [worldExtend]

/-- Lookup at any name `γ' ≠ γ` in `worldExtend`. -/
theorem worldExtend_ne {n : ℕ} (w : World (n + 1)) {γ γ' : GName} (hne : γ' ≠ γ) (P : IProp) :
    worldExtend w γ P γ' = w γ' := by
  simp [worldExtend, hne]

/-- Extending a world at an unallocated name `γ` is a valid `WorldExt`. -/
theorem worldExt_extend {n : ℕ} {w : World (n + 1)} {γ : GName} (hfresh : w γ = none)
    (P : IProp) : WorldExt w (worldExtend w γ P) := by
  intro γ' Q hQ
  by_cases h : γ' = γ
  · subst h; rw [hfresh] at hQ; cases hQ
  · rw [worldExtend_ne w h P]; exact hQ

/-- Extending a well-formed world with any `IProp` preserves `WorldWF`. -/
theorem worldWF_extend {n : ℕ} {w : World (n + 1)} (hwf : WorldWF w) (γ : GName) (P : IProp) :
    WorldWF (worldExtend w γ P) := by
  intro γ' Q hQ
  by_cases h : γ' = γ
  · subst h
    rw [worldExtend_self] at hQ
    cases hQ
    exact predWF_predOfIProp P n
  · rw [worldExtend_ne w h P] at hQ
    exact hwf γ' Q hQ

/-- Satisfaction of the active invariant pool `active` at step `n`, world `w`, and resource
    `r_inv`. -/
def ValidWorld : {n : ℕ} → Finset GName → World n → Resource → Prop
  | 0, _, _, r_inv => URA.Valid r_inv
  | _ + 1, active, w, r_inv =>
    (∀ γ, (w γ).isSome ↔ γ ∈ active) ∧
    ∃ f : GName → Resource,
      r_inv = ∏ γ ∈ active, f γ ∧
      ∀ γ ∈ active, ∃ Q, w γ = some Q ∧ predHead Q (worldTruncOne w) (f γ)

/-- The empty active set and unit resource satisfy `ValidWorld` in the empty world. -/
theorem validWorld_empty : (n : ℕ) → ValidWorld ∅ (worldEmpty n) 1
  | 0 => URA.valid_one
  | _ + 1 => by
    refine ⟨fun _ ↦ by simp [worldEmpty], fun _ ↦ 1, by simp, fun _ h ↦ by simp at h⟩

/-- Truncating one step preserves `ValidWorld` for any well-formed world. -/
theorem ValidWorld.truncOne {n : ℕ} {active : Finset GName} {w : World (n + 1)}
    {r_inv : Resource} (hwf : WorldWF w) (hvw : ValidWorld active w r_inv)
    (hv : URA.Valid r_inv) :
    ValidWorld active (worldTruncOne w) r_inv := by
  cases n with
  | zero => exact hv
  | succ m =>
    rcases hvw with ⟨hdom, f, rfl, hsat⟩
    refine ⟨?_, f, rfl, ?_⟩
    · intro γ
      rw [← hdom γ]
      simp only [worldTruncOne]
      cases w γ <;> rfl
    · intro γ hγ
      rcases hsat γ hγ with ⟨Q, hQ, hfγ⟩
      refine ⟨Q.2, ?_, ?_⟩
      · simp only [worldTruncOne, hQ]; rfl
      · exact (hwf γ Q hQ).1 (worldTruncOne w) (f γ) hfγ

/-- Opening a known invariant `γ` in `ValidWorld` splits out its resource `r_γ` and yields a
    closing rule restoring `ValidWorld` once the invariant is re-established. -/
theorem ValidWorld.openInv {n : ℕ} {active : Finset GName} {w : World (n + 1)}
    {r_inv : Resource} {γ : GName} {Q : Pred n}
    (hvw : ValidWorld active w r_inv) (hγQ : w γ = some Q) :
    ∃ r_γ r_rest : Resource,
      r_inv = r_γ * r_rest ∧
      predHead Q (worldTruncOne w) r_γ ∧
      (∀ r_γ' : Resource,
        predHead Q (worldTruncOne w) r_γ' →
        ValidWorld active w (r_γ' * r_rest)) := by
  classical
  rcases hvw with ⟨hdom, f, rfl, hsat⟩
  have hmem : γ ∈ active := (hdom γ).mp (by simp [hγQ])
  have hprod : ∏ ι ∈ active, f ι = f γ * ∏ ι ∈ active.erase γ, f ι :=
    (Finset.mul_prod_erase active f hmem).symm
  rcases hsat γ hmem with ⟨Q', hQ', hfγ⟩
  rw [hγQ] at hQ'
  cases hQ'
  refine ⟨f γ, ∏ ι ∈ active.erase γ, f ι, hprod, hfγ, ?_⟩
  intro r_γ' hr'
  refine ⟨hdom, Function.update f γ r_γ', ?_, ?_⟩
  · rw [← Finset.mul_prod_erase active (Function.update f γ r_γ') hmem]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun ι hι ↦ ?_
    exact (Function.update_of_ne (Finset.ne_of_mem_erase hι) r_γ' f).symm
  · intro ι hι
    by_cases heq : ι = γ
    · subst heq
      exact ⟨Q, hγQ, by simpa using hr'⟩
    · rcases hsat ι hι with ⟨Qι, hQι, hfι⟩
      exact ⟨Qι, hQι, by simpa [Function.update_of_ne heq] using hfι⟩

/-- Allocating a fresh invariant `γ ∉ active` with assertion `P` in `ValidWorld`. -/
theorem ValidWorld.allocInv {n : ℕ} {active : Finset GName} {w : World (n + 1)}
    {r_inv r_P : Resource} {γ : GName} (P : IProp)
    (hwf : WorldWF w) (hvw : ValidWorld active w r_inv) (hnotmem : γ ∉ active)
    (hP : P.holds n (worldTruncOne w) r_P) :
    let w' := worldExtend w γ P
    WorldExt w w' ∧ WorldWF w' ∧ w' γ = some (predOfIProp P n) ∧
    ValidWorld (insert γ active) w' (r_P * r_inv) := by
  classical
  rcases hvw with ⟨hdom, f, rfl, hsat⟩
  have hfresh : w γ = none := by
    cases h : w γ with
    | none => rfl
    | some Q => exact False.elim (hnotmem ((hdom γ).mp (by simp [h])))
  have hext : WorldExt w (worldExtend w γ P) := worldExt_extend hfresh P
  have hwf' : WorldWF (worldExtend w γ P) := worldWF_extend hwf γ P
  refine ⟨hext, hwf', worldExtend_self w γ P, ?_, Function.update f γ r_P, ?_, ?_⟩
  · intro ι
    by_cases h : ι = γ
    · subst h; simp [worldExtend_self]
    · rw [worldExtend_ne w h P, hdom ι, Finset.mem_insert]
      simp [h]
  · rw [Finset.prod_insert hnotmem, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun ι hι ↦ ?_
    have hne : ι ≠ γ := fun heq ↦ hnotmem (heq ▸ hι)
    exact (Function.update_of_ne hne r_P f).symm
  · intro ι hι
    by_cases h : ι = γ
    · subst h
      refine ⟨predOfIProp P n, worldExtend_self w ι P, ?_⟩
      simp only [Function.update_self, predHead_predOfIProp]
      exact P.world_mono r_P hext.truncOne hP
    · have hι' : ι ∈ active := (Finset.mem_insert.mp hι).resolve_left h
      rcases hsat ι hι' with ⟨Qι, hQι, hfι⟩
      refine ⟨Qι, by rw [worldExtend_ne w h P]; exact hQι, ?_⟩
      rw [Function.update_of_ne h]
      exact (hwf ι Qι hQι).world_mono (f ι) hext.truncOne hfι

/-- Separation logic entailment `P ⊢ Q`: at every step, well-formed world, and valid resource,
    `P` implies `Q`. -/
def Entails (P Q : IProp) : Prop :=
  ∀ (n : ℕ) (w : World n) (r : Resource),
    WorldWF w → URA.Valid r → P.holds n w r → Q.holds n w r

/-- Apply an entailment `P ⊢ Q` semantically at step `n`, world `w`, and valid resource `r`. -/
theorem Entails.apply {P Q : IProp} (h : Entails P Q) {n : ℕ} {w : World n} {r : Resource}
    (hwf : WorldWF w) (hv : URA.Valid r) (hP : P.holds n w r) : Q.holds n w r :=
  h n w r hwf hv hP

/-- Introduce an entailment `P ⊢ Q` semantically. -/
theorem Entails.mk {P Q : IProp}
    (h : ∀ (n : ℕ) (w : World n) (r : Resource),
      WorldWF w → URA.Valid r → P.holds n w r → Q.holds n w r) : Entails P Q :=
  h

/-- Separation logic bi-entailment `P ⊣⊢ Q`. -/
def BiEntails (P Q : IProp) : Prop :=
  Entails P Q ∧ Entails Q P

/-- Introduce a bi-entailment `P ⊣⊢ Q` from its two directions. -/
theorem BiEntails.mk {P Q : IProp} (h₁ : Entails P Q) (h₂ : Entails Q P) : BiEntails P Q :=
  ⟨h₁, h₂⟩

/-- Forward entailment extracted from `P ⊣⊢ Q`. -/
theorem BiEntails.mp {P Q : IProp} (h : BiEntails P Q) : Entails P Q :=
  h.1

/-- Backward entailment extracted from `P ⊣⊢ Q`. -/
theorem BiEntails.mpr {P Q : IProp} (h : BiEntails P Q) : Entails Q P :=
  h.2

/-- Reflexivity of entailment. -/
theorem Entails.refl (P : IProp) : Entails P P :=
  fun _ _ _ _ _ h ↦ h

/-- Transitivity of entailment. -/
theorem Entails.trans {P Q R : IProp} (h₁ : Entails P Q) (h₂ : Entails Q R) : Entails P R :=
  fun n w r hwf hv hP ↦ h₂ n w r hwf hv (h₁ n w r hwf hv hP)

/-- Reflexivity of bi-entailment. -/
theorem BiEntails.refl (P : IProp) : BiEntails P P :=
  ⟨Entails.refl P, Entails.refl P⟩

/-- Symmetry of bi-entailment. -/
theorem BiEntails.symm {P Q : IProp} (h : BiEntails P Q) : BiEntails Q P :=
  ⟨h.2, h.1⟩

/-- Transitivity of bi-entailment. -/
theorem BiEntails.trans {P Q R : IProp} (h₁ : BiEntails P Q) (h₂ : BiEntails Q R) :
    BiEntails P R :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Pure assertion `⌜φ⌝`. -/
def IProp.pure (φ : Prop) : IProp where
  holds _ _ _ := φ
  step_mono _ _ h := h
  world_mono _ _ h := h
  res_mono _ _ h := h

/-- The unit assertion `emp` (equivalent to `⌜True⌝` in affine separation logic). -/
def IProp.emp : IProp := IProp.pure True

/-- Separating conjunction `P ∗ Q`. -/
def IProp.sep (P Q : IProp) : IProp where
  holds n w r := ∃ r₁ r₂ : Resource, r = r₁ * r₂ ∧ P.holds n w r₁ ∧ Q.holds n w r₂
  step_mono w r := by
    rintro ⟨r₁, r₂, rfl, h₁, h₂⟩
    exact ⟨r₁, r₂, rfl, P.step_mono w r₁ h₁, Q.step_mono w r₂ h₂⟩
  world_mono r hext := by
    rintro ⟨r₁, r₂, rfl, h₁, h₂⟩
    exact ⟨r₁, r₂, rfl, P.world_mono r₁ hext h₁, Q.world_mono r₂ hext h₂⟩
  res_mono {n r₁ r₂} w hv := by
    rintro ⟨a, b, rfl, ha, hb⟩
    refine ⟨a, b * r₂, mul_assoc a b r₂, ha, ?_⟩
    have hv' : URA.Valid (b * r₂) := URA.valid_of_mul_right (mul_assoc a b r₂ ▸ hv)
    exact Q.res_mono w hv' hb

/-- Separating implication (magic wand) `P -∗ Q`. -/
def IProp.wand (P Q : IProp) : IProp where
  holds n w r :=
    ∀ (m k : ℕ) (heq : n = m + k) (w' : World m) (r' : Resource),
      WorldWF w' → WorldExt (worldDrop k (heq ▸ w)) w' → URA.Valid (r * r') →
      P.holds m w' r' → Q.holds m w' (r * r')
  step_mono {n} w r hw := by
    intro m k heq w' r' hwf hext hv hP
    have heq' : n + 1 = m + (k + 1) := by omega
    have hdrop : worldDrop (k + 1) (heq' ▸ w) = worldDrop k (heq ▸ worldTruncOne w) := by
      subst heq
      rfl
    rw [← hdrop] at hext
    exact hw m (k + 1) heq' w' r' hwf hext hv hP
  world_mono {n} {w₁ w₂} r hext hw := by
    intro m k heq w' r' hwf hext' hv hP
    subst heq
    exact hw m k rfl w' r' hwf ((hext.drop k).trans hext') hv hP
  res_mono {n r₁ r₂} _ _ hw := by
    intro m k heq w' r' hwf hext hv hP
    have hv1 : URA.Valid (r₁ * (r₂ * r')) := by rwa [← mul_assoc]
    have hP' : P.holds m w' (r₂ * r') := by
      have hv2 : URA.Valid (r' * r₂) := by
        rw [mul_comm]; exact URA.valid_of_mul_right hv1
      simpa [mul_comm] using P.res_mono w' hv2 hP
    have hQ := hw m k heq w' (r₂ * r') hwf hext hv1 hP'
    rwa [← mul_assoc] at hQ

/-- Ordinary conjunction `P ∧ Q`. -/
def IProp.and (P Q : IProp) : IProp where
  holds n w r := P.holds n w r ∧ Q.holds n w r
  step_mono w r hpq := ⟨P.step_mono w r hpq.1, Q.step_mono w r hpq.2⟩
  world_mono r hext hpq := ⟨P.world_mono r hext hpq.1, Q.world_mono r hext hpq.2⟩
  res_mono w hv hpq := ⟨P.res_mono w hv hpq.1, Q.res_mono w hv hpq.2⟩

/-- Disjunction `P ∨ Q`. -/
def IProp.or (P Q : IProp) : IProp where
  holds n w r := P.holds n w r ∨ Q.holds n w r
  step_mono w r hpq := hpq.imp (P.step_mono w r) (Q.step_mono w r)
  world_mono r hext hpq := hpq.imp (P.world_mono r hext) (Q.world_mono r hext)
  res_mono w hv hpq := hpq.imp (P.res_mono w hv) (Q.res_mono w hv)

/-- Existential quantification `∃ x, P x`. -/
def IProp.ex {α : Type*} (P : α → IProp) : IProp where
  holds n w r := ∃ x, (P x).holds n w r
  step_mono w r := fun ⟨x, hx⟩ ↦ ⟨x, (P x).step_mono w r hx⟩
  world_mono r hext := fun ⟨x, hx⟩ ↦ ⟨x, (P x).world_mono r hext hx⟩
  res_mono w hv := fun ⟨x, hx⟩ ↦ ⟨x, (P x).res_mono w hv hx⟩

/-- Universal quantification `∀ x, P x`. -/
def IProp.all {α : Type*} (P : α → IProp) : IProp where
  holds n w r := ∀ x, (P x).holds n w r
  step_mono w r hx x := (P x).step_mono w r (hx x)
  world_mono r hext hx x := (P x).world_mono r hext (hx x)
  res_mono w hv hx x := (P x).res_mono w hv (hx x)

/-- Ownership of a concrete URA resource element `a` (upward-closed). -/
def IProp.ownRes (a : Resource) : IProp where
  holds _ _ r := ∃ r₀ : Resource, r = a * r₀
  step_mono _ _ h := h
  world_mono _ _ h := h
  res_mono {n r₁ r₂} _ _ := fun ⟨r₀, hr⟩ ↦ ⟨r₀ * r₂, by rw [hr, mul_assoc]⟩

/-- Fractional heap points-to assertion `ℓ ↦{q} v`. -/
def IProp.pointsTo (ℓ : Loc) (q : PosRat) (v : Val) : IProp :=
  IProp.ownRes (Resource.singletonHeap ℓ q v)

/-- Impredicative invariant knowledge `knowInv γ P` asserting that invariant name `γ` is
    registered with invariant `P` in the current world. -/
def IProp.knowInv (γ : GName) (P : IProp) : IProp where
  holds n w _ :=
    match n, w with
    | 0, _ => True
    | n' + 1, w => w γ = some (predOfIProp P n')
  step_mono {n} w _ hp := by
    cases n with
    | zero => trivial
    | succ m =>
      change worldTruncOne w γ = some (predOfIProp P m)
      have hp' : w γ = some (predOfIProp P (m + 1)) := hp
      simp only [worldTruncOne, hp']
      exact congrArg some (snd_predOfIProp P m)
  world_mono {n} {w₁ w₂} _ hext hp := by
    cases n with
    | zero => trivial
    | succ _ => exact hext γ _ hp
  res_mono _ _ hp := hp

/-- Satisfaction of `IProp.pure φ`. -/
@[simp]
theorem IProp.holds_pure (φ : Prop) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.pure φ).holds n w r ↔ φ :=
  Iff.rfl

/-- Satisfaction of `IProp.emp`. -/
@[simp]
theorem IProp.holds_emp (n : ℕ) (w : World n) (r : Resource) :
    IProp.emp.holds n w r ↔ True :=
  Iff.rfl

/-- Satisfaction of `IProp.sep`. -/
theorem IProp.holds_sep (P Q : IProp) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.sep P Q).holds n w r ↔ ∃ r₁ r₂, r = r₁ * r₂ ∧ P.holds n w r₁ ∧ Q.holds n w r₂ :=
  Iff.rfl

/-- Satisfaction of `IProp.and`. -/
theorem IProp.holds_and (P Q : IProp) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.and P Q).holds n w r ↔ P.holds n w r ∧ Q.holds n w r :=
  Iff.rfl

/-- Satisfaction of `IProp.or`. -/
theorem IProp.holds_or (P Q : IProp) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.or P Q).holds n w r ↔ P.holds n w r ∨ Q.holds n w r :=
  Iff.rfl

/-- Satisfaction of `IProp.ex`. -/
theorem IProp.holds_ex {α : Type*} (P : α → IProp) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.ex P).holds n w r ↔ ∃ x, (P x).holds n w r :=
  Iff.rfl

/-- Satisfaction of `IProp.all`. -/
theorem IProp.holds_all {α : Type*} (P : α → IProp) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.all P).holds n w r ↔ ∀ x, (P x).holds n w r :=
  Iff.rfl

/-- Satisfaction of `IProp.ownRes`. -/
theorem IProp.holds_ownRes (a : Resource) (n : ℕ) (w : World n) (r : Resource) :
    (IProp.ownRes a).holds n w r ↔ ∃ r₀, r = a * r₀ :=
  Iff.rfl

/-- Satisfaction of `IProp.pointsTo`. -/
theorem IProp.holds_pointsTo (ℓ : Loc) (q : PosRat) (v : Val) (n : ℕ) (w : World n)
    (r : Resource) :
    (IProp.pointsTo ℓ q v).holds n w r ↔ ∃ r₀, r = Resource.singletonHeap ℓ q v * r₀ :=
  Iff.rfl

/-- Satisfaction of `IProp.knowInv` at a successor step index. -/
theorem IProp.holds_knowInv_succ (γ : GName) (P : IProp) (n : ℕ) (w : World (n + 1))
    (r : Resource) :
    (IProp.knowInv γ P).holds (n + 1) w r ↔ w γ = some (predOfIProp P n) :=
  Iff.rfl

/-- `IProp.ownRes a` holds at `a` itself. -/
theorem IProp.holds_ownRes_self (a : Resource) (n : ℕ) (w : World n) :
    (IProp.ownRes a).holds n w a :=
  ⟨1, (mul_one a).symm⟩

/-- `IProp.ownRes` splits multiplicative composition into separating conjunction. -/
theorem IProp.ownRes_mul (a b : Resource) :
    BiEntails (IProp.ownRes (a * b)) (IProp.sep (IProp.ownRes a) (IProp.ownRes b)) := by
  constructor
  · intro n w r _ _ hr
    rcases (IProp.holds_ownRes _ n w r).mp hr with ⟨r₀, rfl⟩
    exact ⟨a, b * r₀, mul_assoc a b r₀, ⟨1, (mul_one a).symm⟩, ⟨r₀, rfl⟩⟩
  · rintro n w r _ _ ⟨r₁, r₂, rfl, h₁, h₂⟩
    rcases (IProp.holds_ownRes a n w r₁).mp h₁ with ⟨s₁, rfl⟩
    rcases (IProp.holds_ownRes b n w r₂).mp h₂ with ⟨s₂, rfl⟩
    refine (IProp.holds_ownRes (a * b) n w _).mpr ⟨s₁ * s₂, ?_⟩
    rw [mul_assoc, ← mul_assoc s₁ b s₂, mul_comm s₁ b, mul_assoc b s₁ s₂, ← mul_assoc]

/-- Owning a resource implies its URA validity. -/
theorem IProp.ownRes_valid (a : Resource) :
    Entails (IProp.ownRes a) (IProp.pure (URA.Valid a)) := by
  intro n w r _ hv hr
  rcases (IProp.holds_ownRes a n w r).mp hr with ⟨r₀, rfl⟩
  exact URA.valid_of_mul_left hv

/-- Commutativity of separating conjunction. -/
theorem IProp.sep_comm (P Q : IProp) : BiEntails (IProp.sep P Q) (IProp.sep Q P) := by
  have h : ∀ A B : IProp, Entails (IProp.sep A B) (IProp.sep B A) := fun A B n w r _ _ hr ↦ by
    rcases hr with ⟨r₁, r₂, rfl, h₁, h₂⟩
    exact ⟨r₂, r₁, mul_comm r₁ r₂, h₂, h₁⟩
  exact ⟨h P Q, h Q P⟩

/-- Associativity of separating conjunction. -/
theorem IProp.sep_assoc (P Q R : IProp) :
    BiEntails (IProp.sep (IProp.sep P Q) R) (IProp.sep P (IProp.sep Q R)) := by
  constructor
  · intro n w r _ _ hr
    rcases hr with ⟨r₁₂, r₃, rfl, ⟨r₁, r₂, rfl, h₁, h₂⟩, h₃⟩
    exact ⟨r₁, r₂ * r₃, mul_assoc r₁ r₂ r₃, h₁, ⟨r₂, r₃, rfl, h₂, h₃⟩⟩
  · intro n w r _ _ hr
    rcases hr with ⟨r₁, r₂₃, rfl, h₁, ⟨r₂, r₃, rfl, h₂, h₃⟩⟩
    exact ⟨r₁ * r₂, r₃, (mul_assoc r₁ r₂ r₃).symm, ⟨r₁, r₂, rfl, h₁, h₂⟩, h₃⟩

/-- Monotonicity (framing) of separating conjunction. -/
theorem IProp.sep_mono {P₁ P₂ Q₁ Q₂ : IProp} (hP : Entails P₁ P₂) (hQ : Entails Q₁ Q₂) :
    Entails (IProp.sep P₁ Q₁) (IProp.sep P₂ Q₂) := by
  intro n w r hwf hv hr
  rcases hr with ⟨r₁, r₂, rfl, h₁, h₂⟩
  exact ⟨r₁, r₂, rfl,
    hP n w r₁ hwf (URA.valid_of_mul_left hv) h₁,
    hQ n w r₂ hwf (URA.valid_of_mul_right hv) h₂⟩

/-- Framing of bi-entailment. -/
theorem IProp.sep_congr {P₁ P₂ Q₁ Q₂ : IProp} (hP : BiEntails P₁ P₂) (hQ : BiEntails Q₁ Q₂) :
    BiEntails (IProp.sep P₁ Q₁) (IProp.sep P₂ Q₂) :=
  ⟨IProp.sep_mono hP.1 hQ.1, IProp.sep_mono hP.2 hQ.2⟩

/-- Left unit law for `emp`. -/
theorem IProp.emp_sep (P : IProp) : BiEntails (IProp.sep IProp.emp P) P := by
  constructor
  · intro n w r _ hv hr
    rcases hr with ⟨r₁, r₂, rfl, _, h₂⟩
    rw [mul_comm] at hv ⊢
    exact P.res_mono w hv h₂
  · intro n w r _ _ hP
    exact ⟨1, r, (one_mul r).symm, trivial, hP⟩

/-- Right unit law for `emp`. -/
theorem IProp.sep_emp (P : IProp) : BiEntails (IProp.sep P IProp.emp) P :=
  (IProp.sep_comm P IProp.emp).trans (IProp.emp_sep P)

/-- Affine weakening on the left factor of `∗`. -/
theorem IProp.sep_elim_left (P Q : IProp) : Entails (IProp.sep P Q) P := by
  intro n w r _ hv hr
  rcases hr with ⟨r₁, r₂, rfl, h₁, _⟩
  exact P.res_mono w hv h₁

/-- Affine weakening on the right factor of `∗`. -/
theorem IProp.sep_elim_right (P Q : IProp) : Entails (IProp.sep P Q) Q :=
  (IProp.sep_comm P Q).1.trans (IProp.sep_elim_left Q P)

/-- Pure elimination from a separating conjunction. -/
theorem IProp.pure_sep_elim {φ : Prop} {P Q : IProp} (h : φ → Entails P Q) :
    Entails (IProp.sep (IProp.pure φ) P) Q := by
  intro n w r hwf hv hr
  rcases hr with ⟨r₁, r₂, rfl, hφ, hP⟩
  have hP' : P.holds n w (r₁ * r₂) := by
    rw [mul_comm] at hv ⊢
    exact P.res_mono w hv hP
  exact h hφ n w (r₁ * r₂) hwf hv hP'

/-- Pure introduction into a separating conjunction. -/
theorem IProp.pure_sep_intro {φ : Prop} {P Q : IProp} (hφ : φ) (h : Entails P Q) :
    Entails P (IProp.sep (IProp.pure φ) Q) := by
  intro n w r hwf hv hP
  exact ⟨1, r, (one_mul r).symm, hφ, h n w r hwf hv hP⟩

/-- Ex-falso elimination from `⌜False⌝`. -/
theorem IProp.false_elim (P : IProp) : Entails (IProp.pure False) P :=
  fun _ _ _ _ _ hf ↦ False.elim hf

/-- Existential introduction. -/
theorem IProp.ex_intro {α : Type*} {P : IProp} {Q : α → IProp} (x : α) (h : Entails P (Q x)) :
    Entails P (IProp.ex Q) :=
  fun n w r hwf hv hP ↦ ⟨x, h n w r hwf hv hP⟩

/-- Existential elimination. -/
theorem IProp.ex_elim {α : Type*} {P : α → IProp} {Q : IProp} (h : ∀ x, Entails (P x) Q) :
    Entails (IProp.ex P) Q :=
  fun n w r hwf hv ⟨x, hx⟩ ↦ h x n w r hwf hv hx

/-- Distributivity of `∃` over `∗`. -/
theorem IProp.sep_ex_distr {α : Type*} (P : IProp) (Q : α → IProp) :
    BiEntails (IProp.sep P (IProp.ex Q)) (IProp.ex fun x ↦ IProp.sep P (Q x)) := by
  constructor
  · rintro n w r _ _ ⟨r₁, r₂, rfl, hP, ⟨x, hQ⟩⟩
    exact ⟨x, r₁, r₂, rfl, hP, hQ⟩
  · rintro n w r _ _ ⟨x, r₁, r₂, rfl, hP, hQ⟩
    exact ⟨r₁, r₂, rfl, hP, ⟨x, hQ⟩⟩

/-- Wand introduction (adjunction with `∗`). -/
theorem IProp.wand_intro {P Q R : IProp} (h : Entails (IProp.sep P Q) R) :
    Entails P (IProp.wand Q R) := by
  intro n w r _ _ hP m k heq w' r' hwf' hext hv hQ
  subst heq
  have hP' : P.holds m w' r := P.world_mono r hext (P.step_drop k w r hP)
  exact h m w' (r * r') hwf' hv ⟨r, r', rfl, hP', hQ⟩

/-- Wand elimination (modus ponens). -/
theorem IProp.wand_elim (P Q : IProp) : Entails (IProp.sep (IProp.wand P Q) P) Q := by
  rintro n w r hwf hv ⟨r₁, r₂, rfl, hw, hP⟩
  exact hw n 0 rfl w r₂ hwf (WorldExt.refl w) hv hP

/-- Fractional heap points-to splits and combines additively on fractions. -/
theorem IProp.pointsTo_add (ℓ : Loc) (q₁ q₂ : PosRat) (v : Val) :
    BiEntails (IProp.pointsTo ℓ (q₁ + q₂) v)
      (IProp.sep (IProp.pointsTo ℓ q₁ v) (IProp.pointsTo ℓ q₂ v)) := by
  simp only [IProp.pointsTo, Resource.singletonHeap_add]
  exact IProp.ownRes_mul _ _

/-- Two compatible fractional points-to assertions at the same location must agree on the value. -/
theorem IProp.pointsTo_agree (ℓ : Loc) (q₁ q₂ : PosRat) (v₁ v₂ : Val) :
    Entails (IProp.sep (IProp.pointsTo ℓ q₁ v₁) (IProp.pointsTo ℓ q₂ v₂))
      (IProp.pure (v₁ = v₂)) := by
  rintro n w _ _ hv ⟨r₁, r₂, rfl, h₁, h₂⟩
  rcases (IProp.holds_pointsTo ℓ q₁ v₁ n w r₁).mp h₁ with ⟨s₁, rfl⟩
  rcases (IProp.holds_pointsTo ℓ q₂ v₂ n w r₂).mp h₂ with ⟨s₂, rfl⟩
  have hℓ := Resource.valid_heap hv ℓ
  have hsub : URA.Valid (FracAgree.elem q₁ v₁ * FracAgree.elem q₂ v₂) := by
    have hrearr :
        (Resource.singletonHeap ℓ q₁ v₁ * s₁ * (Resource.singletonHeap ℓ q₂ v₂ * s₂)).heap ℓ =
          (FracAgree.elem q₁ v₁ * FracAgree.elem q₂ v₂) * (s₁.heap ℓ * s₂.heap ℓ) := by
      simp only [Resource.heap_mul, Resource.heap_singletonHeap, ↓reduceIte]
      rw [mul_assoc, ← mul_assoc (s₁.heap ℓ) (FracAgree.elem q₂ v₂) (s₂.heap ℓ),
        mul_comm (s₁.heap ℓ) (FracAgree.elem q₂ v₂), mul_assoc (FracAgree.elem q₂ v₂), ← mul_assoc]
    rw [hrearr] at hℓ
    exact URA.valid_of_mul_left hℓ
  exact FracAgree.agree hsub

/-- Invariant knowledge is persistent (duplicable). -/
theorem IProp.knowInv_dup (γ : GName) (P : IProp) :
    BiEntails (IProp.knowInv γ P) (IProp.sep (IProp.knowInv γ P) (IProp.knowInv γ P)) := by
  constructor
  · intro n w r _ _ hI
    refine ⟨1, r, (one_mul r).symm, ?_, hI⟩
    cases n with
    | zero => exact trivial
    | succ m => exact (IProp.holds_knowInv_succ γ P m w 1).mpr hI
  · exact IProp.sep_elim_left _ _

end Papers.arxiv_2601_22557
