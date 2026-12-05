module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, David Pym, Eike Ritter, Edmund
   Robinson, "Continuations and Completeness in Proof-theoretic Semantics", arXiv:2605.04689,
   https://arxiv.org/abs/2605.04689. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04689.BaseSemantics

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic

/-!
# Sandqvist's Atomic Encoding, Special Base N, and Kripke Counterexample

This module formalizes Section 4 (`sec:Completeness1`) of
`main.tex` (`arXiv:2605.04689`) inside
`namespace Papers.«arxiv-2605.04689»`:
1. The atomic encoding $\Oval{\phi}$ of propositions into atoms (`IntFormula At` as $\At^\ast$
   with $\Oval{a} = a$, as well as general subformula-restricted encodings
   `oval : IntFormula At → At'` and the interderivability remark when $\Oval{a} \neq a$).
2. Sandqvist's special natural-deduction base $\base{N}$ (`sandqvistBase At`) and its
   subformula-restricted analogue `sandqvistRestrictedBase F oval`.
3. Proposition `prop:validity-reflection`:
   $\Oval{\phi_1}, \dots, \Oval{\phi_n} \vdash_{\base{N}} \Oval{\psi}$ iff
   $\phi_1, \dots, \phi_n \vdash_{\mathrm{NJ}} \psi$, together with the forward reflection theorem
   for `sandqvistRestrictedBase F oval` and the finite subformula embedding lemma over
   `[Infinite At]`.
4. The Section 4 analysis of Kripke semantics over bases extending $\base{N}$: positive inductive
   clauses for $\wedge$, $\top$, $\supset$, and $\vee$-introduction, and a concrete counterexample
   showing that $\Oval{p \vee q} \to p \vee q$ fails in standard Kripke forcing on `Base`.

## Main declarations

- `BaseExtension.IsSandqvistRule`, `BaseExtension.sandqvistRestrictedBase`,
  `BaseExtension.sandqvistBase`: Sandqvist's natural-deduction base $\base{N}$ and its
  subformula-restricted variants.
- `BaseExtension.sandqvistRestrictedBase_derives_to_njProves`,
  `BaseExtension.njProves_to_sandqvistBase_derives`,
  `BaseExtension.sandqvistBase_derives_iff_njProves`: validity reflection
  (`prop:validity-reflection`).
- `BaseExtension.ctxSubformulas`, `BaseExtension.exists_finset_oval_embedding`: finite
  subformula closures and atom embeddings over `[Infinite At]`.
- `BaseExtension.exists_base_extends_sandqvistBase_forces_oval_or_not_forces_or`: Section 4
  separation counterexample showing standard Kripke forcing on bases extending $\base{N}$ fails
  $\Oval{\phi \vee \psi} \to \phi \vee \psi$.

## Source correspondence

- `main.tex` (`\label{sec:Completeness1}`):
  - Atomic encoding $\At^\ast$ and $\base{N}$ (lines 521–570):
    `BaseExtension.IsSandqvistRule`, `BaseExtension.sandqvistRestrictedBase`,
    `BaseExtension.sandqvistBase`, `BaseExtension.atomEquivRules_interderivable`.
  - `\label{prop:validity-reflection}` (lines 576–581):
    `BaseExtension.sandqvistBase_derives_iff_njProves`.
  - Positive Kripke inductive steps (lines 679–725):
    `BaseExtension.kripke_and_iff_oval_of_ih`, `BaseExtension.kripke_oval_or_of_or_of_ih`.
  - Failure of $\Oval{\phi \vee \psi} \to \phi \vee \psi$ in Kripke semantics (lines 727–746):
    `BaseExtension.exists_base_extends_sandqvistBase_forces_oval_or_not_forces_or`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2605_04689

namespace BaseExtension

section SandqvistBaseDef

/-- Atomic deductive rules mimicking intuitionistic natural deduction `NJ` over an atom encoding
`oval : IntFormula At → At'` restricted to a formula set `F : Set (IntFormula At)`.
Taking `F = Set.univ`, `At' = IntFormula At`, and `oval = id` gives Sandqvist's full base $\base{N}$
on $\At^\ast$ with $\Oval{a} = a$ via `IntFormula.var`. -/
inductive IsSandqvistRule {At : Type u} {At' : Type v}
    (F : Set (IntFormula At)) (oval : IntFormula At → At') : AtomicRule At' → Prop where
  /-- Conjunction introduction rule: `(⇒ ⟦φ⟧), (⇒ ⟦ψ⟧) ⇒ ⟦φ ∧ ψ⟧`. -/
  | andI {φ ψ : IntFormula At} :
      φ.and ψ ∈ F → φ ∈ F → ψ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval φ), (∅, oval ψ)], oval (φ.and ψ)⟩
  /-- Left conjunction elimination rule: `(⇒ ⟦φ ∧ ψ⟧) ⇒ ⟦φ⟧`. -/
  | andEL {φ ψ : IntFormula At} :
      φ.and ψ ∈ F → φ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval (φ.and ψ))], oval φ⟩
  /-- Right conjunction elimination rule: `(⇒ ⟦φ ∧ ψ⟧) ⇒ ⟦ψ⟧`. -/
  | andER {φ ψ : IntFormula At} :
      φ.and ψ ∈ F → ψ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval (φ.and ψ))], oval ψ⟩
  /-- Left disjunction introduction rule: `(⇒ ⟦φ⟧) ⇒ ⟦φ ∨ ψ⟧`. -/
  | orIL {φ ψ : IntFormula At} :
      φ.or ψ ∈ F → φ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval φ)], oval (φ.or ψ)⟩
  /-- Right disjunction introduction rule: `(⇒ ⟦ψ⟧) ⇒ ⟦φ ∨ ψ⟧`. -/
  | orIR {φ ψ : IntFormula At} :
      φ.or ψ ∈ F → ψ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval ψ)], oval (φ.or ψ)⟩
  /-- Disjunction elimination rule: `(⇒ ⟦φ ∨ ψ⟧), (⟦φ⟧ ⇒ c), (⟦ψ⟧ ⇒ c) ⇒ c`. -/
  | orE {φ ψ : IntFormula At} (c : At') :
      φ.or ψ ∈ F → φ ∈ F → ψ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval (φ.or ψ)), ({oval φ}, c), ({oval ψ}, c)], c⟩
  /-- Implication introduction rule: `(⟦φ⟧ ⇒ ⟦ψ⟧) ⇒ ⟦φ ⊃ ψ⟧`. -/
  | impI {φ ψ : IntFormula At} :
      φ.imp ψ ∈ F → φ ∈ F → ψ ∈ F →
      IsSandqvistRule F oval ⟨[({oval φ}, oval ψ)], oval (φ.imp ψ)⟩
  /-- Implication elimination rule: `(⇒ ⟦φ ⊃ ψ⟧), (⇒ ⟦φ⟧) ⇒ ⟦ψ⟧`. -/
  | impE {φ ψ : IntFormula At} :
      φ.imp ψ ∈ F → φ ∈ F → ψ ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval (φ.imp ψ)), (∅, oval φ)], oval ψ⟩
  /-- Ex falso quodlibet rule: `(⇒ ⟦⊥⟧) ⇒ c`. -/
  | botE (c : At') :
      .bot ∈ F →
      IsSandqvistRule F oval ⟨[(∅, oval .bot)], c⟩

/-- Subformula-restricted Sandqvist base $\base{N}_F$ over atom type `At'` via encoding `oval`. -/
def sandqvistRestrictedBase {At : Type u} {At' : Type v}
    (F : Set (IntFormula At)) (oval : IntFormula At → At') : Base At' :=
  { r | IsSandqvistRule F oval r }

/-- Definitional unfolding of `sandqvistRestrictedBase`. -/
lemma sandqvistRestrictedBase_def {At : Type u} {At' : Type v}
    (F : Set (IntFormula At)) (oval : IntFormula At → At') :
    sandqvistRestrictedBase F oval = { r | IsSandqvistRule F oval r } := rfl

@[simp, grind =] lemma mem_sandqvistRestrictedBase_iff {At : Type u} {At' : Type v}
    {F : Set (IntFormula At)} {oval : IntFormula At → At'} {r : AtomicRule At'} :
    r ∈ sandqvistRestrictedBase F oval ↔ IsSandqvistRule F oval r := Iff.rfl

/-- Sandqvist's full special base $\base{N}$ on $\At^\ast = \mathrm{IntFormula}\, \At$, where
each proposition $\phi$ serves as its own oval atom $\Oval{\phi}$ and each original atom
$a \in \At$ is identified with $\Oval{a} = \mathrm{var}\, a$. -/
def sandqvistBase (At : Type u) : Base (IntFormula At) :=
  sandqvistRestrictedBase Set.univ id

/-- Definitional unfolding of `sandqvistBase`. -/
lemma sandqvistBase_def (At : Type u) :
    sandqvistBase At = sandqvistRestrictedBase Set.univ id := rfl

@[simp, grind =] lemma mem_sandqvistBase_iff {At : Type u} {r : AtomicRule (IntFormula At)} :
    r ∈ sandqvistBase At ↔ IsSandqvistRule Set.univ id r := Iff.rfl

end SandqvistBaseDef

section AtomIdentificationRemark

/-- Section 4 remark (lines 569–570): when $a$ and $\Oval{a}$ are not identified directly,
adding the two atomic equivalence rules $((\Rightarrow a) \Rightarrow \Oval{a})$ and
$((\Rightarrow \Oval{a}) \Rightarrow a)$ makes $a$ and $\Oval{a}$ mutually derivable. -/
theorem atomEquivRules_interderivable {At' : Type u} (B : Base At') (a oval_a : At')
    (h₁ : ⟨[(∅, a)], oval_a⟩ ∈ B) (h₂ : ⟨[(∅, oval_a)], a⟩ ∈ B) (Q : Set At') :
    (B.Derives Q a ↔ B.Derives Q oval_a) := by
  refine ⟨fun ha ↦ Base.Derives.app h₁ fun p hp ↦ ?_, fun ho ↦ Base.Derives.app h₂ fun p hp ↦ ?_⟩
  · rcases List.mem_singleton.mp hp with rfl
    simpa using ha
  · rcases List.mem_singleton.mp hp with rfl
    simpa using ho

end AtomIdentificationRemark

section ValidityReflection

private noncomputable def decodeAtom {At : Type u} {At' : Type v}
    (F : Set (IntFormula At)) (oval : IntFormula At → At') (b : At') : IntFormula At :=
  by classical exact if h : ∃ χ ∈ F, oval χ = b then h.choose else .bot

private lemma decodeAtom_oval {At : Type u} {At' : Type v}
    {F : Set (IntFormula At)} {oval : IntFormula At → At'}
    (hinj : Set.InjOn oval F) {χ : IntFormula At} (hχ : χ ∈ F) :
    decodeAtom F oval (oval χ) = χ := by
  classical
  have hex : ∃ θ ∈ F, oval θ = oval χ := ⟨χ, hχ, rfl⟩
  rw [decodeAtom, dite_eq_left hex]
  exact hinj hex.choose_spec.1 hχ hex.choose_spec.2

private lemma sandqvistDerivesFin_to_njProves {At : Type u} {At' : Type v} [DecidableEq At']
    {F : Set (IntFormula At)} {oval : IntFormula At → At'}
    (hinj : Set.InjOn oval F) :
    ∀ {Q : Finset At'} {b : At'},
      (sandqvistRestrictedBase F oval).DerivesFin Q b →
        NJProves (Q.toList.map (decodeAtom F oval)) (decodeAtom F oval b) := by
  intro Q b hd
  induction hd with
  | @ref Q' a ha =>
    refine ⟨NJDeriv.hyp ?_⟩
    exact List.mem_map_of_mem (Finset.mem_toList.mpr ha)
  | @app Q' r hr hpre ih =>
    rw [mem_sandqvistRestrictedBase_iff] at hr
    cases hr with
    | @andI φ ψ hφψ hφ hψ =>
      have h1 : NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval φ)) := by
        rcases ih (∅, oval φ) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      have h2 : NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval ψ)) := by
        rcases ih (∅, oval ψ) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hφ] at h1
      rw [decodeAtom_oval hinj hψ] at h2
      rw [decodeAtom_oval hinj hφψ]
      rcases h1 with ⟨d₁⟩; rcases h2 with ⟨d₂⟩
      exact ⟨NJDeriv.andI d₁ d₂⟩
    | @andEL φ ψ hφψ hφ =>
      have h1 :
          NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval (φ.and ψ))) := by
        rcases ih (∅, oval (φ.and ψ)) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hφψ] at h1
      rw [decodeAtom_oval hinj hφ]
      rcases h1 with ⟨d₁⟩
      exact ⟨NJDeriv.andEL d₁⟩
    | @andER φ ψ hφψ hψ =>
      have h1 :
          NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval (φ.and ψ))) := by
        rcases ih (∅, oval (φ.and ψ)) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hφψ] at h1
      rw [decodeAtom_oval hinj hψ]
      rcases h1 with ⟨d₁⟩
      exact ⟨NJDeriv.andER d₁⟩
    | @orIL φ ψ hφψ hφ =>
      have h1 : NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval φ)) := by
        rcases ih (∅, oval φ) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hφ] at h1
      rw [decodeAtom_oval hinj hφψ]
      rcases h1 with ⟨d₁⟩
      exact ⟨NJDeriv.orIL d₁⟩
    | @orIR φ ψ hφψ hψ =>
      have h1 : NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval ψ)) := by
        rcases ih (∅, oval ψ) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hψ] at h1
      rw [decodeAtom_oval hinj hφψ]
      rcases h1 with ⟨d₁⟩
      exact ⟨NJDeriv.orIR d₁⟩
    | @orE φ ψ c hφψ hφ hψ =>
      have hor :
          NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval (φ.or ψ))) := by
        rcases ih (∅, oval (φ.or ψ)) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      have hc₁ : NJProves (φ :: Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval c) := by
        rcases ih ({oval φ}, c) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with hyQ | rfl
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr hyQ))
        · rw [decodeAtom_oval hinj hφ]
          exact List.mem_cons_self
      have hc₂ : NJProves (ψ :: Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval c) := by
        rcases ih ({oval ψ}, c) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with hyQ | rfl
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr hyQ))
        · rw [decodeAtom_oval hinj hψ]
          exact List.mem_cons_self
      rw [decodeAtom_oval hinj hφψ] at hor
      rcases hor with ⟨d₁⟩; rcases hc₁ with ⟨d₂⟩; rcases hc₂ with ⟨d₃⟩
      exact ⟨NJDeriv.orE d₁ d₂ d₃⟩
    | @impI φ ψ hφψ hφ hψ =>
      have h1 : NJProves (φ :: Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval ψ)) := by
        rcases ih ({oval φ}, oval ψ) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.mem_union, Finset.mem_singleton] at hy
        rcases hy with hyQ | rfl
        · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.mpr hyQ))
        · rw [decodeAtom_oval hinj hφ]
          exact List.mem_cons_self
      rw [decodeAtom_oval hinj hψ] at h1
      rw [decodeAtom_oval hinj hφψ]
      rcases h1 with ⟨d₁⟩
      exact ⟨NJDeriv.impI d₁⟩
    | @impE φ ψ hφψ hφ hψ =>
      have h1 :
          NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval (φ.imp ψ))) := by
        rcases ih (∅, oval (φ.imp ψ)) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      have h2 : NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval φ)) := by
        rcases ih (∅, oval φ) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hφψ] at h1
      rw [decodeAtom_oval hinj hφ] at h2
      rw [decodeAtom_oval hinj hψ]
      rcases h1 with ⟨d₁⟩; rcases h2 with ⟨d₂⟩
      exact ⟨NJDeriv.impE d₁ d₂⟩
    | @botE c hbot =>
      have h1 : NJProves (Q'.toList.map (decodeAtom F oval)) (decodeAtom F oval (oval .bot)) := by
        rcases ih (∅, oval .bot) (by simp) with ⟨d⟩
        refine ⟨d.weaken fun _ hx ↦ ?_⟩
        rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_toList, Finset.union_empty] at hy
        exact List.mem_map_of_mem (Finset.mem_toList.mpr hy)
      rw [decodeAtom_oval hinj hbot] at h1
      rcases h1 with ⟨d₁⟩
      exact ⟨NJDeriv.botE d₁⟩

/-- Forward reflection direction for `sandqvistRestrictedBase F oval` (and `sandqvistBase`):
if `oval` is injective on `F`, `Γ ⊆ F`, `ψ ∈ F`, and
`(sandqvistRestrictedBase F oval).Derives (oval '' {θ | θ ∈ Γ}) (oval ψ)`, then `NJProves Γ ψ`. -/
theorem sandqvistRestrictedBase_derives_to_njProves {At : Type u} {At' : Type v}
    {F : Set (IntFormula At)} {oval : IntFormula At → At'} (hinj : Set.InjOn oval F)
    {Γ : List (IntFormula At)} {ψ : IntFormula At}
    (hΓ : ∀ θ ∈ Γ, θ ∈ F) (hψ : ψ ∈ F)
    (hd : (sandqvistRestrictedBase F oval).Derives (oval '' {θ | θ ∈ Γ}) (oval ψ)) :
    NJProves Γ ψ := by
  classical
  rcases Base.derives_iff_exists_finset_subset.mp hd with ⟨Q₀, hsub, hfin⟩
  have hnj := sandqvistDerivesFin_to_njProves hinj hfin
  rw [decodeAtom_oval hinj hψ] at hnj
  refine njProves_weaken (fun x hx ↦ ?_) hnj
  rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
  have hyS : y ∈ oval '' {θ | θ ∈ Γ} := hsub (Finset.mem_coe.mpr (Finset.mem_toList.mp hy))
  rcases hyS with ⟨θ, hθΓ, rfl⟩
  rw [decodeAtom_oval hinj (hΓ θ hθΓ)]
  exact hθΓ

/-- Reverse reflection direction for `sandqvistBase At`: every intuitionistic natural deduction
proof `NJProves Γ ψ` translates into a derivation `(sandqvistBase At).Derives {θ | θ ∈ Γ} ψ`. -/
theorem njProves_to_sandqvistBase_derives {At : Type u}
    {Γ : List (IntFormula At)} {ψ : IntFormula At} (h : NJProves Γ ψ) :
    (sandqvistBase At).Derives {θ | θ ∈ Γ} ψ := by
  rcases h with ⟨d⟩
  induction d with
  | hyp hmem => exact Base.Derives.ref hmem
  | andI _ _ ih₁ ih₂ =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andI trivial trivial trivial))
      fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [ih₁, ih₂]
  | @andEL _ φ' ψ' _ ih =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andEL (ψ := ψ') trivial trivial))
      fun p hp ↦ ?_
    rcases List.mem_singleton.mp hp with rfl
    simpa using ih
  | @andER _ φ' ψ' _ ih =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andER (φ := φ') trivial trivial))
      fun p hp ↦ ?_
    rcases List.mem_singleton.mp hp with rfl
    simpa using ih
  | @orIL _ φ' ψ' _ ih =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.orIL (ψ := ψ') trivial trivial))
      fun p hp ↦ ?_
    rcases List.mem_singleton.mp hp with rfl
    simpa using ih
  | @orIR _ φ' ψ' _ ih =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.orIR (φ := φ') trivial trivial))
      fun p hp ↦ ?_
    rcases List.mem_singleton.mp hp with rfl
    simpa using ih
  | @orE Γ' φ ψ χ _ _ _ ih₁ ih₂ ih₃ =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr
        (IsSandqvistRule.orE (φ := φ) (ψ := ψ) χ trivial trivial trivial))
      fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simpa using ih₁
    · have hset : {θ | θ ∈ Γ'} ∪ (({φ} : Finset (IntFormula At)) : Set (IntFormula At)) =
          {θ | θ ∈ φ :: Γ'} := by
        ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_singleton,
          List.mem_cons]
        tauto
      exact hset ▸ ih₂
    · have hset : {θ | θ ∈ Γ'} ∪ (({ψ} : Finset (IntFormula At)) : Set (IntFormula At)) =
          {θ | θ ∈ ψ :: Γ'} := by
        ext x
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_singleton,
          List.mem_cons]
        tauto
      exact hset ▸ ih₃
  | @impI Γ' φ ψ _ ih =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr
        (IsSandqvistRule.impI (φ := φ) (ψ := ψ) trivial trivial trivial))
      fun p hp ↦ ?_
    rcases List.mem_singleton.mp hp with rfl
    have hset : {θ | θ ∈ Γ'} ∪ (({φ} : Finset (IntFormula At)) : Set (IntFormula At)) =
        {θ | θ ∈ φ :: Γ'} := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_singleton,
        List.mem_cons]
      tauto
    exact hset ▸ ih
  | @impE _ φ' ψ' _ _ ih₁ ih₂ =>
    refine Base.Derives.app
      ((mem_sandqvistBase_iff).mpr
        (IsSandqvistRule.impE (φ := φ') (ψ := ψ') trivial trivial trivial))
      fun p hp ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [ih₁, ih₂]
  | @botE Γ' χ _ ih =>
    refine Base.Derives.app ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.botE χ trivial))
      fun p hp ↦ ?_
    rcases List.mem_singleton.mp hp with rfl
    simpa using ih

/-- **Proposition (`prop:validity-reflection`, Section 4 of `main.tex`)**:
for any finite list of propositions $\Gamma = [\phi_1, \dots, \phi_n]$ and proposition $\psi$,
$\Oval{\phi_1}, \dots, \Oval{\phi_n} \vdash_{\base{N}} \Oval{\psi}$ if and only if
$\phi_1, \dots, \phi_n \vdash_{\mathrm{NJ}} \psi$. -/
theorem sandqvistBase_derives_iff_njProves {At : Type u}
    (Γ : List (IntFormula At)) (ψ : IntFormula At) :
    (sandqvistBase At).Derives {θ | θ ∈ Γ} ψ ↔ NJProves Γ ψ := by
  refine ⟨fun h ↦ ?_, njProves_to_sandqvistBase_derives⟩
  rw [sandqvistBase_def] at h
  have h' : (sandqvistRestrictedBase Set.univ id).Derives
      (id '' {θ | θ ∈ Γ}) (id ψ) := by simpa using h
  exact sandqvistRestrictedBase_derives_to_njProves
    (Set.injOn_id _) (fun _ _ ↦ trivial) trivial h'

end ValidityReflection

section SubformulaEmbedding

/-- Finite subformula closure of a list context `Γ` and goal `ψ`. -/
def ctxSubformulas {At : Type u} [DecidableEq At]
    (Γ : List (IntFormula At)) (ψ : IntFormula At) : Finset (IntFormula At) :=
  Γ.foldr (fun θ acc ↦ intSubformulas θ ∪ acc) (intSubformulas ψ)

/-- Every `θ ∈ Γ` belongs to `ctxSubformulas Γ ψ`. -/
theorem mem_ctxSubformulas_of_mem {At : Type u} [DecidableEq At]
    {Γ : List (IntFormula At)} {ψ θ : IntFormula At} (hθ : θ ∈ Γ) :
    θ ∈ ctxSubformulas Γ ψ := by
  induction Γ with
  | nil => cases hθ
  | cons a t ih =>
    rw [ctxSubformulas, List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hθ with rfl | hmem
    · exact Or.inl (mem_intSubformulas_self _)
    · exact Or.inr (ih hmem)

/-- Goal `ψ` belongs to `ctxSubformulas Γ ψ`. -/
theorem mem_ctxSubformulas_goal {At : Type u} [DecidableEq At]
    (Γ : List (IntFormula At)) (ψ : IntFormula At) :
    ψ ∈ ctxSubformulas Γ ψ := by
  induction Γ with
  | nil => exact mem_intSubformulas_self ψ
  | cons a t ih =>
    rw [ctxSubformulas, List.foldr_cons, Finset.mem_union]
    exact Or.inr ih

/-- `ctxSubformulas Γ ψ` is closed under syntactic subformulas. -/
theorem ctxSubformulas_closed {At : Type u} [DecidableEq At]
    {Γ : List (IntFormula At)} {ψ φ χ : IntFormula At}
    (hφ : φ ∈ ctxSubformulas Γ ψ) (hχ : χ ∈ intSubformulas φ) :
    χ ∈ ctxSubformulas Γ ψ := by
  induction Γ with
  | nil =>
    rw [ctxSubformulas, List.foldr_nil, mem_intSubformulas_iff] at hφ ⊢
    rw [mem_intSubformulas_iff] at hχ
    exact hχ.trans hφ
  | cons a t ih =>
    rw [ctxSubformulas, List.foldr_cons, Finset.mem_union] at hφ ⊢
    rcases hφ with ha | ht
    · rw [mem_intSubformulas_iff] at ha hχ ⊢
      exact Or.inl (hχ.trans ha)
    · exact Or.inr (ih ht)

/-- Over any infinite atom type `At`, any finite subformula set `F : Finset (IntFormula At)` admits
an encoding `oval : IntFormula At → At` that fixes every atom `a` whose variable `.var a ∈ F` and
is injective on `F`. -/
theorem exists_finset_oval_embedding {At : Type u} [Infinite At]
    (F : Finset (IntFormula At)) :
    ∃ oval : IntFormula At → At,
      (∀ a : At, IntFormula.var a ∈ F → oval (.var a) = a) ∧
      Set.InjOn oval (F : Set (IntFormula At)) := by
  classical
  let S : Finset At := F.biUnion intVarFinset
  let isCompound : IntFormula At → Bool := fun χ ↦ match χ with
    | .var _ => false
    | _ => true
  let F₀ : Finset (IntFormula At) := F.filter fun χ ↦ isCompound χ = true
  have hcompl : ((S : Set At)ᶜ).Infinite := S.finite_toSet.infinite_compl
  let _ : Infinite {x : At // x ∉ S} := hcompl.to_subtype
  let g : ℕ ↪ {x : At // x ∉ S} := Infinite.natEmbedding _
  let e : F₀ ≃ Fin (Fintype.card F₀) := Fintype.equivFin F₀
  let fallback : At := Classical.arbitrary At
  let oval : IntFormula At → At := fun χ ↦ match χ with
    | .var a => a
    | _ => if h : χ ∈ F₀ then (g (e ⟨χ, h⟩)).1 else fallback
  refine ⟨oval, fun a _ ↦ rfl, fun χ₁ hχ₁ χ₂ hχ₂ heq ↦ ?_⟩
  have hvarS : ∀ {a : At}, IntFormula.var a ∈ F → a ∈ S := fun {a} ha ↦
    Finset.mem_biUnion.mpr ⟨.var a, ha, Finset.mem_singleton_self a⟩
  have hmemF₀ : ∀ {χ : IntFormula At}, χ ∈ F → isCompound χ = true → χ ∈ F₀ :=
    fun hχ hcmp ↦ Finset.mem_filter.mpr ⟨hχ, hcmp⟩
  have hoval_var : ∀ a : At, oval (.var a) = a := fun _ ↦ rfl
  have hoval_cmp : ∀ {χ : IntFormula At} (hm : χ ∈ F₀),
      isCompound χ = true → oval χ = (g (e ⟨χ, hm⟩)).1 := by
    intro χ hm hcmp
    cases χ with
    | var _ => cases hcmp
    | bot | and _ _ | or _ _ | imp _ _ =>
      change (if h : _ then (g (e ⟨_, h⟩)).1 else fallback) = _
      rw [dite_eq_left hm]
  by_cases hcmp₁ : isCompound χ₁ = true
  · have hm₁ : χ₁ ∈ F₀ := hmemF₀ hχ₁ hcmp₁
    by_cases hcmp₂ : isCompound χ₂ = true
    · have hm₂ : χ₂ ∈ F₀ := hmemF₀ hχ₂ hcmp₂
      rw [hoval_cmp hm₁ hcmp₁, hoval_cmp hm₂ hcmp₂] at heq
      exact congrArg Subtype.val (e.injective (Fin.ext (g.injective (Subtype.ext heq))))
    · cases χ₂ with
      | var a₂ =>
        rw [hoval_cmp hm₁ hcmp₁, hoval_var] at heq
        exact ((g (e ⟨χ₁, hm₁⟩)).2 (heq ▸ hvarS hχ₂)).elim
      | bot | and _ _ | or _ _ | imp _ _ => exact absurd rfl hcmp₂
  · cases χ₁ with
    | var a₁ =>
      by_cases hcmp₂ : isCompound χ₂ = true
      · have hm₂ : χ₂ ∈ F₀ := hmemF₀ hχ₂ hcmp₂
        rw [hoval_var, hoval_cmp hm₂ hcmp₂] at heq
        exact ((g (e ⟨χ₂, hm₂⟩)).2 (heq.symm ▸ hvarS hχ₁)).elim
      · cases χ₂ with
        | var a₂ =>
          rw [hoval_var, hoval_var] at heq
          exact congrArg IntFormula.var heq
        | bot | and _ _ | or _ _ | imp _ _ => exact absurd rfl hcmp₂
    | bot | and _ _ | or _ _ | imp _ _ => exact absurd rfl hcmp₁

end SubformulaEmbedding

section Section4KripkeAnalysis

variable {At : Type u}

/-- Positive conjunction step in Kripke semantics (Section 4, lines 679–711):
for any `B ⊇ sandqvistBase At`, assuming Kripke equivalence of `φ` and `ψ` with their oval atoms
at `B`, `φ ∧ ψ` is Kripke-equivalent to `.var (φ.and ψ)` at `B`. -/
theorem kripke_and_iff_oval_of_ih {B : Base (IntFormula At)} (hNB : sandqvistBase At ⊆ B)
    {φ ψ : IntFormula At}
    (ih₁ : IntFormula.Forces (baseKripkeVal (IntFormula At)) B (φ.map IntFormula.var) ↔
      IntFormula.Forces (baseKripkeVal (IntFormula At)) B (.var φ))
    (ih₂ : IntFormula.Forces (baseKripkeVal (IntFormula At)) B (ψ.map IntFormula.var) ↔
      IntFormula.Forces (baseKripkeVal (IntFormula At)) B (.var ψ)) :
    IntFormula.Forces (baseKripkeVal (IntFormula At)) B ((φ.and ψ).map IntFormula.var) ↔
      IntFormula.Forces (baseKripkeVal (IntFormula At)) B (.var (φ.and ψ)) := by
  simp only [IntFormula.map_and, IntFormula.forces_and, IntFormula.forces_var,
    mem_baseKripkeVal_iff] at ih₁ ih₂ ⊢
  refine ⟨fun ⟨hφ, hψ⟩ ↦ Base.Derives.app
    (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andI trivial trivial trivial)))
    fun p hp ↦ ?_, fun hφψ ↦ ⟨?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simpa using ih₁.mp hφ
    · simpa using ih₂.mp hψ
  · exact ih₁.mpr (Base.Derives.app
      (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andEL trivial trivial)))
      fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hφψ)
  · exact ih₂.mpr (Base.Derives.app
      (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.andER trivial trivial)))
      fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using hφψ)

/-- Positive disjunction-introduction step in Kripke semantics (Section 4, lines 713–725):
for any `B ⊇ sandqvistBase At`, assuming the inductive hypotheses on `φ` and `ψ`, Kripke truth of
`φ ∨ ψ` at `B` implies Kripke truth of `.var (φ.or ψ)`. -/
theorem kripke_oval_or_of_or_of_ih {B : Base (IntFormula At)} (hNB : sandqvistBase At ⊆ B)
    {φ ψ : IntFormula At}
    (ih₁ : IntFormula.Forces (baseKripkeVal (IntFormula At)) B (φ.map IntFormula.var) →
      IntFormula.Forces (baseKripkeVal (IntFormula At)) B (.var φ))
    (ih₂ : IntFormula.Forces (baseKripkeVal (IntFormula At)) B (ψ.map IntFormula.var) →
      IntFormula.Forces (baseKripkeVal (IntFormula At)) B (.var ψ))
    (hor : IntFormula.Forces (baseKripkeVal (IntFormula At)) B ((φ.or ψ).map IntFormula.var)) :
    IntFormula.Forces (baseKripkeVal (IntFormula At)) B (.var (φ.or ψ)) := by
  simp only [IntFormula.map_or, IntFormula.forces_or, IntFormula.forces_var,
    mem_baseKripkeVal_iff] at ih₁ ih₂ hor ⊢
  rcases hor with hφ | hψ
  · exact Base.Derives.app
      (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.orIL trivial trivial)))
      fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using ih₁ hφ
  · exact Base.Derives.app
      (hNB ((mem_sandqvistBase_iff).mpr (IsSandqvistRule.orIR trivial trivial)))
      fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; simpa using ih₂ hψ

/-- **Section 4 Kripke counterexample (lines 727–746 of `main.tex`)**:
for any two distinct atoms `p ≠ q`, extending Sandqvist's base $\base{N}$ by the single axiom
$(\Rightarrow \Oval{p \vee q})$ produces a base `B ⊇ sandqvistBase At` that Kripke-forces
$\Oval{p \vee q}$ without Kripke-forcing $p \vee q$. -/
theorem exists_base_extends_sandqvistBase_forces_oval_or_not_forces_or
    {p q : At} (hpq : p ≠ q) :
    ∃ B : Base (IntFormula At),
      sandqvistBase At ⊆ B ∧
      IntFormula.Forces (baseKripkeVal (IntFormula At)) B
        (.var ((IntFormula.var p).or (.var q))) ∧
      ¬ IntFormula.Forces (baseKripkeVal (IntFormula At)) B
        (((IntFormula.var p).or (.var q)).map IntFormula.var) := by
  classical
  let φor : IntFormula At := (IntFormula.var p).or (.var q)
  let B : Base (IntFormula At) := sandqvistBase At ∪ Base.axiomRules {φor}
  refine ⟨B, Set.subset_union_left, ?_, ?_⟩
  · rw [IntFormula.forces_var, mem_baseKripkeVal_iff]
    exact Base.derives_of_ax_mem (Set.mem_union_right _ (Base.ax_mem_axiomRules_iff.mpr rfl))
  · rw [IntFormula.map_or, IntFormula.forces_or, IntFormula.map_var, IntFormula.map_var,
      IntFormula.forces_var, IntFormula.forces_var, mem_baseKripkeVal_iff, mem_baseKripkeVal_iff]
    rintro (hp | hq)
    · have hd : (sandqvistBase At).Derives {φor} (.var p) := by
        have h' := Base.derives_union_iff_union_axiomRules.mpr hp
        rwa [Set.union_empty] at h'
      have hnj : NJProves [φor] (.var p) :=
        (sandqvistBase_derives_iff_njProves [φor] (.var p)).mp (by simpa using hd)
      have hev := njProves_eval_eq_top (H := Bool) (v := fun x ↦ decide (x ≠ p)) hnj
        (fun θ hθ ↦ by
          rcases List.mem_singleton.mp hθ with rfl
          simp [φor, hpq.symm])
      simp at hev
    · have hd : (sandqvistBase At).Derives {φor} (.var q) := by
        have h' := Base.derives_union_iff_union_axiomRules.mpr hq
        rwa [Set.union_empty] at h'
      have hnj : NJProves [φor] (.var q) :=
        (sandqvistBase_derives_iff_njProves [φor] (.var q)).mp (by simpa using hd)
      have hev := njProves_eval_eq_top (H := Bool) (v := fun x ↦ decide (x ≠ q)) hnj
        (fun θ hθ ↦ by
          rcases List.mem_singleton.mp hθ with rfl
          simp [φor, hpq])
      simp at hev

end Section4KripkeAnalysis

end BaseExtension

end Papers.arxiv_2605_04689
