module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2607_14036.Automata

/-!
# Shortlex Representatives, $\mathrm{SL}_G$, and the Shortlex-Cone Automaton

This module formalizes the group-word and shortlex-cone core of Section 2
(`defs.tex`, lines 29–47) of Lucía Asencio-Martín and Paloma
López-Larios, *Groups with finitely many shortlex cones* (`arXiv:2607.14036v1`):

- **Group words over `↥(S ∪ S⁻¹)` and canonical shortlex representatives**:
  `finite_subtype_union_inv`, `symmGenInv`, `submonoid_closure_union_inv`, `wordEval`,
  `wordLength_le_length_wordEval`, `exists_wordEval_length_eq_wordLength`, `IsShortlexMinRep`,
  `exists_isShortlexMinRep`, `shortlexRep`, `shortlexLanguage` ($\mathrm{SL}_G$),
  `shortlexLanguageEquiv`, subword closure, and `mem_shortlexLanguage_of_unique_geodesic`.
- **$\mathrm{SL}$-cones and the cone automaton**: `shortlexCone` ($\mathrm{C}_{\mathrm{SL}}(g)$),
  `shortlexCone_eq_leftQuotient`, `shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone`,
  `shortlexCone_mul_eq_of_eq`, `shortlexConeAutomaton`, `shortlexConeDFA`, and the equivalence
  `finite_range_shortlexCone_iff_isRegular` between finiteness of the set of $\mathrm{SL}$-cones
  and regularity of $\mathrm{SL}_G$.

## Main declarations

- `Papers.arxiv_2607_14036.finite_subtype_union_inv`, `Papers.arxiv_2607_14036.symmGenInv`,
  `Papers.arxiv_2607_14036.submonoid_closure_union_inv`, `Papers.arxiv_2607_14036.wordEval`,
  `Papers.arxiv_2607_14036.wordLength_le_length_wordEval`,
  `Papers.arxiv_2607_14036.exists_wordEval_length_eq_wordLength`.
- `Papers.arxiv_2607_14036.IsShortlexMinRep`, `Papers.arxiv_2607_14036.exists_isShortlexMinRep`,
  `Papers.arxiv_2607_14036.shortlexRep`,
  `Papers.arxiv_2607_14036.isShortlexMinRep_shortlexRep`,
  `Papers.arxiv_2607_14036.wordEval_shortlexRep`,
  `Papers.arxiv_2607_14036.shortlexRep_injective`,
  `Papers.arxiv_2607_14036.length_shortlexRep`,
  `Papers.arxiv_2607_14036.ne_one_of_mem_shortlexRep`,
  `Papers.arxiv_2607_14036.shortlex_shortlexRep_le`.
- `Papers.arxiv_2607_14036.shortlexLanguage`,
  `Papers.arxiv_2607_14036.mem_shortlexLanguage_iff_isShortlexMinRep`,
  `Papers.arxiv_2607_14036.notMem_shortlexLanguage_iff`,
  `Papers.arxiv_2607_14036.shortlexLanguageEquiv`,
  `Papers.arxiv_2607_14036.mem_shortlexLanguage_of_append_left`,
  `Papers.arxiv_2607_14036.mem_shortlexLanguage_of_append_right`,
  `Papers.arxiv_2607_14036.mem_shortlexLanguage_of_infix`,
  `Papers.arxiv_2607_14036.take_mem_shortlexLanguage`,
  `Papers.arxiv_2607_14036.drop_mem_shortlexLanguage`,
  `Papers.arxiv_2607_14036.mem_shortlexLanguage_of_unique_geodesic`.
- `Papers.arxiv_2607_14036.shortlexCone`,
  `Papers.arxiv_2607_14036.shortlexCone_eq_leftQuotient`,
  `Papers.arxiv_2607_14036.shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone`,
  `Papers.arxiv_2607_14036.shortlexCone_mul_eq_of_eq`,
  `Papers.arxiv_2607_14036.shortlexConeAutomaton`, `Papers.arxiv_2607_14036.shortlexConeDFA`,
  `Papers.arxiv_2607_14036.finite_range_shortlexCone_iff_isRegular`.

## Source correspondence

Corresponds to Section 2 (`defs.tex`, lines 29–47):
- Notation 2.4 (`defs.tex:29-32`): `wordEval`, `IsShortlexMinRep`,
  `exists_isShortlexMinRep`, `shortlexRep`, `shortlexLanguage`, `shortlexLanguageEquiv`.
- Definition 2.5 (`defs.tex:34-36`): `shortlexCone`, `shortlexCone_eq_leftQuotient`,
  `shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone`, `shortlexCone_mul_eq_of_eq`.
- Lemma 2.6 (`defs.tex:39-47`): `shortlexConeAutomaton`,
  `shortlexConeAutomaton_accepts`, `shortlexConeDFA`, `shortlexConeDFA_accepts`,
  `shortlexCone_eq_of_eval_shortlexRep_eq`, `finite_range_shortlexCone_iff_isRegular`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

section SymmGenWords
variable {G : Type*} [Group G]

private lemma inv_union_inv_self (S : Set G) : (S ∪ S⁻¹)⁻¹ = S ∪ S⁻¹ := by
  rw [Set.union_inv, inv_inv, Set.union_comm]

/-- When $S \subseteq G$ is finite, the symmetric alphabet subtype `↥(S ∪ S⁻¹)` is finite. -/
theorem finite_subtype_union_inv {S : Set G} (hFin : S.Finite) : Finite ↥(S ∪ S⁻¹) :=
  (hFin.union hFin.inv).to_subtype

/-- Formal letter inversion $s \mapsto s^{-1}$ on the symmetric generator subtype `↥(S ∪ S⁻¹)`. -/
def symmGenInv {S : Set G} (s : ↥(S ∪ S⁻¹)) : ↥(S ∪ S⁻¹) :=
  ⟨(s : G)⁻¹, s.2.elim (fun h ↦ Or.inr (Set.inv_mem_inv.mpr h)) (fun h ↦ Or.inl (by simpa using h))⟩

lemma symmGenInv_def {S : Set G} (s : ↥(S ∪ S⁻¹)) :
    symmGenInv s = ⟨(s : G)⁻¹,
      s.2.elim (fun h ↦ Or.inr (Set.inv_mem_inv.mpr h)) (fun h ↦ Or.inl (by simpa using h))⟩ :=
  rfl

@[simp, grind =] lemma val_symmGenInv {S : Set G} (s : ↥(S ∪ S⁻¹)) :
    (symmGenInv s : G) = (s : G)⁻¹ := rfl

@[simp, grind =] lemma symmGenInv_symmGenInv {S : Set G} (s : ↥(S ∪ S⁻¹)) :
    symmGenInv (symmGenInv s) = s := by ext; simp

lemma symmGenInv_involutive (S : Set G) : Function.Involutive (symmGenInv (S := S)) :=
  symmGenInv_symmGenInv

/-- The submonoid generated by $S \cup S^{-1}$ equals `(Subgroup.closure S).toSubmonoid`. -/
theorem submonoid_closure_union_inv (S : Set G) :
    Submonoid.closure (S ∪ S⁻¹) = (Subgroup.closure S).toSubmonoid :=
  (Subgroup.closure_toSubmonoid S).symm

/-- Evaluates a word $w \in (S \cup S^{-1})^*$ in the group $G$ by multiplying its entries. -/
def wordEval {S : Set G} (w : List ↥(S ∪ S⁻¹)) : G := (w.map Subtype.val).prod

lemma wordEval_def {S : Set G} (w : List ↥(S ∪ S⁻¹)) : wordEval w = (w.map Subtype.val).prod := rfl

@[simp, grind =] lemma wordEval_nil {S : Set G} : wordEval ([] : List ↥(S ∪ S⁻¹)) = 1 := rfl

@[simp, grind =] lemma wordEval_cons {S : Set G} (s : ↥(S ∪ S⁻¹)) (w : List ↥(S ∪ S⁻¹)) :
    wordEval (s :: w) = (s : G) * wordEval w := by simp [wordEval_def]

@[grind =] lemma wordEval_singleton {S : Set G} (s : ↥(S ∪ S⁻¹)) : wordEval [s] = (s : G) := by
  simp [wordEval_def]

@[simp, grind =] lemma wordEval_append {S : Set G} (w₁ w₂ : List ↥(S ∪ S⁻¹)) :
    wordEval (w₁ ++ w₂) = wordEval w₁ * wordEval w₂ := by simp [wordEval_def]

@[simp, grind =] lemma wordEval_map_symmGenInv_reverse {S : Set G} (w : List ↥(S ∪ S⁻¹)) :
    wordEval (w.map symmGenInv).reverse = (wordEval w)⁻¹ := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.reverse_cons, wordEval_append, wordEval_singleton,
      val_symmGenInv, ih, wordEval_cons, mul_inv_rev]

/-- Every word $w \in (S \cup S^{-1})^*$ has length at least `Group.wordLength S (wordEval w)`. -/
theorem wordLength_le_length_wordEval {S : Set G} (w : List ↥(S ∪ S⁻¹)) :
    Group.wordLength S (wordEval w) ≤ w.length := by
  rw [Group.wordLength_def]
  have hw : Monoid.IsWordOver (Group.symmUnit S) (w.map Subtype.val) (wordEval w) := by
    refine ⟨fun a ha ↦ ?_, rfl⟩
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    rcases s.2 with hS | hinv
    · exact Group.mem_symmUnit_iff.mpr (Or.inl hS)
    · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl (Set.mem_inv.mp hinv)))
  exact (Monoid.setWordLength_le_length hw).trans_eq (List.length_map _)

/-- No letter of a geodesic word $w \in (S \cup S^{-1})^*$ evaluates to $1 \in G$. -/
theorem ne_one_of_mem_of_length_eq_wordLength {S : Set G} {w : List ↥(S ∪ S⁻¹)}
    (hlen : w.length = Group.wordLength S (wordEval w)) {s : ↥(S ∪ S⁻¹)} (hs : s ∈ w) :
    (s : G) ≠ 1 := by
  intro hs1
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hs
  have heval : wordEval (w₁ ++ w₂) = wordEval (w₁ ++ s :: w₂) := by simp [hs1]
  have hle := wordLength_le_length_wordEval (w₁ ++ w₂)
  rw [heval, ← hlen] at hle
  simp at hle

/-- When $\langle S \rangle = G$, every element $g \in G$ is represented by a geodesic word
$w \in (S \cup S^{-1})^*$ of length `Group.wordLength S g` with no trivial letters. -/
theorem exists_wordEval_length_eq_wordLength {S : Set G} (hGen : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List ↥(S ∪ S⁻¹),
      wordEval w = g ∧ w.length = Group.wordLength S g ∧ ∀ s ∈ w, (s : G) ≠ 1 := by
  have hsymm_eq : Group.symmUnit (S ∪ S⁻¹) = Group.symmUnit S := by
    ext x; simp only [Group.mem_symmUnit_iff, Set.mem_union, Set.mem_inv, inv_inv]; tauto
  have hwl : Group.wordLength S g = Monoid.setWordLength (S ∪ S⁻¹) g := by
    rw [Group.wordLength_def, ← hsymm_eq, ← Group.wordLength_def,
      Group.wordLength_eq_setWordLength_of_symm (inv_union_inv_self S)]
  have hg_mem : g ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [submonoid_closure_union_inv, Subgroup.mem_toSubmonoid, hGen]; exact Subgroup.mem_top g
  obtain ⟨u, hu, hulen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg_mem
  let w : List ↥(S ∪ S⁻¹) := u.pmap Subtype.mk hu.1
  have hw_eval : wordEval w = g := by
    rw [wordEval_def, List.map_pmap, List.pmap_eq_map, List.map_id', hu.2]
  have hw_len : w.length = Group.wordLength S g := by rw [List.length_pmap, hulen, hwl]
  exact ⟨w, hw_eval, hw_len, fun s hs ↦
    ne_one_of_mem_of_length_eq_wordLength (hw_len.trans (hw_eval ▸ rfl)) hs⟩

end SymmGenWords

section ShortlexDefs
variable {G : Type*} [Group G]

/-- A word $w \in (\Sigma \cup \Sigma^{-1})^*$ is the shortlex-minimal representative of $g \in G$
if $w$ evaluates to $g$ and no word $w'$ evaluating to $g$ satisfies $w' <_{\mathrm{SL}} w$. -/
def IsShortlexMinRep (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] (g : G) (w : List ↥(S ∪ S⁻¹)) : Prop :=
  wordEval w = g ∧ ∀ w' : List ↥(S ∪ S⁻¹), wordEval w' = g → ¬ List.Shortlex (· < ·) w' w

lemma isShortlexMinRep_def (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] (g : G) (w : List ↥(S ∪ S⁻¹)) :
    IsShortlexMinRep S g w =
      (wordEval w = g ∧
        ∀ w' : List ↥(S ∪ S⁻¹), wordEval w' = g → ¬ List.Shortlex (· < ·) w' w) := rfl

/-- The canonical shortlex representative $\mathrm{SL}(g) \in (\Sigma \cup \Sigma^{-1})^*$ of
$g \in G$, returning the unique shortlex-minimal representative when one exists and `[]`
otherwise. -/
noncomputable def shortlexRep (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] (g : G) : List ↥(S ∪ S⁻¹) := by
  classical exact if hex : ∃ w, IsShortlexMinRep S g w then hex.choose else []

lemma shortlexRep_def (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] (g : G)
    [Decidable (∃ w, IsShortlexMinRep S g w)] :
    shortlexRep S g = if hex : ∃ w, IsShortlexMinRep S g w then hex.choose else [] := by
  rw [shortlexRep]; congr

/-- The language $\mathrm{SL}_G \subseteq (\Sigma \cup \Sigma^{-1})^*$ of canonical shortlex
representatives of elements of $G$. -/
def shortlexLanguage (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] : Language ↥(S ∪ S⁻¹) :=
  {w | shortlexRep S (wordEval w) = w}

lemma shortlexLanguage_def (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] :
    shortlexLanguage S = {w | shortlexRep S (wordEval w) = w} := rfl

/-- The $\mathrm{SL}$-cone $\mathrm{C}_{\mathrm{SL}}(g) = \{w \in (\Sigma \cup \Sigma^{-1})^* :
\mathrm{SL}(g) w \in \mathrm{SL}_G\}$ of a group element $g \in G$. -/
def shortlexCone (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] (g : G) : Language ↥(S ∪ S⁻¹) :=
  {w | shortlexRep S g ++ w ∈ shortlexLanguage S}

lemma shortlexCone_def (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] (g : G) :
    shortlexCone S g = {w | shortlexRep S g ++ w ∈ shortlexLanguage S} := rfl

/-- The $\mathrm{SL}$-cone automaton on state space `↥(Set.range (shortlexCone S))`, with initial
state $\mathrm{C}_{\mathrm{SL}}(1_G)$, all states accepting, and an $s$-labelled transition from
$\mathrm{C}_{\mathrm{SL}}(g)$ to $\mathrm{C}_{\mathrm{SL}}(g s)$ whenever
`[s] ∈ \mathrm{C}_{\mathrm{SL}}(g)`. -/
def shortlexConeAutomaton (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] :
    FiniteStateAutomaton ↥(S ∪ S⁻¹) ↥(Set.range (shortlexCone S)) where
  edges := {t | ∃ g : G, t.1.1 = shortlexCone S g ∧ [t.2.1] ∈ shortlexCone S g ∧
    t.2.2.1 = shortlexCone S (g * (t.2.1 : G))}
  accept := Set.univ
  start := ⟨shortlexCone S 1, ⟨1, rfl⟩⟩

lemma shortlexConeAutomaton_def (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] :
    shortlexConeAutomaton S =
      ⟨{t | ∃ g : G, t.1.1 = shortlexCone S g ∧ [t.2.1] ∈ shortlexCone S g ∧
          t.2.2.1 = shortlexCone S (g * (t.2.1 : G))},
        Set.univ, ⟨shortlexCone S 1, ⟨1, rfl⟩⟩⟩ := rfl

/-- Total deterministic completion of `shortlexConeAutomaton S` on state space
`Option ↥(Set.range (shortlexCone S))` with dead state `none`. -/
noncomputable def shortlexConeDFA (S : Set G) [LinearOrder ↥(S ∪ S⁻¹)] :
    DFA ↥(S ∪ S⁻¹) (Option ↥(Set.range (shortlexCone S))) where
  step q s := by
    classical
    exact match q with
    | none => none
    | some c =>
      if [s] ∈ c.1 then
        some ⟨shortlexCone S (c.2.choose * (s : G)), ⟨c.2.choose * (s : G), rfl⟩⟩
      else
        none
  start := some ⟨shortlexCone S 1, ⟨1, rfl⟩⟩
  accept := {q | q.isSome}

end ShortlexDefs

section ShortlexProperties
variable {G : Type*} [Group G] {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]

@[simp, grind =] lemma isShortlexMinRep_iff {g : G} {w : List ↥(S ∪ S⁻¹)} :
    IsShortlexMinRep S g w ↔
      wordEval w = g ∧
        ∀ w' : List ↥(S ∪ S⁻¹), wordEval w' = g → ¬ List.Shortlex (· < ·) w' w := Iff.rfl

/-- Uniqueness of shortlex-minimal representatives for a group element $g \in G$. -/
theorem IsShortlexMinRep.unique {g : G} {w₁ w₂ : List ↥(S ∪ S⁻¹)}
    (h₁ : IsShortlexMinRep S g w₁) (h₂ : IsShortlexMinRep S g w₂) : w₁ = w₂ :=
  Std.Trichotomous.trichotomous w₁ w₂ (h₂.2 w₁ h₁.1) (h₁.2 w₂ h₂.1)

/-- When $\langle S \rangle = G$, every shortlex-minimal representative of $g \in G$ has length
`Group.wordLength S g`. -/
theorem IsShortlexMinRep.length_eq_wordLength (hGen : Subgroup.closure S = ⊤) {g : G}
    {w : List ↥(S ∪ S⁻¹)} (hw : IsShortlexMinRep S g w) :
    w.length = Group.wordLength S g := by
  refine le_antisymm ?_ (hw.1 ▸ wordLength_le_length_wordEval w)
  by_contra! hlt
  obtain ⟨w', hw'_eval, hw'_len, _⟩ := exists_wordEval_length_eq_wordLength hGen g
  exact hw.2 w' hw'_eval (.of_length_lt (hw'_len ▸ hlt))

/-- For a finite generating set $S$ of $G$ and a linear order on `↥(S ∪ S⁻¹)`, every element
$g \in G$ admits a shortlex-minimal word representative. -/
theorem exists_isShortlexMinRep (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List ↥(S ∪ S⁻¹), IsShortlexMinRep S g w := by
  have := finite_subtype_union_inv hFin
  obtain ⟨w₀, hw₀, _, _⟩ := exists_wordEval_length_eq_wordLength hGen g
  obtain ⟨w, hw_mem, hw_min⟩ :=
    (isWellOrder_shortlex (S := ↥(S ∪ S⁻¹))).wf.has_min {w' | wordEval w' = g} ⟨w₀, hw₀⟩
  exact ⟨w, hw_mem, fun w' hw' ↦ hw_min w' hw'⟩

/-- If $w$ is shortlex-minimal for $g$, then `shortlexRep S g = w`. -/
theorem shortlexRep_eq_of_isShortlexMinRep {g : G} {w : List ↥(S ∪ S⁻¹)}
    (hw : IsShortlexMinRep S g w) : shortlexRep S g = w := by
  classical rw [shortlexRep_def]; split_ifs with hex
  · exact hex.choose_spec.unique hw
  · exact (hex ⟨w, hw⟩).elim

variable (S) in
/-- The shortlex representative of $1 \in G$ is the empty word `[]`. -/
@[simp, grind =] theorem shortlexRep_one : shortlexRep S (1 : G) = [] :=
  shortlexRep_eq_of_isShortlexMinRep ⟨wordEval_nil, fun _ _ ↦ List.not_shortlex_nil_right⟩

/-- When $S$ is a finite generating set of $G$, `shortlexRep S g` is the shortlex-minimal
representative of $g$. -/
theorem isShortlexMinRep_shortlexRep (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (g : G) :
    IsShortlexMinRep S g (shortlexRep S g) := by
  obtain ⟨w, hw⟩ := exists_isShortlexMinRep hFin hGen g
  rwa [shortlexRep_eq_of_isShortlexMinRep hw]

/-- When $S$ is a finite generating set of $G$, `shortlexRep S g` evaluates to $g$. -/
@[simp] theorem wordEval_shortlexRep (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (g : G) :
    wordEval (shortlexRep S g) = g :=
  (isShortlexMinRep_shortlexRep hFin hGen g).1

/-- When $S$ is a finite generating set of $G$, `shortlexRep S` is injective. -/
theorem shortlexRep_injective (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    Function.Injective (shortlexRep S) := fun g₁ g₂ h ↦ by
  rw [← wordEval_shortlexRep hFin hGen g₁, h, wordEval_shortlexRep hFin hGen g₂]

/-- When $S$ is a finite generating set of $G$, `shortlexRep S g` has length
`Group.wordLength S g`. -/
@[simp] theorem length_shortlexRep (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (g : G) :
    (shortlexRep S g).length = Group.wordLength S g :=
  (isShortlexMinRep_shortlexRep hFin hGen g).length_eq_wordLength hGen

/-- No letter appearing in `shortlexRep S g` evaluates to $1 \in G$ when $S$ is a finite generating
set of $G$. -/
theorem ne_one_of_mem_shortlexRep (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) {g : G}
    {s : ↥(S ∪ S⁻¹)} (hs : s ∈ shortlexRep S g) : (s : G) ≠ 1 :=
  ne_one_of_mem_of_length_eq_wordLength
    ((length_shortlexRep hFin hGen g).trans (by rw [wordEval_shortlexRep hFin hGen])) hs

/-- Any word $w$ evaluating to $g$ satisfies either `shortlexRep S g = w` or
`shortlexRep S g <_{\mathrm{SL}} w`. -/
theorem shortlex_shortlexRep_le (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) {g : G}
    {w : List ↥(S ∪ S⁻¹)} (hw : wordEval w = g) :
    shortlexRep S g = w ∨ List.Shortlex (· < ·) (shortlexRep S g) w := by
  by_cases heq : shortlexRep S g = w
  · exact Or.inl heq
  · refine Or.inr ?_
    by_contra hlt
    have hgt : ¬ List.Shortlex (· < ·) w (shortlexRep S g) :=
      (isShortlexMinRep_shortlexRep hFin hGen g).2 w hw
    exact heq (Std.Trichotomous.trichotomous (shortlexRep S g) w hlt hgt)

@[simp, grind =] lemma mem_shortlexLanguage_iff {w : List ↥(S ∪ S⁻¹)} :
    w ∈ shortlexLanguage S ↔ shortlexRep S (wordEval w) = w := Iff.rfl

variable (S) in
lemma nil_mem_shortlexLanguage : [] ∈ shortlexLanguage S := by simp

variable (S) in
/-- Evaluating and re-taking `shortlexRep S` is idempotent on `shortlexRep S g`. -/
@[simp, grind =] theorem shortlexRep_wordEval_shortlexRep (g : G) :
    shortlexRep S (wordEval (shortlexRep S g)) = shortlexRep S g := by
  classical rw [shortlexRep_def S g]; split_ifs with hex
  · rw [hex.choose_spec.1]; exact shortlexRep_eq_of_isShortlexMinRep hex.choose_spec
  · simp

variable (S) in
/-- Every canonical shortlex representative `shortlexRep S g` lies in `shortlexLanguage S`. -/
theorem shortlexRep_mem_shortlexLanguage (g : G) : shortlexRep S g ∈ shortlexLanguage S :=
  shortlexRep_wordEval_shortlexRep S g

/-- When $S$ is a finite generating set of $G$, $w \in \mathrm{SL}_G$ holds if and only if $w$ is
shortlex-minimal for `wordEval w`. -/
theorem mem_shortlexLanguage_iff_isShortlexMinRep (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {w : List ↥(S ∪ S⁻¹)} :
    w ∈ shortlexLanguage S ↔ IsShortlexMinRep S (wordEval w) w := by
  refine ⟨fun hw ↦ ?_, shortlexRep_eq_of_isShortlexMinRep⟩
  have hmin := isShortlexMinRep_shortlexRep hFin hGen (wordEval w)
  rwa [mem_shortlexLanguage_iff.mp hw] at hmin

/-- When $S$ is a finite generating set of $G$, $w \notin \mathrm{SL}_G$ holds if and only if
there exists a shortlex-smaller word $v$ representing the same group element as $w$. -/
theorem notMem_shortlexLanguage_iff (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {w : List ↥(S ∪ S⁻¹)} :
    w ∉ shortlexLanguage S ↔
      ∃ v : List ↥(S ∪ S⁻¹), wordEval v = wordEval w ∧ List.Shortlex (· < ·) v w := by
  refine ⟨fun hnot ↦ ?_, fun ⟨v, hv_eval, hv_lt⟩ hw ↦ ?_⟩
  · rcases shortlex_shortlexRep_le hFin hGen (g := wordEval w) rfl with heq | hlt
    · exact (hnot heq).elim
    · exact ⟨shortlexRep S (wordEval w), wordEval_shortlexRep hFin hGen _, hlt⟩
  · exact ((mem_shortlexLanguage_iff_isShortlexMinRep hFin hGen).mp hw).2 v hv_eval hv_lt

/-- Every word in `shortlexLanguage S` is geodesic of length `Group.wordLength S (wordEval w)` when
$S$ is a finite generating set of $G$. -/
theorem length_eq_wordLength_of_mem_shortlexLanguage (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {w : List ↥(S ∪ S⁻¹)} (hw : w ∈ shortlexLanguage S) :
    w.length = Group.wordLength S (wordEval w) :=
  ((mem_shortlexLanguage_iff_isShortlexMinRep hFin hGen).mp hw).length_eq_wordLength hGen

/-- Every unique geodesic word $w \in (S \cup S^{-1})^*$ belongs to `shortlexLanguage S` under any
linear order on `↥(S ∪ S⁻¹)`. -/
theorem mem_shortlexLanguage_of_unique_geodesic {w : List ↥(S ∪ S⁻¹)}
    (hlen : w.length = Group.wordLength S (wordEval w))
    (huniq : ∀ w' : List ↥(S ∪ S⁻¹), wordEval w' = wordEval w → w'.length = w.length → w' = w) :
    w ∈ shortlexLanguage S := by
  refine shortlexRep_eq_of_isShortlexMinRep ⟨rfl, fun w' hw' hlt ↦ ?_⟩
  rcases List.shortlex_def.mp hlt with hlen_lt | ⟨hlen_eq, hlex⟩
  · exact ((hw' ▸ wordLength_le_length_wordEval w').trans_lt (hlen ▸ hlen_lt)).false
  · rw [huniq w' hw' hlen_eq] at hlex; exact irrefl_of (List.Lex (· < ·)) w hlex

/-- Normal-form bijection $G \simeq \mathrm{SL}_G$ between a finitely generated group $G$ and its
language of shortlex representatives `shortlexLanguage S`. -/
noncomputable def shortlexLanguageEquiv (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    G ≃ {w : List ↥(S ∪ S⁻¹) // w ∈ shortlexLanguage S} where
  toFun g := ⟨shortlexRep S g, shortlexRep_mem_shortlexLanguage S g⟩
  invFun w := wordEval w.1
  left_inv := wordEval_shortlexRep hFin hGen
  right_inv w := Subtype.ext w.2

lemma shortlexLanguageEquiv_def (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    shortlexLanguageEquiv hFin hGen =
      ⟨fun g ↦ ⟨shortlexRep S g, shortlexRep_mem_shortlexLanguage S g⟩,
        fun w ↦ wordEval w.1, wordEval_shortlexRep hFin hGen, fun w ↦ Subtype.ext w.2⟩ := rfl

@[simp, grind =] lemma coe_shortlexLanguageEquiv_apply (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) (g : G) :
    ((shortlexLanguageEquiv hFin hGen g :
        {w : List ↥(S ∪ S⁻¹) // w ∈ shortlexLanguage S}) : List ↥(S ∪ S⁻¹)) =
      shortlexRep S g := rfl

@[simp, grind =] lemma shortlexLanguageEquiv_symm_apply (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) (w : {w : List ↥(S ∪ S⁻¹) // w ∈ shortlexLanguage S}) :
    (shortlexLanguageEquiv hFin hGen).symm w = wordEval w.1 := rfl

/-- The normal-form bijection `shortlexLanguageEquiv` sends each $g \in G$ to a word of length
`Group.wordLength S g`. -/
theorem length_shortlexLanguageEquiv (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (g : G) :
    (shortlexLanguageEquiv hFin hGen g).1.length = Group.wordLength S g :=
  length_shortlexRep hFin hGen g

/-- Prefix closure of `shortlexLanguage S` for a finite generating set $S$ of $G$. -/
theorem mem_shortlexLanguage_of_append_left (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {u v : List ↥(S ∪ S⁻¹)} (h : u ++ v ∈ shortlexLanguage S) : u ∈ shortlexLanguage S := by
  rw [mem_shortlexLanguage_iff_isShortlexMinRep hFin hGen] at h ⊢
  exact ⟨rfl, fun u' hu' hlt ↦ h.2 (u' ++ v)
    (by rw [wordEval_append, wordEval_append, hu'])
    ((Monoid.shortlex_append_right_iff u' u v).mpr hlt)⟩

/-- Suffix closure of `shortlexLanguage S` for a finite generating set $S$ of $G$. -/
theorem mem_shortlexLanguage_of_append_right (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {u v : List ↥(S ∪ S⁻¹)} (h : u ++ v ∈ shortlexLanguage S) : v ∈ shortlexLanguage S := by
  rw [mem_shortlexLanguage_iff_isShortlexMinRep hFin hGen] at h ⊢
  exact ⟨rfl, fun v' hv' hlt ↦ h.2 (u ++ v')
    (by rw [wordEval_append, wordEval_append, hv'])
    ((Monoid.shortlex_append_left_iff u v' v).mpr hlt)⟩

/-- Contiguous-subword (infix) closure of `shortlexLanguage S` for a finite generating set $S$ of
$G$. -/
theorem mem_shortlexLanguage_of_infix (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {u v : List ↥(S ∪ S⁻¹)} (hsub : u <:+: v) (hv : v ∈ shortlexLanguage S) :
    u ∈ shortlexLanguage S := by
  rcases hsub with ⟨s, t, rfl⟩
  exact mem_shortlexLanguage_of_append_right hFin hGen
    (mem_shortlexLanguage_of_append_left hFin hGen hv)

/-- Prefix `w.take i` closure of `shortlexLanguage S` for a finite generating set $S$ of $G$. -/
theorem take_mem_shortlexLanguage (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {w : List ↥(S ∪ S⁻¹)} (hw : w ∈ shortlexLanguage S) (i : ℕ) :
    w.take i ∈ shortlexLanguage S := by
  rw [← List.take_append_drop i w] at hw; exact mem_shortlexLanguage_of_append_left hFin hGen hw

/-- Suffix `w.drop i` closure of `shortlexLanguage S` for a finite generating set $S$ of $G$. -/
theorem drop_mem_shortlexLanguage (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {w : List ↥(S ∪ S⁻¹)} (hw : w ∈ shortlexLanguage S) (i : ℕ) :
    w.drop i ∈ shortlexLanguage S := by
  rw [← List.take_append_drop i w] at hw; exact mem_shortlexLanguage_of_append_right hFin hGen hw

/-- Every prefix $u$ of `shortlexRep S g` is itself the canonical shortlex representative of
`wordEval u`. -/
theorem shortlexRep_wordEval_eq_of_prefix_shortlexRep (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {g : G} {u : List ↥(S ∪ S⁻¹)}
    (hu : u <+: shortlexRep S g) : shortlexRep S (wordEval u) = u := by
  rcases hu with ⟨v, hv⟩
  have hmem := shortlexRep_mem_shortlexLanguage S g
  rw [← hv] at hmem
  exact mem_shortlexLanguage_of_append_left hFin hGen hmem

@[simp, grind =] lemma mem_shortlexCone_iff {g : G} {w : List ↥(S ∪ S⁻¹)} :
    w ∈ shortlexCone S g ↔ shortlexRep S g ++ w ∈ shortlexLanguage S := Iff.rfl

variable (S) in
/-- The empty word belongs to every $\mathrm{SL}$-cone $\mathrm{C}_{\mathrm{SL}}(g)$. -/
theorem nil_mem_shortlexCone (g : G) : [] ∈ shortlexCone S g := by simp

variable (S) in
/-- The $\mathrm{SL}$-cone of $g$ is the left quotient of $\mathrm{SL}_G$ by $\mathrm{SL}(g)$. -/
theorem shortlexCone_eq_leftQuotient (g : G) :
    shortlexCone S g = (shortlexLanguage S).leftQuotient (shortlexRep S g) := rfl

variable (S) in
/-- The $\mathrm{SL}$-cone of the identity element $1 \in G$ equals $\mathrm{SL}_G$. -/
@[simp, grind =] theorem shortlexCone_one : shortlexCone S (1 : G) = shortlexLanguage S := by
  ext w; simp

/-- When $S$ is a finite generating set of $G$, $w \in \mathrm{C}_{\mathrm{SL}}(g)$ holds if and
only if $\mathrm{SL}(g \cdot \mathrm{wordEval}(w)) = \mathrm{SL}(g) w$. -/
theorem mem_shortlexCone_iff_shortlexRep_mul_eq (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {g : G} {w : List ↥(S ∪ S⁻¹)} :
    w ∈ shortlexCone S g ↔ shortlexRep S (g * wordEval w) = shortlexRep S g ++ w := by
  rw [mem_shortlexCone_iff, mem_shortlexLanguage_iff, wordEval_append,
    wordEval_shortlexRep hFin hGen]

/-- If `[s] ∈ shortlexCone S g`, then `shortlexRep S (g * s) = shortlexRep S g ++ [s]`. -/
theorem shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {g : G} {s : ↥(S ∪ S⁻¹)} (hs : [s] ∈ shortlexCone S g) :
    shortlexRep S (g * (s : G)) = shortlexRep S g ++ [s] := by
  simpa using (mem_shortlexCone_iff_shortlexRep_mul_eq hFin hGen).mp hs

/-- Transition well-definedness on $\mathrm{SL}$-cones: if $\mathrm{C}_{\mathrm{SL}}(g) =
\mathrm{C}_{\mathrm{SL}}(h)$ and `[s] ∈ \mathrm{C}_{\mathrm{SL}}(g)`, then
$\mathrm{C}_{\mathrm{SL}}(g s) = \mathrm{C}_{\mathrm{SL}}(h s)$. -/
theorem shortlexCone_mul_eq_of_eq (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {g h : G} {s : ↥(S ∪ S⁻¹)} (hcone : shortlexCone S g = shortlexCone S h)
    (hs : [s] ∈ shortlexCone S g) :
    shortlexCone S (g * (s : G)) = shortlexCone S (h * (s : G)) := by
  have hsg := shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone hFin hGen hs
  have hsh := shortlexRep_mul_eq_append_singleton_of_mem_shortlexCone hFin hGen (hcone ▸ hs)
  ext w
  simp only [mem_shortlexCone_iff, hsg, hsh, List.append_assoc]
  exact Set.ext_iff.mp hcone ([s] ++ w)

/-! ### Explicit cone automata and regularity equivalence -/

variable (S) in
@[simp, grind =] lemma shortlexConeAutomaton_accept :
    (shortlexConeAutomaton S).accept = Set.univ := rfl

variable (S) in
@[simp, grind =] lemma shortlexConeAutomaton_start_coe :
    ((shortlexConeAutomaton S).start : Language ↥(S ∪ S⁻¹)) = shortlexCone S 1 := rfl

/-- From state $\mathrm{C}_{\mathrm{SL}}(g)$, `shortlexConeAutomaton S` has an $s$-transition to
`c` if and only if `[s] ∈ shortlexCone S g` and `c` is $\mathrm{C}_{\mathrm{SL}}(g s)$. -/
theorem mem_shortlexConeAutomaton_edges_iff (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (g : G) (s : ↥(S ∪ S⁻¹)) (c : ↥(Set.range (shortlexCone S))) :
    (⟨shortlexCone S g, ⟨g, rfl⟩⟩, s, c) ∈ (shortlexConeAutomaton S).edges ↔
      [s] ∈ shortlexCone S g ∧ c.1 = shortlexCone S (g * (s : G)) := by
  refine ⟨fun ⟨h, hgh, hs, hc⟩ ↦ ?_, fun ⟨hs, hc⟩ ↦ ⟨g, rfl, hs, hc⟩⟩
  dsimp only at hgh hs hc
  exact ⟨hgh ▸ hs, hc.trans (shortlexCone_mul_eq_of_eq hFin hGen hgh.symm hs)⟩

/-- A word $w$ labels a path in `shortlexConeAutomaton S` from its start state to `c` if and only
if $w \in \mathrm{SL}_G$ and `c` is $\mathrm{C}_{\mathrm{SL}}(\mathrm{wordEval}(w))$. -/
theorem reachesBy_shortlexConeAutomaton_start_iff (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) {w : List ↥(S ∪ S⁻¹)} {c : ↥(Set.range (shortlexCone S))} :
    (shortlexConeAutomaton S).ReachesBy (shortlexConeAutomaton S).start w c ↔
      w ∈ shortlexLanguage S ∧ c.1 = shortlexCone S (wordEval w) := by
  induction w using List.reverseRecOn generalizing c with
  | nil =>
    simp only [FiniteStateAutomaton.reachesBy_nil_iff, nil_mem_shortlexLanguage, wordEval_nil,
      true_and]
    exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Subtype.ext h.symm⟩
  | append_singleton u s ih =>
    rw [FiniteStateAutomaton.reachesBy_append]
    simp only [FiniteStateAutomaton.reachesBy_singleton_iff, ih, wordEval_append,
      wordEval_singleton]
    refine ⟨fun ⟨c₀, ⟨hu, hc₀⟩, hedg⟩ ↦ ?_, fun ⟨hus, hc⟩ ↦ ?_⟩
    · have hc₀_eq : c₀ = ⟨shortlexCone S (wordEval u), ⟨wordEval u, rfl⟩⟩ := Subtype.ext hc₀
      rw [hc₀_eq, mem_shortlexConeAutomaton_edges_iff hFin hGen] at hedg
      have hu_rep : shortlexRep S (wordEval u) = u := hu
      exact ⟨by simpa only [mem_shortlexCone_iff, hu_rep] using hedg.1, hedg.2⟩
    · have hu : u ∈ shortlexLanguage S := mem_shortlexLanguage_of_append_left hFin hGen hus
      have hu_rep : shortlexRep S (wordEval u) = u := hu
      have hs : [s] ∈ shortlexCone S (wordEval u) := by
        simpa only [mem_shortlexCone_iff, hu_rep] using hus
      exact ⟨⟨shortlexCone S (wordEval u), ⟨wordEval u, rfl⟩⟩, ⟨hu, rfl⟩,
        (mem_shortlexConeAutomaton_edges_iff hFin hGen _ _ _).mpr ⟨hs, hc⟩⟩

/-- When $S$ is a finite generating set of $G$, `shortlexConeAutomaton S` recognizes
`shortlexLanguage S`. -/
@[simp] theorem shortlexConeAutomaton_accepts (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    (shortlexConeAutomaton S).accepts = shortlexLanguage S := by
  ext w
  simp only [FiniteStateAutomaton.mem_accepts_iff, shortlexConeAutomaton_accept, Set.mem_univ,
    true_and, reachesBy_shortlexConeAutomaton_start_iff hFin hGen]
  exact ⟨fun ⟨_, hw, _⟩ ↦ hw, fun hw ↦ ⟨⟨shortlexCone S (wordEval w), ⟨wordEval w, rfl⟩⟩, hw, rfl⟩⟩

variable (S) in
@[simp, grind =] lemma shortlexConeDFA_start :
    (shortlexConeDFA S).start = some ⟨shortlexCone S 1, ⟨1, rfl⟩⟩ := rfl

variable (S) in
@[simp, grind =] lemma mem_shortlexConeDFA_accept_iff {q : Option ↥(Set.range (shortlexCone S))} :
    q ∈ (shortlexConeDFA S).accept ↔ q.isSome := Iff.rfl

variable (S) in
@[simp, grind =] lemma shortlexConeDFA_step_none (s : ↥(S ∪ S⁻¹)) :
    (shortlexConeDFA S).step none s = none := rfl

private lemma shortlexConeDFA_step_some_pos {c : ↥(Set.range (shortlexCone S))}
    {s : ↥(S ∪ S⁻¹)} (hs : [s] ∈ c.1) :
    (shortlexConeDFA S).step (some c) s =
      some ⟨shortlexCone S (c.2.choose * (s : G)), ⟨c.2.choose * (s : G), rfl⟩⟩ := by
  simp [shortlexConeDFA, hs]

private lemma shortlexConeDFA_step_some_neg {c : ↥(Set.range (shortlexCone S))}
    {s : ↥(S ∪ S⁻¹)} (hs : [s] ∉ c.1) :
    (shortlexConeDFA S).step (some c) s = none := by simp [shortlexConeDFA, hs]

/-- Evaluating `shortlexConeDFA S` on $w$ yields `some ⟨shortlexCone S (wordEval w), _⟩` if and
only if $w \in \mathrm{SL}_G$, and `none` otherwise. -/
theorem shortlexConeDFA_eval_eq (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (w : List ↥(S ∪ S⁻¹)) :
    (w ∈ shortlexLanguage S ∧
        (shortlexConeDFA S).eval w =
          some ⟨shortlexCone S (wordEval w), ⟨wordEval w, rfl⟩⟩) ∨
      (w ∉ shortlexLanguage S ∧ (shortlexConeDFA S).eval w = none) := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨nil_mem_shortlexLanguage S, by simp⟩
  | append_singleton u s ih =>
    rw [DFA.eval_append_singleton]
    rcases ih with ⟨hu, heval⟩ | ⟨hnot, heval⟩
    · rw [heval]
      let c : ↥(Set.range (shortlexCone S)) := ⟨shortlexCone S (wordEval u), ⟨wordEval u, rfl⟩⟩
      have hu_rep : shortlexRep S (wordEval u) = u := hu
      by_cases hs : [s] ∈ shortlexCone S (wordEval u)
      · refine Or.inl ⟨by simpa only [mem_shortlexCone_iff, hu_rep] using hs, ?_⟩
        rw [shortlexConeDFA_step_some_pos (c := c) hs]; congr 1; apply Subtype.ext
        have hch : shortlexCone S c.2.choose = shortlexCone S (wordEval u) := c.2.choose_spec
        have hs_ch : [s] ∈ shortlexCone S c.2.choose := by rwa [hch]
        simpa only [wordEval_append, wordEval_singleton] using
          shortlexCone_mul_eq_of_eq hFin hGen hch hs_ch
      · exact Or.inr ⟨fun hus ↦ hs (by simpa only [mem_shortlexCone_iff, hu_rep] using hus),
          shortlexConeDFA_step_some_neg (c := c) hs⟩
    · exact Or.inr ⟨fun hus ↦ hnot (mem_shortlexLanguage_of_append_left hFin hGen hus),
        by rw [heval, shortlexConeDFA_step_none]⟩

/-- Evaluating `shortlexConeDFA S` on $w$ yields `some ⟨shortlexCone S (wordEval w), _⟩` if and
only if $w \in \mathrm{SL}_G$. -/
theorem shortlexConeDFA_eval_eq_some_iff (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (w : List ↥(S ∪ S⁻¹)) :
    (shortlexConeDFA S).eval w =
      some ⟨shortlexCone S (wordEval w), ⟨wordEval w, rfl⟩⟩ ↔ w ∈ shortlexLanguage S := by
  rcases shortlexConeDFA_eval_eq hFin hGen w with ⟨hw, heval⟩ | ⟨hnot, heval⟩
  · exact iff_of_true heval hw
  · exact iff_of_false (by rw [heval]; simp) hnot

/-- Evaluating `shortlexConeDFA S` on $w$ yields `none` if and only if $w \notin \mathrm{SL}_G$. -/
theorem shortlexConeDFA_eval_eq_none_iff (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (w : List ↥(S ∪ S⁻¹)) :
    (shortlexConeDFA S).eval w = none ↔ w ∉ shortlexLanguage S := by
  rcases shortlexConeDFA_eval_eq hFin hGen w with ⟨hw, heval⟩ | ⟨hnot, heval⟩
  · exact iff_of_false (by rw [heval]; simp) (not_not_intro hw)
  · exact iff_of_true heval hnot

/-- When $S$ is a finite generating set of $G$, `shortlexConeDFA S` recognizes
`shortlexLanguage S`. -/
@[simp] theorem shortlexConeDFA_accepts (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) :
    (shortlexConeDFA S).accepts = shortlexLanguage S := by
  ext w
  rw [DFA.mem_accepts, mem_shortlexConeDFA_accept_iff]
  rcases shortlexConeDFA_eval_eq hFin hGen w with ⟨hw, heval⟩ | ⟨hnot, heval⟩
  · exact iff_of_true (by rw [heval]; rfl) hw
  · exact iff_of_false (by rw [heval]; simp) hnot

/-- For any deterministic automaton `M` recognizing `shortlexLanguage S`, the $\mathrm{SL}$-cone
of $g$ equals `M.acceptsFrom (M.eval (shortlexRep S g))`. -/
theorem shortlexCone_eq_acceptsFrom_of_accepts_eq {V : Type*} {M : DFA ↥(S ∪ S⁻¹) V}
    (hM : M.accepts = shortlexLanguage S) (g : G) :
    shortlexCone S g = M.acceptsFrom (M.eval (shortlexRep S g)) := by
  rw [shortlexCone_eq_leftQuotient, ← hM, Language.leftQuotient_accepts_apply]

/-- If a deterministic automaton `M` recognizing `shortlexLanguage S` reaches the same state on
`shortlexRep S g` and `shortlexRep S h`, then `shortlexCone S g = shortlexCone S h`. -/
theorem shortlexCone_eq_of_eval_shortlexRep_eq {V : Type*} {M : DFA ↥(S ∪ S⁻¹) V}
    (hM : M.accepts = shortlexLanguage S) {g h : G}
    (heval : M.eval (shortlexRep S g) = M.eval (shortlexRep S h)) :
    shortlexCone S g = shortlexCone S h := by
  rw [shortlexCone_eq_acceptsFrom_of_accepts_eq hM g,
    shortlexCone_eq_acceptsFrom_of_accepts_eq hM h, heval]

/-- A group $G$ with finite generating set $S$ has finitely many $\mathrm{SL}$-cones if and only if
its language of shortlex representatives $\mathrm{SL}_G$ is regular. -/
theorem finite_range_shortlexCone_iff_isRegular (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) :
    (Set.range (shortlexCone S)).Finite ↔ (shortlexLanguage S).IsRegular := by
  refine ⟨fun hcones ↦ ?_, fun hreg ↦ ?_⟩
  · have := hcones.to_subtype
    rw [← shortlexConeAutomaton_accepts hFin hGen]
    exact isRegular_of_finiteStateAutomaton (shortlexConeAutomaton S)
  · refine (Language.isRegular_iff_finite_range_leftQuotient.mp hreg).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨shortlexRep S g, (shortlexCone_eq_leftQuotient S g).symm⟩

end ShortlexProperties

end Papers.arxiv_2607_14036

end
