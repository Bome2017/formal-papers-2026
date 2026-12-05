module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Balbiani, Çigdem Gencer, "Four
   intuitionistic modal connectives", arXiv:2606.07348 (v1), https://arxiv.org/abs/2606.07348.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Preorder.Chain
public import Papers.arxiv_2606_07348.Axiomatization
import Mathlib.Tactic

/-!
# Filters, Ideals, Tips, and Clips for Intuitionistic Modal Logics

This module formalizes Section 8 (Filters, ideals, tips and clips) of Philippe Balbiani and
Çigdem Gencer, *Four intuitionistic modal connectives* (`arXiv:2606.07348v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2606.07348».IsFilter`, `Papers.«arxiv-2606.07348».IsProperFilter`,
  `Papers.«arxiv-2606.07348».IsPrimeFilter`: Filters, proper filters, and prime filters of an
  intuitionistic modal logic $L$, together with filter addition $\Gamma + \Sigma$, the deduction
  lemma for $\Gamma + A$, closure under $\square \Gamma$, and the Lindenbaum lemma for filters.
* `Papers.«arxiv-2606.07348».trFormulaSet`: Syntactic dual translation on sets of formulas
  exchanging $L$-ideals with $\mathtt{tr}(L)$-filters.
* `Papers.«arxiv-2606.07348».IsIdeal`, `Papers.«arxiv-2606.07348».IsProperIdeal`,
  `Papers.«arxiv-2606.07348».IsPrimeIdeal`: Ideals, proper ideals, and prime ideals of an
  intuitionistic modal logic $L$, together with ideal subtraction $\Gamma - \Sigma$, the
  co-deduction lemma for $\Gamma - A$, closure under $\lozenge \Gamma$, and the Lindenbaum lemma
  for ideals.
* `Papers.«arxiv-2606.07348».IsPrimeFilter.isPrimeIdeal_compl`,
  `Papers.«arxiv-2606.07348».IsPrimeIdeal.isPrimeFilter_compl`: Set-complement duality between
  prime $L$-filters and prime $L$-ideals.
* `Papers.«arxiv-2606.07348».Tip`, `Papers.«arxiv-2606.07348».Tip.IsFor`,
  `Papers.«arxiv-2606.07348».Tip.IsCoherent`, `Papers.«arxiv-2606.07348».Tip.IsExhaustive`:
  Tips $(\Gamma^+, \Gamma^-)$, coherence ($\Gamma^+ \cap \Gamma^- = \emptyset$), exhaustiveness
  ($\Gamma^+ \cup \Gamma^- = \mathbf{Fo}$), and the Lindenbaum extension lemma for coherent tips.
* `Papers.«arxiv-2606.07348».Clip`, `Papers.«arxiv-2606.07348».Clip.IsBalanced`,
  `Papers.«arxiv-2606.07348».Clip.isBalanced_tr_iff`,
  `Papers.«arxiv-2606.07348».Tip.IsExhaustive.isBalanced_top_bot`: Clips
  $((\Gamma^+, \Gamma^-), A^+, A^-)$, balanced clips, syntactic duality of balanced clips, and the
  canonical balanced clip $((\Gamma^+, \Gamma^-), \top, \bot)$ associated with any exhaustive tip.

## Source correspondence

* Section 8 (`\label{section:filters:ideals:tips:and:clips}`, lines 4334–4780 of
  `IML_Bundles_3.tex`): Propositions 39–56 (filters, ideals, prime filter/ideal complement
  duality, tips, and balanced clips).
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Section 8.1: Filters, proper filters, and prime filters (Propositions 39–44) -/

/-- A set of formulas $\Gamma \subseteq \mathbf{Fo}$ is an $L$-filter if $L^+ \subseteq \Gamma$
and $\Gamma$ is closed under modus ponens for $\rightharpoonup$. -/
def IsFilter (L : Set SignedFormula) (Γ : Set Formula) : Prop :=
  posPart L ⊆ Γ ∧ ∀ ⦃A B : Formula⦄, A ∈ Γ → A.imp B ∈ Γ → B ∈ Γ

/-- An $L$-filter $\Gamma$ is proper if $\bot \notin \Gamma$. -/
def IsProperFilter (L : Set SignedFormula) (Γ : Set Formula) : Prop :=
  IsFilter L Γ ∧ Formula.bot ∉ Γ

/-- A proper $L$-filter $\Gamma$ is prime if $A \vee B \in \Gamma$ implies $A \in \Gamma$ or
$B \in \Gamma$ for all formulas $A, B$. -/
def IsPrimeFilter (L : Set SignedFormula) (Γ : Set Formula) : Prop :=
  IsProperFilter L Γ ∧ ∀ ⦃A B : Formula⦄, A.or B ∈ Γ → A ∈ Γ ∨ B ∈ Γ

namespace IsFilter

variable {L : Set SignedFormula} {Γ Δ : Set Formula}

theorem posPart_subset (hΓ : IsFilter L Γ) : posPart L ⊆ Γ := hΓ.1

theorem mp (hΓ : IsFilter L Γ) {A B : Formula} (hA : A ∈ Γ) (hAB : A.imp B ∈ Γ) : B ∈ Γ :=
  hΓ.2 hA hAB

/-- If $A \in \Gamma$ and $(+, A \rightharpoonup B) \in L$, then $B \in \Gamma$. -/
theorem mem_of_pos_imp (hΓ : IsFilter L Γ) {A B : Formula}
    (hA : A ∈ Γ) (hAB : (.pos, A.imp B) ∈ L) : B ∈ Γ :=
  hΓ.mp hA (hΓ.posPart_subset hAB)

/-- If $(+, A) \in L$, then $A \in \Gamma$ for every $L$-filter $\Gamma$. -/
theorem mem_of_pos_mem (hΓ : IsFilter L Γ) {A : Formula} (hA : (.pos, A) ∈ L) : A ∈ Γ :=
  hΓ.posPart_subset hA

/-- In any $L$-filter $\Gamma$ of an IML $L$, $\top \in \Gamma$. -/
theorem top_mem (hL : IsIML L) (hΓ : IsFilter L Γ) : Formula.top ∈ Γ :=
  hΓ.mem_of_pos_mem hL.f5Pos

/-- In any $L$-filter $\Gamma$ of an IML $L$, $A \rightharpoonup A \in \Gamma$. -/
theorem imp_self_mem (hL : IsIML L) (hΓ : IsFilter L Γ) (A : Formula) : A.imp A ∈ Γ :=
  hΓ.mem_of_pos_mem (hL.f15Pos A)

/-- If $B \in \Gamma$, then $A \rightharpoonup B \in \Gamma$ for any formula $A$. -/
theorem imp_mem_of_mem (hL : IsIML L) (hΓ : IsFilter L Γ) {B : Formula}
    (A : Formula) (hB : B ∈ Γ) : A.imp B ∈ Γ :=
  hΓ.mem_of_pos_imp hB (hL.f2Pos B A)

/-- In any $L$-filter $\Gamma$ of an IML $L$, $A \wedge B \in \Gamma$ iff $A \in \Gamma$ and
$B \in \Gamma$. -/
theorem and_mem_iff (hL : IsIML L) (hΓ : IsFilter L Γ) {A B : Formula} :
    A.and B ∈ Γ ↔ A ∈ Γ ∧ B ∈ Γ :=
  ⟨fun h ↦ ⟨hΓ.mem_of_pos_imp h (hL.f3PosLeft A B), hΓ.mem_of_pos_imp h (hL.f3PosRight A B)⟩,
   fun ⟨hA, hB⟩ ↦ hΓ.mp hB (hΓ.mem_of_pos_imp hA (hL.f3PosIntro A B))⟩

/-- In any $L$-filter $\Gamma$ of an IML $L$, a finite conjunction list `Formula.conjList l` belongs
to $\Gamma$ iff every formula in $l$ belongs to $\Gamma$. -/
theorem conjList_mem_iff (hL : IsIML L) (hΓ : IsFilter L Γ) {l : List Formula} :
    Formula.conjList l ∈ Γ ↔ ∀ C ∈ l, C ∈ Γ := by
  induction l with
  | nil => simp [hΓ.top_mem hL]
  | cons A l ih => simp [hΓ.and_mem_iff hL, ih]

/-- Applying an iterated implication `Formula.impList l B ∈ Γ` when all premises in $l$ lie in
$\Gamma$. -/
theorem mp_impList (hΓ : IsFilter L Γ) {l : List Formula} {B : Formula}
    (hl : ∀ A ∈ l, A ∈ Γ) (himp : Formula.impList l B ∈ Γ) : B ∈ Γ := by
  induction l with
  | nil => exact himp
  | cons A l ih =>
    exact ih (fun C hC ↦ hl C (List.mem_cons_of_mem A hC))
      (hΓ.mp (hl A List.mem_cons_self) himp)

end IsFilter

/-- For any IML $L$, the positive part $L^+$ is the least $L$-filter. -/
theorem isFilter_posPart {L : Set SignedFormula} (hL : IsIML L) : IsFilter L (posPart L) :=
  ⟨Set.Subset.rfl, fun A B hA hAB ↦ hL.r1Pos A B hA hAB⟩

/-- The universal set $\mathbf{Fo}$ is the greatest $L$-filter. -/
theorem isFilter_univ (L : Set SignedFormula) : IsFilter L Set.univ :=
  ⟨Set.subset_univ _, fun _ _ _ _ ↦ trivial⟩

/-- Any intersection $\bigcap \mathcal{F}$ of a family $\mathcal{F}$ of $L$-filters is an
$L$-filter. -/
theorem isFilter_sInter {L : Set SignedFormula} {ℱ : Set (Set Formula)}
    (hℱ : ∀ Γ ∈ ℱ, IsFilter L Γ) : IsFilter L (⋂₀ ℱ) :=
  ⟨fun _ hA Γ hΓ ↦ (hℱ Γ hΓ).posPart_subset hA,
   fun _ _ hA hAB Γ hΓ ↦ (hℱ Γ hΓ).mp (hA Γ hΓ) (hAB Γ hΓ)⟩

/-- In a nonempty chain $c$ of sets under $\subseteq$, any finite list of elements of $\bigcup c$
is contained in a single member of $c$. -/
theorem IsChain.exists_mem_of_forall_mem_sUnion {α : Type*} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) {l : List α}
    (hl : ∀ x ∈ l, x ∈ ⋃₀ c) : ∃ U ∈ c, ∀ x ∈ l, x ∈ U := by
  induction l with
  | nil =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons x l ih =>
    have ⟨U₁, hU₁, hx⟩ := Set.mem_sUnion.mp (hl x List.mem_cons_self)
    have ⟨U₂, hU₂, hl₂⟩ := ih (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))
    rcases hc.total hU₁ hU₂ with h12 | h21
    · exact ⟨U₂, hU₂, List.forall_mem_cons.mpr ⟨h12 hx, hl₂⟩⟩
    · exact ⟨U₁, hU₁, List.forall_mem_cons.mpr ⟨hx, fun y hy ↦ h21 (hl₂ y hy)⟩⟩

/-- The union $\bigcup c$ of any nonempty chain $c$ of $L$-filters is an $L$-filter. -/
theorem isFilter_sUnion_of_isChain {L : Set SignedFormula} {c : Set (Set Formula)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hF : ∀ Γ ∈ c, IsFilter L Γ) :
    IsFilter L (⋃₀ c) := by
  refine ⟨?_, ?_⟩
  · rcases hne with ⟨Γ, hΓ⟩
    exact (hF Γ hΓ).posPart_subset.trans (Set.subset_sUnion_of_mem hΓ)
  · rintro A B ⟨Γ₁, hΓ₁, hA⟩ ⟨Γ₂, hΓ₂, hAB⟩
    rcases hc.total hΓ₁ hΓ₂ with h12 | h21
    · exact ⟨Γ₂, hΓ₂, (hF Γ₂ hΓ₂).mp (h12 hA) hAB⟩
    · exact ⟨Γ₁, hΓ₁, (hF Γ₁ hΓ₁).mp hA (h21 hAB)⟩

namespace IsProperFilter

variable {L : Set SignedFormula} {Γ : Set Formula}

theorem isFilter (hΓ : IsProperFilter L Γ) : IsFilter L Γ := hΓ.1
theorem bot_notMem (hΓ : IsProperFilter L Γ) : Formula.bot ∉ Γ := hΓ.2

/-- In any proper $L$-filter $\Gamma$, $\Gamma \ne \mathbf{Fo}$. -/
theorem ne_univ (hΓ : IsProperFilter L Γ) : Γ ≠ Set.univ :=
  fun huniv ↦ hΓ.bot_notMem (huniv ▸ Set.mem_univ _)

end IsProperFilter

namespace IsFilter

variable {L : Set SignedFormula} {Γ Δ : Set Formula}

/-- For an $L$-filter $\Gamma$, $\Gamma$ is proper iff $\bot \notin \Gamma$. -/
theorem isProperFilter_iff_bot_notMem (hΓ : IsFilter L Γ) :
    IsProperFilter L Γ ↔ Formula.bot ∉ Γ :=
  ⟨IsProperFilter.bot_notMem, fun h ↦ ⟨hΓ, h⟩⟩

/-- For an $L$-filter $\Gamma$ of an IML $L$, $\Gamma$ is proper iff $\Gamma \ne \mathbf{Fo}$
(Proposition 39). -/
theorem isProperFilter_iff_ne_univ (hL : IsIML L) (hΓ : IsFilter L Γ) :
    IsProperFilter L Γ ↔ Γ ≠ Set.univ := by
  refine ⟨IsProperFilter.ne_univ, fun hne ↦ ⟨hΓ, fun hbot ↦ hne ?_⟩⟩
  ext A
  simp only [Set.mem_univ, iff_true]
  exact hΓ.mem_of_pos_imp hbot (hL.f14Pos A)

/-- Equivalence of properness characterizations for an $L$-filter $\Gamma$ (Proposition 39):
1) $\Gamma$ is proper (`IsProperFilter L Γ`); 2) $\Gamma \ne \mathbf{Fo}$;
3) $\bot \notin \Gamma$. -/
theorem isProperFilter_tfae (hL : IsIML L) (hΓ : IsFilter L Γ) :
    [IsProperFilter L Γ, Γ ≠ Set.univ, Formula.bot ∉ Γ].TFAE := by
  tfae_have 1 ↔ 2 := hΓ.isProperFilter_iff_ne_univ hL
  tfae_have 1 ↔ 3 := hΓ.isProperFilter_iff_bot_notMem
  tfae_finish

end IsFilter

/-- For any IML $L$, $L^+$ is a proper $L$-filter if and only if $L$ is consistent. -/
theorem isProperFilter_posPart_iff {L : Set SignedFormula} (hL : IsIML L) :
    IsProperFilter L (posPart L) ↔ IsConsistent L :=
  (isFilter_posPart hL).isProperFilter_iff_bot_notMem.trans
    hL.isConsistent_iff_pos_bot_notMem.symm

/-- If $L$ is a consistent IML, then $L^+$ is a proper $L$-filter. -/
theorem isProperFilter_posPart {L : Set SignedFormula} (hL : IsIML L) (hcons : IsConsistent L) :
    IsProperFilter L (posPart L) :=
  (isProperFilter_posPart_iff hL).mpr hcons

namespace IsFilter

variable {L : Set SignedFormula} {Γ Δ : Set Formula}

/-- $\Gamma \subseteq \Gamma + \Sigma$ for any $L$-filter $\Gamma$ and set $\Sigma$. -/
theorem subset_addSet_left (hL : IsIML L) (hΓ : IsFilter L Γ) (S : Set Formula) :
    Γ ⊆ addSet Γ S :=
  fun B hB ↦ ⟨[], by simp, hΓ.imp_mem_of_mem hL .top hB⟩

/-- $\Sigma \subseteq \Gamma + \Sigma$ for any $L$-filter $\Gamma$ and set $\Sigma$. -/
theorem subset_addSet_right (hL : IsIML L) (hΓ : IsFilter L Γ) (S : Set Formula) :
    S ⊆ addSet Γ S :=
  fun A hA ↦ ⟨[A], by simp [hA], hΓ.mem_of_pos_mem (hL.f3PosLeft A .top)⟩

/-- For any $L$-filter $\Gamma$ and any set of formulas $\Sigma$, $\Gamma + \Sigma$ is an
$L$-filter. -/
theorem isFilter_addSet (hL : IsIML L) (hΓ : IsFilter L Γ) (S : Set Formula) :
    IsFilter L (addSet Γ S) := by
  refine ⟨hΓ.posPart_subset.trans (hΓ.subset_addSet_left hL S), ?_⟩
  rintro A B ⟨l₁, hl₁, hA⟩ ⟨l₂, hl₂, hAB⟩
  refine ⟨l₁ ++ l₂, fun C hC ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hC with h1 | h2
    · exact hl₁ C h1
    · exact hl₂ C h2
  · have hleft : (Formula.conjList (l₁ ++ l₂)).imp A ∈ Γ :=
      hΓ.mp hA (hΓ.mem_of_pos_mem
        (hL.imp_comp_right A (hL.pos_conjList_append_imp_left l₁ l₂)))
    have hright : (Formula.conjList (l₁ ++ l₂)).imp (A.imp B) ∈ Γ := by
      have hsub : (.pos, (Formula.conjList (l₁ ++ l₂)).imp (Formula.conjList l₂)) ∈ L := by
        clear hA hAB hl₁ hl₂ hleft
        induction l₁ with
        | nil => exact hL.imp_refl (Formula.conjList l₂)
        | cons C l₁ ih =>
          exact hL.imp_trans (hL.f3PosRight C (Formula.conjList (l₁ ++ l₂))) ih
      exact hΓ.mp hAB (hΓ.mem_of_pos_mem (hL.imp_comp_right (A.imp B) hsub))
    exact hΓ.mp hleft
      (hΓ.mem_of_pos_imp hright (hL.f1Pos (Formula.conjList (l₁ ++ l₂)) A B))

/-- Minimality of $\Gamma + \Sigma$: if $\Delta$ is an $L$-filter containing $\Gamma$ and $\Sigma$,
then $\Gamma + \Sigma \subseteq \Delta$. -/
theorem addSet_minimal (hL : IsIML L) (hΔ : IsFilter L Δ) {S : Set Formula}
    (hΓΔ : Γ ⊆ Δ) (hSΔ : S ⊆ Δ) : addSet Γ S ⊆ Δ := by
  rintro B ⟨l, hl, himp⟩
  exact hΔ.mp ((hΔ.conjList_mem_iff hL).mpr (fun A hA ↦ hSΔ (hl A hA))) (hΓΔ himp)

/-- Monotonicity of `addSet` in both arguments. -/
theorem addSet_mono {Γ₁ Γ₂ S₁ S₂ : Set Formula} (hΓ : Γ₁ ⊆ Γ₂) (hS : S₁ ⊆ S₂) :
    addSet Γ₁ S₁ ⊆ addSet Γ₂ S₂ := by
  rintro B ⟨l, hl, himp⟩
  exact ⟨l, fun A hA ↦ hS (hl A hA), hΓ himp⟩

/-- Deduction Lemma for filters: for any $L$-filter $\Gamma$ and formulas $A, B$,
$B \in \Gamma + A \iff A \rightharpoonup B \in \Gamma$. -/
theorem mem_addFormula_iff (hL : IsIML L) (hΓ : IsFilter L Γ) {A B : Formula} :
    B ∈ addFormula Γ A ↔ A.imp B ∈ Γ := by
  constructor
  · rintro ⟨l, hl, himp⟩
    have hA : (.pos, A.imp (Formula.conjList l)) ∈ L := by
      clear himp
      induction l with
      | nil => exact hL.r1Pos .top (A.imp .top) hL.f5Pos (hL.f2Pos .top A)
      | cons C l ih =>
        have hCA : C = A := hl C List.mem_cons_self
        subst hCA
        exact hL.and_intro_imp (hL.imp_refl C)
          (ih (fun D hD ↦ hl D (List.mem_cons_of_mem C hD)))
    exact hΓ.mp himp (hΓ.mem_of_pos_mem (hL.imp_comp_right B hA))
  · intro h
    refine ⟨[A], by simp, ?_⟩
    exact hΓ.mp h (hΓ.mem_of_pos_mem (hL.imp_comp_right B (hL.f3PosLeft A .top)))

/-- Set-equality form of the Deduction Lemma for filters:
$\Gamma + A = \{B \in \mathbf{Fo} : A \rightharpoonup B \in \Gamma\}$. -/
theorem addFormula_eq (hL : IsIML L) (hΓ : IsFilter L Γ) (A : Formula) :
    addFormula Γ A = {B : Formula | A.imp B ∈ Γ} := by
  ext B; exact hΓ.mem_addFormula_iff hL

/-- For any $L$-filter $\Gamma$ and formula $A$, $\Gamma + A$ is an $L$-filter. -/
theorem isFilter_addFormula (hL : IsIML L) (hΓ : IsFilter L Γ) (A : Formula) :
    IsFilter L (addFormula Γ A) :=
  hΓ.isFilter_addSet hL {A}

/-- For any $L$-filter $\Gamma$ and formula $A$, $\Gamma \subseteq \Gamma + A$. -/
theorem subset_addFormula (hL : IsIML L) (hΓ : IsFilter L Γ) (A : Formula) :
    Γ ⊆ addFormula Γ A :=
  hΓ.subset_addSet_left hL {A}

/-- For any $L$-filter $\Gamma$ and formula $A$, $A \in \Gamma + A$. -/
theorem self_mem_addFormula (hL : IsIML L) (hΓ : IsFilter L Γ) (A : Formula) :
    A ∈ addFormula Γ A :=
  hΓ.subset_addSet_right hL {A} (Set.mem_singleton A)

/-- Minimality of $\Gamma + A$: if $\Delta$ is an $L$-filter with $\Gamma \subseteq \Delta$ and
$A \in \Delta$, then $\Gamma + A \subseteq \Delta$. -/
theorem addFormula_minimal (hL : IsIML L) (hΔ : IsFilter L Δ) {A : Formula}
    (hΓΔ : Γ ⊆ Δ) (hA : A ∈ Δ) : addFormula Γ A ⊆ Δ :=
  hΔ.addSet_minimal hL hΓΔ (Set.singleton_subset_iff.mpr hA)

/-- For any $L$-filter $\Gamma$, $\square \Gamma$ (`boxPreimage Γ`) is an $L$-filter. -/
theorem isFilter_boxPreimage (hL : IsIML L) (hΓ : IsFilter L Γ) :
    IsFilter L (boxPreimage Γ) :=
  ⟨fun A hA ↦ hΓ.mem_of_pos_mem (hL.r4Pos A hA),
   fun A B hA hAB ↦ hΓ.mp hA (hΓ.mem_of_pos_imp hAB (hL.f8Pos A B))⟩

end IsFilter

theorem boxPreimage_mono {Γ Δ : Set Formula} (h : Γ ⊆ Δ) : boxPreimage Γ ⊆ boxPreimage Δ :=
  fun _ hA ↦ h hA

theorem diaPreimage_mono {Γ Δ : Set Formula} (h : Γ ⊆ Δ) : diaPreimage Γ ⊆ diaPreimage Δ :=
  fun _ hA ↦ h hA

namespace IsPrimeFilter

variable {L : Set SignedFormula} {Γ : Set Formula}

theorem isProperFilter (hΓ : IsPrimeFilter L Γ) : IsProperFilter L Γ := hΓ.1
theorem isFilter (hΓ : IsPrimeFilter L Γ) : IsFilter L Γ := hΓ.1.1
theorem bot_notMem (hΓ : IsPrimeFilter L Γ) : Formula.bot ∉ Γ := hΓ.1.2
theorem ne_univ (hΓ : IsPrimeFilter L Γ) : Γ ≠ Set.univ := hΓ.1.ne_univ
theorem or_mem (hΓ : IsPrimeFilter L Γ) {A B : Formula} (h : A.or B ∈ Γ) : A ∈ Γ ∨ B ∈ Γ :=
  hΓ.2 h

/-- In any prime $L$-filter $\Gamma$ of an IML $L$, $A \vee B \in \Gamma \iff A \in \Gamma \vee
B \in \Gamma$. -/
theorem or_mem_iff (hL : IsIML L) (hΓ : IsPrimeFilter L Γ) {A B : Formula} :
    A.or B ∈ Γ ↔ A ∈ Γ ∨ B ∈ Γ :=
  ⟨fun h ↦ hΓ.or_mem h, fun h ↦ h.elim
    (fun hA ↦ hΓ.isFilter.mem_of_pos_imp hA (hL.f13PosLeft A B))
    (fun hB ↦ hΓ.isFilter.mem_of_pos_imp hB (hL.f13PosRight A B))⟩

end IsPrimeFilter

namespace IsFilter

variable {L : Set SignedFormula} {Γ Δ : Set Formula}

/-- If $\Delta$ is an $L$-filter, $A \notin \Delta$, and every proper single-formula extension
$\Delta + B$ ($B \notin \Delta$) contains $A$, then $\Delta$ is a prime $L$-filter. -/
theorem isPrimeFilter_of_forall_notMem_addFormula (hL : IsIML L) (hΔ : IsFilter L Δ)
    {A : Formula} (hA : A ∉ Δ) (hmax : ∀ B : Formula, B ∉ Δ → A ∈ addFormula Δ B) :
    IsPrimeFilter L Δ := by
  refine ⟨⟨hΔ, fun hbot ↦ hA (hΔ.mem_of_pos_imp hbot (hL.f14Pos A))⟩, fun B C hBC ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hBA : B.imp A ∈ Δ := (hΔ.mem_addFormula_iff hL).mp (hmax B hnot.1)
  have hCA : C.imp A ∈ Δ := (hΔ.mem_addFormula_iff hL).mp (hmax C hnot.2)
  have hBCA : (B.or C).imp A ∈ Δ :=
    hΔ.mp hCA (hΔ.mem_of_pos_imp hBA (hL.f4Pos B C A))
  exact hA (hΔ.mp hBC hBCA)

/-- Lindenbaum Lemma for filters (maximal form): if $\Gamma$ is an $L$-filter and
$A \notin \Gamma$, then there exists a prime $L$-filter $\Delta$ such that
$\Gamma \subseteq \Delta$, $A \notin \Delta$, and $\Delta$ is maximal among $L$-filters avoiding
$A$. -/
theorem exists_maximal_isPrimeFilter_of_notMem (hL : IsIML L) (hΓ : IsFilter L Γ)
    {A : Formula} (hA : A ∉ Γ) :
    ∃ Δ : Set Formula, IsPrimeFilter L Δ ∧ Γ ⊆ Δ ∧ A ∉ Δ ∧
      ∀ Λ : Set Formula, IsFilter L Λ → Δ ⊆ Λ → A ∉ Λ → Δ = Λ := by
  let S : Set (Set Formula) := {Δ | IsFilter L Δ ∧ Γ ⊆ Δ ∧ A ∉ Δ}
  have hΓS : Γ ∈ S := ⟨hΓ, Set.Subset.rfl, hA⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨isFilter_sUnion_of_isChain hchain hne (fun s hs ↦ (hcS hs).1), ?_, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨s, hs⟩
      exact (hcS hs).2.1.trans (Set.subset_sUnion_of_mem hs)
    · rintro ⟨s, hs, hAs⟩
      exact (hcS hs).2.2 hAs
  rcases zorn_subset_nonempty S hzorn Γ hΓS with ⟨Δ, _, ⟨hΔF, hΓΔ, hAΔ⟩, hmax⟩
  have hmaxEq : ∀ Λ : Set Formula, IsFilter L Λ → Δ ⊆ Λ → A ∉ Λ → Δ = Λ :=
    fun Λ hΛ hΔΛ hAΛ ↦ Set.Subset.antisymm hΔΛ (hmax ⟨hΛ, hΓΔ.trans hΔΛ, hAΛ⟩ hΔΛ)
  have hprime : IsPrimeFilter L Δ := by
    refine hΔF.isPrimeFilter_of_forall_notMem_addFormula hL hAΔ (fun B hB ↦ ?_)
    by_contra hAB
    have hEq := hmaxEq (addFormula Δ B) (hΔF.isFilter_addFormula hL B)
      (hΔF.subset_addFormula hL B) hAB
    exact hB (hEq.symm ▸ hΔF.self_mem_addFormula hL B)
  exact ⟨Δ, hprime, hΓΔ, hAΔ, hmaxEq⟩

/-- In a maximal $L$-filter $\Delta$ avoiding $A$, any formula $B \notin \Delta$ satisfies
$B \rightharpoonup A \in \Delta$. -/
theorem imp_mem_of_maximal (hL : IsIML L) (hΔ : IsFilter L Δ) {A B : Formula}
    (hmax : ∀ Λ : Set Formula, IsFilter L Λ → Δ ⊆ Λ → A ∉ Λ → Δ = Λ) (hB : B ∉ Δ) :
    B.imp A ∈ Δ := by
  rw [← hΔ.mem_addFormula_iff hL]
  by_contra hAB
  have hEq := hmax (addFormula Δ B) (hΔ.isFilter_addFormula hL B)
    (hΔ.subset_addFormula hL B) hAB
  exact hB (hEq.symm ▸ hΔ.self_mem_addFormula hL B)

/-- Lindenbaum Lemma for a single filter $\Gamma$: if $A \notin \Gamma$, there exists a prime
$L$-filter $\Delta$ such that $\Gamma \subseteq \Delta$ and $A \notin \Delta$. -/
theorem exists_isPrimeFilter_of_notMem (hL : IsIML L) (hΓ : IsFilter L Γ)
    {A : Formula} (hA : A ∉ Γ) :
    ∃ Δ : Set Formula, IsPrimeFilter L Δ ∧ Γ ⊆ Δ ∧ A ∉ Δ := by
  rcases hΓ.exists_maximal_isPrimeFilter_of_notMem hL hA with ⟨Δ, hprime, hΓΔ, hAΔ, _⟩
  exact ⟨Δ, hprime, hΓΔ, hAΔ⟩

/-- Lindenbaum Lemma for $\Gamma + \Sigma$: if $A \notin \Gamma + \Sigma$, then there exists a prime
$L$-filter $\Delta$ such that $\Gamma \cup \Sigma \subseteq \Delta$ and $A \notin \Delta$. -/
theorem exists_isPrimeFilter_of_notMem_addSet (hL : IsIML L) (hΓ : IsFilter L Γ)
    {S : Set Formula} {A : Formula} (hA : A ∉ addSet Γ S) :
    ∃ Δ : Set Formula, IsPrimeFilter L Δ ∧ Γ ∪ S ⊆ Δ ∧ A ∉ Δ := by
  rcases (hΓ.isFilter_addSet hL S).exists_isPrimeFilter_of_notMem hL hA with
    ⟨Δ, hprime, hsub, hAΔ⟩
  exact ⟨Δ, hprime, Set.union_subset ((hΓ.subset_addSet_left hL S).trans hsub)
    ((hΓ.subset_addSet_right hL S).trans hsub), hAΔ⟩

/-- Lindenbaum Lemma for $\Gamma + B$: if $A \notin \Gamma + B$, then there exists a prime
$L$-filter $\Delta$ such that $\Gamma \subseteq \Delta$, $B \in \Delta$, and $A \notin \Delta$. -/
theorem exists_isPrimeFilter_of_notMem_addFormula (hL : IsIML L) (hΓ : IsFilter L Γ)
    {A B : Formula} (hA : A ∉ addFormula Γ B) :
    ∃ Δ : Set Formula, IsPrimeFilter L Δ ∧ Γ ⊆ Δ ∧ B ∈ Δ ∧ A ∉ Δ := by
  rcases hΓ.exists_isPrimeFilter_of_notMem_addSet hL hA with ⟨Δ, hprime, hsub, hAΔ⟩
  exact ⟨Δ, hprime, Set.subset_union_left.trans hsub,
    hsub (Or.inr (Set.mem_singleton B)), hAΔ⟩

end IsFilter

/-! ### Section 8.2: Syntactic duality on formula sets and ideals (Propositions 45–50) -/

/-- Image $\mathtt{tr}(\Gamma) := \{\mathtt{tr}(A) : A \in \Gamma\}$ of a set of formulas under the
syntactic dual translation $\mathtt{tr}$. -/
def trFormulaSet (Γ : Set Formula) : Set Formula := Formula.tr '' Γ

@[simp] theorem mem_trFormulaSet_iff {Γ : Set Formula} {A : Formula} :
    A ∈ trFormulaSet Γ ↔ A.tr ∈ Γ := by
  constructor
  · rintro ⟨B, hB, rfl⟩; simpa using hB
  · intro h; exact ⟨A.tr, h, Formula.tr_tr A⟩

@[simp] theorem trFormulaSet_trFormulaSet (Γ : Set Formula) :
    trFormulaSet (trFormulaSet Γ) = Γ := by
  ext A; simp

@[simp] theorem trFormulaSet_compl (Γ : Set Formula) :
    trFormulaSet Γᶜ = (trFormulaSet Γ)ᶜ := by
  ext A; simp

@[simp] theorem trFormulaSet_union (Γ Δ : Set Formula) :
    trFormulaSet (Γ ∪ Δ) = trFormulaSet Γ ∪ trFormulaSet Δ := by
  ext A; simp

@[simp] theorem trFormulaSet_inter (Γ Δ : Set Formula) :
    trFormulaSet (Γ ∩ Δ) = trFormulaSet Γ ∩ trFormulaSet Δ := by
  ext A; simp

@[simp] theorem trFormulaSet_empty : trFormulaSet ∅ = ∅ := by
  ext A; simp

@[simp] theorem trFormulaSet_univ : trFormulaSet Set.univ = Set.univ := by
  ext A; simp

@[simp] theorem trFormulaSet_singleton (A : Formula) :
    trFormulaSet {A} = {A.tr} := by
  ext B
  simp only [mem_trFormulaSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simpa using congrArg Formula.tr h,
    fun h ↦ by simpa using congrArg Formula.tr h⟩

@[simp] theorem trFormulaSet_subset_iff {Γ Δ : Set Formula} :
    trFormulaSet Γ ⊆ trFormulaSet Δ ↔ Γ ⊆ Δ := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have htr : A.tr ∈ trFormulaSet Δ := h (by simpa using hA)
    simpa using htr
  · rw [mem_trFormulaSet_iff] at hA ⊢; exact h hA

@[simp] theorem trFormulaSet_eq_univ_iff {Γ : Set Formula} :
    trFormulaSet Γ = Set.univ ↔ Γ = Set.univ :=
  ⟨fun h ↦ by simpa using congrArg trFormulaSet h, fun h ↦ by simp [h]⟩

@[simp] theorem trFormulaSet_disjoint_iff {Γ Δ : Set Formula} :
    Disjoint (trFormulaSet Γ) (trFormulaSet Δ) ↔ Disjoint Γ Δ := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty, ← trFormulaSet_inter]
  exact ⟨fun h ↦ by simpa using congrArg trFormulaSet h, fun h ↦ by simp [h]⟩

@[simp] theorem trFormulaSet_posPart (L : Set SignedFormula) :
    trFormulaSet (posPart L) = negPart (trSet L) := by
  ext A; simp

@[simp] theorem trFormulaSet_negPart (L : Set SignedFormula) :
    trFormulaSet (negPart L) = posPart (trSet L) := by
  ext A; simp

@[simp] theorem trFormulaSet_subSet (Γ S : Set Formula) :
    trFormulaSet (subSet Γ S) = addSet (trFormulaSet Γ) (trFormulaSet S) := by
  ext B
  simp only [mem_trFormulaSet_iff, mem_subSet_iff, mem_addSet_iff]
  constructor
  · rintro ⟨l, hl, hcoimp⟩
    refine ⟨l.map Formula.tr, ?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨A, hA, rfl⟩
      rw [Formula.tr_tr]
      exact hl A hA
    · have htr : ((Formula.conjList (l.map Formula.tr)).imp B).tr ∈ Γ := by
        simpa [List.map_map, Function.comp_def] using hcoimp
      exact htr
  · rintro ⟨l, hl, himp⟩
    refine ⟨l.map Formula.tr, ?_, ?_⟩
    · intro C hC
      rcases List.mem_map.mp hC with ⟨A, hA, rfl⟩
      exact hl A hA
    · simpa [List.map_map, Function.comp_def] using himp

@[simp] theorem trFormulaSet_addSet (Γ S : Set Formula) :
    trFormulaSet (addSet Γ S) = subSet (trFormulaSet Γ) (trFormulaSet S) := by
  apply_fun trFormulaSet using fun X Y h ↦ by
    simpa using congrArg trFormulaSet h
  simp

@[simp] theorem trFormulaSet_subFormula (Γ : Set Formula) (A : Formula) :
    trFormulaSet (subFormula Γ A) = addFormula (trFormulaSet Γ) A.tr := by
  change trFormulaSet (subSet Γ {A}) = addSet (trFormulaSet Γ) {A.tr}
  rw [trFormulaSet_subSet, trFormulaSet_singleton]

@[simp] theorem trFormulaSet_addFormula (Γ : Set Formula) (A : Formula) :
    trFormulaSet (addFormula Γ A) = subFormula (trFormulaSet Γ) A.tr := by
  change trFormulaSet (addSet Γ {A}) = subSet (trFormulaSet Γ) {A.tr}
  rw [trFormulaSet_addSet, trFormulaSet_singleton]

@[simp] theorem trFormulaSet_diaPreimage (Γ : Set Formula) :
    trFormulaSet (diaPreimage Γ) = boxPreimage (trFormulaSet Γ) := by
  ext A; simp

@[simp] theorem trFormulaSet_boxPreimage (Γ : Set Formula) :
    trFormulaSet (boxPreimage Γ) = diaPreimage (trFormulaSet Γ) := by
  ext A; simp

/-- A set of formulas $\Gamma \subseteq \mathbf{Fo}$ is an $L$-ideal if $L^- \subseteq \Gamma$
and $\Gamma$ is closed under co-modus ponens for $\leftharpoondown$: if $A \in \Gamma$ and
$A \leftharpoondown B \in \Gamma$, then $B \in \Gamma$. -/
def IsIdeal (L : Set SignedFormula) (Γ : Set Formula) : Prop :=
  negPart L ⊆ Γ ∧ ∀ ⦃A B : Formula⦄, A ∈ Γ → A.coimp B ∈ Γ → B ∈ Γ

/-- An $L$-ideal $\Gamma$ is proper if $\top \notin \Gamma$. -/
def IsProperIdeal (L : Set SignedFormula) (Γ : Set Formula) : Prop :=
  IsIdeal L Γ ∧ Formula.top ∉ Γ

/-- A proper $L$-ideal $\Gamma$ is prime if $A \wedge B \in \Gamma$ implies $A \in \Gamma$ or
$B \in \Gamma$ for all formulas $A, B$. -/
def IsPrimeIdeal (L : Set SignedFormula) (Γ : Set Formula) : Prop :=
  IsProperIdeal L Γ ∧ ∀ ⦃A B : Formula⦄, A.and B ∈ Γ → A ∈ Γ ∨ B ∈ Γ

/-- Syntactic duality between $L$-ideals and $\mathtt{tr}(L)$-filters: $\Gamma$ is an $L$-ideal
if and only if $\mathtt{tr}(\Gamma)$ is a $\mathtt{tr}(L)$-filter. -/
theorem isIdeal_iff_isFilter_trSet {L : Set SignedFormula} {Γ : Set Formula} :
    IsIdeal L Γ ↔ IsFilter (trSet L) (trFormulaSet Γ) := by
  refine and_congr ?_ ?_
  · rw [← trFormulaSet_negPart, trFormulaSet_subset_iff]
  · constructor
    · intro h A B hA hAB
      rw [mem_trFormulaSet_iff] at hA hAB ⊢
      exact h hA hAB
    · intro h A B hA hAB
      have hB : B.tr ∈ trFormulaSet Γ :=
        h (A := A.tr) (B := B.tr) (by simpa using hA) (by simpa using hAB)
      simpa using hB

/-- Syntactic duality between $L$-filters and $\mathtt{tr}(L)$-ideals: $\Gamma$ is an $L$-filter
if and only if $\mathtt{tr}(\Gamma)$ is a $\mathtt{tr}(L)$-ideal. -/
theorem isFilter_iff_isIdeal_trSet {L : Set SignedFormula} {Γ : Set Formula} :
    IsFilter L Γ ↔ IsIdeal (trSet L) (trFormulaSet Γ) := by
  rw [isIdeal_iff_isFilter_trSet, trSet_trSet, trFormulaSet_trFormulaSet]

/-- Syntactic duality between proper $L$-ideals and proper $\mathtt{tr}(L)$-filters. -/
theorem isProperIdeal_iff_isProperFilter_trSet {L : Set SignedFormula} {Γ : Set Formula} :
    IsProperIdeal L Γ ↔ IsProperFilter (trSet L) (trFormulaSet Γ) :=
  and_congr isIdeal_iff_isFilter_trSet (by simp)

/-- Syntactic duality between proper $L$-filters and proper $\mathtt{tr}(L)$-ideals. -/
theorem isProperFilter_iff_isProperIdeal_trSet {L : Set SignedFormula} {Γ : Set Formula} :
    IsProperFilter L Γ ↔ IsProperIdeal (trSet L) (trFormulaSet Γ) := by
  rw [isProperIdeal_iff_isProperFilter_trSet, trSet_trSet, trFormulaSet_trFormulaSet]

/-- Syntactic duality between prime $L$-ideals and prime $\mathtt{tr}(L)$-filters. -/
theorem isPrimeIdeal_iff_isPrimeFilter_trSet {L : Set SignedFormula} {Γ : Set Formula} :
    IsPrimeIdeal L Γ ↔ IsPrimeFilter (trSet L) (trFormulaSet Γ) := by
  refine and_congr isProperIdeal_iff_isProperFilter_trSet ⟨fun h A B hAB ↦ ?_, fun h A B hAB ↦ ?_⟩
  · rw [mem_trFormulaSet_iff] at hAB ⊢; rw [mem_trFormulaSet_iff]
    exact h hAB
  · have hmem : (A.tr.or B.tr) ∈ trFormulaSet Γ := by simpa using hAB
    rcases h hmem with hA | hB
    · exact Or.inl (by simpa using hA)
    · exact Or.inr (by simpa using hB)

/-- Syntactic duality between prime $L$-filters and prime $\mathtt{tr}(L)$-ideals. -/
theorem isPrimeFilter_iff_isPrimeIdeal_trSet {L : Set SignedFormula} {Γ : Set Formula} :
    IsPrimeFilter L Γ ↔ IsPrimeIdeal (trSet L) (trFormulaSet Γ) := by
  rw [isPrimeIdeal_iff_isPrimeFilter_trSet, trSet_trSet, trFormulaSet_trFormulaSet]

/-- For any IML $L$, the negative part $L^-$ is the least $L$-ideal. -/
theorem isIdeal_negPart {L : Set SignedFormula} (hL : IsIML L) : IsIdeal L (negPart L) := by
  rw [isIdeal_iff_isFilter_trSet, trFormulaSet_negPart]
  exact isFilter_posPart hL.trSet

/-- The universal set $\mathbf{Fo}$ is the greatest $L$-ideal. -/
theorem isIdeal_univ (L : Set SignedFormula) : IsIdeal L Set.univ :=
  ⟨Set.subset_univ _, fun _ _ _ _ ↦ trivial⟩

/-- Any intersection $\bigcap \mathcal{F}$ of a family $\mathcal{F}$ of $L$-ideals is an
$L$-ideal. -/
theorem isIdeal_sInter {L : Set SignedFormula} {ℱ : Set (Set Formula)}
    (hℱ : ∀ Γ ∈ ℱ, IsIdeal L Γ) : IsIdeal L (⋂₀ ℱ) :=
  ⟨fun _ hA Γ hΓ ↦ (hℱ Γ hΓ).1 hA,
   fun _ _ hA hAB Γ hΓ ↦ (hℱ Γ hΓ).2 (hA Γ hΓ) (hAB Γ hΓ)⟩

/-- The union $\bigcup c$ of any nonempty chain $c$ of $L$-ideals is an $L$-ideal. -/
theorem isIdeal_sUnion_of_isChain {L : Set SignedFormula} {c : Set (Set Formula)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hI : ∀ Γ ∈ c, IsIdeal L Γ) :
    IsIdeal L (⋃₀ c) := by
  refine ⟨?_, ?_⟩
  · rcases hne with ⟨Γ, hΓ⟩
    exact (hI Γ hΓ).1.trans (Set.subset_sUnion_of_mem hΓ)
  · rintro A B ⟨Γ₁, hΓ₁, hA⟩ ⟨Γ₂, hΓ₂, hAB⟩
    rcases hc.total hΓ₁ hΓ₂ with h12 | h21
    · exact ⟨Γ₂, hΓ₂, (hI Γ₂ hΓ₂).2 (h12 hA) hAB⟩
    · exact ⟨Γ₁, hΓ₁, (hI Γ₁ hΓ₁).2 hA (h21 hAB)⟩

namespace IsProperIdeal

variable {L : Set SignedFormula} {Γ : Set Formula}

theorem isIdeal (hΓ : IsProperIdeal L Γ) : IsIdeal L Γ := hΓ.1
theorem top_notMem (hΓ : IsProperIdeal L Γ) : Formula.top ∉ Γ := hΓ.2

/-- In any proper $L$-ideal $\Gamma$, $\Gamma \ne \mathbf{Fo}$. -/
theorem ne_univ (hΓ : IsProperIdeal L Γ) : Γ ≠ Set.univ :=
  fun huniv ↦ hΓ.top_notMem (huniv ▸ Set.mem_univ _)

end IsProperIdeal

namespace IsIdeal

variable {L : Set SignedFormula} {Γ Δ : Set Formula}

theorem negPart_subset (hΓ : IsIdeal L Γ) : negPart L ⊆ Γ := hΓ.1

theorem mp (hΓ : IsIdeal L Γ) {A B : Formula} (hA : A ∈ Γ) (hAB : A.coimp B ∈ Γ) : B ∈ Γ :=
  hΓ.2 hA hAB

/-- Verify that an $L$-ideal $\Gamma$ corresponds to a $\mathtt{tr}(L)$-filter
$\mathtt{tr}(\Gamma)$. -/
theorem isFilter_trFormulaSet (hΓ : IsIdeal L Γ) : IsFilter (trSet L) (trFormulaSet Γ) :=
  isIdeal_iff_isFilter_trSet.mp hΓ

/-- If $A \in \Gamma$ and $(-, A \leftharpoondown B) \in L$, then $B \in \Gamma$. -/
theorem mem_of_neg_coimp (hΓ : IsIdeal L Γ) {A B : Formula}
    (hA : A ∈ Γ) (hAB : (.neg, A.coimp B) ∈ L) : B ∈ Γ :=
  hΓ.mp hA (hΓ.negPart_subset hAB)

/-- If $(-, A) \in L$, then $A \in \Gamma$ for every $L$-ideal $\Gamma$. -/
theorem mem_of_neg_mem (hΓ : IsIdeal L Γ) {A : Formula} (hA : (.neg, A) ∈ L) : A ∈ Γ :=
  hΓ.negPart_subset hA

/-- In any $L$-ideal $\Gamma$ of an IML $L$, $\bot \in \Gamma$. -/
theorem bot_mem (hL : IsIML L) (hΓ : IsIdeal L Γ) : Formula.bot ∈ Γ :=
  hΓ.mem_of_neg_mem hL.f5Neg

/-- For an $L$-ideal $\Gamma$, $\Gamma$ is proper iff $\top \notin \Gamma$. -/
theorem isProperIdeal_iff_top_notMem (hΓ : IsIdeal L Γ) :
    IsProperIdeal L Γ ↔ Formula.top ∉ Γ :=
  ⟨IsProperIdeal.top_notMem, fun h ↦ ⟨hΓ, h⟩⟩

/-- For an $L$-ideal $\Gamma$ of an IML $L$, $\Gamma$ is proper iff $\Gamma \ne \mathbf{Fo}$
(Proposition 45). -/
theorem isProperIdeal_iff_ne_univ (hL : IsIML L) (hΓ : IsIdeal L Γ) :
    IsProperIdeal L Γ ↔ Γ ≠ Set.univ := by
  rw [isProperIdeal_iff_isProperFilter_trSet,
    hΓ.isFilter_trFormulaSet.isProperFilter_iff_ne_univ hL.trSet,
    ne_eq, ne_eq, trFormulaSet_eq_univ_iff]

/-- Equivalence of properness characterizations for an $L$-ideal $\Gamma$ (Proposition 45):
1) $\Gamma$ is proper (`IsProperIdeal L Γ`); 2) $\Gamma \ne \mathbf{Fo}$;
3) $\top \notin \Gamma$. -/
theorem isProperIdeal_tfae (hL : IsIML L) (hΓ : IsIdeal L Γ) :
    [IsProperIdeal L Γ, Γ ≠ Set.univ, Formula.top ∉ Γ].TFAE := by
  tfae_have 1 ↔ 2 := hΓ.isProperIdeal_iff_ne_univ hL
  tfae_have 1 ↔ 3 := hΓ.isProperIdeal_iff_top_notMem
  tfae_finish

/-- In any $L$-ideal $\Gamma$ of an IML $L$, $A \vee B \in \Gamma$ iff $A \in \Gamma$ and
$B \in \Gamma$. -/
theorem or_mem_iff (hL : IsIML L) (hΓ : IsIdeal L Γ) {A B : Formula} :
    A.or B ∈ Γ ↔ A ∈ Γ ∧ B ∈ Γ := by
  simpa using hΓ.isFilter_trFormulaSet.and_mem_iff hL.trSet (A := A.tr) (B := B.tr)

/-- In any $L$-ideal $\Gamma$ of an IML $L$, a finite disjunction list `Formula.disjList l` belongs
to $\Gamma$ iff every formula in $l$ belongs to $\Gamma$. -/
theorem disjList_mem_iff (hL : IsIML L) (hΓ : IsIdeal L Γ) {l : List Formula} :
    Formula.disjList l ∈ Γ ↔ ∀ C ∈ l, C ∈ Γ := by
  induction l with
  | nil => simp [hΓ.bot_mem hL]
  | cons A l ih => simp [hΓ.or_mem_iff hL, ih]

/-- $\Gamma \subseteq \Gamma - \Sigma$ for any $L$-ideal $\Gamma$ and set $\Sigma$. -/
theorem subset_subSet_left (hL : IsIML L) (hΓ : IsIdeal L Γ) (S : Set Formula) :
    Γ ⊆ subSet Γ S := by
  rw [← trFormulaSet_subset_iff, trFormulaSet_subSet]
  exact hΓ.isFilter_trFormulaSet.subset_addSet_left hL.trSet (trFormulaSet S)

/-- $\Sigma \subseteq \Gamma - \Sigma$ for any $L$-ideal $\Gamma$ and set $\Sigma$. -/
theorem subset_subSet_right (hL : IsIML L) (hΓ : IsIdeal L Γ) (S : Set Formula) :
    S ⊆ subSet Γ S := by
  rw [← trFormulaSet_subset_iff, trFormulaSet_subSet]
  exact hΓ.isFilter_trFormulaSet.subset_addSet_right hL.trSet (trFormulaSet S)

/-- For any $L$-ideal $\Gamma$ and any set of formulas $\Sigma$, $\Gamma - \Sigma$ (`subSet Γ S`)
is an $L$-ideal. -/
theorem isIdeal_subSet (hL : IsIML L) (hΓ : IsIdeal L Γ) (S : Set Formula) :
    IsIdeal L (subSet Γ S) := by
  rw [isIdeal_iff_isFilter_trSet, trFormulaSet_subSet]
  exact hΓ.isFilter_trFormulaSet.isFilter_addSet hL.trSet (trFormulaSet S)

/-- Minimality of $\Gamma - \Sigma$: if $\Delta$ is an $L$-ideal containing $\Gamma$ and $\Sigma$,
then $\Gamma - \Sigma \subseteq \Delta$. -/
theorem subSet_minimal (hL : IsIML L) (hΔ : IsIdeal L Δ) {S : Set Formula}
    (hΓΔ : Γ ⊆ Δ) (hSΔ : S ⊆ Δ) : subSet Γ S ⊆ Δ := by
  rw [← trFormulaSet_subset_iff, trFormulaSet_subSet]
  exact hΔ.isFilter_trFormulaSet.addSet_minimal hL.trSet
    (trFormulaSet_subset_iff.mpr hΓΔ) (trFormulaSet_subset_iff.mpr hSΔ)

/-- Monotonicity of `subSet` in both arguments. -/
theorem subSet_mono {Γ₁ Γ₂ S₁ S₂ : Set Formula} (hΓ : Γ₁ ⊆ Γ₂) (hS : S₁ ⊆ S₂) :
    subSet Γ₁ S₁ ⊆ subSet Γ₂ S₂ := by
  rintro B ⟨l, hl, hcoimp⟩
  exact ⟨l, fun A hA ↦ hS (hl A hA), hΓ hcoimp⟩

/-- Deduction Lemma for ideals: for any $L$-ideal $\Gamma$ and formulas $A, B$,
$B \in \Gamma - A \iff A \leftharpoondown B \in \Gamma$. -/
theorem mem_subFormula_iff (hL : IsIML L) (hΓ : IsIdeal L Γ) {A B : Formula} :
    B ∈ subFormula Γ A ↔ A.coimp B ∈ Γ := by
  have h := hΓ.isFilter_trFormulaSet.mem_addFormula_iff hL.trSet (A := A.tr) (B := B.tr)
  rw [← trFormulaSet_subFormula, mem_trFormulaSet_iff, mem_trFormulaSet_iff] at h
  change B.tr.tr ∈ subFormula Γ A ↔ A.tr.tr.coimp B.tr.tr ∈ Γ at h
  rwa [Formula.tr_tr, Formula.tr_tr] at h

/-- Set-equality form of the Deduction Lemma for ideals:
$\Gamma - A = \{B \in \mathbf{Fo} : A \leftharpoondown B \in \Gamma\}$. -/
theorem subFormula_eq (hL : IsIML L) (hΓ : IsIdeal L Γ) (A : Formula) :
    subFormula Γ A = {B : Formula | A.coimp B ∈ Γ} := by
  ext B; exact hΓ.mem_subFormula_iff hL

/-- For any $L$-ideal $\Gamma$ and formula $A$, $\Gamma - A$ is an $L$-ideal. -/
theorem isIdeal_subFormula (hL : IsIML L) (hΓ : IsIdeal L Γ) (A : Formula) :
    IsIdeal L (subFormula Γ A) :=
  hΓ.isIdeal_subSet hL {A}

/-- For any $L$-ideal $\Gamma$ and formula $A$, $\Gamma \subseteq \Gamma - A$. -/
theorem subset_subFormula (hL : IsIML L) (hΓ : IsIdeal L Γ) (A : Formula) :
    Γ ⊆ subFormula Γ A :=
  hΓ.subset_subSet_left hL {A}

/-- For any $L$-ideal $\Gamma$ and formula $A$, $A \in \Gamma - A$. -/
theorem self_mem_subFormula (hL : IsIML L) (hΓ : IsIdeal L Γ) (A : Formula) :
    A ∈ subFormula Γ A :=
  hΓ.subset_subSet_right hL {A} (Set.mem_singleton A)

/-- Minimality of $\Gamma - A$: if $\Delta$ is an $L$-ideal with $\Gamma \subseteq \Delta$ and
$A \in \Delta$, then $\Gamma - A \subseteq \Delta$. -/
theorem subFormula_minimal (hL : IsIML L) (hΔ : IsIdeal L Δ) {A : Formula}
    (hΓΔ : Γ ⊆ Δ) (hA : A ∈ Δ) : subFormula Γ A ⊆ Δ :=
  hΔ.subSet_minimal hL hΓΔ (Set.singleton_subset_iff.mpr hA)

/-- For any $L$-ideal $\Gamma$, $\lozenge \Gamma$ (`diaPreimage Γ`) is an $L$-ideal. -/
theorem isIdeal_diaPreimage (hL : IsIML L) (hΓ : IsIdeal L Γ) :
    IsIdeal L (diaPreimage Γ) := by
  rw [isIdeal_iff_isFilter_trSet, trFormulaSet_diaPreimage]
  exact hΓ.isFilter_trFormulaSet.isFilter_boxPreimage hL.trSet

/-- Lindenbaum Lemma for ideals (maximal form): if $\Gamma$ is an $L$-ideal and
$A \notin \Gamma$, then there exists a prime $L$-ideal $\Delta$ such that
$\Gamma \subseteq \Delta$, $A \notin \Delta$, and $\Delta$ is maximal among $L$-ideals avoiding
$A$. -/
theorem exists_maximal_isPrimeIdeal_of_notMem (hL : IsIML L) (hΓ : IsIdeal L Γ)
    {A : Formula} (hA : A ∉ Γ) :
    ∃ Δ : Set Formula, IsPrimeIdeal L Δ ∧ Γ ⊆ Δ ∧ A ∉ Δ ∧
      ∀ Λ : Set Formula, IsIdeal L Λ → Δ ⊆ Λ → A ∉ Λ → Δ = Λ := by
  have hAtr : A.tr ∉ trFormulaSet Γ := by simpa using hA
  rcases hΓ.isFilter_trFormulaSet.exists_maximal_isPrimeFilter_of_notMem hL.trSet hAtr with
    ⟨Δ', hprime', hΓΔ', hAΔ', hmax'⟩
  refine ⟨trFormulaSet Δ', ?_, ?_, ?_, ?_⟩
  · rwa [isPrimeIdeal_iff_isPrimeFilter_trSet, trFormulaSet_trFormulaSet]
  · simpa using trFormulaSet_subset_iff.mpr hΓΔ'
  · simpa using hAΔ'
  · intro Λ hΛ hΔΛ hAΛ
    have hEq := hmax' (trFormulaSet Λ) hΛ.isFilter_trFormulaSet
      (by simpa using trFormulaSet_subset_iff.mpr hΔΛ) (by simpa using hAΛ)
    exact congrArg trFormulaSet hEq |>.trans (trFormulaSet_trFormulaSet Λ)

/-- Lindenbaum Lemma for a single ideal $\Gamma$: if $A \notin \Gamma$, there exists a prime
$L$-ideal $\Delta$ such that $\Gamma \subseteq \Delta$ and $A \notin \Delta$. -/
theorem exists_isPrimeIdeal_of_notMem (hL : IsIML L) (hΓ : IsIdeal L Γ)
    {A : Formula} (hA : A ∉ Γ) :
    ∃ Δ : Set Formula, IsPrimeIdeal L Δ ∧ Γ ⊆ Δ ∧ A ∉ Δ := by
  rcases hΓ.exists_maximal_isPrimeIdeal_of_notMem hL hA with ⟨Δ, hprime, hΓΔ, hAΔ, _⟩
  exact ⟨Δ, hprime, hΓΔ, hAΔ⟩

/-- Lindenbaum Lemma for $\Gamma - \Sigma$: if $A \notin \Gamma - \Sigma$, then there exists a prime
$L$-ideal $\Delta$ such that $\Gamma \cup \Sigma \subseteq \Delta$ and $A \notin \Delta$. -/
theorem exists_isPrimeIdeal_of_notMem_subSet (hL : IsIML L) (hΓ : IsIdeal L Γ)
    {S : Set Formula} {A : Formula} (hA : A ∉ subSet Γ S) :
    ∃ Δ : Set Formula, IsPrimeIdeal L Δ ∧ Γ ∪ S ⊆ Δ ∧ A ∉ Δ := by
  rcases (hΓ.isIdeal_subSet hL S).exists_isPrimeIdeal_of_notMem hL hA with
    ⟨Δ, hprime, hsub, hAΔ⟩
  exact ⟨Δ, hprime, Set.union_subset ((hΓ.subset_subSet_left hL S).trans hsub)
    ((hΓ.subset_subSet_right hL S).trans hsub), hAΔ⟩

/-- Lindenbaum Lemma for $\Gamma - B$: if $A \notin \Gamma - B$, then there exists a prime
$L$-ideal $\Delta$ such that $\Gamma \subseteq \Delta$, $B \in \Delta$, and $A \notin \Delta$. -/
theorem exists_isPrimeIdeal_of_notMem_subFormula (hL : IsIML L) (hΓ : IsIdeal L Γ)
    {A B : Formula} (hA : A ∉ subFormula Γ B) :
    ∃ Δ : Set Formula, IsPrimeIdeal L Δ ∧ Γ ⊆ Δ ∧ B ∈ Δ ∧ A ∉ Δ := by
  rcases hΓ.exists_isPrimeIdeal_of_notMem_subSet hL hA with ⟨Δ, hprime, hsub, hAΔ⟩
  exact ⟨Δ, hprime, Set.subset_union_left.trans hsub,
    hsub (Or.inr (Set.mem_singleton B)), hAΔ⟩

end IsIdeal

/-- For any IML $L$, $L^-$ is a proper $L$-ideal if and only if $L$ is consistent. -/
theorem isProperIdeal_negPart_iff {L : Set SignedFormula} (hL : IsIML L) :
    IsProperIdeal L (negPart L) ↔ IsConsistent L :=
  (isIdeal_negPart hL).isProperIdeal_iff_top_notMem.trans
    hL.isConsistent_iff_neg_top_notMem.symm

/-- If $L$ is a consistent IML, then $L^-$ is a proper $L$-ideal. -/
theorem isProperIdeal_negPart {L : Set SignedFormula} (hL : IsIML L) (hcons : IsConsistent L) :
    IsProperIdeal L (negPart L) :=
  (isProperIdeal_negPart_iff hL).mpr hcons

namespace IsPrimeIdeal

variable {L : Set SignedFormula} {Γ : Set Formula}

theorem isProperIdeal (hΓ : IsPrimeIdeal L Γ) : IsProperIdeal L Γ := hΓ.1
theorem isIdeal (hΓ : IsPrimeIdeal L Γ) : IsIdeal L Γ := hΓ.1.1
theorem top_notMem (hΓ : IsPrimeIdeal L Γ) : Formula.top ∉ Γ := hΓ.1.2
theorem ne_univ (hΓ : IsPrimeIdeal L Γ) : Γ ≠ Set.univ := hΓ.1.ne_univ
theorem and_mem (hΓ : IsPrimeIdeal L Γ) {A B : Formula} (h : A.and B ∈ Γ) : A ∈ Γ ∨ B ∈ Γ :=
  hΓ.2 h

/-- In any prime $L$-ideal $\Gamma$ of an IML $L$, $A \wedge B \in \Gamma \iff A \in \Gamma \vee
B \in \Gamma$. -/
theorem and_mem_iff (hL : IsIML L) (hΓ : IsPrimeIdeal L Γ) {A B : Formula} :
    A.and B ∈ Γ ↔ A ∈ Γ ∨ B ∈ Γ :=
  ⟨fun h ↦ hΓ.and_mem h, fun h ↦ h.elim
    (fun hA ↦ hΓ.isIdeal.mem_of_neg_coimp hA (hL.f13NegLeft A B))
    (fun hB ↦ hΓ.isIdeal.mem_of_neg_coimp hB (hL.f13NegRight A B))⟩

end IsPrimeIdeal

/-! ### Section 8.3: Complement duality between prime filters and prime ideals -/

/-- If $\Gamma$ is a prime $L$-filter of an IML $L$, then its complement
$\mathbf{Fo} \setminus \Gamma$ (`Γᶜ`) is a prime $L$-ideal. -/
theorem IsPrimeFilter.isPrimeIdeal_compl {L : Set SignedFormula} (hL : IsIML L)
    {Γ : Set Formula} (hΓ : IsPrimeFilter L Γ) : IsPrimeIdeal L Γᶜ := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro A hAneg hApos
    have hrneg : (.pos, A.rneg) ∈ L := (hL.neg_mem_iff_pos_rneg_mem A).mp hAneg
    exact hΓ.bot_notMem (hΓ.isFilter.mem_of_pos_imp hApos hrneg)
  · intro A B hA hAB hB
    have hconj : (A.imp A).and B ∈ Γ :=
      (hΓ.isFilter.and_mem_iff hL).mpr ⟨hΓ.isFilter.imp_self_mem hL A, hB⟩
    have hor : (A.coimp B).or A ∈ Γ :=
      hΓ.isFilter.mem_of_pos_imp hconj (hL.f6Pos A A B)
    rcases hΓ.or_mem hor with hcoimp | hAin
    · exact hAB hcoimp
    · exact hA hAin
  · exact not_not.mpr (hΓ.isFilter.top_mem hL)
  · intro A B hAB
    rw [Set.mem_compl_iff, hΓ.isFilter.and_mem_iff hL, not_and_or] at hAB
    exact hAB

/-- If $\Gamma$ is a prime $L$-ideal of an IML $L$, then its complement
$\mathbf{Fo} \setminus \Gamma$ (`Γᶜ`) is a prime $L$-filter. -/
theorem IsPrimeIdeal.isPrimeFilter_compl {L : Set SignedFormula} (hL : IsIML L)
    {Γ : Set Formula} (hΓ : IsPrimeIdeal L Γ) : IsPrimeFilter L Γᶜ := by
  rw [isPrimeFilter_iff_isPrimeIdeal_trSet, trFormulaSet_compl]
  exact (isPrimeIdeal_iff_isPrimeFilter_trSet.mp hΓ).isPrimeIdeal_compl hL.trSet

/-- The complement $\Gamma^c$ is a prime $L$-ideal iff $\Gamma$ is a prime $L$-filter. -/
@[simp] theorem isPrimeIdeal_compl_iff_isPrimeFilter {L : Set SignedFormula} (hL : IsIML L)
    {Γ : Set Formula} : IsPrimeIdeal L Γᶜ ↔ IsPrimeFilter L Γ :=
  ⟨fun h ↦ by simpa using h.isPrimeFilter_compl hL, fun h ↦ h.isPrimeIdeal_compl hL⟩

/-- The complement $\Gamma^c$ is a prime $L$-filter iff $\Gamma$ is a prime $L$-ideal. -/
@[simp] theorem isPrimeFilter_compl_iff_isPrimeIdeal {L : Set SignedFormula} (hL : IsIML L)
    {Γ : Set Formula} : IsPrimeFilter L Γᶜ ↔ IsPrimeIdeal L Γ :=
  ⟨fun h ↦ by simpa using h.isPrimeIdeal_compl hL, fun h ↦ h.isPrimeFilter_compl hL⟩

/-! ### Section 8.4: Tips and Clips (Propositions 51–56) -/

/-- A tip $(\Gamma^+, \Gamma^-)$ consisting of a positive set of formulas $\Gamma^+$ and a negative
set of formulas $\Gamma^-$. -/
@[ext] structure Tip where
  /-- Positive formula set $\Gamma^+$. -/
  pos : Set Formula
  /-- Negative formula set $\Gamma^-$. -/
  neg : Set Formula

namespace Tip

/-- A pair $T = (\Gamma^+, \Gamma^-)$ is an $L$-tip if $\Gamma^+$ is an $L$-filter and $\Gamma^-$
is an $L$-ideal. -/
def IsFor (L : Set SignedFormula) (T : Tip) : Prop :=
  IsFilter L T.pos ∧ IsIdeal L T.neg

/-- An $L$-tip $T = (\Gamma^+, \Gamma^-)$ is coherent if $\Gamma^+ \cap \Gamma^- = \emptyset$. -/
def IsCoherent (L : Set SignedFormula) (T : Tip) : Prop :=
  T.IsFor L ∧ Disjoint T.pos T.neg

/-- A coherent $L$-tip $T = (\Gamma^+, \Gamma^-)$ is exhaustive if
$\Gamma^+ \cup \Gamma^- = \mathbf{Fo}$. -/
def IsExhaustive (L : Set SignedFormula) (T : Tip) : Prop :=
  T.IsCoherent L ∧ T.pos ∪ T.neg = Set.univ

/-- Componentwise inclusion preorder on tips. -/
def le (T₁ T₂ : Tip) : Prop := T₁.pos ⊆ T₂.pos ∧ T₁.neg ⊆ T₂.neg

/-- Syntactic dual $\mathtt{tr}(\Gamma^+, \Gamma^-) := (\mathtt{tr}(\Gamma^-),
\mathtt{tr}(\Gamma^+))$ of a tip. -/
def tr (T : Tip) : Tip := ⟨trFormulaSet T.neg, trFormulaSet T.pos⟩

@[simp] theorem tr_pos (T : Tip) : T.tr.pos = trFormulaSet T.neg := rfl
@[simp] theorem tr_neg (T : Tip) : T.tr.neg = trFormulaSet T.pos := rfl

@[simp] theorem tr_tr (T : Tip) : T.tr.tr = T := by
  ext <;> simp

@[simp] theorem isFor_tr_iff {L : Set SignedFormula} {T : Tip} :
    T.tr.IsFor (trSet L) ↔ T.IsFor L := by
  simp only [IsFor, tr_pos, tr_neg, ← isIdeal_iff_isFilter_trSet, ← isFilter_iff_isIdeal_trSet,
    and_comm]

@[simp] theorem isCoherent_tr_iff {L : Set SignedFormula} {T : Tip} :
    T.tr.IsCoherent (trSet L) ↔ T.IsCoherent L := by
  refine and_congr isFor_tr_iff ?_
  simp only [tr_pos, tr_neg, trFormulaSet_disjoint_iff, disjoint_comm]

@[simp] theorem isExhaustive_tr_iff {L : Set SignedFormula} {T : Tip} :
    T.tr.IsExhaustive (trSet L) ↔ T.IsExhaustive L := by
  refine and_congr isCoherent_tr_iff ?_
  rw [tr_pos, tr_neg, ← trFormulaSet_union, Set.union_comm, trFormulaSet_eq_univ_iff]

theorem isCoherent_iff_inter_eq_empty {L : Set SignedFormula} {T : Tip} :
    T.IsCoherent L ↔ T.IsFor L ∧ T.pos ∩ T.neg = ∅ :=
  and_congr_right' Set.disjoint_iff_inter_eq_empty

namespace IsFor

variable {L : Set SignedFormula} {T : Tip}

theorem isFilter_pos (hT : T.IsFor L) : IsFilter L T.pos := hT.1
theorem isIdeal_neg (hT : T.IsFor L) : IsIdeal L T.neg := hT.2

/-- If $(\Gamma^+, \Gamma^-)$ is an $L$-tip and $\Sigma^+, \Sigma^- \subseteq \mathbf{Fo}$, then
$(\Gamma^+ + \Sigma^+, \Gamma^- - \Sigma^-)$ is an $L$-tip. -/
theorem addSet_subSet (hL : IsIML L) (hT : T.IsFor L) (Spos Sneg : Set Formula) :
    (Tip.mk (addSet T.pos Spos) (subSet T.neg Sneg)).IsFor L :=
  ⟨hT.isFilter_pos.isFilter_addSet hL Spos, hT.isIdeal_neg.isIdeal_subSet hL Sneg⟩

end IsFor

/-- Extending an $L$-tip by `addSet` and `subSet` yields an $L$-tip. -/
theorem isFor_addSet_subSet {L : Set SignedFormula} (hL : IsIML L) {T : Tip} (hT : T.IsFor L)
    (Spos Sneg : Set Formula) :
    (Tip.mk (addSet T.pos Spos) (subSet T.neg Sneg)).IsFor L :=
  hT.addSet_subSet hL Spos Sneg

namespace IsCoherent

variable {L : Set SignedFormula} {T : Tip}

theorem isFor (hT : T.IsCoherent L) : T.IsFor L := hT.1
theorem isFilter_pos (hT : T.IsCoherent L) : IsFilter L T.pos := hT.1.1
theorem isIdeal_neg (hT : T.IsCoherent L) : IsIdeal L T.neg := hT.1.2
theorem disjoint (hT : T.IsCoherent L) : Disjoint T.pos T.neg := hT.2

theorem notMem_neg_of_mem_pos (hT : T.IsCoherent L) {A : Formula} (hA : A ∈ T.pos) :
    A ∉ T.neg :=
  Set.disjoint_left.mp hT.disjoint hA

theorem notMem_pos_of_mem_neg (hT : T.IsCoherent L) {A : Formula} (hA : A ∈ T.neg) :
    A ∉ T.pos :=
  Set.disjoint_right.mp hT.disjoint hA

/-- In any coherent $L$-tip $(\Gamma^+, \Gamma^-)$, $\Gamma^+$ is a proper $L$-filter. -/
theorem isProperFilter_pos (hL : IsIML L) (hT : T.IsCoherent L) : IsProperFilter L T.pos :=
  hT.isFilter_pos.isProperFilter_iff_bot_notMem.mpr
    (hT.notMem_pos_of_mem_neg (hT.isIdeal_neg.bot_mem hL))

/-- In any coherent $L$-tip $(\Gamma^+, \Gamma^-)$, $\Gamma^-$ is a proper $L$-ideal. -/
theorem isProperIdeal_neg (hL : IsIML L) (hT : T.IsCoherent L) : IsProperIdeal L T.neg :=
  hT.isIdeal_neg.isProperIdeal_iff_top_notMem.mpr
    (hT.notMem_neg_of_mem_pos (hT.isFilter_pos.top_mem hL))

end IsCoherent

end Tip

/-- If $A \notin L^-$, then $(L^+ + A, L^-)$ is a coherent $L$-tip. -/
theorem isCoherent_addFormula_posPart_of_notMem_negPart {L : Set SignedFormula} (hL : IsIML L)
    {A : Formula} (hA : A ∉ negPart L) :
    (Tip.mk (addFormula (posPart L) A) (negPart L)).IsCoherent L := by
  refine ⟨⟨(isFilter_posPart hL).isFilter_addFormula hL A, isIdeal_negPart hL⟩,
    Set.disjoint_left.mpr fun B hBpos hBneg ↦ hA ?_⟩
  have hAB : (.pos, A.imp B) ∈ L :=
    ((isFilter_posPart hL).mem_addFormula_iff hL).mp hBpos
  exact hL.r1Neg B A hBneg (hL.r2Neg A B hAB)

/-- If $A \notin L^+$, then $(L^+, L^- - A)$ is a coherent $L$-tip. -/
theorem isCoherent_subFormula_negPart_of_notMem_posPart {L : Set SignedFormula} (hL : IsIML L)
    {A : Formula} (hA : A ∉ posPart L) :
    (Tip.mk (posPart L) (subFormula (negPart L) A)).IsCoherent L := by
  refine ⟨⟨isFilter_posPart hL, (isIdeal_negPart hL).isIdeal_subFormula hL A⟩,
    Set.disjoint_left.mpr fun B hBpos hBneg ↦ hA ?_⟩
  have hAB : (.neg, A.coimp B) ∈ L :=
    ((isIdeal_negPart hL).mem_subFormula_iff hL).mp hBneg
  exact hL.r1Pos B A hBpos (hL.r2Pos A B hAB)

/-- If $L$ is a consistent IML, then $(L^+, L^-)$ is a coherent $L$-tip. -/
theorem isCoherent_posPart_negPart {L : Set SignedFormula} (hL : IsIML L)
    (hcons : IsConsistent L) : (Tip.mk (posPart L) (negPart L)).IsCoherent L := by
  refine ⟨⟨isFilter_posPart hL, isIdeal_negPart hL⟩, Set.disjoint_left.mpr fun A hpos hneg ↦ ?_⟩
  rcases hcons A with h1 | h2
  · exact h1 hpos
  · exact h2 hneg

namespace Tip

namespace IsExhaustive

variable {L : Set SignedFormula} {T : Tip}

theorem isCoherent (hT : T.IsExhaustive L) : T.IsCoherent L := hT.1
theorem isFor (hT : T.IsExhaustive L) : T.IsFor L := hT.1.1
theorem isFilter_pos (hT : T.IsExhaustive L) : IsFilter L T.pos := hT.1.1.1
theorem isIdeal_neg (hT : T.IsExhaustive L) : IsIdeal L T.neg := hT.1.1.2
theorem disjoint (hT : T.IsExhaustive L) : Disjoint T.pos T.neg := hT.1.2
theorem union_eq_univ (hT : T.IsExhaustive L) : T.pos ∪ T.neg = Set.univ := hT.2

/-- In any exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, $A \in \Gamma^- \iff A \notin \Gamma^+$. -/
theorem mem_neg_iff_notMem_pos (hT : T.IsExhaustive L) {A : Formula} :
    A ∈ T.neg ↔ A ∉ T.pos := by
  refine ⟨fun hneg hpos ↦ hT.isCoherent.notMem_neg_of_mem_pos hpos hneg, fun hnot ↦ ?_⟩
  have hmem : A ∈ T.pos ∪ T.neg := hT.union_eq_univ ▸ Set.mem_univ A
  exact hmem.resolve_left hnot

/-- In any exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, $A \in \Gamma^+ \iff A \notin \Gamma^-$. -/
theorem mem_pos_iff_notMem_neg (hT : T.IsExhaustive L) {A : Formula} :
    A ∈ T.pos ↔ A ∉ T.neg := by
  rw [hT.mem_neg_iff_notMem_pos, Classical.not_not]

/-- In any exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, $\Gamma^- = (\Gamma^+)^c$. -/
theorem neg_eq_compl_pos (hT : T.IsExhaustive L) : T.neg = T.posᶜ := by
  ext A; exact hT.mem_neg_iff_notMem_pos

/-- In any exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, $\Gamma^+ = (\Gamma^-)^c$. -/
theorem pos_eq_compl_neg (hT : T.IsExhaustive L) : T.pos = T.negᶜ := by
  ext A; exact hT.mem_pos_iff_notMem_neg

/-- In any exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, $\Gamma^+$ is a prime $L$-filter. -/
theorem isPrimeFilter_pos (hL : IsIML L) (hT : T.IsExhaustive L) : IsPrimeFilter L T.pos := by
  refine ⟨hT.isCoherent.isProperFilter_pos hL, fun A B hAB ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hAneg : A ∈ T.neg := hT.mem_neg_iff_notMem_pos.mpr hnot.1
  have hBneg : B ∈ T.neg := hT.mem_neg_iff_notMem_pos.mpr hnot.2
  have hABneg : A.or B ∈ T.neg := (hT.isIdeal_neg.or_mem_iff hL).mpr ⟨hAneg, hBneg⟩
  exact hT.isCoherent.notMem_neg_of_mem_pos hAB hABneg

/-- In any exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, $\Gamma^-$ is a prime $L$-ideal. -/
theorem isPrimeIdeal_neg (hL : IsIML L) (hT : T.IsExhaustive L) : IsPrimeIdeal L T.neg := by
  rw [hT.neg_eq_compl_pos]
  exact (hT.isPrimeFilter_pos hL).isPrimeIdeal_compl hL

/-- For any exhaustive $L$-tips $T_1, T_2$, $T_1^+ \subseteq T_2^+ \iff T_2^- \subseteq T_1^-$. -/
theorem pos_subset_pos_iff_neg_subset_neg {T₁ T₂ : Tip}
    (h₁ : T₁.IsExhaustive L) (h₂ : T₂.IsExhaustive L) :
    T₁.pos ⊆ T₂.pos ↔ T₂.neg ⊆ T₁.neg := by
  rw [h₁.neg_eq_compl_pos, h₂.neg_eq_compl_pos, Set.compl_subset_compl]

end IsExhaustive

/-- In any exhaustive $L$-tip $T$, $T^- = (T^+)^c$. -/
theorem neg_eq_compl_pos {L : Set SignedFormula} {T : Tip} (hE : T.IsExhaustive L) :
    T.neg = T.posᶜ :=
  hE.neg_eq_compl_pos

/-- In any exhaustive $L$-tip $T$, $T^+ = (T^-)^c$. -/
theorem pos_eq_compl_neg {L : Set SignedFormula} {T : Tip} (hE : T.IsExhaustive L) :
    T.pos = T.negᶜ :=
  hE.pos_eq_compl_neg

end Tip

/-- For any prime $L$-filter $\Gamma$, $(\Gamma, \Gamma^c)$ is an exhaustive $L$-tip. -/
theorem IsPrimeFilter.isExhaustive_tip_compl {L : Set SignedFormula} (hL : IsIML L)
    {Γ : Set Formula} (hΓ : IsPrimeFilter L Γ) : (Tip.mk Γ Γᶜ).IsExhaustive L :=
  ⟨⟨⟨hΓ.isFilter, (hΓ.isPrimeIdeal_compl hL).isIdeal⟩, disjoint_compl_right⟩,
   Set.union_compl_self Γ⟩

/-- For any prime $L$-ideal $\Delta$, $(\Delta^c, \Delta)$ is an exhaustive $L$-tip. -/
theorem IsPrimeIdeal.isExhaustive_tip_compl {L : Set SignedFormula} (hL : IsIML L)
    {Δ : Set Formula} (hΔ : IsPrimeIdeal L Δ) : (Tip.mk Δᶜ Δ).IsExhaustive L :=
  ⟨⟨⟨(hΔ.isPrimeFilter_compl hL).isFilter, hΔ.isIdeal⟩, disjoint_compl_left⟩,
   Set.compl_union_self Δ⟩

namespace Tip

/-- Prime Filter Separation Lemma for coherent tips: for any coherent $L$-tip
$(\Gamma^+, \Gamma^-)$, there exists a prime $L$-filter $\Delta$ such that
$\Gamma^+ \subseteq \Delta$ and $\Delta \cap \Gamma^- = \emptyset$. -/
theorem IsCoherent.exists_isPrimeFilter_disjoint_neg {L : Set SignedFormula} (hL : IsIML L)
    {T : Tip} (hT : T.IsCoherent L) :
    ∃ Δ : Set Formula, IsPrimeFilter L Δ ∧ T.pos ⊆ Δ ∧ Disjoint Δ T.neg := by
  let S : Set (Set Formula) := {Δ | IsFilter L Δ ∧ T.pos ⊆ Δ ∧ Disjoint Δ T.neg}
  have hTS : T.pos ∈ S := ⟨hT.isFilter_pos, Set.Subset.rfl, hT.disjoint⟩
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain hne
    refine ⟨⋃₀ c, ⟨isFilter_sUnion_of_isChain hchain hne (fun s hs ↦ (hcS hs).1), ?_, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨s, hs⟩
      exact (hcS hs).2.1.trans (Set.subset_sUnion_of_mem hs)
    · rw [Set.disjoint_left]
      rintro A ⟨s, hs, hAs⟩ hAneg
      exact Set.disjoint_left.mp (hcS hs).2.2 hAs hAneg
  rcases zorn_subset_nonempty S hzorn T.pos hTS with ⟨Δ, _, ⟨hΔF, hTΔ, hdisj⟩, hmax⟩
  have hProper : IsProperFilter L Δ :=
    hΔF.isProperFilter_iff_bot_notMem.mpr fun hbot ↦
      Set.disjoint_left.mp hdisj hbot (hT.isIdeal_neg.bot_mem hL)
  refine ⟨Δ, ⟨hProper, fun B C hBC ↦ ?_⟩, hTΔ, hdisj⟩
  by_contra hnot; push Not at hnot
  have hex : ∀ X : Formula, X ∉ Δ → ∃ D ∈ T.neg, X.imp D ∈ Δ := by
    intro X hX
    have hnotDisj : ¬ Disjoint (addFormula Δ X) T.neg := by
      intro hd
      have hsub := hmax ⟨hΔF.isFilter_addFormula hL X,
        hTΔ.trans (hΔF.subset_addFormula hL X), hd⟩ (hΔF.subset_addFormula hL X)
      exact hX (hsub (hΔF.self_mem_addFormula hL X))
    rw [Set.not_disjoint_iff] at hnotDisj
    rcases hnotDisj with ⟨D, hDadd, hDneg⟩
    exact ⟨D, hDneg, (hΔF.mem_addFormula_iff hL).mp hDadd⟩
  rcases hex B hnot.1 with ⟨D₁, hD₁neg, hBD₁⟩
  rcases hex C hnot.2 with ⟨D₂, hD₂neg, hCD₂⟩
  have hD₁₂neg : D₁.or D₂ ∈ T.neg := (hT.isIdeal_neg.or_mem_iff hL).mpr ⟨hD₁neg, hD₂neg⟩
  have hBD₁₂ : B.imp (D₁.or D₂) ∈ Δ :=
    hΔF.mp (hΔF.mem_of_pos_mem (hL.f13PosLeft D₁ D₂))
      (hΔF.mem_of_pos_imp hBD₁ (hL.f16Pos B (D₁.or D₂) D₁))
  have hCD₁₂ : C.imp (D₁.or D₂) ∈ Δ :=
    hΔF.mp (hΔF.mem_of_pos_mem (hL.f13PosRight D₁ D₂))
      (hΔF.mem_of_pos_imp hCD₂ (hL.f16Pos C (D₁.or D₂) D₂))
  have hBCD₁₂ : (B.or C).imp (D₁.or D₂) ∈ Δ :=
    hΔF.mp hCD₁₂ (hΔF.mem_of_pos_imp hBD₁₂ (hL.f4Pos B C (D₁.or D₂)))
  exact Set.disjoint_left.mp hdisj (hΔF.mp hBC hBCD₁₂) hD₁₂neg

/-- Lindenbaum Lemma for tips: for every coherent $L$-tip $T = (\Gamma^+, \Gamma^-)$, there exists
an exhaustive $L$-tip $T' = (\Delta^+, \Delta^-)$ such that $\Gamma^+ \subseteq \Delta^+$ and
$\Gamma^- \subseteq \Delta^-$. -/
theorem IsCoherent.exists_exhaustive_extension {L : Set SignedFormula} (hL : IsIML L)
    {T : Tip} (hT : T.IsCoherent L) :
    ∃ T' : Tip, T'.IsExhaustive L ∧ T.pos ⊆ T'.pos ∧ T.neg ⊆ T'.neg := by
  rcases hT.exists_isPrimeFilter_disjoint_neg hL with ⟨Δ, hprime, hpos, hdisj⟩
  refine ⟨⟨Δ, Δᶜ⟩, hprime.isExhaustive_tip_compl hL, hpos, ?_⟩
  exact Set.disjoint_right.mp hdisj

/-- Every coherent $L$-tip $T$ can be extended to a coherent and exhaustive $L$-tip $T'$. -/
theorem exists_coherent_exhaustive_extension {L : Set SignedFormula} (hL : IsIML L)
    {T : Tip} (hT : T.IsCoherent L) :
    ∃ T' : Tip, T'.IsCoherent L ∧ T'.IsExhaustive L ∧ T.pos ⊆ T'.pos ∧ T.neg ⊆ T'.neg := by
  rcases hT.exists_exhaustive_extension hL with ⟨T', hE, hpos, hneg⟩
  exact ⟨T', hE.isCoherent, hE, hpos, hneg⟩

end Tip

/-- A clip $((\Gamma^+, \Gamma^-), A^+, A^-)$ consisting of a positive formula set $\Gamma^+$,
a negative formula set $\Gamma^-$, a positive witness formula $A^+$, and a negative witness
formula $A^-$. -/
@[ext] structure Clip where
  /-- Positive formula set $\Gamma^+$. -/
  pos : Set Formula
  /-- Negative formula set $\Gamma^-$. -/
  neg : Set Formula
  /-- Positive witness formula $A^+$. -/
  fmlPos : Formula
  /-- Negative witness formula $A^-$. -/
  fmlNeg : Formula

namespace Clip

/-- The underlying tip $(\Gamma^+, \Gamma^-)$ of a clip $((\Gamma^+, \Gamma^-), A^+, A^-)$. -/
def toTip (C : Clip) : Tip := ⟨C.pos, C.neg⟩

@[simp] theorem toTip_pos (C : Clip) : C.toTip.pos = C.pos := rfl
@[simp] theorem toTip_neg (C : Clip) : C.toTip.neg = C.neg := rfl

/-- A clip $C$ has an $L$-tip if $\Gamma^+$ is an $L$-filter and $\Gamma^-$ is an $L$-ideal. -/
def IsFor (L : Set SignedFormula) (C : Clip) : Prop := C.toTip.IsFor L

/-- A clip $C$ is coherent for $L$ if $(\Gamma^+, \Gamma^-)$ is a coherent $L$-tip. -/
def IsCoherent (L : Set SignedFormula) (C : Clip) : Prop := C.toTip.IsCoherent L

/-- A clip $C$ is an $L$-clip (exhaustive for $L$) if $(\Gamma^+, \Gamma^-)$ is an exhaustive
coherent $L$-tip. -/
def IsExhaustive (L : Set SignedFormula) (C : Clip) : Prop := C.toTip.IsExhaustive L

/-- A clip $C = ((\Gamma^+, \Gamma^-), A^+, A^-)$ is balanced for $L$ if $(\Gamma^+, \Gamma^-)$ is
an exhaustive $L$-tip and for every formula $D \in \mathbf{Fo}$:
1) if $\blacklozenge((A^- \leftharpoondown A^+) \rightharpoonup (A^+ \rightharpoonup A^-) \vee D)
   \in \Gamma^+$ then $\lozenge D \in \Gamma^+$;
2) if $\blacksquare((A^+ \rightharpoonup A^-) \leftharpoondown (A^- \leftharpoondown A^+) \wedge D)
   \in \Gamma^-$ then $\square D \in \Gamma^-$. -/
def IsBalanced (L : Set SignedFormula) (C : Clip) : Prop :=
  C.IsExhaustive L ∧
  (∀ D : Formula,
    ((C.fmlNeg.coimp C.fmlPos).imp ((C.fmlPos.imp C.fmlNeg).or D)).bdia ∈ C.pos →
      D.dia ∈ C.pos) ∧
  (∀ D : Formula,
    ((C.fmlPos.imp C.fmlNeg).coimp ((C.fmlNeg.coimp C.fmlPos).and D)).bbox ∈ C.neg →
      D.box ∈ C.neg)

/-- Syntactic dual $\mathtt{tr}((\Gamma^+, \Gamma^-), A^+, A^-) :=
((\mathtt{tr}(\Gamma^-), \mathtt{tr}(\Gamma^+)), \mathtt{tr}(A^-), \mathtt{tr}(A^+))$ of a clip. -/
def tr (C : Clip) : Clip :=
  ⟨trFormulaSet C.neg, trFormulaSet C.pos, C.fmlNeg.tr, C.fmlPos.tr⟩

@[simp] theorem tr_pos (C : Clip) : C.tr.pos = trFormulaSet C.neg := rfl
@[simp] theorem tr_neg (C : Clip) : C.tr.neg = trFormulaSet C.pos := rfl
@[simp] theorem tr_fmlPos (C : Clip) : C.tr.fmlPos = C.fmlNeg.tr := rfl
@[simp] theorem tr_fmlNeg (C : Clip) : C.tr.fmlNeg = C.fmlPos.tr := rfl
@[simp] theorem toTip_tr (C : Clip) : C.tr.toTip = C.toTip.tr := rfl

@[simp] theorem tr_tr (C : Clip) : C.tr.tr = C := by
  ext <;> simp

@[simp] theorem isFor_tr_iff {L : Set SignedFormula} {C : Clip} :
    C.tr.IsFor (trSet L) ↔ C.IsFor L :=
  Tip.isFor_tr_iff (T := C.toTip)

@[simp] theorem isCoherent_tr_iff {L : Set SignedFormula} {C : Clip} :
    C.tr.IsCoherent (trSet L) ↔ C.IsCoherent L :=
  Tip.isCoherent_tr_iff (T := C.toTip)

@[simp] theorem isExhaustive_tr_iff {L : Set SignedFormula} {C : Clip} :
    C.tr.IsExhaustive (trSet L) ↔ C.IsExhaustive L :=
  Tip.isExhaustive_tr_iff (T := C.toTip)

/-- Syntactic duality preserves balanced clips: $\mathtt{tr}(C)$ is balanced for $\mathtt{tr}(L)$
if and only if $C$ is balanced for $L$. -/
@[simp] theorem isBalanced_tr_iff {L : Set SignedFormula} {C : Clip} :
    C.tr.IsBalanced (trSet L) ↔ C.IsBalanced L := by
  refine and_congr isExhaustive_tr_iff ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · intro D hD
    have hD' :
        ((C.tr.fmlPos.imp C.tr.fmlNeg).coimp
          ((C.tr.fmlNeg.coimp C.tr.fmlPos).and D.tr)).bbox ∈ C.tr.neg := by
      simpa using hD
    have hres := h2 D.tr hD'
    simpa using hres
  · intro D hD
    have hD' :
        ((C.tr.fmlNeg.coimp C.tr.fmlPos).imp
          ((C.tr.fmlPos.imp C.tr.fmlNeg).or D.tr)).bdia ∈ C.tr.pos := by
      simpa using hD
    have hres := h1 D.tr hD'
    simpa using hres
  · intro D hD
    have hD' :
        ((C.fmlPos.imp C.fmlNeg).coimp
          ((C.fmlNeg.coimp C.fmlPos).and D.tr)).bbox ∈ C.neg := by
      simpa using hD
    have hres := h2 D.tr hD'
    simpa using hres
  · intro D hD
    have hD' :
        ((C.fmlNeg.coimp C.fmlPos).imp
          ((C.fmlPos.imp C.fmlNeg).or D.tr)).bdia ∈ C.pos := by
      simpa using hD
    have hres := h1 D.tr hD'
    simpa using hres

namespace IsBalanced

variable {L : Set SignedFormula} {C : Clip}

theorem isExhaustive (hC : C.IsBalanced L) : C.IsExhaustive L := hC.1
theorem isCoherent (hC : C.IsBalanced L) : C.IsCoherent L := hC.1.1
theorem isFor (hC : C.IsBalanced L) : C.IsFor L := hC.1.1.1
theorem isFilter_pos (hC : C.IsBalanced L) : IsFilter L C.pos := hC.1.1.1.1
theorem isIdeal_neg (hC : C.IsBalanced L) : IsIdeal L C.neg := hC.1.1.1.2
theorem disjoint (hC : C.IsBalanced L) : Disjoint C.pos C.neg := hC.1.1.2
theorem union_eq_univ (hC : C.IsBalanced L) : C.pos ∪ C.neg = Set.univ := hC.1.2
theorem neg_eq_compl_pos (hC : C.IsBalanced L) : C.neg = C.posᶜ := hC.1.neg_eq_compl_pos
theorem pos_eq_compl_neg (hC : C.IsBalanced L) : C.pos = C.negᶜ := hC.1.pos_eq_compl_neg

theorem mem_neg_iff_notMem_pos (hC : C.IsBalanced L) {A : Formula} :
    A ∈ C.neg ↔ A ∉ C.pos :=
  hC.1.mem_neg_iff_notMem_pos

theorem mem_pos_iff_notMem_neg (hC : C.IsBalanced L) {A : Formula} :
    A ∈ C.pos ↔ A ∉ C.neg :=
  hC.1.mem_pos_iff_notMem_neg

theorem isPrimeFilter_pos (hL : IsIML L) (hC : C.IsBalanced L) : IsPrimeFilter L C.pos :=
  hC.1.isPrimeFilter_pos hL

theorem isPrimeIdeal_neg (hL : IsIML L) (hC : C.IsBalanced L) : IsPrimeIdeal L C.neg :=
  hC.1.isPrimeIdeal_neg hL

theorem dia_mem_pos (hC : C.IsBalanced L) {D : Formula}
    (h : ((C.fmlNeg.coimp C.fmlPos).imp ((C.fmlPos.imp C.fmlNeg).or D)).bdia ∈ C.pos) :
    D.dia ∈ C.pos :=
  hC.2.1 D h

theorem box_mem_neg (hC : C.IsBalanced L) {D : Formula}
    (h : ((C.fmlPos.imp C.fmlNeg).coimp ((C.fmlNeg.coimp C.fmlPos).and D)).bbox ∈ C.neg) :
    D.box ∈ C.neg :=
  hC.2.2 D h

end IsBalanced

end Clip

/-- For every exhaustive $L$-tip $(\Gamma^+, \Gamma^-)$, the clip
$((\Gamma^+, \Gamma^-), \top, \bot)$ is balanced. -/
theorem Tip.IsExhaustive.isBalanced_top_bot {L : Set SignedFormula} (hL : IsIML L)
    {T : Tip} (hT : T.IsExhaustive L) :
    (Clip.mk T.pos T.neg .top .bot).IsBalanced L :=
  ⟨hT,
   fun D hD ↦ hT.isFilter_pos.mem_of_pos_imp hD (hL.f20Pos D),
   fun D hD ↦ hT.isIdeal_neg.mem_of_neg_coimp hD (hL.f20Neg D)⟩

/-- For any prime $L$-filter $\Delta$, $((\Delta, \Delta^c), \top, \bot)$ is a balanced $L$-clip. -/
theorem IsPrimeFilter.isBalanced_top_bot {L : Set SignedFormula} (hL : IsIML L)
    {Δ : Set Formula} (hΔ : IsPrimeFilter L Δ) :
    (Clip.mk Δ Δᶜ .top .bot).IsBalanced L :=
  (hΔ.isExhaustive_tip_compl hL).isBalanced_top_bot hL

/-- For any prime $L$-ideal $\Delta$, $((\Delta^c, \Delta), \top, \bot)$ is a balanced $L$-clip. -/
theorem IsPrimeIdeal.isBalanced_top_bot {L : Set SignedFormula} (hL : IsIML L)
    {Δ : Set Formula} (hΔ : IsPrimeIdeal L Δ) :
    (Clip.mk Δᶜ Δ .top .bot).IsBalanced L :=
  (hΔ.isExhaustive_tip_compl hL).isBalanced_top_bot hL

/-- If $A \notin L^-$, there exists a balanced $L$-clip $C$ with $A \in C^+$. -/
theorem exists_isBalanced_clip_of_notMem_negPart {L : Set SignedFormula} (hL : IsIML L)
    {A : Formula} (hA : A ∉ negPart L) :
    ∃ C : Clip, C.IsBalanced L ∧ A ∈ C.pos := by
  have hC := isCoherent_addFormula_posPart_of_notMem_negPart hL hA
  rcases hC.exists_exhaustive_extension hL with ⟨T, hE, hpos, _⟩
  exact ⟨⟨T.pos, T.neg, .top, .bot⟩, hE.isBalanced_top_bot hL,
    hpos ((isFilter_posPart hL).self_mem_addFormula hL A)⟩

/-- If $A \notin L^+$, there exists a balanced $L$-clip $C$ with $A \in C^-$. -/
theorem exists_isBalanced_clip_of_notMem_posPart {L : Set SignedFormula} (hL : IsIML L)
    {A : Formula} (hA : A ∉ posPart L) :
    ∃ C : Clip, C.IsBalanced L ∧ A ∈ C.neg := by
  have hC := isCoherent_subFormula_negPart_of_notMem_posPart hL hA
  rcases hC.exists_exhaustive_extension hL with ⟨T, hE, _, hneg⟩
  exact ⟨⟨T.pos, T.neg, .top, .bot⟩, hE.isBalanced_top_bot hL,
    hneg ((isIdeal_negPart hL).self_mem_subFormula hL A)⟩

/-- For any consistent IML $L$, the set of balanced $L$-clips is nonempty. -/
theorem exists_isBalanced_clip_of_isConsistent {L : Set SignedFormula} (hL : IsIML L)
    (hcons : IsConsistent L) : ∃ C : Clip, C.IsBalanced L := by
  have hbot : Formula.bot ∉ posPart L := hL.isConsistent_iff_pos_bot_notMem.mp hcons
  rcases exists_isBalanced_clip_of_notMem_posPart hL hbot with ⟨C, hCB, _⟩
  exact ⟨C, hCB⟩

end Papers.arxiv_2606_07348
