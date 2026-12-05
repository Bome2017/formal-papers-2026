module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoàv Montacute, "Halo Semantics for Modal
   Logic", arXiv:2606.31885, https://arxiv.org/abs/2606.31885, DOI:
   https://doi.org/10.4204/EPTCS.447.35. Original paper copyright (c) 2026 Yoàv Montacute,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.Modal.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Order.Zorn
public import «Papers».arxiv_2606_31885.HilbertSystems

/-!
# Kripke Completeness for S4, K4, wK4, and GL

Finite canonical models and Zorn maximal-consistent-set constructions establishing Kripke
completeness for the four normal modal systems $\mathsf{S4}$, $\mathsf{K4}$, $\mathsf{wK4}$, and
$\mathsf{GL}$ in Yoàv Montacute, *Halo Semantics for Modal Logic* (`arXiv:2606.31885`).

## Main declarations

- `exists_finite_kripke_countermodel_S4`: every formula unprovable in $\mathsf{S4}$ is falsified on
  a finite, nonempty, reflexive, transitive Kripke frame.
- `exists_finite_kripke_countermodel_K4`: every formula unprovable in $\mathsf{K4}$ is falsified on
  a finite, nonempty, transitive Kripke frame.
- `exists_finite_kripke_countermodel_GL`: every formula unprovable in $\mathsf{GL}$ is falsified on
  a finite, nonempty, irreflexive, transitive Kripke frame.
- `exists_kripke_countermodel_wK4`: every formula unprovable in $\mathsf{wK4}$ is falsified on a
  nonempty, weakly transitive Kripke frame.

## Source correspondence

- `main.tex` (Corollary `\ref{cor:stalexandroff}`, McKinsey–Tarski,
  Theorem `\ref{thm:soundd}`, Theorem `\ref{thm:nscompleteness}`, Theorem `\ref{cor:GLcomplete}`):
  Kripke completeness theorems used to construct topological countermodels via Alexandroff
  upper-set topologies and scattered tree $d$-morphisms.
-/

namespace Papers.arxiv_2606_31885

universe u

section FiniteCanonicalModel

variable {K : Type u}

private def closureList : ModalFormula K → List (ModalFormula K)
  | .var k => [.var k]
  | .top => [.top]
  | .bot => [.bot]
  | .and φ ψ => (.and φ ψ) :: (closureList φ ++ closureList ψ)
  | .or φ ψ => (.or φ ψ) :: (closureList φ ++ closureList ψ)
  | .neg φ => (.neg φ) :: closureList φ
  | .box φ => (.box φ) :: closureList φ
  | .dia φ => (.dia φ) :: (ModalFormula.neg φ).box :: (ModalFormula.neg φ) :: closureList φ

private lemma self_mem_closureList (φ : ModalFormula K) : φ ∈ closureList φ := by
  cases φ <;> simp [closureList]

private lemma closureList_subset_of_mem {φ χ : ModalFormula K}
    (h : χ ∈ closureList φ) : closureList χ ⊆ closureList φ := by
  induction φ with
  | var _ | top | bot =>
    simp only [closureList, List.mem_singleton] at h
    exact h ▸ .refl _
  | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .refl _
    · exact (List.mem_append.mp hmem).elim
        (fun h₁ _ hθ ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h₁ hθ)))
        (fun h₂ _ hθ ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h₂ hθ)))
  | neg ψ ih | box ψ ih =>
    exact (List.mem_cons.mp h).elim (fun e ↦ e ▸ .refl _)
      fun hψ _ hθ ↦ List.mem_cons_of_mem _ (ih hψ hθ)
  | dia ψ ih =>
    simp only [closureList, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | hψ
    · exact .refl _
    · intro θ hθ
      simp only [closureList, List.mem_cons] at hθ ⊢
      rcases hθ with rfl | rfl | hψ'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hψ'))
    · intro θ hθ
      simp only [closureList, List.mem_cons] at hθ ⊢
      rcases hθ with rfl | hψ'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hψ'))
    · intro θ hθ
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (ih hψ hθ)))

private lemma isSubformulaClosed_closureList (φ : ModalFormula K) :
    ModalFormula.IsSubformulaClosed {ψ : ModalFormula K | ψ ∈ closureList φ} := by
  refine ⟨fun ψ₁ ψ₂ h ↦ ⟨closureList_subset_of_mem h ?_, closureList_subset_of_mem h ?_⟩,
    fun ψ₁ ψ₂ h ↦ ⟨closureList_subset_of_mem h ?_, closureList_subset_of_mem h ?_⟩,
    fun ψ h ↦ closureList_subset_of_mem h ?_,
    fun ψ h ↦ closureList_subset_of_mem h ?_,
    fun ψ h ↦ closureList_subset_of_mem h ?_⟩
  all_goals simp [closureList, self_mem_closureList]

private lemma neg_box_mem_closureList_of_dia {φ ψ : ModalFormula K}
    (h : ψ.dia ∈ closureList φ) : ψ.neg.box ∈ closureList φ := by
  have hsub := closureList_subset_of_mem h
  refine hsub ?_
  simp [closureList]

private lemma not_boolVal_conjList {v : ModalFormula K → Bool} (hv : IsBoolValuation v)
    (l : List (ModalFormula K)) :
    v (ModalFormula.conjList l).neg = true ↔ ¬ ∀ φ ∈ l, v φ = true := by
  rw [hv.2.2.2.2]
  cases h : v (ModalFormula.conjList l)
  · simp [← boolVal_conjList hv, h]
  · simp [← boolVal_conjList hv, h]

private def signedList [DecidableEq (ModalFormula K)]
    (L : List (ModalFormula K)) (w : Finset (ModalFormula K)) : List (ModalFormula K) :=
  L.map fun γ ↦ if γ ∈ w then γ else γ.neg

private def IsAtom [DecidableEq (ModalFormula K)]
    (S : ModalSystem) (subf : Finset (ModalFormula K)) (w : Finset (ModalFormula K)) : Prop :=
  w ⊆ subf ∧ ¬ ModalProvable S (ModalFormula.conjList (signedList subf.toList w)).neg

private lemma lindenbaum_list [DecidableEq (ModalFormula K)] (S : ModalSystem)
    (L Γ : List (ModalFormula K))
    (hcons : ¬ ModalProvable S (ModalFormula.conjList Γ).neg) :
    ∃ w : Finset (ModalFormula K),
      w ⊆ L.toFinset ∧ ¬ ModalProvable S (ModalFormula.conjList (Γ ++ signedList L w)).neg := by
  induction L generalizing Γ with
  | nil =>
    exact ⟨∅, Finset.empty_subset _, by simpa [signedList] using hcons⟩
  | cons γ L' ih =>
    by_cases h1 : ModalProvable S (ModalFormula.conjList (γ :: Γ)).neg
    · have h2 : ¬ ModalProvable S (ModalFormula.conjList (γ.neg :: Γ)).neg := by
        intro h2
        apply hcons
        refine provable_imp2_of_taut (fun v hv p1 p2 ↦ ?_) h1 h2
        rw [hv.2.2.2.2] at p1 p2 ⊢
        simp only [ModalFormula.conjList_cons, hv.2.2.1, hv.2.2.2.2] at p1 p2
        cases hγ : v γ <;> cases hΓ : v (ModalFormula.conjList Γ) <;> simp_all
      obtain ⟨w', hw', hcons'⟩ := ih (γ.neg :: Γ) h2
      refine ⟨w'.erase γ, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨_, hx'⟩
        exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hw' hx')))
      · intro hbot
        apply hcons'
        refine provable_imp_of_taut (fun v hv hb ↦ ?_) hbot
        rw [not_boolVal_conjList hv] at hb ⊢
        intro htrue
        apply hb
        intro α hα
        simp only [signedList, List.map_cons] at hα
        rw [List.mem_append, List.mem_cons] at hα
        rcases hα with hΓ | hγeq | hrest
        · exact htrue α (List.mem_append_left _ (List.mem_cons_of_mem _ hΓ))
        · subst α
          simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          exact htrue γ.neg (List.mem_append_left _ (List.mem_cons_self ..))
        · rcases List.mem_map.mp hrest with ⟨x, hx, rfl⟩
          by_cases hxq : x = γ
          · subst x
            simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            exact htrue γ.neg (List.mem_append_left _ (List.mem_cons_self ..))
          · have hiff : (x ∈ w'.erase γ) ↔ x ∈ w' := by
              rw [Finset.mem_erase]
              exact and_iff_right hxq
            simp only [hiff]
            exact htrue _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    · obtain ⟨w', hw', hcons'⟩ := ih (γ :: Γ) h1
      refine ⟨insert γ w', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxeq | hx'
        · subst x; exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hw' hx')))
      · intro hbot
        apply hcons'
        refine provable_imp_of_taut (fun v hv hb ↦ ?_) hbot
        rw [not_boolVal_conjList hv] at hb ⊢
        intro htrue
        apply hb
        intro α hα
        simp only [signedList, List.map_cons] at hα
        rw [List.mem_append, List.mem_cons] at hα
        rcases hα with hΓ | hγeq | hrest
        · exact htrue α (List.mem_append_left _ (List.mem_cons_of_mem _ hΓ))
        · subst α
          simp only [Finset.mem_insert, true_or, ↓reduceIte]
          exact htrue γ (List.mem_append_left _ (List.mem_cons_self ..))
        · rcases List.mem_map.mp hrest with ⟨x, hx, rfl⟩
          by_cases hxq : x = γ
          · subst x
            simp only [Finset.mem_insert, true_or, ↓reduceIte]
            exact htrue γ (List.mem_append_left _ (List.mem_cons_self ..))
          · have hiff : (x ∈ insert γ w') ↔ x ∈ w' := by
              rw [Finset.mem_insert]
              exact or_iff_right hxq
            simp only [hiff]
            exact htrue _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

private def atomBoolVal [DecidableEq (ModalFormula K)] (w : Finset (ModalFormula K)) :
    ModalFormula K → Bool
  | .var k => decide (.var k ∈ w)
  | .top => true
  | .bot => false
  | .and φ ψ => atomBoolVal w φ && atomBoolVal w ψ
  | .or φ ψ => atomBoolVal w φ || atomBoolVal w ψ
  | .neg φ => !(atomBoolVal w φ)
  | .box φ => decide (φ.box ∈ w)
  | .dia φ => decide (φ.dia ∈ w)

private lemma inconsistent_of_subf [DecidableEq (ModalFormula K)]
    {S : ModalSystem} {subf : Finset (ModalFormula K)}
    {w : Finset (ModalFormula K)} (hw : IsAtom S subf w)
    {L : List (ModalFormula K)}
    (hL : ∀ γ ∈ L, ∃ θ ∈ subf, (θ ∈ w ∧ γ = θ) ∨ (θ ∉ w ∧ γ = θ.neg))
    (htaut : IsPropTautology (ModalFormula.conjList L).neg) : False := by
  apply hw.2
  refine provable_imp_of_taut (fun v hv hp ↦ ?_) (ModalProvable.taut htaut)
  rw [not_boolVal_conjList hv] at hp ⊢
  intro hall
  apply hp
  intro γ hγ
  rcases hL γ hγ with ⟨θ, hθ, hcase⟩
  have hm := hall _ (List.mem_map.mpr ⟨θ, Finset.mem_toList.mpr hθ, rfl⟩)
  rcases hcase with ⟨hθw, hgeq⟩ | ⟨hθw, hgeq⟩
  · subst γ; simpa [hθw] using hm
  · subst γ; simpa [hθw, hv.2.2.2.2] using hm

private lemma atomBoolVal_eq_decide [DecidableEq (ModalFormula K)]
    {S : ModalSystem} {subf : Finset (ModalFormula K)}
    (hclosed : ModalFormula.IsSubformulaClosed {ψ : ModalFormula K | ψ ∈ subf})
    {w : Finset (ModalFormula K)} (hw : IsAtom S subf w)
    {γ : ModalFormula K} (hγ : γ ∈ subf) :
    atomBoolVal w γ = decide (γ ∈ w) := by
  induction γ with
  | var _ | box _ | dia _ => rfl
  | top =>
    simp only [atomBoolVal]
    by_cases hmem : (.top : ModalFormula K) ∈ w
    · simp [hmem]
    · exfalso
      exact inconsistent_of_subf hw (L := [(.top : ModalFormula K).neg])
        (fun x hx ↦ ⟨.top, hγ, Or.inr ⟨hmem, List.mem_singleton.mp hx⟩⟩)
        (fun v hv ↦ by
          simp [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
            hv.2.2.2.2])
  | bot =>
    simp only [atomBoolVal]
    by_cases hmem : (.bot : ModalFormula K) ∈ w
    · exfalso
      exact inconsistent_of_subf hw (L := [.bot])
        (fun x hx ↦ ⟨.bot, hγ, Or.inl ⟨hmem, List.mem_singleton.mp hx⟩⟩)
        (fun v hv ↦ by
          simp [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.2.1,
            hv.2.2.2.2])
    · simp [hmem]
  | and α β ihα ihβ =>
    have hα : α ∈ subf := hclosed.and_left hγ
    have hβ : β ∈ subf := hclosed.and_right hγ
    simp only [atomBoolVal, ihα hα, ihβ hβ]
    by_cases hαw : α ∈ w <;> by_cases hβw : β ∈ w <;> by_cases hγw : α.and β ∈ w <;>
      simp only [hαw, hβw, hγw, decide_true, decide_false, Bool.and_true, Bool.and_false,
        reduceCtorEq]
    · exfalso; refine inconsistent_of_subf hw (L := [α, β, (α.and β).neg]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 | h3 <;> subst x
        exacts [⟨α, hα, Or.inl ⟨hαw, rfl⟩⟩, ⟨β, hβ, Or.inl ⟨hβw, rfl⟩⟩,
          ⟨α.and β, hγ, Or.inr ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [β.neg, α.and β]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨β, hβ, Or.inr ⟨hβw, rfl⟩⟩, ⟨α.and β, hγ, Or.inl ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [α.neg, α.and β]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨α, hα, Or.inr ⟨hαw, rfl⟩⟩, ⟨α.and β, hγ, Or.inl ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [α.neg, α.and β]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨α, hα, Or.inr ⟨hαw, rfl⟩⟩, ⟨α.and β, hγ, Or.inl ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
  | or α β ihα ihβ =>
    have hα : α ∈ subf := hclosed.or_left hγ
    have hβ : β ∈ subf := hclosed.or_right hγ
    simp only [atomBoolVal, ihα hα, ihβ hβ]
    by_cases hαw : α ∈ w <;> by_cases hβw : β ∈ w <;> by_cases hγw : α.or β ∈ w <;>
      simp only [hαw, hβw, hγw, decide_true, decide_false, Bool.or_true, Bool.or_false,
        reduceCtorEq]
    · exfalso; refine inconsistent_of_subf hw (L := [α, (α.or β).neg]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨α, hα, Or.inl ⟨hαw, rfl⟩⟩, ⟨α.or β, hγ, Or.inr ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.1, hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [α, (α.or β).neg]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨α, hα, Or.inl ⟨hαw, rfl⟩⟩, ⟨α.or β, hγ, Or.inr ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.1, hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [β, (α.or β).neg]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨β, hβ, Or.inl ⟨hβw, rfl⟩⟩, ⟨α.or β, hγ, Or.inr ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.1, hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [α.neg, β.neg, α.or β]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 | h3 <;> subst x
        exacts [⟨α, hα, Or.inr ⟨hαw, rfl⟩⟩, ⟨β, hβ, Or.inr ⟨hβw, rfl⟩⟩,
          ⟨α.or β, hγ, Or.inl ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.1, hv.2.2.2.2]
        cases h1 : v α <;> cases h2 : v β <;> simp
  | neg α ihα =>
    have hα : α ∈ subf := hclosed.of_neg hγ
    simp only [atomBoolVal, ihα hα]
    by_cases hαw : α ∈ w <;> by_cases hγw : α.neg ∈ w <;>
      simp only [hαw, hγw, decide_true, decide_false, Bool.not_true, Bool.not_false,
        reduceCtorEq]
    · exfalso; refine inconsistent_of_subf hw (L := [α, α.neg]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨α, hα, Or.inl ⟨hαw, rfl⟩⟩, ⟨α.neg, hγ, Or.inl ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.2]
        cases h1 : v α <;> simp
    · exfalso; refine inconsistent_of_subf hw (L := [α.neg, α.neg.neg]) ?_ ?_
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h1 | h2 <;> subst x
        exacts [⟨α, hα, Or.inr ⟨hαw, rfl⟩⟩, ⟨α.neg, hγ, Or.inr ⟨hγw, rfl⟩⟩]
      · intro v hv
        simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
          hv.2.2.2.2]
        cases h1 : v α <;> simp

private lemma mem_of_provable_conjList_imp [DecidableEq (ModalFormula K)]
    {S : ModalSystem} {subf : Finset (ModalFormula K)}
    (hclosed : ModalFormula.IsSubformulaClosed {ψ : ModalFormula K | ψ ∈ subf})
    {w : Finset (ModalFormula K)} (hw : IsAtom S subf w)
    {Γ : List (ModalFormula K)} (hΓsubf : ∀ γ ∈ Γ, γ ∈ subf) (hΓw : ∀ γ ∈ Γ, γ ∈ w)
    {χ : ModalFormula K} (hχsubf : χ ∈ subf)
    (hprov : ModalProvable S ((ModalFormula.conjList Γ).imp χ)) :
    χ ∈ w := by
  by_contra hχnot
  apply hw.2
  refine provable_imp_of_taut (fun v hv hp ↦ ?_) hprov
  rw [boolVal_imp hv] at hp
  rw [not_boolVal_conjList hv]
  intro hall
  have hagree : ∀ θ ∈ subf, v θ = atomBoolVal w θ := by
    intro θ hθ
    rw [atomBoolVal_eq_decide hclosed hw hθ]
    have hm := hall _ (List.mem_map.mpr ⟨θ, Finset.mem_toList.mpr hθ, rfl⟩)
    split_ifs at hm with hθw <;> simp_all [hv.2.2.2.2]
  have hΓv : v (ModalFormula.conjList Γ) = true := by
    rw [boolVal_conjList hv]
    intro γ hγ
    rw [hagree γ (hΓsubf γ hγ), atomBoolVal_eq_decide hclosed hw (hΓsubf γ hγ),
      decide_eq_true (hΓw γ hγ)]
  have hχv : v χ = false := by
    rw [hagree χ hχsubf, atomBoolVal_eq_decide hclosed hw hχsubf, decide_eq_false hχnot]
  simp [hΓv, hχv] at hp

private lemma dia_mem_iff_not_neg_box_mem [DecidableEq (ModalFormula K)]
    {S : ModalSystem} {φ₀ : ModalFormula K}
    {w : Finset (ModalFormula K)} (hw : IsAtom S (closureList φ₀).toFinset w)
    {ψ : ModalFormula K} (hψ : ψ.dia ∈ (closureList φ₀).toFinset) :
    ψ.dia ∈ w ↔ ψ.neg.box ∉ w := by
  have hclosed : ModalFormula.IsSubformulaClosed
      {θ : ModalFormula K | θ ∈ (closureList φ₀).toFinset} := by
    simpa only [List.mem_toFinset] using isSubformulaClosed_closureList φ₀
  have hnb : ψ.neg.box ∈ (closureList φ₀).toFinset :=
    List.mem_toFinset.mpr (neg_box_mem_closureList_of_dia (List.mem_toFinset.mp hψ))
  have hn : ψ.neg ∈ (closureList φ₀).toFinset := hclosed.of_box hnb
  have hdual := provable_dia_iff_neg_box_neg (S := S) ψ
  constructor
  · intro hdia hbox
    apply hw.2
    refine provable_imp_of_taut (fun v hv hd ↦ ?_) hdual
    rw [boolVal_biimp hv, hv.2.2.2.2] at hd
    rw [not_boolVal_conjList hv]
    intro hall
    have h1 := hall _ (List.mem_map.mpr ⟨ψ.dia, Finset.mem_toList.mpr hψ, rfl⟩)
    have h2 := hall _ (List.mem_map.mpr ⟨ψ.neg.box, Finset.mem_toList.mpr hnb, rfl⟩)
    simp only [hdia, hbox, ↓reduceIte] at h1 h2
    simp [h1, h2] at hd
  · intro hnotbox
    by_contra hnotdia
    apply hw.2
    refine provable_imp_of_taut (fun v hv hd ↦ ?_) hdual
    rw [boolVal_biimp hv, hv.2.2.2.2] at hd
    rw [not_boolVal_conjList hv]
    intro hall
    have h1 := hall _ (List.mem_map.mpr ⟨ψ.dia, Finset.mem_toList.mpr hψ, rfl⟩)
    have h2 := hall _ (List.mem_map.mpr ⟨ψ.neg.box, Finset.mem_toList.mpr hnb, rfl⟩)
    simp only [hnotdia, hnotbox, ↓reduceIte, hv.2.2.2.2] at h1 h2
    cases h3 : v ψ.dia <;> cases h4 : v ψ.neg.box <;> simp_all

private lemma exists_atom_of_not_provable [DecidableEq (ModalFormula K)]
    (S : ModalSystem) (φ₀ : ModalFormula K) (hnot : ¬ ModalProvable S φ₀) :
    ∃ w : Finset (ModalFormula K), IsAtom S (closureList φ₀).toFinset w ∧ φ₀ ∉ w := by
  let subf := (closureList φ₀).toFinset
  have hcons : ¬ ModalProvable S (ModalFormula.conjList [φ₀.neg]).neg := by
    intro h
    apply hnot
    refine provable_imp_of_taut (fun v hv hp ↦ ?_) h
    rw [hv.2.2.2.2, ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
      hv.2.2.2.2] at hp
    cases h1 : v φ₀ <;> simp_all
  obtain ⟨w, hwsub, hcons'⟩ := lindenbaum_list S subf.toList [φ₀.neg] hcons
  have hwsubf : w ⊆ subf := fun x hx ↦ Finset.mem_toList.mp (List.mem_toFinset.mp (hwsub hx))
  refine ⟨w, ⟨hwsubf, fun hbot ↦ hcons' ?_⟩, fun hφw ↦ hcons' ?_⟩
  · refine provable_imp_of_taut (fun v hv hb ↦ ?_) hbot
    rw [not_boolVal_conjList hv] at hb ⊢
    exact fun hall ↦ hb fun x hx ↦ hall x (List.mem_append_right _ hx)
  · refine ModalProvable.taut fun v hv ↦ ?_
    rw [not_boolVal_conjList hv]
    intro hall
    have h1 := hall φ₀.neg (List.mem_append_left _ (List.mem_singleton.mpr rfl))
    have h2 := hall (if φ₀ ∈ w then φ₀ else φ₀.neg)
      (List.mem_append_right _ (List.mem_map.mpr
        ⟨φ₀, Finset.mem_toList.mpr (List.mem_toFinset.mpr (self_mem_closureList φ₀)), rfl⟩))
    simp only [hφw, ↓reduceIte, hv.2.2.2.2] at h1 h2
    simp [h2] at h1

private lemma provable_box_list_imp_of_four {S : ModalSystem}
    (h4 : ∀ θ : ModalFormula K, ModalProvable S (θ.box.imp θ.box.box))
    (B : List (ModalFormula K)) :
    ModalProvable S ((ModalFormula.conjList (B.map ModalFormula.box)).imp
      (ModalFormula.conjList (B.flatMap fun θ ↦ [θ, θ.box])).box) := by
  have h1 : ModalProvable S ((ModalFormula.conjList (B.map ModalFormula.box)).imp
      (ModalFormula.conjList ((B.flatMap fun θ ↦ [θ, θ.box]).map ModalFormula.box))) := by
    induction B with
    | nil =>
      refine ModalProvable.taut fun v hv ↦ ?_
      rw [boolVal_imp hv]; simp [hv.1]
    | cons θ tl ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        ModalFormula.conjList_cons]
      have hθ4 := h4 θ
      refine provable_imp2_of_taut (fun v hv h4θ htl ↦ ?_) hθ4 ih
      rw [boolVal_imp hv] at h4θ htl ⊢
      simp only [hv.2.2.1]
      cases h1 : v θ.box <;> cases h2 : v θ.box.box <;>
        cases h3 : v (ModalFormula.conjList (tl.map ModalFormula.box)) <;>
        cases h4' : v (ModalFormula.conjList
          ((tl.flatMap fun θ ↦ [θ, θ.box]).map ModalFormula.box)) <;> simp_all
  exact provable_imp_trans h1 (provable_box_conjList _)

private lemma exists_box_witness_K4 [DecidableEq (ModalFormula K)]
    {S : ModalSystem} (hS : S = .S4 ∨ S = .K4) (φ₀ : ModalFormula K)
    {w : Finset (ModalFormula K)} (hw : IsAtom S (closureList φ₀).toFinset w)
    {ψ : ModalFormula K} (hψbox : ψ.box ∈ (closureList φ₀).toFinset)
    (hnotbox : ψ.box ∉ w) :
    ∃ v : Finset (ModalFormula K), IsAtom S (closureList φ₀).toFinset v ∧
      ψ ∉ v ∧ ∀ θ : ModalFormula K, θ.box ∈ (closureList φ₀).toFinset →
        θ.box ∈ w → θ ∈ v ∧ θ.box ∈ v := by
  let subf := (closureList φ₀).toFinset
  have hclosed : ModalFormula.IsSubformulaClosed {θ : ModalFormula K | θ ∈ subf} := by
    simpa only [subf, List.mem_toFinset] using isSubformulaClosed_closureList φ₀
  let B := subf.toList.filter fun θ ↦ decide (θ.box ∈ subf ∧ θ.box ∈ w)
  let Γ := ψ.neg :: (B.flatMap fun θ ↦ [θ, θ.box])
  have hcons : ¬ ModalProvable S (ModalFormula.conjList Γ).neg := by
    intro hbot
    have hinner : ModalProvable S
        ((ModalFormula.conjList (B.flatMap fun θ ↦ [θ, θ.box])).imp ψ) := by
      refine provable_imp_of_taut (fun v hv hb ↦ ?_) hbot
      rw [hv.2.2.2.2, ModalFormula.conjList_cons, hv.2.2.1, hv.2.2.2.2] at hb
      rw [boolVal_imp hv]
      cases h1 : v ψ <;> cases h2 : v (ModalFormula.conjList (B.flatMap _)) <;> simp_all
    have hbox₁ : ModalProvable S
        ((ModalFormula.conjList (B.flatMap fun θ ↦ [θ, θ.box])).box.imp ψ.box) :=
      provable_box_mono hinner
    have hbox₂ := provable_box_list_imp_of_four (fun θ ↦ ModalProvable.axiomFour hS θ) B
    have himp := provable_imp_trans hbox₂ hbox₁
    apply hnotbox
    refine mem_of_provable_conjList_imp hclosed hw (Γ := B.map ModalFormula.box) ?_ ?_ hψbox himp
    · intro γ hγ
      rcases List.mem_map.mp hγ with ⟨θ, hθB, rfl⟩
      exact (of_decide_eq_true (List.mem_filter.mp hθB).2).1
    · intro γ hγ
      rcases List.mem_map.mp hγ with ⟨θ, hθB, rfl⟩
      exact (of_decide_eq_true (List.mem_filter.mp hθB).2).2
  obtain ⟨v, hvsub, hcons'⟩ := lindenbaum_list S subf.toList Γ hcons
  have hvsubf : v ⊆ subf := fun x hx ↦ Finset.mem_toList.mp (List.mem_toFinset.mp (hvsub hx))
  have hvat : IsAtom S subf v := ⟨hvsubf, fun hbot ↦ hcons' (by
    refine provable_imp_of_taut (fun u hu hb ↦ ?_) hbot
    rw [not_boolVal_conjList hu] at hb ⊢
    exact fun hall ↦ hb fun x hx ↦ hall x (List.mem_append_right _ hx))⟩
  have hψsubf : ψ ∈ subf := hclosed.of_box hψbox
  refine ⟨v, hvat, ?_, ?_⟩
  · intro hψv
    apply hcons'
    refine ModalProvable.taut fun u hu ↦ ?_
    rw [not_boolVal_conjList hu]
    intro hall
    have h1 := hall ψ.neg (List.mem_append_left _ (List.mem_cons_self ..))
    have h2 := hall (if ψ ∈ v then ψ else ψ.neg)
      (List.mem_append_right _ (List.mem_map.mpr ⟨ψ, Finset.mem_toList.mpr hψsubf, rfl⟩))
    simp only [hψv, ↓reduceIte, hu.2.2.2.2] at h1 h2
    simp [h2] at h1
  · intro θ hθbox hθw
    have hθsubf : θ ∈ subf := hclosed.of_box hθbox
    have hθB : θ ∈ B := List.mem_filter.mpr
      ⟨Finset.mem_toList.mpr hθsubf, decide_eq_true ⟨hθbox, hθw⟩⟩
    refine ⟨?_, ?_⟩
    · by_contra hθnot
      apply hcons'
      refine ModalProvable.taut fun u hu ↦ ?_
      rw [not_boolVal_conjList hu]; intro hall
      have h1 := hall θ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨θ, hθB, by simp⟩)))
      have h2 := hall (if θ ∈ v then θ else θ.neg)
        (List.mem_append_right _ (List.mem_map.mpr ⟨θ, Finset.mem_toList.mpr hθsubf, rfl⟩))
      simp only [hθnot, ↓reduceIte, hu.2.2.2.2] at h1 h2
      simp [h1] at h2
    · by_contra hθbnot
      apply hcons'
      refine ModalProvable.taut fun u hu ↦ ?_
      rw [not_boolVal_conjList hu]; intro hall
      have h1 := hall θ.box (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨θ, hθB, by simp⟩)))
      have h2 := hall (if θ.box ∈ v then θ.box else θ.box.neg)
        (List.mem_append_right _ (List.mem_map.mpr ⟨θ.box, Finset.mem_toList.mpr hθbox, rfl⟩))
      simp only [hθbnot, ↓reduceIte, hu.2.2.2.2] at h1 h2
      simp [h1] at h2

private lemma exists_box_witness_GL [DecidableEq (ModalFormula K)]
    (φ₀ : ModalFormula K)
    {w : Finset (ModalFormula K)} (hw : IsAtom .GL (closureList φ₀).toFinset w)
    {ψ : ModalFormula K} (hψbox : ψ.box ∈ (closureList φ₀).toFinset)
    (hnotbox : ψ.box ∉ w) :
    ∃ v : Finset (ModalFormula K), IsAtom .GL (closureList φ₀).toFinset v ∧
      ψ ∉ v ∧ ψ.box ∈ v ∧ ∀ θ : ModalFormula K, θ.box ∈ (closureList φ₀).toFinset →
        θ.box ∈ w → θ ∈ v ∧ θ.box ∈ v := by
  let subf := (closureList φ₀).toFinset
  have hclosed : ModalFormula.IsSubformulaClosed {θ : ModalFormula K | θ ∈ subf} := by
    simpa only [subf, List.mem_toFinset] using isSubformulaClosed_closureList φ₀
  let B := subf.toList.filter fun θ ↦ decide (θ.box ∈ subf ∧ θ.box ∈ w)
  let Γ := ψ.neg :: ψ.box :: (B.flatMap fun θ ↦ [θ, θ.box])
  have hcons : ¬ ModalProvable .GL (ModalFormula.conjList Γ).neg := by
    intro hbot
    have hinner : ModalProvable .GL
        ((ModalFormula.conjList (B.flatMap fun θ ↦ [θ, θ.box])).imp (ψ.box.imp ψ)) := by
      refine provable_imp_of_taut (fun v hv hb ↦ ?_) hbot
      rw [hv.2.2.2.2, ModalFormula.conjList_cons, ModalFormula.conjList_cons,
        hv.2.2.1, hv.2.2.1, hv.2.2.2.2] at hb
      rw [boolVal_imp hv, boolVal_imp hv]
      cases h1 : v ψ <;> cases h2 : v ψ.box <;>
        cases h3 : v (ModalFormula.conjList (B.flatMap _)) <;> simp_all
    have hbox₁ : ModalProvable .GL
        ((ModalFormula.conjList (B.flatMap fun θ ↦ [θ, θ.box])).box.imp (ψ.box.imp ψ).box) :=
      provable_box_mono hinner
    have hbox₂ := provable_box_list_imp_of_four modalProvable_GL_axiomFour B
    have hL : ModalProvable .GL ((ψ.box.imp ψ).box.imp ψ.box) := ModalProvable.axiomL rfl ψ
    have himp := provable_imp_trans (provable_imp_trans hbox₂ hbox₁) hL
    apply hnotbox
    refine mem_of_provable_conjList_imp hclosed hw (Γ := B.map ModalFormula.box) ?_ ?_ hψbox himp
    · intro γ hγ
      rcases List.mem_map.mp hγ with ⟨θ, hθB, rfl⟩
      exact (of_decide_eq_true (List.mem_filter.mp hθB).2).1
    · intro γ hγ
      rcases List.mem_map.mp hγ with ⟨θ, hθB, rfl⟩
      exact (of_decide_eq_true (List.mem_filter.mp hθB).2).2
  obtain ⟨v, hvsub, hcons'⟩ := lindenbaum_list .GL subf.toList Γ hcons
  have hvsubf : v ⊆ subf := fun x hx ↦ Finset.mem_toList.mp (List.mem_toFinset.mp (hvsub hx))
  have hvat : IsAtom .GL subf v := ⟨hvsubf, fun hbot ↦ hcons' (by
    refine provable_imp_of_taut (fun u hu hb ↦ ?_) hbot
    rw [not_boolVal_conjList hu] at hb ⊢
    exact fun hall ↦ hb fun x hx ↦ hall x (List.mem_append_right _ hx))⟩
  have hψsubf : ψ ∈ subf := hclosed.of_box hψbox
  refine ⟨v, hvat, ?_, ?_, ?_⟩
  · intro hψv
    apply hcons'
    refine ModalProvable.taut fun u hu ↦ ?_
    rw [not_boolVal_conjList hu]; intro hall
    have h1 := hall ψ.neg (List.mem_append_left _ (List.mem_cons_self ..))
    have h2 := hall (if ψ ∈ v then ψ else ψ.neg)
      (List.mem_append_right _ (List.mem_map.mpr ⟨ψ, Finset.mem_toList.mpr hψsubf, rfl⟩))
    simp only [hψv, ↓reduceIte, hu.2.2.2.2] at h1 h2
    simp [h2] at h1
  · by_contra hψbnot
    apply hcons'
    refine ModalProvable.taut fun u hu ↦ ?_
    rw [not_boolVal_conjList hu]; intro hall
    have h1 := hall ψ.box (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h2 := hall (if ψ.box ∈ v then ψ.box else ψ.box.neg)
      (List.mem_append_right _ (List.mem_map.mpr ⟨ψ.box, Finset.mem_toList.mpr hψbox, rfl⟩))
    simp only [hψbnot, ↓reduceIte, hu.2.2.2.2] at h1 h2
    simp [h1] at h2
  · intro θ hθbox hθw
    have hθsubf : θ ∈ subf := hclosed.of_box hθbox
    have hθB : θ ∈ B := List.mem_filter.mpr
      ⟨Finset.mem_toList.mpr hθsubf, decide_eq_true ⟨hθbox, hθw⟩⟩
    refine ⟨?_, ?_⟩
    · by_contra hθnot
      apply hcons'
      refine ModalProvable.taut fun u hu ↦ ?_
      rw [not_boolVal_conjList hu]; intro hall
      have h1 := hall θ (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨θ, hθB, by simp⟩))))
      have h2 := hall (if θ ∈ v then θ else θ.neg)
        (List.mem_append_right _ (List.mem_map.mpr ⟨θ, Finset.mem_toList.mpr hθsubf, rfl⟩))
      simp only [hθnot, ↓reduceIte, hu.2.2.2.2] at h1 h2
      simp [h1] at h2
    · by_contra hθbnot
      apply hcons'
      refine ModalProvable.taut fun u hu ↦ ?_
      rw [not_boolVal_conjList hu]; intro hall
      have h1 := hall θ.box (List.mem_append_left _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨θ, hθB, by simp⟩))))
      have h2 := hall (if θ.box ∈ v then θ.box else θ.box.neg)
        (List.mem_append_right _ (List.mem_map.mpr ⟨θ.box, Finset.mem_toList.mpr hθbox, rfl⟩))
      simp only [hθbnot, ↓reduceIte, hu.2.2.2.2] at h1 h2
      simp [h1] at h2

private lemma truth_lemma_atom [DecidableEq (ModalFormula K)]
    {S : ModalSystem} (φ₀ : ModalFormula K)
    {W : Type*} (R : SetRel W W) (atomOf : W → Finset (ModalFormula K))
    (hatom : ∀ w : W, IsAtom S (closureList φ₀).toFinset (atomOf w))
    (hbox_forth : ∀ (w v : W) (ψ : ModalFormula K),
      ψ.box ∈ (closureList φ₀).toFinset → ψ.box ∈ atomOf w → (w, v) ∈ R → ψ ∈ atomOf v)
    (hbox_back : ∀ (w : W) (ψ : ModalFormula K),
      ψ.box ∈ (closureList φ₀).toFinset → ψ.box ∉ atomOf w →
      ∃ v : W, (w, v) ∈ R ∧ ψ ∉ atomOf v)
    {ψ : ModalFormula K} (hψ : ψ ∈ (closureList φ₀).toFinset) (w : W) :
    ψ.Satisfies R (fun k ↦ {w' | .var k ∈ atomOf w'}) w ↔ ψ ∈ atomOf w := by
  have hclosed : ModalFormula.IsSubformulaClosed
      {θ : ModalFormula K | θ ∈ (closureList φ₀).toFinset} := by
    simpa only [List.mem_toFinset] using isSubformulaClosed_closureList φ₀
  induction ψ generalizing w with
  | var k => rfl
  | top =>
    simp only [ModalFormula.satisfies_top, true_iff]
    have h1 := atomBoolVal_eq_decide hclosed (hatom w) hψ
    simp only [atomBoolVal] at h1
    exact of_decide_eq_true h1.symm
  | bot =>
    simp only [ModalFormula.satisfies_bot, false_iff]
    have h1 := atomBoolVal_eq_decide hclosed (hatom w) hψ
    simp only [atomBoolVal] at h1
    exact of_decide_eq_false h1.symm
  | and α β ihα ihβ =>
    simp only [ModalFormula.satisfies_and, ihα (hclosed.and_left hψ) w,
      ihβ (hclosed.and_right hψ) w]
    have h1 := atomBoolVal_eq_decide hclosed (hatom w) hψ
    rw [atomBoolVal, atomBoolVal_eq_decide hclosed (hatom w) (hclosed.and_left hψ),
      atomBoolVal_eq_decide hclosed (hatom w) (hclosed.and_right hψ)] at h1
    by_cases hαw : α ∈ atomOf w <;> by_cases hβw : β ∈ atomOf w <;>
      by_cases hγw : α.and β ∈ atomOf w <;> simp_all
  | or α β ihα ihβ =>
    simp only [ModalFormula.satisfies_or, ihα (hclosed.or_left hψ) w,
      ihβ (hclosed.or_right hψ) w]
    have h1 := atomBoolVal_eq_decide hclosed (hatom w) hψ
    rw [atomBoolVal, atomBoolVal_eq_decide hclosed (hatom w) (hclosed.or_left hψ),
      atomBoolVal_eq_decide hclosed (hatom w) (hclosed.or_right hψ)] at h1
    by_cases hαw : α ∈ atomOf w <;> by_cases hβw : β ∈ atomOf w <;>
      by_cases hγw : α.or β ∈ atomOf w <;> simp_all
  | neg α ihα =>
    simp only [ModalFormula.satisfies_neg, ihα (hclosed.of_neg hψ) w]
    have h1 := atomBoolVal_eq_decide hclosed (hatom w) hψ
    rw [atomBoolVal, atomBoolVal_eq_decide hclosed (hatom w) (hclosed.of_neg hψ)] at h1
    by_cases hαw : α ∈ atomOf w <;> by_cases hγw : α.neg ∈ atomOf w <;> simp_all
  | box α ihα =>
    rw [ModalFormula.satisfies_box]
    refine ⟨fun hsat ↦ ?_, fun hbox v hwv ↦
      (ihα (hclosed.of_box hψ) v).mpr (hbox_forth w v α hψ hbox hwv)⟩
    by_contra hnot
    obtain ⟨v, hwv, hαnot⟩ := hbox_back w α hψ hnot
    exact hαnot ((ihα (hclosed.of_box hψ) v).mp (hsat v hwv))
  | dia α ihα =>
    have hnb : α.neg.box ∈ (closureList φ₀).toFinset :=
      List.mem_toFinset.mpr (neg_box_mem_closureList_of_dia (List.mem_toFinset.mp hψ))
    have hn : α.neg ∈ (closureList φ₀).toFinset := hclosed.of_box hnb
    have ha : α ∈ (closureList φ₀).toFinset := hclosed.of_neg hn
    rw [← ModalFormula.satisfies_neg_box_neg, ModalFormula.satisfies_neg,
      ModalFormula.satisfies_box, dia_mem_iff_not_neg_box_mem (hatom w) hψ]
    refine not_congr ⟨fun hsat ↦ ?_, fun hbox v hwv ↦ ?_⟩
    · by_contra hnot
      obtain ⟨v, hwv, hαnot⟩ := hbox_back w α.neg hnb hnot
      apply hαnot
      have h1 := atomBoolVal_eq_decide hclosed (hatom v) hn
      rw [atomBoolVal, atomBoolVal_eq_decide hclosed (hatom v) ha] at h1
      have hsatv := hsat v hwv
      simp only [ModalFormula.satisfies_neg, ihα ha v] at hsatv
      by_cases hnv : α.neg ∈ atomOf v <;> simp_all
    · simp only [ModalFormula.satisfies_neg, ihα ha v]
      have hnv : α.neg ∈ atomOf v := hbox_forth w v α.neg hnb hbox hwv
      have h1 := atomBoolVal_eq_decide hclosed (hatom v) hn
      rw [atomBoolVal, atomBoolVal_eq_decide hclosed (hatom v) ha] at h1
      simp only [hnv, decide_true, Bool.not_eq_true'] at h1
      exact of_decide_eq_false h1

/-- Finite-frame Kripke completeness for $\mathsf{S4}$: every formula unprovable in $\mathsf{S4}$
is falsified on a finite, nonempty, reflexive, transitive Kripke frame. -/
public theorem exists_finite_kripke_countermodel_S4 {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .S4 φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : SetRel W W),
      R.IsRefl ∧ R.IsTrans ∧ ¬ φ.ValidOnFrame R := by
  classical
  let subf := (closureList φ).toFinset
  have hclosed : ModalFormula.IsSubformulaClosed {θ : ModalFormula K | θ ∈ subf} := by
    simpa only [subf, List.mem_toFinset] using isSubformulaClosed_closureList φ
  let W0 := {w : Finset (ModalFormula K) // IsAtom .S4 subf w}
  let _ : Fintype W0 := Fintype.ofInjective
    (fun w : W0 ↦ (⟨w.1, Finset.mem_powerset.mpr w.2.1⟩ : subf.powerset))
    (fun a b h ↦ Subtype.ext (Subtype.mk.inj h))
  obtain ⟨w₀, hw₀, hφnot⟩ := exists_atom_of_not_provable .S4 φ hnot
  let e : W0 ≃ Fin (Fintype.card W0) := Fintype.equivFin W0
  let R : SetRel (Fin (Fintype.card W0)) (Fin (Fintype.card W0)) :=
    {p | ∀ ψ : ModalFormula K, ψ.box ∈ subf → ψ.box ∈ (e.symm p.1).1 →
      ψ ∈ (e.symm p.2).1 ∧ ψ.box ∈ (e.symm p.2).1}
  have hrefl : R.IsRefl := by
    refine ⟨fun x ψ hψsub hψx ↦ ⟨?_, hψx⟩⟩
    refine mem_of_provable_conjList_imp hclosed (e.symm x).2 (Γ := [ψ.box])
      (by simp [hψsub]) (by simp [hψx]) (hclosed.of_box hψsub) ?_
    refine provable_imp_of_taut (fun v hv ht ↦ ?_) (ModalProvable.axiomT rfl ψ)
    rw [boolVal_imp hv] at ht ⊢
    rw [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1]
    cases h1 : v ψ.box <;> cases h2 : v ψ <;> simp_all
  have htrans : R.IsTrans := ⟨fun x y z hxy hyz ψ hψsub hψx ↦ hyz ψ hψsub (hxy ψ hψsub hψx).2⟩
  refine ⟨Fin (Fintype.card W0), inferInstance, ⟨e ⟨w₀, hw₀⟩⟩, R, hrefl, htrans, fun hvalid ↦ ?_⟩
  have htruth := truth_lemma_atom φ R (fun i ↦ (e.symm i).1) (fun i ↦ (e.symm i).2)
    (fun i j ψ hψsub hψi hij ↦ (hij ψ hψsub hψi).1)
    (fun i ψ hψsub hψnot ↦ by
      obtain ⟨v, hv, hψv, hrel⟩ := exists_box_witness_K4 (Or.inl rfl) φ (e.symm i).2 hψsub hψnot
      refine ⟨e ⟨v, hv⟩, fun θ hθsub hθi ↦ ?_, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using hrel θ hθsub hθi
      · simpa only [Equiv.symm_apply_apply] using hψv)
    (List.mem_toFinset.mpr (self_mem_closureList φ)) (e ⟨w₀, hw₀⟩)
  have hsat := hvalid (fun k ↦ {i | .var k ∈ (e.symm i).1}) (e ⟨w₀, hw₀⟩)
  rw [htruth, Equiv.symm_apply_apply] at hsat
  exact hφnot hsat

/-- Finite-frame Kripke completeness for $\mathsf{K4}$: every formula unprovable in $\mathsf{K4}$
is falsified on a finite, nonempty, transitive Kripke frame. -/
public theorem exists_finite_kripke_countermodel_K4 {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .K4 φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : SetRel W W),
      R.IsTrans ∧ ¬ φ.ValidOnFrame R := by
  classical
  let subf := (closureList φ).toFinset
  have hclosed : ModalFormula.IsSubformulaClosed {θ : ModalFormula K | θ ∈ subf} := by
    simpa only [subf, List.mem_toFinset] using isSubformulaClosed_closureList φ
  let W0 := {w : Finset (ModalFormula K) // IsAtom .K4 subf w}
  let _ : Fintype W0 := Fintype.ofInjective
    (fun w : W0 ↦ (⟨w.1, Finset.mem_powerset.mpr w.2.1⟩ : subf.powerset))
    (fun a b h ↦ Subtype.ext (Subtype.mk.inj h))
  obtain ⟨w₀, hw₀, hφnot⟩ := exists_atom_of_not_provable .K4 φ hnot
  let e : W0 ≃ Fin (Fintype.card W0) := Fintype.equivFin W0
  let R : SetRel (Fin (Fintype.card W0)) (Fin (Fintype.card W0)) :=
    {p | ∀ ψ : ModalFormula K, ψ.box ∈ subf → ψ.box ∈ (e.symm p.1).1 →
      ψ ∈ (e.symm p.2).1 ∧ ψ.box ∈ (e.symm p.2).1}
  have htrans : R.IsTrans := ⟨fun x y z hxy hyz ψ hψsub hψx ↦ hyz ψ hψsub (hxy ψ hψsub hψx).2⟩
  refine ⟨Fin (Fintype.card W0), inferInstance, ⟨e ⟨w₀, hw₀⟩⟩, R, htrans, fun hvalid ↦ ?_⟩
  have htruth := truth_lemma_atom φ R (fun i ↦ (e.symm i).1) (fun i ↦ (e.symm i).2)
    (fun i j ψ hψsub hψi hij ↦ (hij ψ hψsub hψi).1)
    (fun i ψ hψsub hψnot ↦ by
      obtain ⟨v, hv, hψv, hrel⟩ := exists_box_witness_K4 (Or.inr rfl) φ (e.symm i).2 hψsub hψnot
      refine ⟨e ⟨v, hv⟩, fun θ hθsub hθi ↦ ?_, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using hrel θ hθsub hθi
      · simpa only [Equiv.symm_apply_apply] using hψv)
    (List.mem_toFinset.mpr (self_mem_closureList φ)) (e ⟨w₀, hw₀⟩)
  have hsat := hvalid (fun k ↦ {i | .var k ∈ (e.symm i).1}) (e ⟨w₀, hw₀⟩)
  rw [htruth, Equiv.symm_apply_apply] at hsat
  exact hφnot hsat

/-- Finite-frame Kripke completeness for $\mathsf{GL}$: every formula unprovable in $\mathsf{GL}$
is falsified on a finite, nonempty, irreflexive, transitive Kripke frame. -/
public theorem exists_finite_kripke_countermodel_GL {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .GL φ) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (R : SetRel W W),
      R.IsIrrefl ∧ R.IsTrans ∧ ¬ φ.ValidOnFrame R := by
  classical
  let subf := (closureList φ).toFinset
  have hclosed : ModalFormula.IsSubformulaClosed {θ : ModalFormula K | θ ∈ subf} := by
    simpa only [subf, List.mem_toFinset] using isSubformulaClosed_closureList φ
  let W0 := {w : Finset (ModalFormula K) // IsAtom .GL subf w}
  let _ : Fintype W0 := Fintype.ofInjective
    (fun w : W0 ↦ (⟨w.1, Finset.mem_powerset.mpr w.2.1⟩ : subf.powerset))
    (fun a b h ↦ Subtype.ext (Subtype.mk.inj h))
  obtain ⟨w₀, hw₀, hφnot⟩ := exists_atom_of_not_provable .GL φ hnot
  let e : W0 ≃ Fin (Fintype.card W0) := Fintype.equivFin W0
  let R : SetRel (Fin (Fintype.card W0)) (Fin (Fintype.card W0)) :=
    {p | (∀ ψ : ModalFormula K, ψ.box ∈ subf → ψ.box ∈ (e.symm p.1).1 →
      ψ ∈ (e.symm p.2).1 ∧ ψ.box ∈ (e.symm p.2).1) ∧
      (∃ ψ : ModalFormula K, ψ.box ∈ subf ∧ ψ.box ∉ (e.symm p.1).1 ∧ ψ.box ∈ (e.symm p.2).1)}
  have hirrefl : R.IsIrrefl := ⟨fun x ⟨_, ψ, _, hnotx, hmemx⟩ ↦ hnotx hmemx⟩
  have htrans : R.IsTrans := ⟨fun x y z ⟨hxy1, ψ, hψsub, hψx, hψy⟩ ⟨hyz1, _⟩ ↦
    ⟨fun θ hθsub hθx ↦ hyz1 θ hθsub (hxy1 θ hθsub hθx).2,
      ⟨ψ, hψsub, hψx, (hyz1 ψ hψsub hψy).2⟩⟩⟩
  refine ⟨Fin (Fintype.card W0), inferInstance, ⟨e ⟨w₀, hw₀⟩⟩, R, hirrefl, htrans, fun hvalid ↦ ?_⟩
  have htruth := truth_lemma_atom φ R (fun i ↦ (e.symm i).1) (fun i ↦ (e.symm i).2)
    (fun i j ψ hψsub hψi hij ↦ (hij.1 ψ hψsub hψi).1)
    (fun i ψ hψsub hψnot ↦ by
      obtain ⟨v, hv, hψv, hψbv, hrel⟩ := exists_box_witness_GL φ (e.symm i).2 hψsub hψnot
      refine ⟨e ⟨v, hv⟩, ⟨fun θ hθsub hθi ↦ ?_, ⟨ψ, hψsub, hψnot, ?_⟩⟩, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using hrel θ hθsub hθi
      · simpa only [Equiv.symm_apply_apply] using hψbv
      · simpa only [Equiv.symm_apply_apply] using hψv)
    (List.mem_toFinset.mpr (self_mem_closureList φ)) (e ⟨w₀, hw₀⟩)
  have hsat := hvalid (fun k ↦ {i | .var k ∈ (e.symm i).1}) (e ⟨w₀, hw₀⟩)
  rw [htruth, Equiv.symm_apply_apply] at hsat
  exact hφnot hsat

end FiniteCanonicalModel

section WeaklyTransitiveCompleteness

variable {K : Type u}

private def FiniteConsistent (S : ModalSystem) (Γ : Set (ModalFormula K)) : Prop :=
  ∀ l : List (ModalFormula K), (∀ ψ ∈ l, ψ ∈ Γ) → ¬ ModalProvable S (ModalFormula.conjList l).neg

private def IsMCS (S : ModalSystem) (W : Set (ModalFormula K)) : Prop :=
  FiniteConsistent S W ∧ ∀ φ : ModalFormula K, φ ∈ W ∨ φ.neg ∈ W

private lemma finiteConsistent_insert_of_not_mem_neg {S : ModalSystem}
    {Γ : Set (ModalFormula K)} (hcons : FiniteConsistent S Γ)
    {φ : ModalFormula K} (hnot : ¬ FiniteConsistent S (insert φ Γ)) :
    FiniteConsistent S (insert φ.neg Γ) := by
  classical
  intro l₂ hl₂ hprov₂
  rw [FiniteConsistent] at hnot
  push Not at hnot
  rcases hnot with ⟨l₁, hl₁, hprov₁⟩
  let l₁' := l₁.filter fun ψ ↦ decide (ψ ≠ φ)
  let l₂' := l₂.filter fun ψ ↦ decide (ψ ≠ φ.neg)
  apply hcons (l₁' ++ l₂')
  · intro ψ hψ
    rcases List.mem_append.mp hψ with h1 | h2
    · rcases List.mem_filter.mp h1 with ⟨hmem, hne⟩
      rcases hl₁ ψ hmem with rfl | hΓ
      · simp at hne
      · exact hΓ
    · rcases List.mem_filter.mp h2 with ⟨hmem, hne⟩
      rcases hl₂ ψ hmem with rfl | hΓ
      · simp at hne
      · exact hΓ
  · refine provable_imp2_of_taut (fun v hv p1 p2 ↦ ?_) hprov₁ hprov₂
    rw [not_boolVal_conjList hv] at p1 p2 ⊢
    intro hall
    cases hφv : v φ
    · apply p2
      intro ψ hψ
      by_cases hψeq : ψ = φ.neg
      · subst hψeq; simp [hv.2.2.2.2, hφv]
      · exact hall ψ (List.mem_append_right _ (List.mem_filter.mpr ⟨hψ, decide_eq_true hψeq⟩))
    · apply p1
      intro ψ hψ
      by_cases hψeq : ψ = φ
      · subst hψeq; exact hφv
      · exact hall ψ (List.mem_append_left _ (List.mem_filter.mpr ⟨hψ, decide_eq_true hψeq⟩))

private lemma lindenbaum_mcs (S : ModalSystem) {Γ₀ : Set (ModalFormula K)}
    (hcons₀ : FiniteConsistent S Γ₀) :
    ∃ W : Set (ModalFormula K), Γ₀ ⊆ W ∧ IsMCS S W := by
  let C : Set (Set (ModalFormula K)) := {Γ | Γ₀ ⊆ Γ ∧ FiniteConsistent S Γ}
  obtain ⟨W, hW_sub, hW_max⟩ := zorn_subset_nonempty C (fun c hc_sub hc_chain hne ↦ by
    obtain ⟨Γ₁, hΓ₁⟩ := hne
    refine ⟨⋃₀ c, ⟨fun x hx ↦ Set.mem_sUnion.mpr ⟨Γ₁, hΓ₁, (hc_sub hΓ₁).1 hx⟩, ?_⟩,
      fun Γ hΓ ↦ Set.subset_sUnion_of_mem hΓ⟩
    intro l hl hprov
    have hex : ∀ ψ ∈ l, ∃ Γ ∈ c, ψ ∈ Γ := fun ψ hψ ↦ Set.mem_sUnion.mp (hl ψ hψ)
    have hupper : ∀ l' : List (ModalFormula K), (∀ ψ ∈ l', ∃ Γ ∈ c, ψ ∈ Γ) →
        ∃ Γ ∈ c, ∀ ψ ∈ l', ψ ∈ Γ := by
      intro l'
      induction l' with
      | nil => intro _; exact ⟨Γ₁, hΓ₁, by simp⟩
      | cons a tl ih =>
        intro hall
        rcases hall a (List.mem_cons_self ..) with ⟨Γa, hΓa, ha⟩
        rcases ih (fun ψ hψ ↦ hall ψ (List.mem_cons_of_mem _ hψ)) with ⟨Γt, hΓt, htl⟩
        rcases hc_chain.total hΓa hΓt with hsub | hsub
        · exact ⟨Γt, hΓt, fun ψ hψ ↦ (List.mem_cons.mp hψ).elim (fun e ↦ e ▸ hsub ha) (htl ψ)⟩
        · exact ⟨Γa, hΓa, fun ψ hψ ↦ (List.mem_cons.mp hψ).elim (fun e ↦ e ▸ ha)
            (fun h ↦ hsub (htl ψ h))⟩
    rcases hupper l hex with ⟨Γm, hΓm, hlm⟩
    exact (hc_sub hΓm).2 l hlm hprov) Γ₀ ⟨Set.Subset.refl _, hcons₀⟩
  refine ⟨W, hW_sub, hW_max.prop.2, fun φ ↦ ?_⟩
  by_cases h1 : FiniteConsistent S (insert φ W)
  · left
    have heq := hW_max.eq_of_le ⟨Set.Subset.trans hW_sub (Set.subset_insert φ W), h1⟩
      (Set.subset_insert φ W)
    exact heq ▸ Set.mem_insert φ W
  · right
    have h2 := finiteConsistent_insert_of_not_mem_neg hW_max.prop.2 h1
    have heq := hW_max.eq_of_le ⟨Set.Subset.trans hW_sub (Set.subset_insert φ.neg W), h2⟩
      (Set.subset_insert φ.neg W)
    exact heq ▸ Set.mem_insert φ.neg W

private lemma mem_mcs_of_provable_conjList_imp {S : ModalSystem}
    {W : Set (ModalFormula K)} (hW : IsMCS S W)
    {l : List (ModalFormula K)} (hl : ∀ ψ ∈ l, ψ ∈ W)
    {χ : ModalFormula K} (hprov : ModalProvable S ((ModalFormula.conjList l).imp χ)) :
    χ ∈ W := by
  rcases hW.2 χ with hχ | hχneg
  · exact hχ
  · exfalso
    apply hW.1 (χ.neg :: l)
    · intro ψ hψ
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact hχneg
      · exact hl ψ hmem
    · refine provable_imp_of_taut (fun v hv hp ↦ ?_) hprov
      rw [boolVal_imp hv] at hp
      rw [hv.2.2.2.2, ModalFormula.conjList_cons, hv.2.2.1, hv.2.2.2.2]
      cases h1 : v χ <;> cases h2 : v (ModalFormula.conjList l) <;> simp_all

private lemma mcs_taut_elim {S : ModalSystem} {W : Set (ModalFormula K)} (hW : IsMCS S W)
    {l : List (ModalFormula K)} (hl : ∀ ψ ∈ l, ψ ∈ W)
    {χ : ModalFormula K}
    (htaut : ∀ v : ModalFormula K → Bool, IsBoolValuation v →
      (∀ ψ ∈ l, v ψ = true) → v χ = true) :
    χ ∈ W := by
  refine mem_mcs_of_provable_conjList_imp hW hl (ModalProvable.taut fun v hv ↦ ?_)
  rw [boolVal_imp hv]
  cases hconj : v (ModalFormula.conjList l)
  · simp
  · have hall := (boolVal_conjList hv l).mp hconj
    simp [htaut v hv hall]

/-- Canonical Kripke completeness for $\mathsf{wK4}$: every formula unprovable in $\mathsf{wK4}$
is falsified on a nonempty, weakly transitive Kripke frame. -/
public theorem exists_kripke_countermodel_wK4 {φ : ModalFormula K}
    (hnot : ¬ ModalProvable .wK4 φ) :
    ∃ (W : Type u) (_ : Nonempty W) (R : SetRel W W),
      isWeaklyTrans R ∧ ¬ φ.ValidOnFrame R := by
  classical
  let MCS := {W : Set (ModalFormula K) // IsMCS .wK4 W}
  have hcons₀ : FiniteConsistent .wK4 ({φ.neg} : Set (ModalFormula K)) := by
    intro l hl hprov
    apply hnot
    refine provable_imp_of_taut (fun v hv hp ↦ ?_) hprov
    rw [not_boolVal_conjList hv] at hp
    cases hφv : v φ
    · exfalso
      apply hp
      intro ψ hψ
      rcases Set.mem_singleton_iff.mp (hl ψ hψ) with rfl
      simp [hv.2.2.2.2, hφv]
    · rfl
  obtain ⟨w₀, hw₀sub, hw₀mcs⟩ := lindenbaum_mcs .wK4 hcons₀
  let R : SetRel MCS MCS :=
    {p | ∀ ψ : ModalFormula K, ψ.box ∈ p.1.1 → ψ ∈ p.2.1 ∧ (ψ ∈ p.1.1 → ψ.box ∈ p.2.1)}
  have hweak : isWeaklyTrans R := by
    intro x y z hxy hyz
    by_cases hxz : x = z
    · exact Or.inr hxz
    · refine Or.inl fun ψ hψx ↦ ?_
      by_cases hψin : ψ ∈ x.1
      · have h1 := hxy ψ hψx
        have h2 := hyz ψ (h1.2 hψin)
        exact ⟨h2.1, fun _ ↦ h2.2 h1.1⟩
      · refine ⟨?_, fun hcontra ↦ absurd hcontra hψin⟩
        have hdiff : x.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hxz
        obtain ⟨α, hαx, hαz⟩ : ∃ α : ModalFormula K, α ∈ x.1 ∧ α ∉ z.1 := by
          by_cases hsub : x.1 ⊆ z.1
          · obtain ⟨β, hβz, hβx⟩ := Set.not_subset.mp fun hsub' ↦
              hdiff (Set.Subset.antisymm hsub hsub')
            refine ⟨β.neg, (x.2.2 β).resolve_left hβx, fun hnegz ↦ ?_⟩
            exact z.2.1 [β, β.neg] (by
              intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
              rcases hθ with h1 | h2 <;> subst θ <;> assumption)
              (ModalProvable.taut fun v hv ↦ by
                simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1,
                  hv.1, hv.2.2.2.2]
                cases h1 : v β <;> simp)
          · exact Set.not_subset.mp hsub
        let γ := ψ.or α
        have hγx : γ ∈ x.1 := mcs_taut_elim x.2 (l := [α]) (by simp [hαx]) fun v hv hall ↦ by
          simp only [List.mem_singleton, forall_eq] at hall
          simp [γ, hv.2.2.2.1, hall]
        have hγbox_x : γ.box ∈ x.1 := by
          refine mem_mcs_of_provable_conjList_imp x.2 (l := [ψ.box]) (by simp [hψx]) ?_
          have hmono : ModalProvable .wK4 (ψ.box.imp γ.box) := by
            refine provable_box_mono (ModalProvable.taut fun v hv ↦ ?_)
            rw [boolVal_imp hv, hv.2.2.2.1]
            cases h1 : v ψ <;> cases h2 : v α <;> simp
          refine provable_imp_of_taut (fun v hv hm ↦ ?_) hmono
          rw [boolVal_imp hv] at hm
          rw [boolVal_imp hv, ModalFormula.conjList_cons, ModalFormula.conjList_nil,
            hv.2.2.1, hv.1]
          cases h1 : v ψ.box <;> cases h2 : v γ.box <;> simp_all
        have hγbox_y : γ.box ∈ y.1 := (hxy γ hγbox_x).2 hγx
        have hγz : γ ∈ z.1 := (hyz γ hγbox_y).1
        have hαnegz : α.neg ∈ z.1 := (z.2.2 α).resolve_left hαz
        refine mcs_taut_elim z.2 (l := [γ, α.neg]) (by
          intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
          rcases hθ with h1 | h2 <;> subst θ <;> assumption) fun v hv hall ↦ ?_
        have h1 := hall γ (List.mem_cons_self ..)
        have h2 := hall α.neg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [γ, hv.2.2.2.1, hv.2.2.2.2] at h1 h2
        cases h3 : v ψ <;> cases h4 : v α <;> simp_all
  have htruth : ∀ (ψ : ModalFormula K) (w : MCS),
      ψ.Satisfies R (fun k ↦ {u | .var k ∈ u.1}) w ↔ ψ ∈ w.1 := by
    intro ψ
    induction ψ with
    | var k => intro w; rfl
    | top =>
      intro w
      simp only [ModalFormula.satisfies_top, true_iff]
      exact mcs_taut_elim w.2 (l := []) (by simp) fun v hv _ ↦ hv.1
    | bot =>
      intro w
      simp only [ModalFormula.satisfies_bot, false_iff]
      intro hbot
      exact w.2.1 [.bot] (by simp [hbot]) (ModalProvable.taut fun v hv ↦ by
        simp [hv.2.2.2.2, hv.2.2.1, hv.2.1, hv.1])
    | and α β ihα ihβ =>
      intro w
      rw [ModalFormula.satisfies_and, ihα w, ihβ w]
      refine ⟨fun ⟨hα, hβ⟩ ↦ mcs_taut_elim w.2 (l := [α, β]) (by
        intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with h1 | h2 <;> subst θ <;> assumption) (fun v hv hall ↦ by
          have h1 := hall α (List.mem_cons_self ..)
          have h2 := hall β (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          simp [hv.2.2.1, h1, h2]), fun hab ↦ ⟨mcs_taut_elim w.2 (l := [α.and β]) (by simp [hab])
            (fun v hv hall ↦ by
              have h1 := hall (α.and β) (List.mem_cons_self ..)
              simp only [hv.2.2.1, Bool.and_eq_true] at h1; exact h1.1),
            mcs_taut_elim w.2 (l := [α.and β]) (by simp [hab]) (fun v hv hall ↦ by
              have h1 := hall (α.and β) (List.mem_cons_self ..)
              simp only [hv.2.2.1, Bool.and_eq_true] at h1; exact h1.2)⟩⟩
    | or α β ihα ihβ =>
      intro w
      rw [ModalFormula.satisfies_or, ihα w, ihβ w]
      refine ⟨fun h ↦ h.elim (fun hα ↦ mcs_taut_elim w.2 (l := [α]) (by simp [hα])
        (fun v hv hall ↦ by simp [hv.2.2.2.1, hall α (List.mem_cons_self ..)]))
        (fun hβ ↦ mcs_taut_elim w.2 (l := [β]) (by simp [hβ])
          (fun v hv hall ↦ by simp [hv.2.2.2.1, hall β (List.mem_cons_self ..)])), fun hor ↦ ?_⟩
      by_cases hα : α ∈ w.1
      · exact Or.inl hα
      · right
        have hαneg := (w.2.2 α).resolve_left hα
        refine mcs_taut_elim w.2 (l := [α.or β, α.neg]) (by
          intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
          rcases hθ with h1 | h2 <;> subst θ <;> assumption) fun v hv hall ↦ ?_
        have h1 := hall (α.or β) (List.mem_cons_self ..)
        have h2 := hall α.neg (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only [hv.2.2.2.1, hv.2.2.2.2] at h1 h2
        cases h3 : v α <;> cases h4 : v β <;> simp_all
    | neg α ihα =>
      intro w
      rw [ModalFormula.satisfies_neg, ihα w]
      refine ⟨fun hnot ↦ (w.2.2 α).resolve_left hnot, fun hneg hα ↦ ?_⟩
      exact w.2.1 [α, α.neg] (by
        intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with h1 | h2 <;> subst θ <;> assumption)
        (ModalProvable.taut fun v hv ↦ by
          simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
            hv.2.2.2.2]
          cases h1 : v α <;> simp)
    | box α ihα =>
      intro w
      rw [ModalFormula.satisfies_box]
      refine ⟨fun hsat ↦ ?_, fun hbox u hwu ↦ (ihα u).mpr (hwu α hbox).1⟩
      by_contra hnotbox
      let Γ₀ : Set (ModalFormula K) :=
        insert α.neg ({θ | θ.box ∈ w.1} ∪
          {δ | ∃ θ : ModalFormula K, θ.box ∈ w.1 ∧ θ ∈ w.1 ∧ δ = θ.box})
      have hconsΓ : FiniteConsistent .wK4 Γ₀ := by
        intro l hl hprov
        let l' := l.filter fun θ ↦ decide (θ ≠ α.neg)
        have hl' : ∀ θ ∈ l', ∃ γ : ModalFormula K, γ.box ∈ w.1 ∧
            (θ = γ ∨ (γ ∈ w.1 ∧ θ = γ.box)) := by
          intro θ hθ
          rcases List.mem_filter.mp hθ with ⟨hmem, hne⟩
          rcases hl θ hmem with rfl | hrest
          · simp at hne
          · rcases hrest with h1 | ⟨γ, hγb, hγin, rfl⟩
            · exact ⟨θ, h1, Or.inl rfl⟩
            · exact ⟨γ, hγb, Or.inr ⟨hγin, rfl⟩⟩
        have himp_α : ModalProvable .wK4 ((ModalFormula.conjList l').imp α) := by
          refine provable_imp_of_taut (fun v hv hp ↦ ?_) hprov
          rw [not_boolVal_conjList hv] at hp
          rw [boolVal_imp hv]
          cases hαv : v α
          · cases hl'v : v (ModalFormula.conjList l')
            · simp
            · exfalso
              apply hp
              intro θ hθ
              by_cases hθeq : θ = α.neg
              · subst hθeq; simp [hv.2.2.2.2, hαv]
              · rw [boolVal_conjList hv] at hl'v
                exact hl'v θ (List.mem_filter.mpr ⟨hθ, decide_eq_true hθeq⟩)
          · simp
        have hbox_l' : ModalProvable .wK4 ((ModalFormula.conjList l').box.imp α.box) :=
          provable_box_mono himp_α
        have hl'_in_w : ∀ θ ∈ l', θ.box ∈ w.1 := by
          intro θ hθ
          rcases (Classical.choose_spec (hl' θ hθ)).2 with heq | ⟨hγin, heq⟩
          · rw [heq]; exact (Classical.choose_spec (hl' θ hθ)).1
          · rw [heq]
            exact mem_mcs_of_provable_conjList_imp w.2
              (l := [(Classical.choose (hl' θ hθ)).box, Classical.choose (hl' θ hθ)])
              (by
                intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with h1 | h2 <;> subst x
                exacts [(Classical.choose_spec (hl' θ hθ)).1, hγin])
              (provable_imp_of_taut (fun v hv hw4 ↦ by
                rw [boolVal_imp hv, ModalFormula.conjList_cons, ModalFormula.conjList_cons,
                  ModalFormula.conjList_nil, hv.2.2.1, hv.2.2.1, hv.1]
                rw [boolVal_imp hv, hv.2.2.1] at hw4
                cases h1 : v (Classical.choose (hl' θ hθ)).box <;>
                  cases h2 : v (Classical.choose (hl' θ hθ)) <;>
                  cases h3 : v (Classical.choose (hl' θ hθ)).box.box <;>
                  simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.true_and,
                    Bool.false_and, Bool.true_or, Bool.false_or] at hw4 ⊢
                exact hw4)
                (provable_w4_box rfl (Classical.choose (hl' θ hθ))))
        apply hnotbox
        exact mem_mcs_of_provable_conjList_imp w.2 (l := l'.map ModalFormula.box)
          (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨θ, hθ, rfl⟩; exact hl'_in_w θ hθ)
          (provable_imp_trans (provable_box_conjList l') hbox_l')
      obtain ⟨v, hvsub, hvmcs⟩ := lindenbaum_mcs .wK4 hconsΓ
      have hwv : (w, ⟨v, hvmcs⟩) ∈ R := fun θ hθb ↦
        ⟨hvsub (Set.mem_insert_of_mem _ (Or.inl hθb)),
          fun hθin ↦ hvsub (Set.mem_insert_of_mem _ (Or.inr ⟨θ, hθb, hθin, rfl⟩))⟩
      have hαv : α ∈ v := (ihα ⟨v, hvmcs⟩).mp (hsat ⟨v, hvmcs⟩ hwv)
      have hαnegv : α.neg ∈ v := hvsub (Set.mem_insert _ _)
      exact hvmcs.1 [α, α.neg] (by
        intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
        rcases hθ with h1 | h2 <;> subst θ <;> assumption)
        (ModalProvable.taut fun v' hv' ↦ by
          simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv'.2.2.1, hv'.1,
            hv'.2.2.2.2]
          cases h1 : v' α <;> simp)
    | dia α ihα =>
      intro w
      rw [← ModalFormula.satisfies_neg_box_neg, ModalFormula.satisfies_neg,
        ModalFormula.satisfies_box]
      simp only [ModalFormula.satisfies_neg, ihα]
      constructor
      · intro hnotall
        push Not at hnotall
        rcases hnotall with ⟨u, hwu, hαu⟩
        by_contra hnotdia
        have hdianeg : α.dia.neg ∈ w.1 := (w.2.2 α.dia).resolve_left hnotdia
        have hboxneg : α.neg.box ∈ w.1 := by
          refine mem_mcs_of_provable_conjList_imp w.2 (l := [α.dia.neg]) (by simp [hdianeg]) ?_
          have hdual := provable_dia_iff_neg_box_neg (S := .wK4) α
          refine provable_imp_of_taut (fun v hv hd ↦ ?_) hdual
          rw [boolVal_biimp hv, hv.2.2.2.2] at hd
          rw [boolVal_imp hv, ModalFormula.conjList_cons, ModalFormula.conjList_nil,
            hv.2.2.1, hv.1, hv.2.2.2.2]
          cases h1 : v α.dia <;> cases h2 : v α.neg.box <;> simp_all
        have hαnegu : α.neg ∈ u.1 := (hwu α.neg hboxneg).1
        exact u.2.1 [α, α.neg] (by
          intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
          rcases hθ with h1 | h2 <;> subst θ <;> assumption)
          (ModalProvable.taut fun v' hv' ↦ by
            simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv'.2.2.1, hv'.1,
              hv'.2.2.2.2]
            cases h1 : v' α <;> simp)
      · intro hdia hall
        have hnotboxneg : α.neg.box ∉ w.1 := by
          intro hboxneg
          exact w.2.1 [α.dia, α.neg.box] (by
            intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
            rcases hθ with h1 | h2 <;> subst θ <;> assumption)
            (provable_imp_of_taut (fun v hv hd ↦ by
              rw [boolVal_biimp hv, hv.2.2.2.2] at hd
              rw [not_boolVal_conjList hv]
              intro hallv
              have h1 := hallv α.dia (List.mem_cons_self ..)
              have h2 := hallv α.neg.box (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              cases h3 : v α.dia <;> cases h4 : v α.neg.box <;> simp_all)
              (provable_dia_iff_neg_box_neg (S := .wK4) α))
        let Γ₁ : Set (ModalFormula K) :=
          insert α ({θ | θ.box ∈ w.1} ∪
            {δ | ∃ θ : ModalFormula K, θ.box ∈ w.1 ∧ θ ∈ w.1 ∧ δ = θ.box})
        have hconsΓ : FiniteConsistent .wK4 Γ₁ := by
          intro l hl hprov
          let l' := l.filter fun θ ↦ decide (θ ≠ α)
          have hl' : ∀ θ ∈ l', ∃ γ : ModalFormula K, γ.box ∈ w.1 ∧
              (θ = γ ∨ (γ ∈ w.1 ∧ θ = γ.box)) := by
            intro θ hθ
            rcases List.mem_filter.mp hθ with ⟨hmem, hne⟩
            rcases hl θ hmem with rfl | hrest
            · simp at hne
            · rcases hrest with h1 | ⟨γ, hγb, hγin, rfl⟩
              · exact ⟨θ, h1, Or.inl rfl⟩
              · exact ⟨γ, hγb, Or.inr ⟨hγin, rfl⟩⟩
          have himp_na : ModalProvable .wK4 ((ModalFormula.conjList l').imp α.neg) := by
            refine provable_imp_of_taut (fun v hv hp ↦ ?_) hprov
            rw [not_boolVal_conjList hv] at hp
            rw [boolVal_imp hv, hv.2.2.2.2]
            cases hαv : v α
            · simp
            · cases hl'v : v (ModalFormula.conjList l')
              · simp
              · exfalso
                apply hp
                intro θ hθ
                by_cases hθeq : θ = α
                · subst hθeq; exact hαv
                · rw [boolVal_conjList hv] at hl'v
                  exact hl'v θ (List.mem_filter.mpr ⟨hθ, decide_eq_true hθeq⟩)
          have hbox_l' : ModalProvable .wK4 ((ModalFormula.conjList l').box.imp α.neg.box) :=
            provable_box_mono himp_na
          have hl'_in_w : ∀ θ ∈ l', θ.box ∈ w.1 := by
            intro θ hθ
            rcases (Classical.choose_spec (hl' θ hθ)).2 with heq | ⟨hγin, heq⟩
            · rw [heq]; exact (Classical.choose_spec (hl' θ hθ)).1
            · rw [heq]
              exact mem_mcs_of_provable_conjList_imp w.2
                (l := [(Classical.choose (hl' θ hθ)).box, Classical.choose (hl' θ hθ)])
                (by
                  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                  rcases hx with h1 | h2 <;> subst x
                  exacts [(Classical.choose_spec (hl' θ hθ)).1, hγin])
                (provable_imp_of_taut (fun v hv hw4 ↦ by
                  rw [boolVal_imp hv, ModalFormula.conjList_cons, ModalFormula.conjList_cons,
                    ModalFormula.conjList_nil, hv.2.2.1, hv.2.2.1, hv.1]
                  rw [boolVal_imp hv, hv.2.2.1] at hw4
                  cases h1 : v (Classical.choose (hl' θ hθ)).box <;>
                    cases h2 : v (Classical.choose (hl' θ hθ)) <;>
                    cases h3 : v (Classical.choose (hl' θ hθ)).box.box <;>
                    simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.true_and,
                      Bool.false_and, Bool.true_or, Bool.false_or] at hw4 ⊢
                  exact hw4)
                  (provable_w4_box rfl (Classical.choose (hl' θ hθ))))
          apply hnotboxneg
          exact mem_mcs_of_provable_conjList_imp w.2 (l := l'.map ModalFormula.box)
            (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨θ, hθ, rfl⟩; exact hl'_in_w θ hθ)
            (provable_imp_trans (provable_box_conjList l') hbox_l')
        obtain ⟨u, husub, humcs⟩ := lindenbaum_mcs .wK4 hconsΓ
        have hwu : (w, ⟨u, humcs⟩) ∈ R := fun θ hθb ↦
          ⟨husub (Set.mem_insert_of_mem _ (Or.inl hθb)),
            fun hθin ↦ husub (Set.mem_insert_of_mem _ (Or.inr ⟨θ, hθb, hθin, rfl⟩))⟩
        exact hall ⟨u, humcs⟩ hwu (husub (Set.mem_insert _ _))
  refine ⟨MCS, ⟨⟨w₀, hw₀mcs⟩⟩, R, hweak, fun hvalid ↦ ?_⟩
  have hsat := (htruth φ ⟨w₀, hw₀mcs⟩).mp (hvalid (fun k ↦ {u | .var k ∈ u.1}) ⟨w₀, hw₀mcs⟩)
  exact hw₀mcs.1 [φ, φ.neg] (by
    intro θ hθ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hθ
    rcases hθ with h1 | h2 <;> subst θ
    · exact hsat
    · exact hw₀sub (Set.mem_singleton _))
    (ModalProvable.taut fun v hv ↦ by
      simp only [ModalFormula.conjList_cons, ModalFormula.conjList_nil, hv.2.2.1, hv.1,
        hv.2.2.2.2]
      cases h1 : v φ <;> simp)

end WeaklyTransitiveCompleteness

end Papers.arxiv_2606_31885
