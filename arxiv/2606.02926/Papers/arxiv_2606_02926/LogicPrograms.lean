module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Papers.arxiv_2606_02926.Interpretations
public import Papers.arxiv_2606_02926.Modality

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Connections to Well-Founded Semantics and Stable Model Semantics

This module formalizes Section 5 of Skvortsov et al., *Diamonds Are Forever: Stabilization
Semantics for Unrestricted Aggregation and Recursion in Logica* (`arXiv:2606.02926`), under
standard Lean axioms, reusing `Cslib.Logics.Kleene.Basic` for three-valued WFS truth values.

## Main definitions

- `NormalRule`, `NormalProgram`, `NormalProgram.groundRewrite`, `NormalProgram.groundNMFS`:
  ground normal logic programs and their per-ground-atom nonmonotonic formal system
  `(H, A, W_gr)` (Definition `def:ground-do`).
- `NormalProgram.reductOp`, `NormalProgram.gamma`, `NormalProgram.wfsTrue`,
  `NormalProgram.wfsPossible`, `NormalProgram.wfsFalse`, `NormalProgram.wfsValue`:
  Gelfond–Lifschitz reduct and Van Gelder alternating-fixpoint Well-Founded Semantics.
- `NormalProgram.IsStableModel`: Gelfond–Lifschitz stable model semantics.

## Main results

- `NormalProgram.thm_wfs` and `NormalProgram.thm_wfs_finite`: compatibility with Well-Founded
  Semantics under finite `wfsTrue` / finite Herbrand base (Theorem `thm:wfs`).
- `thm_wfs_infinite_counterexample`: 5-rule infinite-Herbrand counterexample showing finiteness
  of `wfsTrue` is necessary in Theorem `thm:wfs`.
- `NormalProgram.thm_stable` and `NormalProgram.thm_stable_finite`: every finite stable model is
  a fixpoint and static interpretation of the ground system (Theorem `thm:stable`).
- `thm_stable_infinite_counterexample`: infinite-Herbrand counterexample showing finiteness of `M`
  is necessary for reachability in Theorem `thm:stable`.
- `fig4_selfDefeating_separation`: formalization of the Figure 4 left program
  (`b ← a, ¬b; c ← b; c ← c`), showing `c` is a DO theorem while WFS leaves `c` undefined and
  SMS admits no stable model.
-/

public section

namespace Papers.arxiv_2606_02926

universe u

/-! ### 1. Ground Normal Logic Programs and Definition `def:ground-do` (`main.tex:882-893`) -/

/-- A ground normal logic program rule `head ← pos, not neg` with finite positive and negative
body atom sets. -/
@[ext]
structure NormalRule (H : Type u) where
  /-- Head ground atom of the rule. -/
  head : H
  /-- Finite set of positive body literals. -/
  pos : Finset H
  /-- Finite set of negative body literals. -/
  neg : Finset H

/-- A rule body is satisfied in state `T` iff all positive body atoms lie in `T` and no negative
body atom lies in `T`. -/
def NormalRule.BodySatisfied {H : Type u} (r : NormalRule H) (T : Set H) : Prop :=
  (∀ b ∈ r.pos, b ∈ T) ∧ (∀ c ∈ r.neg, c ∉ T)

/-- A ground normal logic program over Herbrand base `H`. -/
@[ext]
structure NormalProgram (H : Type u) where
  /-- Ground rules of the program. -/
  rules : Set (NormalRule H)

namespace NormalProgram

variable {H : Type u} (P : NormalProgram H)

/-- Facts of `P`: ground atoms derived by an empty-body rule (`pos = ∅`, `neg = ∅`). -/
def facts : Set H :=
  {h | ∃ r ∈ P.rules, r.head = h ∧ r.pos = ∅ ∧ r.neg = ∅}

/-- Per-ground-atom rewrite rule `w_a` (Definition `def:ground-do`, `main.tex:888-892`):
ensures `a` belongs to the resulting state iff some rule with head `a` has its body satisfied in
`T`, leaving all other atoms unchanged. -/
noncomputable def groundRewrite (a : H) (T : Set H) : Set H := by
  classical
  exact if ∃ r ∈ P.rules, r.head = a ∧ r.BodySatisfied T then insert a T else T \ {a}

/-- Exact membership characterization of `P.groundRewrite a T` (`main.tex:890-892`). -/
theorem mem_groundRewrite_iff (a : H) (T : Set H) (x : H) :
    x ∈ P.groundRewrite a T ↔
      (x = a ∧ ∃ r ∈ P.rules, r.head = a ∧ r.BodySatisfied T) ∨ (x ≠ a ∧ x ∈ T) := by
  classical
  dsimp only [groundRewrite]
  split_ifs with h
  · constructor
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxT
      · exact Or.inl ⟨rfl, h⟩
      · by_cases hxa : x = a
        · exact Or.inl ⟨hxa, h⟩
        · exact Or.inr ⟨hxa, hxT⟩
    · rintro (⟨rfl, _⟩ | ⟨_, hxT⟩)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ hxT
  · constructor
    · intro hx
      exact Or.inr ⟨hx.2, hx.1⟩
    · rintro (⟨_, hsat⟩ | ⟨hne, hxT⟩)
      · exact absurd hsat h
      · exact ⟨hxT, hne⟩

/-- Membership of `a` itself after applying `w_a`. -/
theorem mem_groundRewrite_self (a : H) (T : Set H) :
    a ∈ P.groundRewrite a T ↔ ∃ r ∈ P.rules, r.head = a ∧ r.BodySatisfied T := by
  rw [P.mem_groundRewrite_iff]
  simp

/-- Atoms `x ≠ a` are unchanged by `w_a`. -/
theorem mem_groundRewrite_of_ne {a x : H} (hne : x ≠ a) (T : Set H) :
    x ∈ P.groundRewrite a T ↔ x ∈ T := by
  rw [P.mem_groundRewrite_iff]
  simp [hne]

/-- The ground nonmonotonic system `(H, A, W_gr)` of a normal logic program `P`
(Definition `def:ground-do`, `main.tex:882-893`). -/
noncomputable def groundNMFS : NMFS H where
  axioms := P.facts
  rules := Set.range P.groundRewrite

/-- Axioms of `P.groundNMFS` are `P.facts`. -/
@[simp]
theorem groundNMFS_axioms : P.groundNMFS.axioms = P.facts := by
  rfl

/-- Rewrite rules of `P.groundNMFS` are `{P.groundRewrite a | a : H}`. -/
theorem mem_groundNMFS_rules_iff {w : Set H → Set H} :
    w ∈ P.groundNMFS.rules ↔ ∃ a : H, P.groundRewrite a = w := by
  rfl

/-! ### 2. Gelfond–Lifschitz Reduct, Alternating Fixpoint WFS, and Stable Models -/

/-- Immediate consequence operator `T_{P^I}` of the Gelfond–Lifschitz reduct `P^I`: keeps rules
whose negative body is disjoint from `I`. -/
def reductOp (I : Set H) : Set H →o Set H where
  toFun S := {h | ∃ r ∈ P.rules, r.head = h ∧ (∀ b ∈ r.pos, b ∈ S) ∧ (∀ c ∈ r.neg, c ∉ I)}
  monotone' _ _ hsub _ := by
    rintro ⟨r, hr, rfl, hpos, hneg⟩
    exact ⟨r, hr, rfl, fun b hb ↦ hsub (hpos b hb), hneg⟩

/-- The Van Gelder / Gelfond–Lifschitz operator `γ_P(I) = lfp(T_{P^I})`. -/
def gamma (I : Set H) : Set H :=
  (P.reductOp I).lfp

/-- `γ_P` is antitone: larger negative assumptions `I₁ ⊆ I₂` yield smaller least models
`γ_P(I₂) ⊆ γ_P(I₁)`. -/
theorem gamma_antitone : Antitone P.gamma := by
  intro I₁ I₂ hsub
  refine OrderHom.lfp_le _ ?_
  intro h hh
  rw [gamma, ← (P.reductOp I₁).map_lfp]
  rcases hh with ⟨r, hr, rfl, hpos, hneg⟩
  exact ⟨r, hr, rfl, hpos, fun c hc hcI₁ ↦ hneg c hc (hsub hcI₁)⟩

/-- Monotone alternating operator `γ_P ∘ γ_P` for Well-Founded Semantics. -/
def gammaSq : Set H →o Set H where
  toFun I := P.gamma (P.gamma I)
  monotone' _ _ hsub := P.gamma_antitone (P.gamma_antitone hsub)

/-- WFS-true atoms: least fixpoint `lfp(γ_P ∘ γ_P)` of the alternating fixpoint operator. -/
def wfsTrue : Set H :=
  P.gammaSq.lfp

/-- WFS-possible (not WFS-false) atoms: `γ_P(wfsTrue) = gfp(γ_P ∘ γ_P)`. -/
def wfsPossible : Set H :=
  P.gamma P.wfsTrue

/-- WFS-false atoms: the complement of `wfsPossible`. -/
def wfsFalse : Set H :=
  (P.wfsPossible)ᶜ

/-- Three-valued Kleene classification (`Cslib.Logic.Kleene.Value`) of ground atoms under WFS. -/
noncomputable def wfsValue (a : H) : Cslib.Logic.Kleene.Value := by
  classical
  exact if a ∈ P.wfsTrue then .true else if a ∈ P.wfsFalse then .false else .unknown

/-- `wfsPossible` equals `gfp(γ_P ∘ γ_P)`. -/
theorem wfsPossible_eq_gfp : P.wfsPossible = P.gammaSq.gfp := by
  apply Set.Subset.antisymm
  · refine OrderHom.le_gfp _ ?_
    have hfp : P.gammaSq P.wfsTrue = P.wfsTrue := P.gammaSq.map_lfp
    change P.gamma P.wfsTrue ⊆ P.gamma (P.gamma (P.gamma P.wfsTrue))
    have heq : P.gamma (P.gamma (P.gamma P.wfsTrue)) = P.gamma P.wfsTrue :=
      congrArg P.gamma hfp
    rw [heq]
  · have hfix : P.gammaSq (P.gamma P.gammaSq.gfp) = P.gamma P.gammaSq.gfp := by
      change P.gamma (P.gamma (P.gamma P.gammaSq.gfp)) = P.gamma P.gammaSq.gfp
      exact congrArg P.gamma P.gammaSq.map_gfp
    have hle : P.wfsTrue ⊆ P.gamma P.gammaSq.gfp := OrderHom.lfp_le_fixed P.gammaSq hfix
    have hanti := P.gamma_antitone hle
    have hgfp : P.gamma (P.gamma P.gammaSq.gfp) = P.gammaSq.gfp := P.gammaSq.map_gfp
    rwa [hgfp] at hanti

/-- Every WFS-true atom is WFS-possible (`wfsTrue ⊆ wfsPossible`). -/
theorem wfsTrue_subset_wfsPossible : P.wfsTrue ⊆ P.wfsPossible := by
  rw [P.wfsPossible_eq_gfp]
  exact P.gammaSq.lfp_le_gfp

/-- `wfsTrue = γ_P(wfsPossible)`. -/
theorem wfsTrue_eq_gamma_wfsPossible : P.wfsTrue = P.gamma P.wfsPossible :=
  P.gammaSq.map_lfp.symm

/-- `wfsTrue` and `wfsFalse` are disjoint. -/
theorem disjoint_wfsTrue_wfsFalse : Disjoint P.wfsTrue P.wfsFalse :=
  Set.disjoint_compl_right_iff_subset.mpr P.wfsTrue_subset_wfsPossible

/-- Scott continuity of `reductOp I`: `(reductOp I).lfp = ⋃ k, (reductOp I)^[k] ∅`. -/
theorem reductOp_lfp_eq_iUnion (I : Set H) :
    (P.reductOp I).lfp = ⋃ k : ℕ, (P.reductOp I)^[k] ∅ := by
  apply Set.Subset.antisymm
  · refine OrderHom.lfp_le _ ?_
    rintro h ⟨r, hr, rfl, hpos, hneg⟩
    classical
    have hidx : ∀ b ∈ r.pos, ∃ k : ℕ, b ∈ (P.reductOp I)^[k] ∅ := fun b hb ↦
      Set.mem_iUnion.mp (hpos b hb)
    let f : H → ℕ := fun b ↦ if hb : b ∈ r.pos then (hidx b hb).choose else 0
    let K : ℕ := r.pos.sup f
    have hmono_iter : ∀ {m n : ℕ}, m ≤ n →
        (P.reductOp I)^[m] ∅ ⊆ (P.reductOp I)^[n] ∅ := by
      intro m n hmn
      have hstep : ∀ j, (P.reductOp I)^[j] ∅ ⊆ (P.reductOp I)^[j + 1] ∅ := by
        intro j
        induction j with
        | zero => exact Set.empty_subset _
        | succ j ihj =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact (P.reductOp I).monotone ihj
      induction hmn with
      | refl => exact Set.Subset.rfl
      | step _ ihmn => exact ihmn.trans (hstep _)
    refine Set.mem_iUnion.mpr ⟨K + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    refine ⟨r, hr, rfl, fun b hb ↦ ?_, hneg⟩
    have hle : f b ≤ K := Finset.le_sup hb
    have hmem : b ∈ (P.reductOp I)^[f b] ∅ := by
      dsimp only [f]
      split_ifs
      exact (hidx b hb).choose_spec
    exact hmono_iter hle hmem
  · refine Set.iUnion_subset fun k ↦ ?_
    induction k with
    | zero => exact Set.empty_subset _
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← (P.reductOp I).map_lfp]
      exact (P.reductOp I).monotone ih

/-- Every fact of `P` belongs to `γ_P(I)` for every `I`. -/
theorem facts_subset_gamma (I : Set H) : P.facts ⊆ P.gamma I := by
  rintro h ⟨r, hr, rfl, hpos, hneg⟩
  rw [gamma, ← (P.reductOp I).map_lfp]
  exact ⟨r, hr, rfl, fun b hb ↦ by simp [hpos] at hb, fun c hc ↦ by simp [hneg] at hc⟩

/-- **Unified Reachability Lemma**: if `M = γ_P(I)` with `M ⊆ I` and `M` finite, then `M` is
reachable from `P.facts` in `P.groundNMFS` (i.e., `M` is a state of derivation). -/
theorem isState_of_eq_gamma_of_finite {M I : Set H}
    (hM : M = P.gamma I) (hMI : M ⊆ I) (hfin : M.Finite) :
    P.groundNMFS.IsState M := by
  classical
  have hfacts : P.facts ⊆ M := hM ▸ P.facts_subset_gamma I
  have hrec : ∀ (n : ℕ) (T : Set H), T ⊆ M →
      (hfin.subset (Set.sdiff_subset (t := T))).toFinset.card = n →
      P.groundNMFS.Reachable T M := by
    intro n
    induction n with
    | zero =>
      intro T hTM hcard
      have hemp : (hfin.subset (Set.sdiff_subset (t := T))).toFinset = ∅ :=
        Finset.card_eq_zero.mp hcard
      have hMT : M ⊆ T := by
        intro x hx
        by_contra hxT
        have hmem : x ∈ (hfin.subset (Set.sdiff_subset (t := T))).toFinset :=
          (Set.Finite.mem_toFinset _).mpr ⟨hx, hxT⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty x hmem
      rw [Set.Subset.antisymm hTM hMT]
      exact P.groundNMFS.reachable_refl M
    | succ n ih =>
      intro T hTM hcard
      have hne : (M \ T).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hzero : (hfin.subset (Set.sdiff_subset (t := T))).toFinset.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hx' : x ∈ M \ T := (Set.Finite.mem_toFinset _).mp hx
          rw [h] at hx'
          exact hx'
        omega
      obtain ⟨x₀, hx₀M, hx₀T⟩ := hne
      have hx₀_iU : x₀ ∈ ⋃ k : ℕ, (P.reductOp I)^[k] ∅ := by
        rw [← P.reductOp_lfp_eq_iUnion I, ← gamma, ← hM]
        exact hx₀M
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hx₀_iU
      have hex_k : ∃ k : ℕ, ∃ a ∈ (P.reductOp I)^[k] ∅, a ∉ T := ⟨k₀, x₀, hk₀, hx₀T⟩
      let k := Nat.find hex_k
      have hk_spec : ∃ a ∈ (P.reductOp I)^[k] ∅, a ∉ T := Nat.find_spec hex_k
      obtain ⟨a, ha_iter, haT⟩ := hk_spec
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk_eq] at ha_iter
        exact ha_iter
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have hprev_sub : (P.reductOp I)^[k'] ∅ ⊆ T := by
        intro y hy
        by_contra hyT
        have hlt : k' < k := by omega
        exact Nat.find_min hex_k hlt ⟨y, hy, hyT⟩
      rw [hk', Function.iterate_succ_apply'] at ha_iter
      rcases ha_iter with ⟨r, hr, rfl, hpos, hneg⟩
      have hsat : r.BodySatisfied T :=
        ⟨fun b hb ↦ hprev_sub (hpos b hb), fun c hc hcT ↦ hneg c hc (hMI (hTM hcT))⟩
      have haM : r.head ∈ M := by
        rw [hM, gamma, P.reductOp_lfp_eq_iUnion I]
        refine Set.mem_iUnion.mpr ⟨k' + 1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨r, hr, rfl, hpos, hneg⟩
      have hrew : P.groundRewrite r.head T = insert r.head T := by
        ext x
        rw [P.mem_groundRewrite_iff]
        constructor
        · rintro (⟨rfl, _⟩ | ⟨_, hxT⟩)
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ hxT
        · intro hx
          rcases Set.mem_insert_iff.mp hx with rfl | hxT
          · exact Or.inl ⟨rfl, r, hr, rfl, hsat⟩
          · by_cases hxeq : x = r.head
            · exact Or.inl ⟨hxeq, r, hr, rfl, hsat⟩
            · exact Or.inr ⟨hxeq, hxT⟩
      have hstep : P.groundNMFS.Reachable T (insert r.head T) := by
        rw [← hrew]
        exact P.groundNMFS.reachable_rule (P.mem_groundNMFS_rules_iff.mpr ⟨r.head, rfl⟩)
      have hTM' : insert r.head T ⊆ M := Set.insert_subset haM hTM
      have hfin1 := hfin.subset (Set.sdiff_subset (t := T))
      have hfin2 := hfin.subset (Set.sdiff_subset (t := insert r.head T))
      have hfinset_eq : hfin1.toFinset = insert r.head hfin2.toFinset := by
        ext y
        simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Set.mem_sdiff, Set.mem_insert_iff,
          not_or]
        constructor
        · rintro ⟨hyM, hyT⟩
          by_cases hyr : y = r.head
          · exact Or.inl hyr
          · exact Or.inr ⟨hyM, hyr, hyT⟩
        · rintro (rfl | ⟨hyM, _, hyT⟩)
          · exact ⟨haM, haT⟩
          · exact ⟨hyM, hyT⟩
      have hnotmem : r.head ∉ hfin2.toFinset := by
        simp [Set.Finite.mem_toFinset]
      have hcard' : hfin2.toFinset.card = n := by
        have h1 : hfin1.toFinset.card = hfin2.toFinset.card + 1 := by
          rw [hfinset_eq, Finset.card_insert_of_notMem hnotmem]
        omega
      exact P.groundNMFS.reachable_trans hstep (ih (insert r.head T) hTM' hcard')
  rw [P.groundNMFS.isState_iff_reachable, P.groundNMFS_axioms]
  exact hrec _ P.facts hfacts rfl

/-! ### 3. Well-Founded Semantics Compatibility (Theorem `thm:wfs`, `main.tex:927-941`) -/

/-- The interval `[wfsTrue, wfsPossible]` is closed under every ground rewrite rule `w_a`. -/
theorem groundRewrite_mem_wfsInterval {T : Set H}
    (hlo : P.wfsTrue ⊆ T) (hhi : T ⊆ P.wfsPossible) (a : H) :
    P.wfsTrue ⊆ P.groundRewrite a T ∧ P.groundRewrite a T ⊆ P.wfsPossible := by
  constructor
  · intro x hx
    rw [P.mem_groundRewrite_iff]
    by_cases hxa : x = a
    · refine Or.inl ⟨hxa, ?_⟩
      subst hxa
      have hx' : x ∈ P.reductOp P.wfsPossible P.wfsTrue := by
        have hfp : P.wfsTrue = P.reductOp P.wfsPossible P.wfsTrue := by
          have h1 := P.wfsTrue_eq_gamma_wfsPossible
          conv_lhs => rw [h1]
          rw [gamma, ← (P.reductOp P.wfsPossible).map_lfp, ← gamma, ← h1]
        rwa [← hfp]
      rcases hx' with ⟨r, hr, rfl, hpos, hneg⟩
      exact ⟨r, hr, rfl, fun b hb ↦ hlo (hpos b hb), fun c hc hcT ↦ hneg c hc (hhi hcT)⟩
    · exact Or.inr ⟨hxa, hlo hx⟩
  · intro x hx
    rw [P.mem_groundRewrite_iff] at hx
    rcases hx with ⟨rfl, r, hr, rfl, hpos, hneg⟩ | ⟨_, hxT⟩
    · have hfp : P.wfsPossible = P.reductOp P.wfsTrue P.wfsPossible :=
        ((P.reductOp P.wfsTrue).map_lfp).symm
      rw [hfp]
      exact ⟨r, hr, rfl, fun b hb ↦ hhi (hpos b hb), fun c hc hcT ↦ hneg c hc (hlo hcT)⟩
    · exact hhi hxT

/-- The interval `[wfsTrue, wfsPossible]` is closed under reachability in `P.groundNMFS`. -/
theorem reachable_mem_wfsInterval {T T' : Set H}
    (hlo : P.wfsTrue ⊆ T) (hhi : T ⊆ P.wfsPossible) (hreach : P.groundNMFS.Reachable T T') :
    P.wfsTrue ⊆ T' ∧ T' ⊆ P.wfsPossible := by
  refine P.groundNMFS.reachable_induction
    (motive := fun U _ ↦ P.wfsTrue ⊆ U ∧ U ⊆ P.wfsPossible) ⟨hlo, hhi⟩ ?_ hreach
  intro b c _ hstep ih
  rcases P.groundNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
  rcases P.mem_groundNMFS_rules_iff.mp hw with ⟨a, rfl⟩
  exact P.groundRewrite_mem_wfsInterval ih.1 ih.2 a

/-- **Theorem `thm:wfs`** (`main.tex:927-937`, with finiteness hypothesis `P.wfsTrue.Finite`
needed for reachability of `T_WFS`; see `thm_wfs_infinite_counterexample`):
- If `t` is true under WFS, then `A ⊩ ◇□ t` and `t` is not an anti-theorem in `P.groundNMFS`.
- If `t` is false under WFS, then `A ⊩ ◇□ (¬t)` and `t` is not a theorem in `P.groundNMFS`. -/
theorem thm_wfs (hfin : P.wfsTrue.Finite) (t : H) :
    (t ∈ P.wfsTrue →
      P.groundNMFS.ModalSat P.groundNMFS.axioms (.diamond (.box (.atom t))) ∧
      t ∉ P.groundNMFS.antiTheorems) ∧
    (t ∈ P.wfsFalse →
      P.groundNMFS.ModalSat P.groundNMFS.axioms (.diamond (.box (.negAtom t))) ∧
      t ∉ P.groundNMFS.theorems) := by
  have hWFS_state : P.groundNMFS.IsState P.wfsTrue :=
    P.isState_of_eq_gamma_of_finite P.wfsTrue_eq_gamma_wfsPossible P.wfsTrue_subset_wfsPossible hfin
  have hWFS_reach : P.groundNMFS.Reachable P.groundNMFS.axioms P.wfsTrue :=
    P.groundNMFS.isState_iff_reachable.mp hWFS_state
  have hstay : ∀ T', P.groundNMFS.Reachable P.wfsTrue T' →
      P.wfsTrue ⊆ T' ∧ T' ⊆ P.wfsPossible := fun T' hreach ↦
    P.reachable_mem_wfsInterval Set.Subset.rfl P.wfsTrue_subset_wfsPossible hreach
  constructor
  · intro ht
    have hdb : P.groundNMFS.ModalSat P.groundNMFS.axioms (.diamond (.box (.atom t))) := by
      rw [NMFS.modalSat_diamond]
      refine ⟨P.wfsTrue, hWFS_reach, ?_⟩
      rw [NMFS.modalSat_box]
      intro T' hT'
      rw [NMFS.modalSat_atom]
      exact (hstay T' hT').1 ht
    refine ⟨hdb, fun hanti ↦ ?_⟩
    rw [P.groundNMFS.mem_antiTheorems_iff] at hanti
    obtain ⟨Tⱼ, hreach, hTⱼ_stay⟩ := P.groundNMFS.holds_iff.mp hanti P.wfsTrue hWFS_state
    exact hTⱼ_stay Tⱼ (P.groundNMFS.reachable_refl Tⱼ) ((hstay Tⱼ hreach).1 ht)
  · intro hf
    have hdb : P.groundNMFS.ModalSat P.groundNMFS.axioms (.diamond (.box (.negAtom t))) := by
      rw [NMFS.modalSat_diamond]
      refine ⟨P.wfsTrue, hWFS_reach, ?_⟩
      rw [NMFS.modalSat_box]
      intro T' hT'
      rw [NMFS.modalSat_negAtom]
      intro ht'
      exact hf ((hstay T' hT').2 ht')
    refine ⟨hdb, fun hthm ↦ ?_⟩
    rw [P.groundNMFS.mem_theorems_iff] at hthm
    obtain ⟨Tⱼ, hreach, hTⱼ_stay⟩ := P.groundNMFS.holds_iff.mp hthm P.wfsTrue hWFS_state
    exact hf ((hstay Tⱼ hreach).2 (hTⱼ_stay Tⱼ (P.groundNMFS.reachable_refl Tⱼ)))

/-- Corollary of Theorem `thm:wfs` for any normal logic program over a finite Herbrand base. -/
theorem thm_wfs_finite [Finite H] (t : H) :
    (t ∈ P.wfsTrue → t ∉ P.groundNMFS.antiTheorems) ∧
    (t ∈ P.wfsFalse → t ∉ P.groundNMFS.theorems) :=
  let h := P.thm_wfs (Set.toFinite P.wfsTrue) t
  ⟨fun ht ↦ (h.1 ht).2, fun hf ↦ (h.2 hf).2⟩

/-! ### 4. Stable Model Semantics Compatibility (Theorem `thm:stable`, `main.tex:947-971`) -/

/-- A subset `M ⊆ H` is a Gelfond–Lifschitz stable model of `P` iff `M = lfp(T_{P^M})`. -/
def IsStableModel (M : Set H) : Prop :=
  M = P.gamma M

/-- Every stable model `M` (finite or infinite) is unchanged by every ground rewrite rule `w_a`
(`main.tex:960-968`). -/
theorem isStableModel_groundRewrite_eq {M : Set H} (hM : P.IsStableModel M) (a : H) :
    P.groundRewrite a M = M := by
  have hfp : M = P.reductOp M M := by
    conv_lhs => rw [hM]
    rw [gamma, ← (P.reductOp M).map_lfp, ← gamma, ← hM]
  ext x
  rw [P.mem_groundRewrite_iff]
  constructor
  · rintro (⟨rfl, r, hr, rfl, hpos, hneg⟩ | ⟨_, hxM⟩)
    · rw [hfp]
      exact ⟨r, hr, rfl, hpos, hneg⟩
    · exact hxM
  · intro hxM
    by_cases hxa : x = a
    · refine Or.inl ⟨hxa, ?_⟩
      subst hxa
      rw [hfp] at hxM
      rcases hxM with ⟨r, hr, rfl, hpos, hneg⟩
      exact ⟨r, hr, rfl, hpos, hneg⟩
    · exact Or.inr ⟨hxa, hxM⟩

/-- **Theorem `thm:stable`** (`main.tex:951-956`, with finiteness hypothesis `M.Finite` needed for
reachability of `M`; see `thm_stable_infinite_counterexample`): every finite stable model `M` of
`P` is a fixpoint and hence a static interpretation of `P.groundNMFS`. -/
theorem thm_stable {M : Set H} (hM : P.IsStableModel M) (hfin : M.Finite) :
    P.groundNMFS.IsFixpoint M ∧ P.groundNMFS.IsStaticInterp M := by
  have hstate : P.groundNMFS.IsState M :=
    P.isState_of_eq_gamma_of_finite hM Set.Subset.rfl hfin
  have hfix : P.groundNMFS.IsFixpoint M := by
    rw [P.groundNMFS.isFixpoint_iff]
    refine ⟨hstate, fun w hw ↦ ?_⟩
    rcases P.mem_groundNMFS_rules_iff.mp hw with ⟨a, rfl⟩
    exact P.isStableModel_groundRewrite_eq hM a
  exact ⟨hfix, P.groundNMFS.obs_fixpoint_is_interpretation hfix⟩

/-- Corollary of Theorem `thm:stable` for any normal logic program over a finite Herbrand base. -/
theorem thm_stable_finite [Finite H] {M : Set H} (hM : P.IsStableModel M) :
    P.groundNMFS.IsStaticInterp M :=
  (P.thm_stable hM (Set.toFinite M)).2

end NormalProgram

/-! ### 5. Infinite-Herbrand Counterexamples for Theorems `thm:wfs` and `thm:stable` -/

/-- Ground atoms for the 5-rule infinite-Herbrand counterexample to unguarded `thm:wfs`:
`a(0). a(s(X)) :- a(X). b(X) :- not a(X). bad :- b(X). bad :- bad.` -/
inductive InfWFSAtom where
  /-- Positive chain atom `a(n)`. -/
  | a (n : ℕ)
  /-- Negated witness atom `b(n)`. -/
  | b (n : ℕ)
  /-- Self-supporting atom `bad`. -/
  | bad
  deriving DecidableEq

/-- The 5-rule normal logic program over `InfWFSAtom` whose Herbrand base is infinite. -/
def infWFSProgram : NormalProgram InfWFSAtom where
  rules :=
    {⟨.a 0, ∅, ∅⟩, ⟨.bad, {.bad}, ∅⟩} ∪
    {r | ∃ n : ℕ, r = ⟨.a (n + 1), {.a n}, ∅⟩} ∪
    {r | ∃ n : ℕ, r = ⟨.b n, ∅, {.a n}⟩} ∪
    {r | ∃ n : ℕ, r = ⟨.bad, {.b n}, ∅⟩}

/-- **Counterexample to unguarded Theorem `thm:wfs` on infinite Herbrand bases**: in
`infWFSProgram`, `bad` is WFS-false (`bad ∈ wfsFalse`), yet `bad` is a DO theorem
(`bad ∈ groundNMFS.theorems`), because every finite derivation state misses some `a(n)`. -/
theorem thm_wfs_infinite_counterexample :
    InfWFSAtom.bad ∈ infWFSProgram.wfsFalse ∧
    InfWFSAtom.bad ∈ infWFSProgram.groundNMFS.theorems := by
  have ha_mem_gamma : ∀ (I : Set InfWFSAtom) (n : ℕ),
      InfWFSAtom.a n ∈ infWFSProgram.gamma I := by
    intro I n
    induction n with
    | zero =>
      rw [NormalProgram.gamma, ← (infWFSProgram.reductOp I).map_lfp]
      refine ⟨⟨.a 0, ∅, ∅⟩, ?_, rfl, by simp, by simp⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    | succ n ih =>
      rw [NormalProgram.gamma, ← (infWFSProgram.reductOp I).map_lfp]
      refine ⟨⟨.a (n + 1), {.a n}, ∅⟩, ?_, rfl, ?_, by simp⟩
      · exact Or.inl (Or.inl (Or.inr ⟨n, rfl⟩))
      · intro b hb
        simp only [Finset.mem_singleton] at hb
        subst hb
        exact ih
  have ha_wfsTrue : ∀ n : ℕ, InfWFSAtom.a n ∈ infWFSProgram.wfsTrue := by
    intro n
    rw [infWFSProgram.wfsTrue_eq_gamma_wfsPossible]
    exact ha_mem_gamma infWFSProgram.wfsPossible n
  have hposs_sub : infWFSProgram.wfsPossible ⊆ {x | ∃ n, x = .a n} := by
    rw [NormalProgram.wfsPossible, NormalProgram.gamma]
    refine OrderHom.lfp_le _ ?_
    rintro x ⟨r, hr, rfl, hpos, hneg⟩
    rcases hr with (((rfl | rfl) | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := hpos .bad (Finset.mem_singleton_self _)
      exact absurd hn (by simp)
    · exact ⟨n + 1, rfl⟩
    · exact absurd (ha_wfsTrue n) (hneg (.a n) (Finset.mem_singleton_self _))
    · obtain ⟨m, hm⟩ := hpos (.b n) (Finset.mem_singleton_self _)
      exact absurd hm (by simp)
  have hbad_false : InfWFSAtom.bad ∈ infWFSProgram.wfsFalse := by
    intro hmem
    obtain ⟨n, hn⟩ := hposs_sub hmem
    exact absurd hn (by simp)
  have hstate_fin : ∀ T, infWFSProgram.groundNMFS.IsState T → T.Finite := by
    intro T hT
    have hreach := infWFSProgram.groundNMFS.isState_iff_reachable.mp hT
    refine infWFSProgram.groundNMFS.reachable_induction
      (motive := fun U _ ↦ U.Finite) ?_ ?_ hreach
    · rw [NormalProgram.groundNMFS_axioms]
      have hsub : infWFSProgram.facts ⊆ {InfWFSAtom.a 0} := by
        rintro h ⟨r, hr, rfl, hpos, hneg⟩
        rcases hr with (((rfl | rfl) | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩
        · rfl
        · simp at hpos
        · simp at hpos
        · simp at hneg
        · simp at hpos
      exact (Set.finite_singleton _).subset hsub
    · intro b c _ hstep ih
      rcases infWFSProgram.groundNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
      rcases infWFSProgram.mem_groundNMFS_rules_iff.mp hw with ⟨x, rfl⟩
      have hsub : infWFSProgram.groundRewrite x b ⊆ insert x b := by
        intro y hy
        rw [infWFSProgram.mem_groundRewrite_iff] at hy
        rcases hy with ⟨rfl, _⟩ | ⟨_, hyb⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hyb
      exact (ih.insert x).subset hsub
  have hbad_persist : ∀ T, InfWFSAtom.bad ∈ T →
      ∀ U, infWFSProgram.groundNMFS.Reachable T U → InfWFSAtom.bad ∈ U := by
    intro T hT U hU
    refine infWFSProgram.groundNMFS.reachable_induction
      (motive := fun V _ ↦ InfWFSAtom.bad ∈ V) hT ?_ hU
    intro b c _ hstep ih
    rcases infWFSProgram.groundNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases infWFSProgram.mem_groundNMFS_rules_iff.mp hw with ⟨x, rfl⟩
    by_cases hxb : InfWFSAtom.bad = x
    · subst hxb
      rw [infWFSProgram.mem_groundRewrite_self]
      refine ⟨⟨.bad, {.bad}, ∅⟩, Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_singleton _)))),
        rfl, ?_, by simp⟩
      intro y hy
      simp only [Finset.mem_singleton] at hy
      exact hy ▸ ih
    · exact (infWFSProgram.mem_groundRewrite_of_ne hxb b).mpr ih
  have hbad_thm : InfWFSAtom.bad ∈ infWFSProgram.groundNMFS.theorems := by
    rw [NormalProgram.groundNMFS, NMFS.mem_theorems_iff, NMFS.holds_iff]
    intro Tᵢ hTᵢ
    have hfinT : Tᵢ.Finite := hstate_fin Tᵢ hTᵢ
    have hnot_all : ¬ ∀ n : ℕ, InfWFSAtom.a n ∈ Tᵢ := by
      intro hall
      have hinf : (Set.range InfWFSAtom.a).Infinite :=
        Set.infinite_range_of_injective fun _ _ h ↦ InfWFSAtom.a.inj h
      exact hinf (hfinT.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
    push Not at hnot_all
    obtain ⟨N, hN⟩ := hnot_all
    let T₁ := infWFSProgram.groundRewrite (.b N) Tᵢ
    let T₂ := infWFSProgram.groundRewrite .bad T₁
    have hstep1 : infWFSProgram.groundNMFS.Reachable Tᵢ T₁ :=
      infWFSProgram.groundNMFS.reachable_rule
        (infWFSProgram.mem_groundNMFS_rules_iff.mpr ⟨.b N, rfl⟩)
    have hstep2 : infWFSProgram.groundNMFS.Reachable T₁ T₂ :=
      infWFSProgram.groundNMFS.reachable_rule
        (infWFSProgram.mem_groundNMFS_rules_iff.mpr ⟨.bad, rfl⟩)
    have hbN_mem : InfWFSAtom.b N ∈ T₁ := by
      rw [infWFSProgram.mem_groundRewrite_self]
      refine ⟨⟨.b N, ∅, {.a N}⟩, Or.inl (Or.inr ⟨N, rfl⟩), rfl, by simp, ?_⟩
      intro c hc
      simp only [Finset.mem_singleton] at hc
      exact hc ▸ hN
    have hbad_mem : InfWFSAtom.bad ∈ T₂ := by
      rw [infWFSProgram.mem_groundRewrite_self]
      refine ⟨⟨.bad, {.b N}, ∅⟩, Or.inr ⟨N, rfl⟩, rfl, ?_, by simp⟩
      intro b hb
      simp only [Finset.mem_singleton] at hb
      exact hb ▸ hbN_mem
    exact ⟨T₂, infWFSProgram.groundNMFS.reachable_trans hstep1 hstep2,
      fun Tₖ hjk ↦ hbad_persist T₂ hbad_mem Tₖ hjk⟩
  exact ⟨hbad_false, hbad_thm⟩

/-- **Counterexample to unguarded Theorem `thm:stable` on infinite Herbrand bases**: the simple
positive program `0 ← ⊤; n + 1 ← n` over `ℕ` has `Set.univ` as a stable model, yet `Set.univ`
is not a state of derivation (every derivation state is finite) and hence not a static
interpretation of `groundNMFS`. -/
theorem thm_stable_infinite_counterexample :
    ∃ (P : NormalProgram ℕ) (M : Set ℕ),
      P.IsStableModel M ∧ ¬ P.groundNMFS.IsState M ∧ ¬ P.groundNMFS.IsStaticInterp M := by
  let P : NormalProgram ℕ := ⟨{⟨0, ∅, ∅⟩} ∪ {r | ∃ n : ℕ, r = ⟨n + 1, {n}, ∅⟩}⟩
  have hstable : P.IsStableModel Set.univ := by
    rw [NormalProgram.IsStableModel]
    symm
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro n _
    induction n with
    | zero =>
      rw [NormalProgram.gamma, ← (P.reductOp Set.univ).map_lfp]
      exact ⟨⟨0, ∅, ∅⟩, Or.inl rfl, rfl, by simp, by simp⟩
    | succ n ih =>
      rw [NormalProgram.gamma, ← (P.reductOp Set.univ).map_lfp]
      refine ⟨⟨n + 1, {n}, ∅⟩, Or.inr ⟨n, rfl⟩, rfl, ?_, by simp⟩
      intro b hb
      simp only [Finset.mem_singleton] at hb
      exact hb ▸ ih (Set.mem_univ n)
  have hfin_states : ∀ T, P.groundNMFS.IsState T → T.Finite := by
    intro T hT
    have hreach := P.groundNMFS.isState_iff_reachable.mp hT
    refine P.groundNMFS.reachable_induction (motive := fun U _ ↦ U.Finite) ?_ ?_ hreach
    · rw [NormalProgram.groundNMFS_axioms]
      have hsub : P.facts ⊆ {0} := by
        rintro h ⟨r, hr, rfl, hpos, _⟩
        rcases hr with rfl | ⟨n, rfl⟩
        · rfl
        · simp at hpos
      exact (Set.finite_singleton _).subset hsub
    · intro b c _ hstep ih
      rcases P.groundNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
      rcases P.mem_groundNMFS_rules_iff.mp hw with ⟨x, rfl⟩
      have hsub : P.groundRewrite x b ⊆ insert x b := by
        intro y hy
        rw [P.mem_groundRewrite_iff] at hy
        rcases hy with ⟨rfl, _⟩ | ⟨_, hyb⟩
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hyb
      exact (ih.insert x).subset hsub
  have hnot_state : ¬ P.groundNMFS.IsState Set.univ := fun h ↦
    Set.infinite_univ (hfin_states Set.univ h)
  exact ⟨P, Set.univ, hstable, hnot_state, fun hs ↦
    hnot_state (P.groundNMFS.isStaticInterp_iff.mp hs).1⟩

/-! ### 6. Separation Witness: Figure 4 Left Program (`main.tex:840-870`) -/

/-- The Figure 4 (left) normal logic program over `Fin 3` (`0 = a, 1 = b, 2 = c`):
`a ← ⊤`, `b ← a, ¬b`, `c ← b`, `c ← c` (`main.tex:840-870`). -/
def fig4Program : NormalProgram (Fin 3) where
  rules := {⟨0, ∅, ∅⟩, ⟨1, {0}, {1}⟩, ⟨2, {1}, ∅⟩, ⟨2, {2}, ∅⟩}

/-- **Figure 4 Separation Witness (`main.tex:840-870`)**: in `fig4Program`,
1. `c` (`2`) is a DO theorem in `fig4Program.groundNMFS`;
2. WFS leaves `c` undefined (`2 ∉ wfsTrue`, `2 ∉ wfsFalse`, `wfsValue 2 = .unknown`);
3. SMS admits no stable model at all (`∀ M, ¬ IsStableModel M`). -/
theorem fig4_selfDefeating_separation :
    (2 : Fin 3) ∈ fig4Program.groundNMFS.theorems ∧
    (2 : Fin 3) ∉ fig4Program.wfsTrue ∧
    (2 : Fin 3) ∉ fig4Program.wfsFalse ∧
    fig4Program.wfsValue (2 : Fin 3) = .unknown ∧
    (∀ M, ¬ fig4Program.IsStableModel M) := by
  -- Helper: `0 ∈ T` in every state of `fig4Program`.
  have h0_state : ∀ T, fig4Program.groundNMFS.IsState T → (0 : Fin 3) ∈ T := by
    intro T hT
    have hreach := fig4Program.groundNMFS.isState_iff_reachable.mp hT
    refine fig4Program.groundNMFS.reachable_induction
      (motive := fun U _ ↦ (0 : Fin 3) ∈ U) ?_ ?_ hreach
    · rw [NormalProgram.groundNMFS_axioms]
      exact ⟨⟨0, ∅, ∅⟩, Or.inl rfl, rfl, rfl, rfl⟩
    · intro b c _ hstep ih
      rcases fig4Program.groundNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
      rcases fig4Program.mem_groundNMFS_rules_iff.mp hw with ⟨x, rfl⟩
      by_cases hx0 : (0 : Fin 3) = x
      · subst hx0
        rw [fig4Program.mem_groundRewrite_self]
        exact ⟨⟨0, ∅, ∅⟩, Or.inl rfl, rfl, by simp, by simp⟩
      · exact (fig4Program.mem_groundRewrite_of_ne hx0 b).mpr ih
  -- Helper: once `2 ∈ T`, `2` persists in all reachable states via `c ← c`.
  have h2_persist : ∀ T, (2 : Fin 3) ∈ T →
      ∀ U, fig4Program.groundNMFS.Reachable T U → (2 : Fin 3) ∈ U := by
    intro T hT U hU
    refine fig4Program.groundNMFS.reachable_induction
      (motive := fun V _ ↦ (2 : Fin 3) ∈ V) hT ?_ hU
    intro b c _ hstep ih
    rcases fig4Program.groundNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases fig4Program.mem_groundNMFS_rules_iff.mp hw with ⟨x, rfl⟩
    by_cases hx2 : (2 : Fin 3) = x
    · subst hx2
      rw [fig4Program.mem_groundRewrite_self]
      refine ⟨⟨2, {2}, ∅⟩, Or.inr (Or.inr (Or.inr rfl)), rfl, ?_, by simp⟩
      intro y hy
      simp only [Finset.mem_singleton] at hy
      exact hy ▸ ih
    · exact (fig4Program.mem_groundRewrite_of_ne hx2 b).mpr ih
  -- 1. `2` is a DO theorem.
  have h2_thm : (2 : Fin 3) ∈ fig4Program.groundNMFS.theorems := by
    rw [NMFS.mem_theorems_iff, NMFS.holds_iff]
    intro Tᵢ hTᵢ
    have h0i : (0 : Fin 3) ∈ Tᵢ := h0_state Tᵢ hTᵢ
    by_cases h1i : (1 : Fin 3) ∈ Tᵢ
    · let T₂ := fig4Program.groundRewrite 2 Tᵢ
      have hstep : fig4Program.groundNMFS.Reachable Tᵢ T₂ :=
        fig4Program.groundNMFS.reachable_rule
          (fig4Program.mem_groundNMFS_rules_iff.mpr ⟨2, rfl⟩)
      have h2mem : (2 : Fin 3) ∈ T₂ := by
        rw [fig4Program.mem_groundRewrite_self]
        refine ⟨⟨2, {1}, ∅⟩, Or.inr (Or.inr (Or.inl rfl)), rfl, ?_, by simp⟩
        intro y hy
        simp only [Finset.mem_singleton] at hy
        exact hy ▸ h1i
      exact ⟨T₂, hstep, fun Tₖ hjk ↦ h2_persist T₂ h2mem Tₖ hjk⟩
    · let T₁ := fig4Program.groundRewrite 1 Tᵢ
      let T₂ := fig4Program.groundRewrite 2 T₁
      have hstep1 : fig4Program.groundNMFS.Reachable Tᵢ T₁ :=
        fig4Program.groundNMFS.reachable_rule
          (fig4Program.mem_groundNMFS_rules_iff.mpr ⟨1, rfl⟩)
      have hstep2 : fig4Program.groundNMFS.Reachable T₁ T₂ :=
        fig4Program.groundNMFS.reachable_rule
          (fig4Program.mem_groundNMFS_rules_iff.mpr ⟨2, rfl⟩)
      have h1mem : (1 : Fin 3) ∈ T₁ := by
        rw [fig4Program.mem_groundRewrite_self]
        refine ⟨⟨1, {0}, {1}⟩, Or.inr (Or.inl rfl), rfl, ?_, ?_⟩
        · intro y hy; simp only [Finset.mem_singleton] at hy; exact hy ▸ h0i
        · intro y hy; simp only [Finset.mem_singleton] at hy; exact hy ▸ h1i
      have h2mem : (2 : Fin 3) ∈ T₂ := by
        rw [fig4Program.mem_groundRewrite_self]
        refine ⟨⟨2, {1}, ∅⟩, Or.inr (Or.inr (Or.inl rfl)), rfl, ?_, by simp⟩
        intro y hy; simp only [Finset.mem_singleton] at hy; exact hy ▸ h1mem
      exact ⟨T₂, fig4Program.groundNMFS.reachable_trans hstep1 hstep2,
        fun Tₖ hjk ↦ h2_persist T₂ h2mem Tₖ hjk⟩
  -- Compute `gamma I`: equals `{0}` if `1 ∈ I`, and `Set.univ` if `1 ∉ I`.
  have hgamma : ∀ I : Set (Fin 3),
      ((1 : Fin 3) ∈ I → fig4Program.gamma I = {0}) ∧
      ((1 : Fin 3) ∉ I → fig4Program.gamma I = Set.univ) := by
    intro I
    constructor
    · intro h1I
      apply Set.Subset.antisymm
      · refine OrderHom.lfp_le _ ?_
        rintro x ⟨r, hr, rfl, hpos, hneg⟩
        rcases hr with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd h1I (hneg 1 (Finset.mem_singleton_self 1))
        · have h := hpos 1 (Finset.mem_singleton_self 1); simp at h
        · have h := hpos 2 (Finset.mem_singleton_self 2); simp at h
      · intro x hx
        simp only [Set.mem_singleton_iff] at hx
        subst hx
        rw [NormalProgram.gamma, ← (fig4Program.reductOp I).map_lfp]
        exact ⟨⟨0, ∅, ∅⟩, Or.inl rfl, rfl, by simp, by simp⟩
    · intro h1I
      apply Set.Subset.antisymm (Set.subset_univ _)
      have h0g : (0 : Fin 3) ∈ fig4Program.gamma I := by
        rw [NormalProgram.gamma, ← (fig4Program.reductOp I).map_lfp]
        exact ⟨⟨0, ∅, ∅⟩, Or.inl rfl, rfl, by simp, by simp⟩
      have h1g : (1 : Fin 3) ∈ fig4Program.gamma I := by
        rw [NormalProgram.gamma, ← (fig4Program.reductOp I).map_lfp]
        refine ⟨⟨1, {0}, {1}⟩, Or.inr (Or.inl rfl), rfl, ?_, ?_⟩
        · intro y hy; simp only [Finset.mem_singleton] at hy; exact hy ▸ h0g
        · intro y hy; simp only [Finset.mem_singleton] at hy; exact hy ▸ h1I
      have h2g : (2 : Fin 3) ∈ fig4Program.gamma I := by
        rw [NormalProgram.gamma, ← (fig4Program.reductOp I).map_lfp]
        refine ⟨⟨2, {1}, ∅⟩, Or.inr (Or.inr (Or.inl rfl)), rfl, ?_, by simp⟩
        intro y hy; simp only [Finset.mem_singleton] at hy; exact hy ▸ h1g
      intro x _
      fin_cases x
      · exact h0g
      · exact h1g
      · exact h2g
  -- 2. Compute `wfsTrue = {0}` and `wfsPossible = Set.univ`.
  have hwfsTrue : fig4Program.wfsTrue = {0} := by
    apply Set.Subset.antisymm
    · refine OrderHom.lfp_le _ ?_
      change fig4Program.gamma (fig4Program.gamma {0}) ⊆ {0}
      have h1not : (1 : Fin 3) ∉ ({0} : Set (Fin 3)) := by simp
      rw [(hgamma {0}).2 h1not, (hgamma Set.univ).1 (Set.mem_univ 1)]
    · intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      rw [fig4Program.wfsTrue_eq_gamma_wfsPossible]
      exact fig4Program.facts_subset_gamma _ ⟨⟨0, ∅, ∅⟩, Or.inl rfl, rfl, rfl, rfl⟩
  have hwfsPoss : fig4Program.wfsPossible = Set.univ := by
    rw [NormalProgram.wfsPossible, hwfsTrue]
    exact (hgamma {0}).2 (by simp)
  have h2_nt : (2 : Fin 3) ∉ fig4Program.wfsTrue := by rw [hwfsTrue]; simp
  have h2_nf : (2 : Fin 3) ∉ fig4Program.wfsFalse := by
    rw [NormalProgram.wfsFalse, hwfsPoss]; simp
  have hval : fig4Program.wfsValue (2 : Fin 3) = .unknown := by
    classical
    simp [NormalProgram.wfsValue, h2_nt, h2_nf]
  -- 3. No stable model exists.
  have hno_stable : ∀ M, ¬ fig4Program.IsStableModel M := by
    intro M hM
    rw [NormalProgram.IsStableModel] at hM
    by_cases h1M : (1 : Fin 3) ∈ M
    · rw [(hgamma M).1 h1M] at hM
      rw [hM] at h1M
      simp at h1M
    · rw [(hgamma M).2 h1M] at hM
      exact h1M (hM ▸ Set.mem_univ 1)
  exact ⟨h2_thm, h2_nt, h2_nf, hval, hno_stable⟩

/-- Non-degenerate finite Win-Move witness (`main.tex:919-926`) on a 2-step chain `0 → 1 → 2`
(`win(0) ← ¬win(1)`, `win(1) ← ¬win(2)`): witnesses both `NormalProgram.thm_wfs_finite`
(with nonempty `wfsTrue = {1}` and nonempty `wfsFalse = {0, 2}`) and
`NormalProgram.thm_stable_finite` (with unique stable model `{1}`). -/
theorem winMove_wfs_stable_witness :
    let P : NormalProgram (Fin 3) := ⟨{⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}⟩
    (1 : Fin 3) ∈ P.wfsTrue ∧ (0 : Fin 3) ∈ P.wfsFalse ∧ (2 : Fin 3) ∈ P.wfsFalse ∧
    (1 : Fin 3) ∉ P.groundNMFS.antiTheorems ∧
    (0 : Fin 3) ∉ P.groundNMFS.theorems ∧
    P.IsStableModel {1} ∧ P.groundNMFS.IsStaticInterp {1} := by
  let P : NormalProgram (Fin 3) := ⟨{⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}⟩
  have hgamma_sub : ∀ I : Set (Fin 3), P.gamma I ⊆ {0, 1} := fun I ↦ by
    refine OrderHom.lfp_le _ ?_
    rintro x ⟨r, hr, rfl, _, _⟩
    rcases hr with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h1_gamma : ∀ I : Set (Fin 3), (2 : Fin 3) ∉ I → (1 : Fin 3) ∈ P.gamma I := fun I h2I ↦ by
    rw [NormalProgram.gamma, ← (P.reductOp I).map_lfp]
    refine ⟨⟨1, ∅, {2}⟩, Or.inr rfl, rfl, by simp, ?_⟩
    intro c hc; simp only [Finset.mem_singleton] at hc; exact hc ▸ h2I
  have hgamma_one : P.gamma {1} = {1} := by
    apply Set.Subset.antisymm
    · refine OrderHom.lfp_le _ ?_
      rintro x ⟨r, hr, rfl, _, hneg⟩
      rcases hr with rfl | rfl
      · exact absurd (Set.mem_singleton 1) (hneg 1 (Finset.mem_singleton_self 1))
      · rfl
    · intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact h1_gamma {1} (by simp)
  have h2_not_gamma : ∀ I : Set (Fin 3), (2 : Fin 3) ∉ P.gamma I := fun I h2 ↦ by
    have h := hgamma_sub I h2
    simp at h
  have h1_wfs : (1 : Fin 3) ∈ P.wfsTrue := by
    rw [P.wfsTrue_eq_gamma_wfsPossible]
    exact h1_gamma P.wfsPossible (h2_not_gamma P.wfsTrue)
  have h0_not_poss : (0 : Fin 3) ∉ P.wfsPossible := by
    intro h0
    have hsub : P.wfsPossible ⊆ {1} := by
      refine OrderHom.lfp_le _ ?_
      rintro x ⟨r, hr, rfl, _, hneg⟩
      rcases hr with rfl | rfl
      · exact absurd h1_wfs (hneg 1 (Finset.mem_singleton_self 1))
      · rfl
    have h := hsub h0
    simp at h
  have h0_false : (0 : Fin 3) ∈ P.wfsFalse := h0_not_poss
  have h2_false : (2 : Fin 3) ∈ P.wfsFalse := h2_not_gamma P.wfsTrue
  have hstable : P.IsStableModel {1} := hgamma_one.symm
  exact ⟨h1_wfs, h0_false, h2_false,
    (P.thm_wfs_finite 1).1 h1_wfs, (P.thm_wfs_finite 0).2 h0_false,
    hstable, P.thm_stable_finite hstable⟩

end Papers.arxiv_2606_02926
