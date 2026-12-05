module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Petrović, "How far is
   Kolmogorov-Loveland randomness from Martin-Löf randomness?", arXiv:2610.13585 (v1),
   https://arxiv.org/abs/2610.13585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_13585.KlrStageExits

import TauCeti.Computability.Primrec.List

/-!
# Global Dovetailed State and Computability (`arXiv:2610.13585v1`, Section 4)

Defines the global dovetailed active-stage state (`ActiveStage`, `GlobalState`, `stepActiveStage`,
`globalStep`, `globalState`), proves its computability (`computable_globalState`), and establishes
basic assignment-equivalence, pool-invariant, and disjointness lemmas used for the global tree.
-/

public section

namespace Papers.arxiv_2610_13585

open Computability InformationTheory
open scoped ENNReal

section LeafMatchingAndStagePools

/-- Equivalence of two stage leaves: equal relative word, equal `dotNu` capital, and
assignment-equivalent finite assignments. -/
def LeafMatches (l l' : StageLeaf) : Prop :=
  l'.1 = l.1 ∧ l'.2.2 = l.2.2 ∧ AssignEquiv l'.2.1 l.2.1

lemma leafMatches_def (l l' : StageLeaf) :
    LeafMatches l l' = (l'.1 = l.1 ∧ l'.2.2 = l.2.2 ∧ AssignEquiv l'.2.1 l.2.1) := by rfl

lemma leafMatches_refl (l : StageLeaf) : LeafMatches l l :=
  ⟨rfl, rfl, assignEquiv_iff.mpr fun _ ↦ Iff.rfl⟩

lemma leafMatches_symm {l₁ l₂ : StageLeaf} (h : LeafMatches l₁ l₂) :
    LeafMatches l₂ l₁ :=
  ⟨h.1.symm, h.2.1.symm,
    (assignEquiv_def _ _).mpr ⟨((assignEquiv_def _ _).mp h.2.2).2,
      ((assignEquiv_def _ _).mp h.2.2).1⟩⟩

lemma leafMatches_trans {l₁ l₂ l₃ : StageLeaf}
    (h₁ : LeafMatches l₁ l₂) (h₂ : LeafMatches l₂ l₃) : LeafMatches l₁ l₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1,
    (assignEquiv_def _ _).mpr
      ⟨((assignEquiv_def _ _).mp h₂.2.2).1.trans ((assignEquiv_def _ _).mp h₁.2.2).1,
       ((assignEquiv_def _ _).mp h₁.2.2).2.trans ((assignEquiv_def _ _).mp h₂.2.2).2⟩⟩

lemma forall₂_append {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hx _ ih => exact List.Forall₂.cons hx ih

lemma forall₂_append_left_inv {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b : List β} (h : List.Forall₂ R (a₁ ++ a₂) b) :
    ∃ b₁ b₂ : List β, b = b₁ ++ b₂ ∧ List.Forall₂ R a₁ b₁ ∧ List.Forall₂ R a₂ b₂ := by
  induction a₁ generalizing b with
  | nil => exact ⟨[], b, rfl, List.Forall₂.nil, h⟩
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      rw [List.cons_append, List.forall₂_cons] at h
      obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := ih h.2
      exact ⟨y :: b₁, b₂, rfl, List.Forall₂.cons h.1 h₁, h₂⟩

lemma forall₂_of_perm_left {α β : Type*} {R : α → β → Prop}
    {a a' : List α} {b : List β} (hp : a'.Perm a) (h : List.Forall₂ R a b) :
    ∃ b' : List β, b'.Perm b ∧ List.Forall₂ R a' b' := by
  induction hp generalizing b with
  | nil =>
    cases h
    exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
  | cons x _ ih =>
    cases h with
    | cons hx hrest =>
      obtain ⟨b', hbp, hfa⟩ := ih hrest
      exact ⟨_ :: b', List.Perm.cons _ hbp, List.Forall₂.cons hx hfa⟩
  | swap x y l =>
    cases h with
    | cons hx h1 =>
      cases h1 with
      | cons hy hrest =>
        exact ⟨_, List.Perm.swap _ _ _, List.Forall₂.cons hy (List.Forall₂.cons hx hrest)⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨b1, hp1, hf1⟩ := ih2 h
    obtain ⟨b2, hp2, hf2⟩ := ih1 hf1
    exact ⟨b2, hp2.trans hp1, hf2⟩

lemma forall₂_trans {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (hcomp : ∀ a b c, R a b → S b c → T a c)
    {xs : List α} {ys : List β} {zs : List γ}
    (h₁ : List.Forall₂ R xs ys) (h₂ : List.Forall₂ S ys zs) :
    List.Forall₂ T xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hxy _ ih =>
    cases h₂ with
    | cons hyz hrest => exact List.Forall₂.cons (hcomp _ _ _ hxy hyz) (ih hrest)

lemma nodup_map_eq_of_mem {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < (l.map f).length := by simpa using hi
  have hj' : j < (l.map f).length := by simpa using hj
  have hget : (l.map f)[i]'hi' = (l.map f)[j]'hj' := by
    simp only [List.getElem_map]
    exact heq
  have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp hget
  subst hij
  rfl

lemma LeafExpansion.replace_root_fa {u : List Bool} {fa fa' : FiniteAssignment} {d : ℚ}
    {leaves : List StageLeaf} {emits : List BetEmit}
    (h : LeafExpansion (u, fa, d) leaves emits) (heqv : AssignEquiv fa' fa) :
    ∃ leaves' : List StageLeaf,
      LeafExpansion (u, fa', d) leaves' emits ∧ List.Forall₂ LeafMatches leaves leaves' := by
  revert fa'
  generalize hroot : (u, fa, d) = root at h
  induction h generalizing u fa d with
  | leaf r =>
    intro fa' heqv
    subst hroot
    exact ⟨[(u, fa', d)], LeafExpansion.leaf _,
      List.Forall₂.cons ⟨rfl, rfl, heqv⟩ List.Forall₂.nil⟩
  | @branch u0 fa0 d0 dd0 dd1 p leaves0 leaves1 leaves emits0 emits1 emits hp hd0 hd1 hsum h0 h1
      hlp hep ih0 ih1 =>
    intro fa' heqv
    rcases Prod.mk.inj hroot with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    have hp' : p ∉ assignPos fa' := fun hmem ↦ hp (heqv.mem_assignPos_iff.mp hmem)
    have heqv0 : AssignEquiv (fa' ++ [(p, false)]) (fa ++ [(p, false)]) := by
      rw [assignEquiv_iff] at heqv ⊢
      intro pb
      simp only [List.mem_append, List.mem_singleton]
      rw [heqv pb]
    have heqv1 : AssignEquiv (fa' ++ [(p, true)]) (fa ++ [(p, true)]) := by
      rw [assignEquiv_iff] at heqv ⊢
      intro pb
      simp only [List.mem_append, List.mem_singleton]
      rw [heqv pb]
    obtain ⟨leaves0', h0', hf0⟩ := ih0 rfl heqv0
    obtain ⟨leaves1', h1', hf1⟩ := ih1 rfl heqv1
    obtain ⟨leaves', hlp', hfa'⟩ := forall₂_of_perm_left hlp (forall₂_append hf0 hf1)
    exact ⟨leaves', LeafExpansion.branch hp' hd0 hd1 hsum h0' h1' hlp' hep, hfa'⟩

lemma stageFMinus_and_FCirc_poolInv (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageFMinus c capF capR n) ∧ LeafPoolInv (stageFCirc c capF capR n) := by
  suffices h : ∀ k : ℕ, LeafPoolInv (stageFMinus c capF capR k) by
    have hstep := stageStep_leafExpansion_F c hF hFR n
    have hbind := leafPoolInv_bind_list (h n) hstep.1
    exact ⟨h n, (leafPoolInv_of_perm_append hbind.1 hstep.2.1).2⟩
  intro k
  induction k with
  | zero =>
    rw [stageFMinus_zero, leafPoolInv_def]
    refine ⟨by simp, fun l₁ h₁ l₂ h₂ _ ↦ by rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂],
      fun l hl ↦ by
        rw [List.mem_singleton.mp hl]
        exact ⟨nodup_assignPos_stringAssign c, by rw [stageNuF_def]; positivity⟩,
      fun l₁ h₁ l₂ h₂ hne ↦ by
        rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂] at hne; exact absurd rfl hne⟩
  | succ k ih =>
    have hstep := stageStep_leafExpansion_F c hF hFR k
    have hbind := leafPoolInv_bind_list ih hstep.1
    exact (leafPoolInv_of_perm_append hbind.1 hstep.2.1).1

lemma stageRMinus_and_RCirc_poolInv (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    LeafPoolInv (stageRMinus c capF capR n) ∧ LeafPoolInv (stageRCirc c capF capR n) := by
  have hR : 0 < capR := hF.trans_le hFR
  suffices h : ∀ k : ℕ, LeafPoolInv (stageRMinus c capF capR k) by
    have hstep := stageStep_leafExpansion_R c hF hFR n
    have hbind := leafPoolInv_bind_list (h n) hstep.1
    exact ⟨h n, (leafPoolInv_of_perm_append hbind.1 hstep.2.1).2⟩
  intro k
  induction k with
  | zero =>
    rw [stageRMinus_zero, leafPoolInv_def]
    refine ⟨by simp, fun l₁ h₁ l₂ h₂ _ ↦ by rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂],
      fun l hl ↦ by
        rw [List.mem_singleton.mp hl]
        exact ⟨nodup_assignPos_stringAssign c, by rw [stageNuR_def]; positivity⟩,
      fun l₁ h₁ l₂ h₂ hne ↦ by
        rw [List.mem_singleton.mp h₁, List.mem_singleton.mp h₂] at hne; exact absurd rfl hne⟩
  | succ k ih =>
    have hstep := stageStep_leafExpansion_R c hF hFR k
    have hbind := leafPoolInv_bind_list ih hstep.1
    exact (leafPoolInv_of_perm_append hbind.1 hstep.2.1).1

lemma stageExits_eq_stageMakeExits (c : List Bool) (capF capR : ℚ) (n : ℕ) :
    stageExits c capF capR n =
      stageMakeExits (stageGrid c capF capR n) (stageEtaF capF) (stageEtaR capR)
        (stageFCirc c capF capR n) (stageRCirc c capF capR n) := by
  simp only [stageExits_def, stageStep_def, stageStepWithWord_def, stagePhaseC_def,
    stageGrid_def, stageZ_def, stageFCirc_def, stageRCirc_def, stageFPrime_def,
    stageFPlus_def, stageRPrime_def, stageRPlus_def, stageFMinus_def, stageRMinus_def]

lemma stageFCirc_forall₂_stageExits (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    List.Forall₂ (fun fCirc ex ↦
      ex.1 = fCirc.1 ∧ AssignEquiv fCirc.2.1 (stringAssign ex.2.2.1) ∧
        ex.2.2.2.1 = stageEtaF capF + fCirc.2.2)
      (stageFCirc c capF capR n) (stageExits c capF capR n) := by
  have hlem := lemma_FR_exit_seqs c hF hFR n
  have hnd_ex := stageExits_nodup_fst c hF hFR n
  rw [stageExits_eq_stageMakeExits, stageMakeExits_def]
  suffices h : ∀ xs : List StageLeaf, (∀ fCirc ∈ xs, fCirc ∈ stageFCirc c capF capR n) →
      List.Forall₂ (fun fCirc ex ↦
        ex.1 = fCirc.1 ∧ AssignEquiv fCirc.2.1 (stringAssign ex.2.2.1) ∧
          ex.2.2.2.1 = stageEtaF capF + fCirc.2.2)
        xs (xs.flatMap fun fCirc ↦ Option.casesOn
          ((stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1)) []
          fun rCirc ↦ [(fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
            stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2)]) from
    h (stageFCirc c capF capR n) fun _ hx ↦ hx
  intro xs hxs
  induction xs with
  | nil => simp
  | cons fCirc rest ih =>
    have hf := hxs fCirc List.mem_cons_self
    obtain ⟨r₀, hr₀, c', _, _, heqv_f, heqv_r, _, _, _, hex₀⟩ := hlem.2.2.1 fCirc hf
    have heqv_fr : AssignEquiv fCirc.2.1 r₀.2.1 := (assignEquiv_def _ _).mpr
      ⟨((assignEquiv_def _ _).mp heqv_f).1.trans ((assignEquiv_def _ _).mp heqv_r).2,
       ((assignEquiv_def _ _).mp heqv_r).1.trans ((assignEquiv_def _ _).mp heqv_f).2⟩
    obtain ⟨rCirc, hr_some⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r : StageLeaf ↦ assignEquivBool fCirc.2.1 r.2.1)).mpr
        ⟨r₀, hr₀, assignEquivBool_eq_true_iff.mpr heqv_fr⟩)
    let ex₁ : StageExit := (fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
      stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2)
    have hex₁ : ex₁ ∈ stageExits c capF capR n := by
      rw [stageExits_eq_stageMakeExits, stageMakeExits_def, List.mem_flatMap]
      exact ⟨fCirc, hf, by simp [hr_some, ex₁]⟩
    have heq_ex : ex₁ = (fCirc.1, r₀.1, c', stageEtaF capF + fCirc.2.2,
        stageEtaR capR + r₀.2.2) :=
      nodup_map_eq_of_mem hnd_ex hex₁ hex₀ rfl
    have hc'_eq : wordOfAssign (stageGrid c capF capR n) fCirc.2.1 = c' := by
      have := congr_arg (fun ex : StageExit ↦ ex.2.2.1) heq_ex
      exact this
    simp only [List.flatMap_cons, hr_some, List.singleton_append]
    exact List.Forall₂.cons ⟨rfl, hc'_eq ▸ heqv_f, rfl⟩
      (ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))

lemma stageRCirc_forall₂_stageExits (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) (n : ℕ) :
    ∃ rList : List StageLeaf, rList.Perm (stageRCirc c capF capR n) ∧
      List.Forall₂ (fun rCirc ex ↦
        ex.2.1 = rCirc.1 ∧ AssignEquiv rCirc.2.1 (stringAssign ex.2.2.1) ∧
          ex.2.2.2.2 = stageEtaR capR + rCirc.2.2)
        rList (stageExits c capF capR n) := by
  have hlem := lemma_FR_exit_seqs c hF hFR n
  have hpool_f := (stageFMinus_and_FCirc_poolInv c hF hFR n).2
  have hpool_r := (stageRMinus_and_RCirc_poolInv c hF hFR n).2
  rw [leafPoolInv_def] at hpool_f hpool_r
  have hnd_ex := stageExits_nodup_fst c hF hFR n
  let rOf : StageLeaf → List StageLeaf := fun fCirc ↦
    Option.casesOn ((stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1))
      [] fun rCirc ↦ [rCirc]
  let rList : List StageLeaf := (stageFCirc c capF capR n).flatMap rOf
  have hfind_each : ∀ fCirc ∈ stageFCirc c capF capR n,
      ∃ rCirc ∈ stageRCirc c capF capR n,
        (stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1) = some rCirc ∧
        AssignEquiv fCirc.2.1 rCirc.2.1 ∧
        AssignEquiv rCirc.2.1 (stringAssign (wordOfAssign (stageGrid c capF capR n) fCirc.2.1)) ∧
        (fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
          stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2) ∈ stageExits c capF capR n := by
    intro fCirc hf
    obtain ⟨r₀, hr₀, c', _, _, heqv_f, heqv_r, _, _, _, hex₀⟩ := hlem.2.2.1 fCirc hf
    have heqv_fr : AssignEquiv fCirc.2.1 r₀.2.1 := (assignEquiv_def _ _).mpr
      ⟨((assignEquiv_def _ _).mp heqv_f).1.trans ((assignEquiv_def _ _).mp heqv_r).2,
       ((assignEquiv_def _ _).mp heqv_r).1.trans ((assignEquiv_def _ _).mp heqv_f).2⟩
    obtain ⟨rCirc, hr_some⟩ := Option.isSome_iff_exists.mp
      ((List.find?_isSome (p := fun r : StageLeaf ↦ assignEquivBool fCirc.2.1 r.2.1)).mpr
        ⟨r₀, hr₀, assignEquivBool_eq_true_iff.mpr heqv_fr⟩)
    have htrue : assignEquivBool fCirc.2.1 rCirc.2.1 = true :=
      List.find?_some (p := fun r : StageLeaf ↦ assignEquivBool fCirc.2.1 r.2.1) hr_some
    have heqv_fc_rc : AssignEquiv fCirc.2.1 rCirc.2.1 := assignEquivBool_eq_true_iff.mp htrue
    let ex₁ : StageExit := (fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
      stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2)
    have hex₁ : ex₁ ∈ stageExits c capF capR n := by
      rw [stageExits_eq_stageMakeExits, stageMakeExits_def, List.mem_flatMap]
      exact ⟨fCirc, hf, by simp [hr_some, ex₁]⟩
    have heq_ex := nodup_map_eq_of_mem hnd_ex hex₁ hex₀ rfl
    have hc'_eq : wordOfAssign (stageGrid c capF capR n) fCirc.2.1 = c' :=
      congr_arg (fun ex : StageExit ↦ ex.2.2.1) heq_ex
    have heqv_rc_c' : AssignEquiv rCirc.2.1 (stringAssign (wordOfAssign (stageGrid c capF capR n)
        fCirc.2.1)) := by
      rw [hc'_eq]
      exact (assignEquiv_def _ _).mpr
        ⟨((assignEquiv_def _ _).mp heqv_fc_rc).2.trans ((assignEquiv_def _ _).mp heqv_f).1,
         ((assignEquiv_def _ _).mp heqv_f).2.trans ((assignEquiv_def _ _).mp heqv_fc_rc).1⟩
    exact ⟨rCirc, List.mem_of_find?_eq_some hr_some, hr_some, heqv_fc_rc, heqv_rc_c', hex₁⟩
  have hnd_r : (stageRCirc c capF capR n).Nodup := List.Nodup.of_map Prod.fst hpool_r.1
  have hnd_rList : rList.Nodup := by
    have hnd_f : (stageFCirc c capF capR n).Nodup := List.Nodup.of_map Prod.fst hpool_f.1
    rw [List.nodup_flatMap]
    refine ⟨fun f hf ↦ ?_, ?_⟩
    · obtain ⟨rCirc, _, hr_some, _⟩ := hfind_each f hf
      simp [rOf, hr_some]
    · refine (List.nodup_iff_pairwise_ne.mp hnd_f).imp_of_mem fun {f₁ f₂} hf₁ hf₂ hne ↦ ?_
      intro r hr₁ hr₂
      obtain ⟨r₁, _, hrs₁, heq₁, _⟩ := hfind_each f₁ hf₁
      obtain ⟨r₂, _, hrs₂, heq₂, _⟩ := hfind_each f₂ hf₂
      simp only [rOf, hrs₁, hrs₂, List.mem_singleton] at hr₁ hr₂
      subst hr₁ hr₂
      obtain ⟨α, hα⟩ := nonempty_assignCyl_iff_isSelfConsistent.mpr
        (isSelfConsistent_of_nodup_assignPos (hpool_f.2.2.1 f₁ hf₁).1)
      have hα₂ : α ∈ assignCyl f₂.2.1 :=
        heq₂.assignCyl_eq ▸ heq₁.assignCyl_eq.symm ▸ hα
      exact Set.disjoint_left.mp (hpool_f.2.2.2 f₁ hf₁ f₂ hf₂ hne) hα hα₂
  have hext : ∀ r : StageLeaf, r ∈ rList ↔ r ∈ stageRCirc c capF capR n := fun r ↦ by
    constructor
    · intro hr
      rw [List.mem_flatMap] at hr
      obtain ⟨f, hf, hrf⟩ := hr
      obtain ⟨rCirc, hrCirc, hrs, _⟩ := hfind_each f hf
      simp only [rOf, hrs, List.mem_singleton] at hrf
      exact hrf ▸ hrCirc
    · intro hr
      obtain ⟨f, hf, heqv_fr⟩ := hlem.2.2.2.1 r hr
      obtain ⟨rCirc, hrCirc, hrs, heq_f_rc, _⟩ := hfind_each f hf
      have hr_eq : rCirc = r := by
        by_contra hne
        obtain ⟨α, hα⟩ := nonempty_assignCyl_iff_isSelfConsistent.mpr
          (isSelfConsistent_of_nodup_assignPos (hpool_r.2.2.1 r hr).1)
        have hα_rc : α ∈ assignCyl rCirc.2.1 :=
          heq_f_rc.assignCyl_eq ▸ heqv_fr.assignCyl_eq.symm ▸ hα
        exact Set.disjoint_left.mp (hpool_r.2.2.2 rCirc hrCirc r hr hne) hα_rc hα
      subst hr_eq
      rw [List.mem_flatMap]
      exact ⟨f, hf, by simp [rOf, hrs]⟩
  refine ⟨rList, (List.perm_ext_iff_of_nodup hnd_rList hnd_r).mpr hext, ?_⟩
  rw [stageExits_eq_stageMakeExits, stageMakeExits_def]
  suffices h : ∀ xs : List StageLeaf, (∀ fCirc ∈ xs, fCirc ∈ stageFCirc c capF capR n) →
      List.Forall₂ (fun rCirc ex ↦
        ex.2.1 = rCirc.1 ∧ AssignEquiv rCirc.2.1 (stringAssign ex.2.2.1) ∧
          ex.2.2.2.2 = stageEtaR capR + rCirc.2.2)
        (xs.flatMap rOf)
        (xs.flatMap fun fCirc ↦ Option.casesOn
          ((stageRCirc c capF capR n).find? (fun r ↦ assignEquivBool fCirc.2.1 r.2.1)) []
          fun rCirc ↦ [(fCirc.1, rCirc.1, wordOfAssign (stageGrid c capF capR n) fCirc.2.1,
            stageEtaF capF + fCirc.2.2, stageEtaR capR + rCirc.2.2)]) from
    h (stageFCirc c capF capR n) fun _ hx ↦ hx
  intro xs hxs
  induction xs with
  | nil => simp
  | cons fCirc rest ih =>
    have hf := hxs fCirc List.mem_cons_self
    obtain ⟨rCirc, _, hrs, _, heqv_rc, _⟩ := hfind_each fCirc hf
    simp only [List.flatMap_cons, rOf, hrs, List.singleton_append]
    exact List.Forall₂.cons ⟨rfl, heqv_rc, rfl⟩
      (ih fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))

lemma disjoint_stageFMinus_stageWord (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) {n m : ℕ} (hnm : n < m) {f : StageLeaf}
    (hf : f ∈ stageFMinus c capF capR m) :
    Disjoint (assignCyl f.2.1) (paperEncoding.set (stageWord c capF capR n)) := by
  have hstep1 : ∀ {k : ℕ}, ∀ f' ∈ stageFMinus c capF capR (k + 1),
      Disjoint (assignCyl f'.2.1) (paperEncoding.set (stageWord c capF capR k)) := by
    intro k f' hf'
    rw [stageFMinus_succ, stageFPrime_def, stagePhaseF_def, List.mem_flatMap] at hf'
    obtain ⟨res, hres, hf'_res⟩ := hf'
    obtain ⟨f0, _, rfl⟩ := List.mem_map.mp hres
    rw [paperEncoding_set_eq_assignCyl]
    by_cases hc : AssignConsistent f0.2.1 (encAssign (stageWord c capF capR k))
    · rw [phaseFOnLeaf_of_consistent hc] at hf'_res
      set missing := ((encAssign (stageWord c capF capR k)).drop (stageAnchor c).length).filter
        (fun pb ↦ !hasPos f0.2.1 pb.1)
      obtain ⟨j, hj, hfa', _⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 f' hf'_res
      rw [Set.disjoint_left]
      intro α hα1 hα2
      have h1 := mem_assignCyl_iff.mp hα1 (missing[j].1, !missing[j].2)
        (by rw [hfa']; exact List.mem_append_right _ (List.mem_singleton_self _))
      have h2 := mem_assignCyl_iff.mp hα2 missing[j]
        ((List.drop_sublist _ _).subset (List.mem_filter.mp (List.getElem_mem hj)).1)
      have h3 : (!missing[j].2) = missing[j].2 := h1.symm.trans h2
      cases hv : missing[j].2 <;> simp [hv] at h3
    · rw [phaseFOnLeaf_of_not_consistent hc, List.mem_singleton] at hf'_res
      subst hf'_res
      exact disjoint_assignCyl_of_not_assignConsistent hc
  have hanc : ∀ {k r : ℕ}, k ≤ r → ∀ g ∈ stageFMinus c capF capR r,
      ∃ g₀ ∈ stageFMinus c capF capR k, AssignRefines g.2.1 g₀.2.1 := by
    intro k r hkr
    induction hkr with
    | refl => exact fun g hg ↦ ⟨g, hg, assignRefines_iff.mpr fun _ h ↦ h⟩
    | @step r hkr ih =>
      intro g hg
      have hstep := stageStep_leafExpansion_F c hF hFR r
      have hpool := (stageFMinus_and_FCirc_poolInv c hF hFR r).1
      rw [leafPoolInv_def] at hpool
      have hg_flat : g ∈ (stageFMinus c capF capR r).flatMap (fun fMinus ↦
          let res := phaseFOnLeaf (encAssign (stageWord c capF capR r))
            (stageAnchor c).length fMinus
          res.1 ++ ((res.2.1.map (phaseCOnFLeaf (stageGrid c capF capR r)
            (stageZ c capF capR r))).flatMap Prod.fst)) :=
        hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ hg)
      obtain ⟨l, hl, hgl⟩ := List.mem_flatMap.mp hg_flat
      have href := ((hstep.1 l hl).mem_leaves_props (hpool.2.2.1 l hl).1
        (hpool.2.2.1 l hl).2 hgl).2.2.1
      obtain ⟨g₀, hg₀, href₀⟩ := ih l hl
      exact ⟨g₀, hg₀, href.trans href₀⟩
  obtain ⟨f', hf', href⟩ := hanc hnm f hf
  exact Disjoint.mono_left href.assignCyl_subset (hstep1 f' hf')

lemma disjoint_stageRMinus_stageWord (c : List Bool) {capF capR : ℚ} (hF : 0 < capF)
    (hFR : capF ≤ capR) {n m : ℕ} (hnm : n < m) {r : StageLeaf}
    (hr : r ∈ stageRMinus c capF capR m) :
    Disjoint (assignCyl r.2.1) (paperEncoding.set (stageWord c capF capR n)) := by
  have hstep1 : ∀ {k : ℕ}, ∀ r' ∈ stageRMinus c capF capR (k + 1),
      Disjoint (assignCyl r'.2.1) (paperEncoding.set (stageWord c capF capR k)) := by
    intro k r' hr'
    rw [stageRMinus_succ, stageRPrime_def] at hr'
    dsimp only at hr'
    rw [stagePhaseR_def, List.mem_flatMap] at hr'
    obtain ⟨res, hres, hr'_res⟩ := hr'
    obtain ⟨r0, _, rfl⟩ := List.mem_map.mp hres
    rw [paperEncoding_set_eq_assignCyl]
    let s := stageAnchor c
    let s_k := stageWord c capF capR k
    let e_k := encAssign s_k
    let vAnc := s_k.getD s.length false
    by_cases hc : AssignConsistent r0.2.1 e_k
    · rw [phaseROnLeaf_of_consistent hc] at hr'_res
      dsimp only at hr'_res
      set missing := (e_k.drop (s.length + 1)).filter (fun pb ↦ !hasPos r0.2.1 pb.1)
      set rr := phaseRHighBranch r0.1 r0.2.1 r0.2.2 missing
      obtain ⟨_, hr1_eq, _, _, _⟩ := phaseRHighBranch_eq r0.1 r0.2.1 r0.2.2 missing
      have hdisj_high : ∀ l ∈ rr.1, Disjoint (assignCyl l.2.1) (assignCyl e_k) := fun l hl ↦ by
        rw [hr1_eq] at hl
        obtain ⟨j, hj, hfa, _⟩ := (phaseFBranch_leaves_spec _ _ _ _).1 l hl
        rw [Set.disjoint_left]
        intro α hα1 hα2
        have h1 := mem_assignCyl_iff.mp hα1 (missing[j].1, !missing[j].2)
          (by rw [hfa]; exact List.mem_append_right _ (List.mem_singleton_self _))
        have h2 := mem_assignCyl_iff.mp hα2 missing[j]
          ((List.drop_sublist _ _).subset (List.mem_filter.mp (List.getElem_mem hj)).1)
        have h3 : (!missing[j].2) = missing[j].2 := h1.symm.trans h2
        cases hv : missing[j].2 <;> simp [hv] at h3
      by_cases hp : encPos s ∈ assignPos rr.2.1.2.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hr'_res
        exact hdisj_high r' hr'_res
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp] at hr'_res
        rcases List.mem_append.mp hr'_res with hl | hsing
        · exact hdisj_high r' hl
        · rw [List.mem_singleton.mp hsing]
          have hsn_ext := stageWord_ext (c := c) hF hFR k
          have hbit_eq : vAnc = s_k[s.length]'hsn_ext.2 := by
            dsimp only [vAnc]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsn_ext.2, Option.getD_some]
          have hs_take : s_k.take s.length = s := by
            obtain ⟨t, ht⟩ := hsn_ext.1; dsimp only [s, s_k]; rw [← ht, List.take_left' rfl]
          have hmem2 : (encPos s, vAnc) ∈ e_k := by
            have h0 := mem_encAssign_iff.mpr ⟨s.length, hsn_ext.2, rfl, rfl⟩
            dsimp only [e_k, s_k] at h0 ⊢
            rwa [hs_take, ← hbit_eq] at h0
          rw [Set.disjoint_left]
          intro α hα1 hα2
          have h1 := mem_assignCyl_iff.mp hα1 (encPos s, !vAnc)
            (List.mem_append_right _ (List.mem_singleton_self _))
          have h2 := mem_assignCyl_iff.mp hα2 (encPos s, vAnc) hmem2
          have h3 : (!vAnc) = vAnc := h1.symm.trans h2
          cases hv : vAnc <;> simp [hv] at h3
    · rw [phaseROnLeaf_of_not_consistent hc, List.mem_singleton] at hr'_res
      subst hr'_res
      exact disjoint_assignCyl_of_not_assignConsistent hc
  have hanc : ∀ {k q : ℕ}, k ≤ q → ∀ g ∈ stageRMinus c capF capR q,
      ∃ g₀ ∈ stageRMinus c capF capR k, AssignRefines g.2.1 g₀.2.1 := by
    intro k q hkq
    induction hkq with
    | refl => exact fun g hg ↦ ⟨g, hg, assignRefines_iff.mpr fun _ h ↦ h⟩
    | @step q hkq ih =>
      intro g hg
      have hstep := stageStep_leafExpansion_R c hF hFR q
      have hpool := (stageRMinus_and_RCirc_poolInv c hF hFR q).1
      rw [leafPoolInv_def] at hpool
      have hg_flat : g ∈ (stageRMinus c capF capR q).flatMap (fun rMinus ↦
          let s := stageAnchor c
          let s_q := stageWord c capF capR q
          let res := phaseROnLeaf (encAssign s_q) s.length (encPos s)
            (s_q.getD s.length false) rMinus
          res.1 ++ ((res.2.1.map (phaseCOnRLeaf (stageGrid c capF capR q))).flatMap Prod.fst)) :=
        hstep.2.1.symm.mem_iff.mp (List.mem_append_left _ hg)
      obtain ⟨l, hl, hgl⟩ := List.mem_flatMap.mp hg_flat
      have href := ((hstep.1 l hl).mem_leaves_props (hpool.2.2.1 l hl).1
        (hpool.2.2.1 l hl).2 hgl).2.2.1
      obtain ⟨g₀, hg₀, href₀⟩ := ih l hl
      exact ⟨g₀, hg₀, href.trans href₀⟩
  obtain ⟨r', hr', href⟩ := hanc hnm r hr
  exact Disjoint.mono_left href.assignCyl_subset (hstep1 r' hr')

end LeafMatchingAndStagePools

section GlobalConstruction

/-- State of an active stage in the global dovetailed construction:
`(a₀, b₀, c, capA, capB, iter, st)`. -/
abbrev ActiveStage := List Bool × List Bool × List Bool × ℚ × ℚ × ℕ × StageState

/-- Global tree state across all spawned active stages and emitted bets for `A` and `B`:
`(stages, emitsA, emitsB)`. -/
abbrev GlobalState := List ActiveStage × List BetEmit × List BetEmit

/-- Shift a `StageLeaf` by prefix word `w₀` and base `eta` capital. -/
def shiftLeaf (w₀ : List Bool) (eta : ℚ) (l : StageLeaf) : StageLeaf :=
  (w₀ ++ l.1, l.2.1, eta + l.2.2)

lemma shiftLeaf_def (w₀ : List Bool) (eta : ℚ) (l : StageLeaf) :
    shiftLeaf w₀ eta l = (w₀ ++ l.1, l.2.1, eta + l.2.2) := by rfl

/-- Shift a `BetEmit` by prefix word `w₀` and base `eta` capital. -/
def shiftEmit (w₀ : List Bool) (eta : ℚ) (e : BetEmit) : BetEmit :=
  (w₀ ++ e.1, e.2.1, eta + e.2.2.1, eta + e.2.2.2)

lemma shiftEmit_def (w₀ : List Bool) (eta : ℚ) (e : BetEmit) :
    shiftEmit w₀ eta e = (w₀ ++ e.1, e.2.1, eta + e.2.2.1, eta + e.2.2.2) := by rfl

/-- Initial `StageState` for a stage on `(c, capA, capB)`. -/
def initStageState (c : List Bool) (capA capB : ℚ) : StageState :=
  let capF := if capA ≤ capB then capA else capB
  let capR := if capA ≤ capB then capB else capA
  ([([], stringAssign c, stageNuF capF)], [([], stringAssign c, stageNuR capR)])

lemma initStageState_def (c : List Bool) (capA capB : ℚ) :
    initStageState c capA capB =
      let capF := if capA ≤ capB then capA else capB
      let capR := if capA ≤ capB then capB else capA
      ([([], stringAssign c, stageNuF capF)], [([], stringAssign c, stageNuR capR)]) := by rfl

/-- Child `ActiveStage` spawned from an exiting pair `ex`. -/
def spawnStage (a₀ b₀ : List Bool) (isAB : Bool) (ex : StageExit) : ActiveStage :=
  if isAB then
    let a' := a₀ ++ ex.1
    let b' := b₀ ++ ex.2.1
    let c' := ex.2.2.1
    let capA' := ex.2.2.2.1
    let capB' := ex.2.2.2.2
    (a', b', c', capA', capB', 0, initStageState c' capA' capB')
  else
    let a' := a₀ ++ ex.2.1
    let b' := b₀ ++ ex.1
    let c' := ex.2.2.1
    let capA' := ex.2.2.2.2
    let capB' := ex.2.2.2.1
    (a', b', c', capA', capB', 0, initStageState c' capA' capB')

lemma spawnStage_def (a₀ b₀ : List Bool) (isAB : Bool) (ex : StageExit) :
    spawnStage a₀ b₀ isAB ex =
      (if isAB then
        (a₀ ++ ex.1, b₀ ++ ex.2.1, ex.2.2.1, ex.2.2.2.1, ex.2.2.2.2, 0,
          initStageState ex.2.2.1 ex.2.2.2.1 ex.2.2.2.2)
      else
        (a₀ ++ ex.2.1, b₀ ++ ex.1, ex.2.2.1, ex.2.2.2.2, ex.2.2.2.1, 0,
          initStageState ex.2.2.1 ex.2.2.2.2 ex.2.2.2.1)) := by rfl

/-- Advance one iteration of a single `ActiveStage`, returning the updated stage, shifted emits
for `A` and `B`, and newly spawned child stages. -/
def stepActiveStage (stg : ActiveStage) :
    ActiveStage × List BetEmit × List BetEmit × List ActiveStage :=
  let a₀ := stg.1
  let b₀ := stg.2.1
  let c := stg.2.2.1
  let capA := stg.2.2.2.1
  let capB := stg.2.2.2.2.1
  let iter := stg.2.2.2.2.2.1
  let st := stg.2.2.2.2.2.2
  let isAB := decide (capA ≤ capB)
  let capF := if isAB then capA else capB
  let capR := if isAB then capB else capA
  let res := stageStep c capF capR iter st
  let stg' := (a₀, b₀, c, capA, capB, iter + 1, (res.1, res.2.1))
  let emF := res.2.2.1.map (shiftEmit (if isAB then a₀ else b₀) (stageEtaF capF))
  let emR := res.2.2.2.1.map (shiftEmit (if isAB then b₀ else a₀) (stageEtaR capR))
  let emA := if isAB then emF else emR
  let emB := if isAB then emR else emF
  let children := res.2.2.2.2.map (spawnStage a₀ b₀ isAB)
  (stg', emA, emB, children)

lemma stepActiveStage_def (stg : ActiveStage) :
    stepActiveStage stg =
      let a₀ := stg.1
      let b₀ := stg.2.1
      let c := stg.2.2.1
      let capA := stg.2.2.2.1
      let capB := stg.2.2.2.2.1
      let iter := stg.2.2.2.2.2.1
      let st := stg.2.2.2.2.2.2
      let isAB := decide (capA ≤ capB)
      let capF := if isAB then capA else capB
      let capR := if isAB then capB else capA
      let res := stageStep c capF capR iter st
      let stg' := (a₀, b₀, c, capA, capB, iter + 1, (res.1, res.2.1))
      let emF := res.2.2.1.map (shiftEmit (if isAB then a₀ else b₀) (stageEtaF capF))
      let emR := res.2.2.2.1.map (shiftEmit (if isAB then b₀ else a₀) (stageEtaR capR))
      (stg', if isAB then emF else emR, if isAB then emR else emF,
        res.2.2.2.2.map (spawnStage a₀ b₀ isAB)) := by rfl

/-- Global dovetailed transition step advancing stage `t.unpair.1`. -/
def globalStep (t : ℕ) (gs : GlobalState) : GlobalState :=
  let id := t.unpair.1
  Option.casesOn (motive := fun _ ↦ GlobalState) gs.1[id]? gs fun stg ↦
    let stepRes := stepActiveStage stg
    (gs.1.set id stepRes.1 ++ stepRes.2.2.2,
     gs.2.1 ++ stepRes.2.1,
     gs.2.2 ++ stepRes.2.2.1)

lemma globalStep_def (t : ℕ) (gs : GlobalState) :
    globalStep t gs =
      Option.casesOn (motive := fun _ ↦ GlobalState) gs.1[t.unpair.1]? gs fun stg ↦
        let stepRes := stepActiveStage stg
        (gs.1.set t.unpair.1 stepRes.1 ++ stepRes.2.2.2,
         gs.2.1 ++ stepRes.2.1,
         gs.2.2 ++ stepRes.2.2.1) := by rfl

/-- Initial root stage `([], [], [], 1, 1, 0, initStageState [] 1 1)`. -/
def rootStage : ActiveStage := ([], [], [], 1, 1, 0, initStageState [] 1 1)

lemma rootStage_def : rootStage = ([], [], [], 1, 1, 0, initStageState [] 1 1) := by rfl

/-- Global dovetailed construction after `t` transitions. -/
def globalState : ℕ → GlobalState
  | 0 => ([rootStage], [], [])
  | t + 1 => globalStep t (globalState t)

@[simp] lemma globalState_zero : globalState 0 = ([rootStage], [], []) := by rfl
lemma globalState_succ (t : ℕ) : globalState (t + 1) = globalStep t (globalState t) := by rfl

private lemma computable_ratLeDecide : Computable (fun p : ℚ × ℚ ↦ decide (p.1 ≤ p.2)) := by
  obtain ⟨fle, hfle, heq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  exact hfle.of_eq fun p ↦ Bool.eq_iff_iff.mpr
    ((Eq.to_iff (congr_fun heq p)).symm.trans decide_eq_true_iff.symm)

private lemma computable_shiftEmit :
    Computable (fun q : (List Bool × ℚ) × BetEmit ↦ shiftEmit q.1.1 q.1.2 q.2) := by
  have hw : Computable (fun q : (List Bool × ℚ) × BetEmit ↦ q.1.1 ++ q.2.1) :=
    Computable.list_append.comp (Computable.fst.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have hp : Computable (fun q : (List Bool × ℚ) × BetEmit ↦ q.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heta : Computable (fun q : (List Bool × ℚ) × BetEmit ↦ q.1.2) :=
    Computable.snd.comp Computable.fst
  have hd0 : Computable (fun q : (List Bool × ℚ) × BetEmit ↦ q.1.2 + q.2.2.2.1) :=
    computable_rat_add.comp heta
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hd1 : Computable (fun q : (List Bool × ℚ) × BetEmit ↦ q.1.2 + q.2.2.2.2) :=
    computable_rat_add.comp heta
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact (hw.pair (hp.pair (hd0.pair hd1))).of_eq fun _ ↦ (shiftEmit_def _ _ _).symm

private lemma computable_initStageState :
    Computable (fun q : List Bool × ℚ × ℚ ↦ initStageState q.1 q.2.1 q.2.2) := by
  have hisAB : Computable (fun q : List Bool × ℚ × ℚ ↦ decide (q.2.1 ≤ q.2.2)) :=
    computable_ratLeDecide.comp Computable.snd
  have hcapF : Computable (fun q : List Bool × ℚ × ℚ ↦
      bif decide (q.2.1 ≤ q.2.2) then q.2.1 else q.2.2) :=
    Computable.cond hisAB (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hcapR : Computable (fun q : List Bool × ℚ × ℚ ↦
      bif decide (q.2.1 ≤ q.2.2) then q.2.2 else q.2.1) :=
    Computable.cond hisAB (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd)
  have hfa : Computable (fun q : List Bool × ℚ × ℚ ↦ stringAssign q.1) :=
    computable_stringAssign.comp Computable.fst
  have hnuF := computable_rat_div.comp hcapF (Computable.const (2 : ℚ))
  have hnuR := computable_rat_div.comp hcapR (Computable.const (2 : ℚ))
  have lF := Computable.list_cons.comp
    ((Computable.const ([] : List Bool)).pair (hfa.pair hnuF))
    (Computable.const ([] : List StageLeaf))
  have lR := Computable.list_cons.comp
    ((Computable.const ([] : List Bool)).pair (hfa.pair hnuR))
    (Computable.const ([] : List StageLeaf))
  exact (lF.pair lR).of_eq fun q ↦ by
    rw [initStageState_def]
    dsimp only
    rw [stageNuF_def, stageNuR_def]
    by_cases h : q.2.1 ≤ q.2.2 <;> simp [h]

private lemma computable_spawnStage :
    Computable (fun q : (List Bool × List Bool × Bool) × StageExit ↦
      spawnStage q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have ha₀ : Computable (fun q : (List Bool × List Bool × Bool) × StageExit ↦ q.1.1) :=
    Computable.fst.comp Computable.fst
  have hb₀ : Computable (fun q : (List Bool × List Bool × Bool) × StageExit ↦ q.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hisAB : Computable (fun q : (List Bool × List Bool × Bool) × StageExit ↦ q.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hex : Computable (fun q : (List Bool × List Bool × Bool) × StageExit ↦ q.2) :=
    Computable.snd
  have hc' := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hex))
  have hm1 := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    hex)))
  have hm2 := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    hex)))
  have ha' := Computable.cond hisAB
    (Computable.list_append.comp ha₀ (Computable.fst.comp hex))
    (Computable.list_append.comp ha₀ (Computable.fst.comp (Computable.snd.comp hex)))
  have hb' := Computable.cond hisAB
    (Computable.list_append.comp hb₀ (Computable.fst.comp (Computable.snd.comp hex)))
    (Computable.list_append.comp hb₀ (Computable.fst.comp hex))
  have hcapA' := Computable.cond hisAB hm1 hm2
  have hcapB' := Computable.cond hisAB hm2 hm1
  have hst' := computable_initStageState.comp (hc'.pair (hcapA'.pair hcapB'))
  exact (ha'.pair (hb'.pair (hc'.pair (hcapA'.pair (hcapB'.pair
    ((Computable.const (0 : ℕ)).pair hst')))))).of_eq fun q ↦ by
    rw [spawnStage_def]
    cases q.1.2.2 <;> simp

private lemma computable_stepActiveStage : Computable stepActiveStage := by
  have ha₀ : Computable (fun s : ActiveStage ↦ s.1) := Computable.fst
  have hb₀ : Computable (fun s : ActiveStage ↦ s.2.1) := Computable.fst.comp Computable.snd
  have hc : Computable (fun s : ActiveStage ↦ s.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hcapA : Computable (fun s : ActiveStage ↦ s.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hcapB : Computable (fun s : ActiveStage ↦ s.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd)))
  have hiter : Computable (fun s : ActiveStage ↦ s.2.2.2.2.2.1) :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd))))
  have hst : Computable (fun s : ActiveStage ↦ s.2.2.2.2.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp Computable.snd))))
  have hisAB := computable_ratLeDecide.comp (hcapA.pair hcapB)
  have hcapF := Computable.cond hisAB hcapA hcapB
  have hcapR := Computable.cond hisAB hcapB hcapA
  have hres := computable_stageStep.comp
    ((hc.pair (hcapF.pair hcapR)).pair (hiter.pair hst))
  have hstg' := ha₀.pair (hb₀.pair (hc.pair (hcapA.pair (hcapB.pair
    ((Primrec.succ.to_comp.comp hiter).pair
      ((Computable.fst.comp hres).pair (Computable.fst.comp (Computable.snd.comp hres))))))))
  have hwF := Computable.cond hisAB ha₀ hb₀
  have hwR := Computable.cond hisAB hb₀ ha₀
  have hetaF := computable_rat_div.comp hcapF (Computable.const (2 : ℚ))
  have hetaR := computable_rat_div.comp hcapR (Computable.const (2 : ℚ))
  have hemF := Computable.list_map
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hres)))
    (computable_shiftEmit.comp (((hwF.pair hetaF).comp Computable.fst).pair Computable.snd)).to₂
  have hemR := Computable.list_map
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hres))))
    (computable_shiftEmit.comp (((hwR.pair hetaR).comp Computable.fst).pair Computable.snd)).to₂
  have hemA := Computable.cond hisAB hemF hemR
  have hemB := Computable.cond hisAB hemR hemF
  have hch := Computable.list_map
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hres))))
    (computable_spawnStage.comp
      (((ha₀.pair (hb₀.pair hisAB)).comp Computable.fst).pair Computable.snd)).to₂
  exact (hstg'.pair (hemA.pair (hemB.pair hch))).of_eq fun a ↦ by
    rw [stepActiveStage_def]
    dsimp only
    by_cases h : a.2.2.2.1 ≤ a.2.2.2.2.1 <;> simp [h, stageEtaF_def, stageEtaR_def]

private lemma computable_globalStep : Computable₂ globalStep := by
  refine Computable₂.mk ?_
  have hid : Computable (fun q : ℕ × GlobalState ↦ q.1.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.fst)
  have hgs : Computable (fun q : ℕ × GlobalState ↦ q.2) := Computable.snd
  have hopt := Computable.list_getElem?.comp (Computable.fst.comp hgs) hid
  have hsome : Computable₂ (fun (q : ℕ × GlobalState) (stg : ActiveStage) ↦
      let stepRes := stepActiveStage stg
      (q.2.1.set q.1.unpair.1 stepRes.1 ++ stepRes.2.2.2,
       q.2.2.1 ++ stepRes.2.1,
       q.2.2.2 ++ stepRes.2.2.1)) := by
    refine Computable₂.mk ?_
    have hsr : Computable (fun q : (ℕ × GlobalState) × ActiveStage ↦ stepActiveStage q.2) :=
      computable_stepActiveStage.comp Computable.snd
    have hid' : Computable (fun q : (ℕ × GlobalState) × ActiveStage ↦ q.1.1.unpair.1) :=
      Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst))
    have hgs' : Computable (fun q : (ℕ × GlobalState) × ActiveStage ↦ q.1.2) :=
      Computable.snd.comp Computable.fst
    have hset := Primrec.list_set.to_comp.comp (Computable.fst.comp hgs')
      (hid'.pair (Computable.fst.comp hsr))
    have h1 := Computable.list_append.comp hset
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hsr)))
    have h2 := Computable.list_append.comp (Computable.fst.comp (Computable.snd.comp hgs'))
      (Computable.fst.comp (Computable.snd.comp hsr))
    have h3 := Computable.list_append.comp (Computable.snd.comp (Computable.snd.comp hgs'))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hsr)))
    exact h1.pair (h2.pair h3)
  exact (Computable.option_casesOn hopt hgs hsome).of_eq fun ⟨t, gs⟩ ↦
    (globalStep_def t gs).symm

/-- Computing `globalState` is computable. -/
theorem computable_globalState : Computable globalState := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × GlobalState) ↦ globalStep p.1 p.2) :=
    Computable₂.mk (computable_globalStep.comp
      (Computable.fst.comp (Computable.snd (α := ℕ) (β := ℕ × GlobalState)))
      (Computable.snd.comp (Computable.snd (α := ℕ) (β := ℕ × GlobalState))))
  refine (Computable.nat_rec (α := ℕ) Computable.id
    (Computable.const (([rootStage], [], []) : GlobalState)) hstep).of_eq fun t ↦ ?_
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only at ih
    change globalStep t
      (Nat.rec ([rootStage], [], []) (fun y IH ↦ globalStep y IH) (id t)) = globalState (t + 1)
    rw [ih, globalState_succ]

lemma globalState_emits_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    (globalState m).2.1 <+: (globalState n).2.1 ∧
      (globalState m).2.2 <+: (globalState n).2.2 := by
  induction h with
  | refl => exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | @step n _ ih =>
    rw [globalState_succ, globalStep_def]
    rcases (globalState n).1[n.unpair.1]? with _ | stg
    · exact ih
    · exact ⟨ih.1.trans (List.prefix_append _ _), ih.2.trans (List.prefix_append _ _)⟩

lemma globalState_stages_length_le {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (globalState t₁).1.length ≤ (globalState t₂).1.length := by
  induction h with
  | refl => exact le_rfl
  | @step n _ ih =>
    rw [globalState_succ, globalStep_def]
    rcases (globalState n).1[n.unpair.1]? with _ | stg
    · exact ih
    · dsimp only
      rw [List.length_append, List.length_set]
      omega

private lemma globalState_stages_prefix_step {n id : ℕ} (hid : id < (globalState n).1.length) :
    have hlen : id < (globalState (n + 1)).1.length :=
      hid.trans_le (globalState_stages_length_le (Nat.le_succ n))
    (globalState (n + 1)).1[id].1 = (globalState n).1[id].1 ∧
      (globalState (n + 1)).1[id].2.1 = (globalState n).1[id].2.1 ∧
      (globalState (n + 1)).1[id].2.2.1 = (globalState n).1[id].2.2.1 ∧
      (globalState (n + 1)).1[id].2.2.2.1 = (globalState n).1[id].2.2.2.1 ∧
      (globalState (n + 1)).1[id].2.2.2.2.1 = (globalState n).1[id].2.2.2.2.1 := by
  intro hlen
  have hgs : globalState (n + 1) = globalStep n (globalState n) := globalState_succ n
  rcases hopt : (globalState n).1[n.unpair.1]? with _ | stg
  · have h1 : (globalState (n + 1)).1 = (globalState n).1 := by
      rw [hgs, globalStep_def, hopt]
    simp [h1]
  · have h1 : (globalState (n + 1)).1 =
        (globalState n).1.set n.unpair.1 (stepActiveStage stg).1 ++
          (stepActiveStage stg).2.2.2 := by
      rw [hgs, globalStep_def, hopt]
    have hset_len : id < ((globalState n).1.set n.unpair.1 (stepActiveStage stg).1).length := by
      rw [List.length_set]; exact hid
    have hget_eq : (globalState (n + 1)).1[id]'hlen =
        ((globalState n).1.set n.unpair.1 (stepActiveStage stg).1)[id]'hset_len := by
      simp only [h1]
      exact List.getElem_append_left hset_len
    by_cases heq : n.unpair.1 = id
    · subst heq
      have hstg_eq : stg = (globalState n).1[n.unpair.1] :=
        ((List.getElem?_eq_some_iff.mp hopt).2).symm
      have hset_self :
          ((globalState n).1.set n.unpair.1 (stepActiveStage stg).1)[n.unpair.1]'hset_len =
            (stepActiveStage stg).1 := List.getElem_set_self hset_len
      rw [hget_eq, hset_self, stepActiveStage_def]
      dsimp only
      rw [hstg_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hset_ne : ((globalState n).1.set n.unpair.1 (stepActiveStage stg).1)[id]'hset_len =
          (globalState n).1[id] := List.getElem_set_ne heq hset_len
      rw [hget_eq, hset_ne]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma globalState_stages_prefix_of_lt {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) {id : ℕ}
    (hid : id < (globalState t₁).1.length) :
    id < (globalState t₂).1.length ∧
      ((globalState t₂).1[id]'(hid.trans_le (globalState_stages_length_le h))).1 =
        (globalState t₁).1[id].1 ∧
      ((globalState t₂).1[id]'(hid.trans_le (globalState_stages_length_le h))).2.1 =
        (globalState t₁).1[id].2.1 ∧
      ((globalState t₂).1[id]'(hid.trans_le (globalState_stages_length_le h))).2.2.1 =
        (globalState t₁).1[id].2.2.1 ∧
      ((globalState t₂).1[id]'(hid.trans_le (globalState_stages_length_le h))).2.2.2.1 =
        (globalState t₁).1[id].2.2.2.1 ∧
      ((globalState t₂).1[id]'(hid.trans_le (globalState_stages_length_le h))).2.2.2.2.1 =
        (globalState t₁).1[id].2.2.2.2.1 := by
  induction h with
  | refl => exact ⟨hid, rfl, rfl, rfl, rfl, rfl⟩
  | @step n hle ih =>
    rcases ih with ⟨hlen, h1, h2, h3, h4, h5⟩
    have hs := globalState_stages_prefix_step hlen
    exact ⟨hlen.trans_le (globalState_stages_length_le (Nat.le_succ n)),
      hs.1.trans h1, hs.2.1.trans h2, hs.2.2.1.trans h3, hs.2.2.2.1.trans h4,
      hs.2.2.2.2.trans h5⟩

/-- Expected `A`-leaves contributed by a single `ActiveStage`. -/
def stageLeavesA (stg : ActiveStage) : List StageLeaf :=
  let a₀ := stg.1
  let capA := stg.2.2.2.1
  let capB := stg.2.2.2.2.1
  let st := stg.2.2.2.2.2.2
  if capA ≤ capB then st.1.map (shiftLeaf a₀ (stageEtaF capA))
  else st.2.map (shiftLeaf a₀ (stageEtaR capA))

lemma stageLeavesA_def (stg : ActiveStage) :
    stageLeavesA stg =
      if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then
        stg.2.2.2.2.2.2.1.map (shiftLeaf stg.1 (stageEtaF stg.2.2.2.1))
      else stg.2.2.2.2.2.2.2.map (shiftLeaf stg.1 (stageEtaR stg.2.2.2.1)) := by rfl

/-- Expected `B`-leaves contributed by a single `ActiveStage`. -/
def stageLeavesB (stg : ActiveStage) : List StageLeaf :=
  let b₀ := stg.2.1
  let capA := stg.2.2.2.1
  let capB := stg.2.2.2.2.1
  let st := stg.2.2.2.2.2.2
  if capA ≤ capB then st.2.map (shiftLeaf b₀ (stageEtaR capB))
  else st.1.map (shiftLeaf b₀ (stageEtaF capB))

lemma stageLeavesB_def (stg : ActiveStage) :
    stageLeavesB stg =
      if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then
        stg.2.2.2.2.2.2.2.map (shiftLeaf stg.2.1 (stageEtaR stg.2.2.2.2.1))
      else stg.2.2.2.2.2.2.1.map (shiftLeaf stg.2.1 (stageEtaF stg.2.2.2.2.1)) := by rfl

/-- Invariant on a single `ActiveStage`: positive capitals and exact `stageRun` state. -/
def ActiveStageInv (stg : ActiveStage) : Prop :=
  0 < stg.2.2.2.1 ∧ 0 < stg.2.2.2.2.1 ∧
    stg.2.2.2.2.2.2 = stageRun stg.2.2.1
      (if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then stg.2.2.2.1 else stg.2.2.2.2.1)
      (if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then stg.2.2.2.2.1 else stg.2.2.2.1)
      stg.2.2.2.2.2.1

lemma activeStageInv_def (stg : ActiveStage) :
    ActiveStageInv stg =
      (0 < stg.2.2.2.1 ∧ 0 < stg.2.2.2.2.1 ∧
        stg.2.2.2.2.2.2 = stageRun stg.2.2.1
          (if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then stg.2.2.2.1 else stg.2.2.2.2.1)
          (if stg.2.2.2.1 ≤ stg.2.2.2.2.1 then stg.2.2.2.2.1 else stg.2.2.2.1)
          stg.2.2.2.2.2.1) := by rfl

/-- Global tree invariant on `GlobalState`: every active stage satisfies `ActiveStageInv`, and
both `emitsA` and `emitsB` expand the root `([], [], 1)` to leaf pools matching `stageLeavesA` /
`stageLeavesB`. -/
def GlobalStateInv (gs : GlobalState) : Prop :=
  (∀ stg ∈ gs.1, ActiveStageInv stg) ∧
    (∃ leavesA, LeafExpansion ([], [], 1) leavesA gs.2.1 ∧
      List.Forall₂ LeafMatches (gs.1.flatMap stageLeavesA) leavesA) ∧
    (∃ leavesB, LeafExpansion ([], [], 1) leavesB gs.2.2 ∧
      List.Forall₂ LeafMatches (gs.1.flatMap stageLeavesB) leavesB)

lemma globalStateInv_def (gs : GlobalState) :
    GlobalStateInv gs =
      ((∀ stg ∈ gs.1, ActiveStageInv stg) ∧
        (∃ leavesA, LeafExpansion ([], [], 1) leavesA gs.2.1 ∧
          List.Forall₂ LeafMatches (gs.1.flatMap stageLeavesA) leavesA) ∧
        (∃ leavesB, LeafExpansion ([], [], 1) leavesB gs.2.2 ∧
          List.Forall₂ LeafMatches (gs.1.flatMap stageLeavesB) leavesB)) := by rfl

lemma stageLeavesA_spawnStage (a₀ b₀ : List Bool) (isAB : Bool) (ex : StageExit) :
    stageLeavesA (spawnStage a₀ b₀ isAB ex) =
      [(if isAB then a₀ ++ ex.1 else a₀ ++ ex.2.1, stringAssign ex.2.2.1,
        if isAB then ex.2.2.2.1 else ex.2.2.2.2)] := by
  rw [stageLeavesA_def, spawnStage_def]
  cases isAB
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [initStageState_def]
    split_ifs <;> simp [shiftLeaf_def, stageEtaF_def, stageNuF_def, stageEtaR_def, stageNuR_def]
  · simp only [↓reduceIte]
    rw [initStageState_def]
    split_ifs <;> simp [shiftLeaf_def, stageEtaF_def, stageNuF_def, stageEtaR_def, stageNuR_def]

lemma stageLeavesB_spawnStage (a₀ b₀ : List Bool) (isAB : Bool) (ex : StageExit) :
    stageLeavesB (spawnStage a₀ b₀ isAB ex) =
      [(if isAB then b₀ ++ ex.2.1 else b₀ ++ ex.1, stringAssign ex.2.2.1,
        if isAB then ex.2.2.2.2 else ex.2.2.2.1)] := by
  rw [stageLeavesB_def, spawnStage_def]
  cases isAB
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [initStageState_def]
    split_ifs <;> simp [shiftLeaf_def, stageEtaF_def, stageNuF_def, stageEtaR_def, stageNuR_def]
  · simp only [↓reduceIte]
    rw [initStageState_def]
    split_ifs <;> simp [shiftLeaf_def, stageEtaF_def, stageNuF_def, stageEtaR_def, stageNuR_def]


end GlobalConstruction

end Papers.arxiv_2610_13585
