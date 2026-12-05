module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Alexander Knop,
   "Supercritical Tradeoff Between Size and Depth for Resolution over Parities",
   lipics-itcs-2026-81, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.81. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_81.ResXor
public import Papers.lipics_itcs_2026_81.Closure
public import Papers.lipics_itcs_2026_81.AmortizedClosure
public import Papers.lipics_itcs_2026_81.Stifling
public import Papers.lipics_itcs_2026_81.Games
public import Papers.lipics_itcs_2026_81.WidthDepthGames
public import Papers.lipics_itcs_2026_81.AffineStifling
public import Papers.lipics_itcs_2026_81.WalkStepBound
import Mathlib.Tactic.FinCases

/-!
# Random-Walk Theorem (`Theorem 24`)

This module formalizes Section 5 (`Theorem 24`) of `lipics-itcs-2026-81`:
* `theorem24_random_walk_nat` and `theorem24_random_walk`: any `(Π, C₀, Σ, t)`-random walk with
  `t ≤ w - |tildeCl(L(C₀))| + |ρ₀|` reaches a clause `C` whose induced partial assignment
  `(hat σ)|_{Cl(L(C))}` belongs to `A` and lies within game distance `w` of `ρ₀` with
  probability at least `2^{-c(ℓ-1)}`.
-/

public section

namespace Papers.lipics_itcs_2026_81

open Cslib.Logic.PL

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem walkResult_fst_resolve_succ {V : Type*} [DecidableEq V] {φ : CNF V}
    {p : ResXorProof φ} {i : Fin p.size} {rem : ℕ} (hrem : rem ≠ 0) {i₁ i₂ : ℕ}
    {f : LinearForm V} {a : ZMod 2}
    (hi₁ : i₁ < p.size) (hi₂ : i₂ < p.size) (hr : p.rule i = .resolve i₁ i₂ f a)
    (σ : V → ZMod 2) :
    (walkResult p i rem σ).1 =
      (walkResult p (if f.eval σ = a + 1 then ⟨i₁, hi₁⟩ else ⟨i₂, hi₂⟩) (rem - 1) σ).1 := by
  have hv := p.valid i
  rw [hr] at hv
  rw [walkResult_resolve_succ p i hrem σ hr hv.1 hv.2.1]

section Theorem24

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

private theorem walk_prob_ind {φ : CNF V} {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool}
    (hg : IsKStifling g 2) {p : ResXorProof (cnfLift φ g)} {i₀ : Fin p.size}
    {A : Set (V → Option Bool)} (hA : ProperSet φ A) {H : LinearDesc V}
    {ρ₀ : V → Option Bool} {w c t : ℕ} (hwin : H.IsWinningFrom A ρ₀ w c)
    (ht_le : t + (amortizedClosure (ℓ := ℓ)
      ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card ≤ w + assignCard ρ₀) :
    ∀ (rem : ℕ) (i : Fin p.size) (Φ : LinearSystem (V × Fin ℓ)) (L_seen : List V)
      (σ₀ : (V × Fin ℓ) → ZMod 2),
      Φ.eval σ₀ = true →
      (∀ σ, Φ.eval σ = true → (p.clause i).eval σ = false) →
      ((p.clause i).forms : Set (LinearForm (V × Fin ℓ))) ⊆
        (Submodule.span (ZMod 2) Φ.formSet : Set (LinearForm (V × Fin ℓ))) →
      (amortizedClosure Φ.formSet).card + rem ≤
        (amortizedClosure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card +
          t →
      (∀ v b, ρ₀ v = some b → liftAssign g (fun x => zmod2ToBool (σ₀ x)) v = b) →
      (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen).2.2.2.2 =
        true →
      assignDom (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen).1 =
        closure Φ.formSet →
      let U := closure Φ.formSet
      let st_seen :=
        linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen
      let Sol := Finset.univ.filter fun σ : (V × Fin ℓ) → ZMod 2 =>
        Φ.eval σ = true ∧ ∀ u ∈ U, ∀ j : Fin ℓ, σ (u, j) = σ₀ (u, j)
      let Good := @Finset.filter _ (fun σ =>
        let C := (walkResult p i rem σ).1
        let ρ := fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
          (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
        ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ (w : WithTop ℕ))
        (fun _ => @instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) Sol
      Sol.card ≤ 2 ^ ((c - st_seen.2.2.2.1) * (ℓ - 1)) * Good.card := by
  classical
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih_rem =>
    intro i
    obtain ⟨i_nat, hi_eq⟩ : ∃ n, i.1 = n := ⟨i.1, rfl⟩
    induction i_nat using Nat.strong_induction_on generalizing i with
    | ind i_nat ih_i =>
      intro Φ L_seen σ₀ hσ₀ hΦ_eval hΦ_sub h_ac_bound hagr0 hok0 hdom0 U st_seen Sol Good
      have hU_le_w : U.card ≤ w + assignCard ρ₀ := by
        have h10 := Finset.card_le_card (lemma10_closure_subset_amortized Φ.formSet)
        change U.card ≤ (amortizedClosure Φ.formSet).card at h10
        omega
      have hw_seen : st_seen.2.2.1 ≤ w := by
        have hwc : st_seen.2.2.1 + assignCard ρ₀ = (assignDom st_seen.1).card :=
          linearPlayState_white_add_card H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₀ x))) L_seen
        have hdomU : (assignDom st_seen.1).card = U.card := congrArg Finset.card hdom0
        omega
      have hb_seen_le : st_seen.2.2.2.1 ≤ c := (hwin.2 L_seen _ hagr0 hw_seen hok0).2
      have hbase : (∀ σ ∈ Sol, (walkResult p i rem σ).1 = i) →
          Sol.card ≤ 2 ^ ((c - st_seen.2.2.2.1) * (ℓ - 1)) * Good.card := by
        intro hwalk_id
        have hGood_eq : Good = Sol := by
          ext σ
          simp only [Good, Finset.mem_filter]
          constructor
          · exact fun h => h.1
          · intro hσ
            refine ⟨hσ, ?_⟩
            rw [hwalk_id σ hσ]
            have hS_sub : closure (ℓ := ℓ) (p.clause i).forms ⊆ assignDom st_seen.1 := by
              rw [hdom0]
              exact closure_span_le (Submodule.span_le.2 hΦ_sub)
            have hgd := gameDistance_le_of_linearPlayState hA H hwin hagr0 hw_seen hok0 hS_sub
            have hσ_U := (Finset.mem_filter.1 hσ).2.2
            have hpt_eq :
                fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
                  (closure (ℓ := ℓ) (p.clause i).forms) =
                fullToPartial (liftAssign g (fun x => zmod2ToBool (σ₀ x)))
                  (closure (ℓ := ℓ) (p.clause i).forms) := by
              funext v
              simp only [fullToPartial_apply]
              by_cases hv : v ∈ closure (ℓ := ℓ) (p.clause i).forms
              · simp only [hv, ↓reduceIte, Option.some.injEq]
                have hvU : v ∈ U := by
                  change v ∈ closure Φ.formSet
                  rw [← hdom0]; exact hS_sub hv
                simp only [liftAssign_apply]
                congr 1; funext j; exact congrArg zmod2ToBool (hσ_U v hvU j)
              · simp [hv]
            rwa [hpt_eq]
        rw [hGood_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      have hweaken_step : ∀ {i₁ : ℕ}, p.rule i = .weaken i₁ →
          ∃ hi₁ : i₁ < i.1,
            (∀ σ, walkResult p i rem σ = walkResult p ⟨i₁, lt_trans hi₁ i.2⟩ rem σ) →
            Sol.card ≤ 2 ^ ((c - st_seen.2.2.2.1) * (ℓ - 1)) * Good.card := by
        intro i₁ hr
        have hv := p.valid i
        rw [hr] at hv
        refine ⟨hv.1, fun hwalk_eq => ?_⟩
        have hΦ₁_eval : ∀ σ, Φ.eval σ = true →
            (p.clause ⟨i₁, lt_trans hv.1 i.2⟩).eval σ = false := fun σ hσ => by
          have hfi := hΦ_eval σ hσ
          cases hev : (p.clause ⟨i₁, lt_trans hv.1 i.2⟩).eval σ with
          | false => rfl
          | true => exact absurd (hv.2.1 σ hev) (by rw [hfi]; decide)
        have hΦ₁_sub : ((p.clause ⟨i₁, lt_trans hv.1 i.2⟩).forms : Set (LinearForm (V × Fin ℓ))) ⊆
            (Submodule.span (ZMod 2) Φ.formSet : Set (LinearForm (V × Fin ℓ))) := by
          have hsp := forms_subset_span_of_weaken hv.2.1 (hΦ_eval σ₀ hσ₀)
          have hle : Submodule.span (ZMod 2) ((p.clause i).forms : Set (LinearForm (V × Fin ℓ))) ≤
              Submodule.span (ZMod 2) Φ.formSet := Submodule.span_le.2 hΦ_sub
          exact fun g hg => hle (hsp hg)
        have hih := ih_i i₁ (hi_eq ▸ hv.1) ⟨i₁, lt_trans hv.1 i.2⟩ rfl Φ L_seen σ₀ hσ₀
          hΦ₁_eval hΦ₁_sub h_ac_bound hagr0 hok0 hdom0
        have hGood_eq : Good = Sol.filter (fun σ =>
            let C := (walkResult p ⟨i₁, lt_trans hv.1 i.2⟩ rem σ).1
            let ρ := fullToPartial (liftAssign g fun x => zmod2ToBool (σ x))
              (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
            ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ (w : WithTop ℕ)) := by
          refine Finset.filter_congr fun σ _ => ?_
          dsimp only
          rw [hwalk_eq σ]
        rw [hGood_eq]
        exact hih
      by_cases hrem : rem = 0
      · subst hrem
        cases hr : p.rule i with
        | axiomClause _ => exact hbase fun σ _ => congrArg Prod.fst (walkResult_axiom p i 0 σ hr)
        | resolve _ _ _ _ =>
          exact hbase fun σ _ => congrArg Prod.fst (walkResult_resolve_zero p i σ hr)
        | weaken i₁ =>
          obtain ⟨hi₁, hfn⟩ := hweaken_step hr
          exact hfn fun σ => walkResult_weaken p i 0 σ hr hi₁
      · cases hr : p.rule i with
        | axiomClause _ =>
          exact hbase fun σ _ => congrArg Prod.fst (walkResult_axiom p i rem σ hr)
        | weaken i₁ =>
          obtain ⟨hi₁, hfn⟩ := hweaken_step hr
          exact hfn fun σ => walkResult_weaken p i rem σ hr hi₁
        | resolve i₁ i₂ f a =>
          have hv := p.valid i
          rw [hr] at hv
          rcases hv with ⟨hi₁, hi₂, _, _, hres⟩
          let F' : Set (LinearForm (V × Fin ℓ)) := insert f Φ.formSet
          let U' : Finset V := closure F'
          have hUU' : U ⊆ U' := lemma8_closure_mono (Set.subset_insert f Φ.formSet)
          have h_ac_f : (amortizedClosure F').card ≤ (amortizedClosure Φ.formSet).card + 1 :=
            lemma11_amortizedClosure_card_le Φ.formSet f
          have hU'_le_w : U'.card ≤ w + assignCard ρ₀ := by
            have h10 := Finset.card_le_card (lemma10_closure_subset_amortized F')
            change U'.card ≤ (amortizedClosure F').card at h10
            omega
          let L_new := (U' \ U).toList
          let b_new := (blackList H st_seen.2.1 L_new).length
          let SolPass := Sol.filter fun σ =>
            (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ x)))
              (L_seen ++ L_new)).2.2.2.2 = true
          obtain ⟨hstep_card, hb_add_le⟩ := solFiber_step_bound hg Φ σ₀ hσ₀ hwin hagr0 hok0
            hdom0 hUU' hU'_le_w
          change Sol.card ≤ 2 ^ (b_new * (ℓ - 1)) * SolPass.card at hstep_card
          change st_seen.2.2.2.1 + b_new ≤ c at hb_add_le
          let key (σ : (V × Fin ℓ) → ZMod 2) : ZMod 2 × (U' → Fin ℓ → ZMod 2) :=
            (f.eval σ, fun u j => σ (u.1, j))
          let keys := SolPass.image key
          have hSolPass_part : SolPass.card =
              ∑ kp ∈ keys, (SolPass.filter fun σ => key σ = kp).card :=
            Finset.card_eq_sum_card_fiberwise fun σ hσ => Finset.mem_image_of_mem key hσ
          have hGood_part : (Good ∩ SolPass).card =
              ∑ kp ∈ keys, ((Good ∩ SolPass).filter fun σ => key σ = kp).card :=
            Finset.card_eq_sum_card_fiberwise fun σ hσ =>
              Finset.mem_image_of_mem key (Finset.mem_inter.1 hσ).2
          have hfiber_ih : ∀ kp ∈ keys,
              (SolPass.filter fun σ => key σ = kp).card ≤
                2 ^ ((c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1)) *
                  ((Good ∩ SolPass).filter fun σ => key σ = kp).card := by
            intro kp hkp
            obtain ⟨σ₁, hσ₁_pass, hσ₁_key⟩ := Finset.mem_image.1 hkp
            have hσ₁_Sol : σ₁ ∈ Sol := (Finset.mem_filter.1 hσ₁_pass).1
            have hσ₁_Phi : Φ.eval σ₁ = true := (Finset.mem_filter.1 hσ₁_Sol).2.1
            have hσ₁_U : ∀ u ∈ U, ∀ j : Fin ℓ, σ₁ (u, j) = σ₀ (u, j) :=
              (Finset.mem_filter.1 hσ₁_Sol).2.2
            have hσ₁_ok : (linearPlayState H ρ₀ (liftAssign g (fun x => zmod2ToBool (σ₁ x)))
                (L_seen ++ L_new)).2.2.2.2 = true := (Finset.mem_filter.1 hσ₁_pass).2
            let b : ZMod 2 := kp.1
            let Φ' : LinearSystem (V × Fin ℓ) := ⟨f, b⟩ :: Φ
            have hΦ'_formSet : Φ'.formSet = F' := by
              ext q
              simp only [F', LinearSystem.mem_formSet_iff, Set.mem_insert_iff]
              refine ⟨fun ⟨e, he, hq⟩ => ?_, ?_⟩
              · rcases List.mem_cons.1 he with rfl | he
                · exact Or.inl hq.symm
                · exact Or.inr ⟨e, he, hq⟩
              · rintro (hqf | ⟨e, he, hq⟩)
                · exact ⟨⟨f, b⟩, List.mem_cons_self, hqf.symm⟩
                · exact ⟨e, List.mem_cons_of_mem _ he, hq⟩
            have hσ₁_Phi' : Φ'.eval σ₁ = true := by
              have hfb : f.eval σ₁ = b := congrArg Prod.fst hσ₁_key
              simp only [Φ', LinearSystem.eval_cons, LinearEq.eval_eq_decide,
                decide_eq_true_eq, Bool.and_eq_true]
              exact ⟨hfb, hσ₁_Phi⟩
            let nextIdx : Fin p.size :=
              if b = a + 1 then ⟨i₁, lt_trans hi₁ i.2⟩ else ⟨i₂, lt_trans hi₂ i.2⟩
            have hΦ'_eval : ∀ σ, Φ'.eval σ = true → (p.clause nextIdx).eval σ = false := by
              intro σ hσ
              simp only [Φ', LinearSystem.eval_cons, LinearEq.eval_eq_decide,
                Bool.and_eq_true, decide_eq_true_eq] at hσ
              have hfσ : f.eval σ = b := hσ.1
              have hcl : ((p.clause ⟨i₁, lt_trans hi₁ i.2⟩).resolvent
                  (p.clause ⟨i₂, lt_trans hi₂ i.2⟩) f a).eval σ = false := by
                rw [← hres]; exact hΦ_eval σ hσ.2
              dsimp only [nextIdx]
              split_ifs with hb
              · exact LinearClause.resolvent_eval_false_left hcl (hfσ.trans hb)
              · have hba : b = a := by
                  rcases zmod2_cases b with hb0 | hb1 <;> rcases zmod2_cases a with ha0 | ha1
                  · rw [hb0, ha0]
                  · rw [hb0, ha1] at hb; exact absurd (by decide) hb
                  · rw [hb1, ha0] at hb; exact absurd (by decide) hb
                  · rw [hb1, ha1]
                exact LinearClause.resolvent_eval_false_right hcl (hfσ.trans hba)
            have hΦ'_sub : ((p.clause nextIdx).forms : Set (LinearForm (V × Fin ℓ))) ⊆
                (Submodule.span (ZMod 2) Φ'.formSet : Set (LinearForm (V × Fin ℓ))) := by
              rw [hΦ'_formSet]
              have hsub_ins : ((p.clause nextIdx).forms : Set (LinearForm (V × Fin ℓ))) ⊆
                  insert f ((p.clause i).forms : Set (LinearForm (V × Fin ℓ))) := by
                dsimp only [nextIdx]
                split_ifs
                · rw [hres]; exact forms_resolvent_left_subset
                · rw [hres]; exact forms_resolvent_right_subset
              exact fun q hq => by
                rcases hsub_ins hq with rfl | hqC
                · exact Submodule.subset_span (Set.mem_insert _ _)
                · exact Submodule.span_mono (Set.subset_insert _ _) (hΦ_sub hqC)
            have hac' : (amortizedClosure Φ'.formSet).card + (rem - 1) ≤
                (amortizedClosure (ℓ := ℓ)
                  ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card + t := by
              rw [hΦ'_formSet]
              have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem
              omega
            have hσ₁_b_agree : ∀ v b', ρ₀ v = some b' →
                liftAssign g (fun x => zmod2ToBool (σ₁ x)) v = b' := fun v b' hv => by
              have hv_dom : v ∈ assignDom ρ₀ := by rw [mem_assignDom_iff, hv]; rfl
              have hv_st : v ∈ assignDom st_seen.1 := by
                have hsub := linearPlayState_subAssign H ρ₀
                  (liftAssign g fun x => zmod2ToBool (σ₀ x)) L_seen
                rw [mem_assignDom_iff] at hv_dom ⊢
                cases hrv : ρ₀ v with
                | none => rw [hrv] at hv_dom; cases hv_dom
                | some bit => rw [hsub v bit hrv]; rfl
              have hvU : v ∈ U := by
                change v ∈ closure Φ.formSet
                rw [← hdom0]
                exact hv_st
              have heq_v : liftAssign g (fun x => zmod2ToBool (σ₁ x)) v =
                  liftAssign g (fun x => zmod2ToBool (σ₀ x)) v := by
                simp only [liftAssign_apply]; congr 1; funext j
                exact congrArg zmod2ToBool (hσ₁_U v hvU j)
              rw [heq_v]
              exact hagr0 v b' hv
            have hcongr_seen : linearPlayState H ρ₀
                (liftAssign g (fun x => zmod2ToBool (σ₁ x))) L_seen = st_seen :=
              linearPlayState_congr_of_agree_on_dom H hagr0 hok0 fun v b' hv => by
                have hvU : v ∈ U := by
                  change v ∈ closure Φ.formSet
                  rw [← hdom0, mem_assignDom_iff, hv]; rfl
                have heq_v : liftAssign g (fun x => zmod2ToBool (σ₁ x)) v =
                    liftAssign g (fun x => zmod2ToBool (σ₀ x)) v := by
                  simp only [liftAssign_apply]; congr 1; funext j
                  exact congrArg zmod2ToBool (hσ₁_U v hvU j)
                rw [heq_v]; exact linearPlayState_matches_full H hagr0 L_seen hok0 v b' hv
            have hdom' : assignDom (linearPlayState H ρ₀
                (liftAssign g fun x => zmod2ToBool (σ₁ x)) (L_seen ++ L_new)).1 =
                closure Φ'.formSet := by
              rw [hΦ'_formSet]
              have hd1 := (linearPlayState_dom_sub_and_seen H ρ₀
                (liftAssign g fun x => zmod2ToBool (σ₁ x)) (L_seen ++ L_new)).1
              have hd0' := (linearPlayState_dom_sub_and_seen H ρ₀
                (liftAssign g fun x => zmod2ToBool (σ₁ x)) L_seen).1
              have hdom_s1 : assignDom (linearPlayState H ρ₀
                  (liftAssign g fun x => zmod2ToBool (σ₁ x)) L_seen).1 = U := by
                rwa [hcongr_seen]
              rw [hdom_s1] at hd0'
              rw [hd1, List.toFinset_append, ← Finset.union_assoc, ← hd0']
              ext v
              simp only [Finset.mem_union, List.mem_toFinset]
              refine ⟨?_, fun hvU' => ?_⟩
              · rintro (hvU | hv_mem)
                · exact hUU' hvU
                · exact (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv_mem)).1
              · by_cases hvU : v ∈ U
                · exact Or.inl hvU
                · exact Or.inr (Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hvU', hvU⟩))
            have hb'_eq : (linearPlayState H ρ₀
                (liftAssign g fun x => zmod2ToBool (σ₁ x)) (L_seen ++ L_new)).2.2.2.1 =
                st_seen.2.2.2.1 + b_new := by
              let σ₁_b := liftAssign g fun x => zmod2ToBool (σ₁ x)
              rw [linearPlayState_eq_foldl, List.foldl_append]
              change (L_new.foldl (linearPlayStep H σ₁_b)
                (linearPlayState H ρ₀ σ₁_b L_seen)).2.2.2.1 = _
              rw [hcongr_seen]
              have hnd : L_new.Nodup := Finset.nodup_toList _
              have hdisj : ∀ v ∈ L_new, (st_seen.1 v).isSome = false := fun v hv => by
                have hv_nU : v ∉ U := (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).2
                have hv_dom : v ∉ assignDom st_seen.1 := by rwa [hdom0]
                rw [mem_assignDom_iff] at hv_dom
                exact Bool.eq_false_iff.2 hv_dom
              exact foldl_linearPlayStep_black_eq H σ₁_b L_new st_seen hnd hdisj
            have hih := ih_rem (rem - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hrem) Nat.zero_lt_one)
              nextIdx Φ' (L_seen ++ L_new) σ₁ hσ₁_Phi' hΦ'_eval hΦ'_sub hac'
              hσ₁_b_agree hσ₁_ok hdom'
            dsimp only at hih
            rw [hb'_eq] at hih
            have hfib_eq_sol :
                SolPass.filter (fun σ => key σ = kp) =
                Finset.univ.filter (fun σ : (V × Fin ℓ) → ZMod 2 =>
                  Φ'.eval σ = true ∧
                    ∀ u ∈ closure Φ'.formSet, ∀ j : Fin ℓ, σ (u, j) = σ₁ (u, j)) := by
              ext σ
              constructor
              · intro hmem
                rcases Finset.mem_filter.1 hmem with ⟨hpass, hkey⟩
                have hsol := (Finset.mem_filter.1 hpass).1
                have hPhi : Φ.eval σ = true := (Finset.mem_filter.1 hsol).2.1
                have hfb : f.eval σ = b := congrArg Prod.fst hkey
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun u hu j => ?_⟩
                · simp only [Φ', LinearSystem.eval_cons, LinearEq.eval_eq_decide,
                    decide_eq_true_eq, Bool.and_eq_true]
                  exact ⟨hfb, hPhi⟩
                · rw [hΦ'_formSet] at hu
                  exact congrFun (congrFun (congrArg Prod.snd (hkey.trans hσ₁_key.symm)) ⟨u, hu⟩) j
              · intro hmem
                rcases Finset.mem_filter.1 hmem with ⟨_, hPhi', hU'⟩
                rw [hΦ'_formSet] at hU'
                simp only [Φ', LinearSystem.eval_cons, LinearEq.eval_eq_decide,
                  decide_eq_true_eq, Bool.and_eq_true] at hPhi'
                rcases hPhi' with ⟨hfb, hPhi⟩
                have hσ_key : key σ = kp := by
                  rw [← hσ₁_key]
                  exact Prod.ext (hfb.trans (congrArg Prod.fst hσ₁_key).symm)
                    (funext fun ⟨u, hu⟩ => funext fun j => hU' u hu j)
                have hσ_U : ∀ u ∈ U, ∀ j : Fin ℓ, σ (u, j) = σ₀ (u, j) := fun u hu j =>
                  (hU' u (hUU' hu) j).trans (hσ₁_U u hu j)
                have hcongr_σ : linearPlayState H ρ₀
                    (liftAssign g fun x => zmod2ToBool (σ x)) (L_seen ++ L_new) =
                    linearPlayState H ρ₀
                    (liftAssign g fun x => zmod2ToBool (σ₁ x)) (L_seen ++ L_new) :=
                  linearPlayState_congr_of_agree_on_dom H hσ₁_b_agree hσ₁_ok fun v b' hv => by
                    have hvU' : v ∈ U' := by
                      have hd := hdom'
                      rw [hΦ'_formSet] at hd
                      change v ∈ closure F'
                      rw [← hd, mem_assignDom_iff, hv]; rfl
                    have heq_v : liftAssign g (fun x => zmod2ToBool (σ x)) v =
                        liftAssign g (fun x => zmod2ToBool (σ₁ x)) v := by
                      simp only [liftAssign_apply]; congr 1; funext j
                      exact congrArg zmod2ToBool (hU' v hvU' j)
                    rw [heq_v]
                    exact linearPlayState_matches_full H hσ₁_b_agree (L_seen ++ L_new)
                      hσ₁_ok v b' hv
                refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2
                  ⟨Finset.mem_univ _, hPhi, hσ_U⟩, ?_⟩, hσ_key⟩
                rw [hcongr_σ]; exact hσ₁_ok
            have hgood_sub :
                (Finset.univ.filter (fun σ : (V × Fin ℓ) → ZMod 2 =>
                  Φ'.eval σ = true ∧
                  ∀ u ∈ closure Φ'.formSet, ∀ j : Fin ℓ, σ (u, j) = σ₁ (u, j))).filter
                  (fun σ =>
                    let C := (walkResult p nextIdx (rem - 1) σ).1
                    let ρ := fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
                      (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
                    ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ (w : WithTop ℕ)) ⊆
                (Good ∩ SolPass).filter (fun σ => key σ = kp) := by
              intro σ hσ
              rw [Finset.mem_filter] at hσ
              have hσ_fib : σ ∈ SolPass.filter (fun σ => key σ = kp) := by
                rw [hfib_eq_sol]; exact hσ.1
              have hσ_pass := (Finset.mem_filter.1 hσ_fib).1
              have hσ_key := (Finset.mem_filter.1 hσ_fib).2
              have hwalk_eq : (walkResult p i rem σ).1 = (walkResult p nextIdx (rem - 1) σ).1 := by
                have hfb : f.eval σ = b := congrArg Prod.fst hσ_key
                rw [walkResult_fst_resolve_succ hrem (lt_trans hi₁ i.2) (lt_trans hi₂ i.2) hr σ]
                dsimp only [nextIdx]
                by_cases hcond : f.eval σ = a + 1
                · have hb1 : b = a + 1 := hfb ▸ hcond
                  simp only [hcond, hb1, ↓reduceIte]
                · have hnb1 : ¬ b = a + 1 := fun h => hcond (hfb.trans h)
                  simp only [hcond, hnb1, ↓reduceIte]
              refine Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨Finset.mem_filter.2
                ⟨(Finset.mem_filter.1 hσ_pass).1, ?_⟩, hσ_pass⟩, hσ_key⟩
              simpa [hwalk_eq] using hσ.2
            rw [hfib_eq_sol]
            exact hih.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hgood_sub))
          have hsum_good : SolPass.card ≤
              2 ^ ((c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1)) * Good.card := by
            calc SolPass.card
                = ∑ kp ∈ keys, (SolPass.filter fun σ => key σ = kp).card := hSolPass_part
              _ ≤ ∑ kp ∈ keys, 2 ^ ((c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1)) *
                    ((Good ∩ SolPass).filter fun σ => key σ = kp).card :=
                  Finset.sum_le_sum hfiber_ih
              _ = 2 ^ ((c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1)) * (Good ∩ SolPass).card := by
                  rw [← Finset.mul_sum, hGood_part]
              _ ≤ 2 ^ ((c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1)) * Good.card :=
                  Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_left)
          have hexp_eq : b_new * (ℓ - 1) + (c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1) =
              (c - st_seen.2.2.2.1) * (ℓ - 1) := by
            rw [← Nat.add_mul]
            congr 1
            omega
          calc Sol.card
              ≤ 2 ^ (b_new * (ℓ - 1)) * SolPass.card := hstep_card
            _ ≤ 2 ^ (b_new * (ℓ - 1)) *
                  (2 ^ ((c - (st_seen.2.2.2.1 + b_new)) * (ℓ - 1)) * Good.card) :=
                Nat.mul_le_mul_left _ hsum_good
            _ = 2 ^ ((c - st_seen.2.2.2.1) * (ℓ - 1)) * Good.card := by
                rw [← mul_assoc, ← pow_add, hexp_eq]

/-- **Theorem 24 (natural-number counting form)**: for a `2`-stifling gadget `g`, any
`(Π, C₀, Σ, t)`-random walk with `t ≤ w - |tildeCl(L(C₀))| + |ρ₀|` reaches a clause `C` whose
induced partial assignment `(hat σ)|_{Cl(L(C))}` stays in `A` within game distance `w` of `ρ₀`
with fraction at least `2^{-c(ℓ-1)}`. -/
theorem theorem24_random_walk_nat {φ : CNF V} {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool}
    (hg : IsKStifling g 2) (p : ResXorProof (cnfLift φ g)) (i₀ : Fin p.size)
    (τ : (V × Fin ℓ) → ZMod 2) (hτ : (p.clause i₀).eval τ = false)
    {A : Set (V → Option Bool)} (hA : ProperSet φ A) (H : LinearDesc V) {w c t : ℕ}
    (hwin : H.IsWinningFrom A
      (fullToPartial (liftAssign g (fun x => zmod2ToBool (τ x)))
        (closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ))))) w c)
    (ht_le : t + (amortizedClosure (ℓ := ℓ)
        ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card ≤
      w + (closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card) :
    let S₀ := closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))
    let ρ₀ := fullToPartial (liftAssign g (fun x => zmod2ToBool (τ x))) S₀
    let Sigma : Finset ((V × Fin ℓ) → ZMod 2) :=
      Finset.univ.filter fun σ =>
        (p.clause i₀).eval σ = false ∧
        ∀ v ∈ S₀, liftAssign g (fun x => zmod2ToBool (σ x)) v =
          liftAssign g (fun x => zmod2ToBool (τ x)) v
    let Good := @Finset.filter _ (fun σ =>
      let C := (walkResult p i₀ t σ).1
      let ρ := fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
        (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
      ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ (w : WithTop ℕ))
      (fun _ => @instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) Sigma
    Sigma.Nonempty ∧ Sigma.card ≤ 2 ^ (c * (ℓ - 1)) * Good.card := by
  classical
  intro S₀ ρ₀ Sigma Good
  have hρ₀_card : assignCard ρ₀ = S₀.card := fullToPartial_card _ S₀
  have hτ_mem : τ ∈ Sigma := Finset.mem_filter.2 ⟨Finset.mem_univ _, hτ, fun _ _ => rfl⟩
  refine ⟨⟨τ, hτ_mem⟩, ?_⟩
  let Φ₀ := (p.clause i₀).negSystem
  have hΦ₀_forms : Φ₀.formSet = (p.clause i₀).forms := by
    ext f
    rw [LinearSystem.formSet_eq_coe_forms, LinearClause.forms_negSystem]
  have ht_le' : t + (amortizedClosure (ℓ := ℓ)
      ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card ≤ w + assignCard ρ₀ := by
    rwa [hρ₀_card]
  let key (σ : (V × Fin ℓ) → ZMod 2) : S₀ → Fin ℓ → ZMod 2 := fun u j => σ (u.1, j)
  let keys := Sigma.image key
  have hSig_part : Sigma.card = ∑ π ∈ keys, (Sigma.filter fun σ => key σ = π).card :=
    Finset.card_eq_sum_card_fiberwise fun σ hσ => Finset.mem_image_of_mem key hσ
  have hGood_part : Good.card = ∑ π ∈ keys, (Good.filter fun σ => key σ = π).card :=
    Finset.card_eq_sum_card_fiberwise fun σ hσ =>
      Finset.mem_image_of_mem key (Finset.mem_filter.1 hσ).1
  have hfib : ∀ π ∈ keys,
      (Sigma.filter fun σ => key σ = π).card ≤
        2 ^ (c * (ℓ - 1)) * (Good.filter fun σ => key σ = π).card := by
    intro π hπ
    obtain ⟨σ₀, hσ₀_Sig, hσ₀_key⟩ := Finset.mem_image.1 hπ
    have hσ₀_eval : (p.clause i₀).eval σ₀ = false := (Finset.mem_filter.1 hσ₀_Sig).2.1
    have hσ₀_hat : ∀ v ∈ S₀, liftAssign g (fun x => zmod2ToBool (σ₀ x)) v =
        liftAssign g (fun x => zmod2ToBool (τ x)) v := (Finset.mem_filter.1 hσ₀_Sig).2.2
    have hσ₀_Phi : Φ₀.eval σ₀ = true :=
      (LinearClause.negSystem_eval_eq_true_iff _ _).2 hσ₀_eval
    have hΦ₀_eval : ∀ σ, Φ₀.eval σ = true → (p.clause i₀).eval σ = false := fun σ hσ =>
      (LinearClause.negSystem_eval_eq_true_iff _ _).1 hσ
    have hΦ₀_sub : ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ))) ⊆
        (Submodule.span (ZMod 2) Φ₀.formSet : Set (LinearForm (V × Fin ℓ))) := by
      rw [hΦ₀_forms]; exact Submodule.subset_span
    have hac0 : (amortizedClosure Φ₀.formSet).card + t ≤
        (amortizedClosure (ℓ := ℓ)
          ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card + t := by
      rw [hΦ₀_forms]
    have hagr0 : ∀ v b, ρ₀ v = some b → liftAssign g (fun x => zmod2ToBool (σ₀ x)) v = b := by
      intro v b hv
      dsimp only [ρ₀] at hv
      rw [fullToPartial_apply] at hv
      split_ifs at hv with hvS
      simp only [Option.some.injEq] at hv
      rw [hσ₀_hat v hvS, hv]
    have hdom0 : assignDom (linearPlayState H ρ₀
        (liftAssign g fun x => zmod2ToBool (σ₀ x)) []).1 = closure Φ₀.formSet := by
      rw [hΦ₀_forms]
      change assignDom ρ₀ = S₀
      exact fullToPartial_dom _ S₀
    have hind := walk_prob_ind hg hA hwin ht_le' t i₀ Φ₀ [] σ₀ hσ₀_Phi hΦ₀_eval hΦ₀_sub
      hac0 hagr0 rfl hdom0
    have hb0 : (linearPlayState H ρ₀
        (liftAssign g fun x => zmod2ToBool (σ₀ x)) []).2.2.2.1 = 0 := by
      rw [linearPlayState_eq_foldl]; rfl
    dsimp only at hind
    rw [hb0, Nat.sub_zero] at hind
    have hfib_eq : Sigma.filter (fun σ => key σ = π) =
        Finset.univ.filter (fun σ : (V × Fin ℓ) → ZMod 2 =>
          Φ₀.eval σ = true ∧ ∀ u ∈ closure Φ₀.formSet, ∀ j : Fin ℓ, σ (u, j) = σ₀ (u, j)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma, Φ₀,
        LinearClause.negSystem_eval_eq_true_iff, hΦ₀_forms]
      constructor
      · rintro ⟨⟨hC0, _⟩, hkey⟩
        refine ⟨hC0, fun u hu j => ?_⟩
        exact congrFun (congrFun (hkey.trans hσ₀_key.symm) ⟨u, hu⟩) j
      · rintro ⟨hC0, hall⟩
        have hkey : key σ = π := by
          rw [← hσ₀_key]
          exact funext fun ⟨u, hu⟩ => funext fun j => hall u hu j
        have hhat : ∀ v ∈ S₀, liftAssign g (fun x => zmod2ToBool (σ x)) v =
            liftAssign g (fun x => zmod2ToBool (τ x)) v := fun v hv => by
          rw [← hσ₀_hat v hv]
          simp only [liftAssign_apply]; congr 1; funext j; exact congrArg zmod2ToBool (hall v hv j)
        exact ⟨⟨hC0, hhat⟩, hkey⟩
    have hgood_sub : (Finset.univ.filter (fun σ : (V × Fin ℓ) → ZMod 2 =>
        Φ₀.eval σ = true ∧ ∀ u ∈ closure Φ₀.formSet, ∀ j : Fin ℓ, σ (u, j) = σ₀ (u, j))).filter
        (fun σ =>
          let C := (walkResult p i₀ t σ).1
          let ρ := fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
            (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
          ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ (w : WithTop ℕ)) ⊆
        Good.filter (fun σ => key σ = π) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hσ_fib : σ ∈ Sigma.filter (fun σ => key σ = π) := by rw [hfib_eq]; exact hσ.1
      rw [Finset.mem_filter] at hσ_fib
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hσ_fib.1, hσ.2⟩, hσ_fib.2⟩
    rw [hfib_eq]
    exact hind.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hgood_sub))
  rw [hSig_part, hGood_part, Finset.mul_sum]
  exact Finset.sum_le_sum hfib

/-- **Theorem 24 (real-valued probability form)**: the probability over uniform `σ ∈ Σ` that
`(hat σ)|_{Cl(L(C))} ∈ A` and `Δ_{A, H}(ρ₀, (hat σ)|_{Cl(L(C))}) ≤ w` is at least
`2^{-c(ℓ-1)}`. -/
theorem theorem24_random_walk {φ : CNF V} {ℓ : ℕ} {g : (Fin ℓ → Bool) → Bool}
    (hg : IsKStifling g 2) (p : ResXorProof (cnfLift φ g)) (i₀ : Fin p.size)
    (τ : (V × Fin ℓ) → ZMod 2) (hτ : (p.clause i₀).eval τ = false)
    {A : Set (V → Option Bool)} (hA : ProperSet φ A) (H : LinearDesc V) {w c t : ℕ}
    (hwin : H.IsWinningFrom A
      (fullToPartial (liftAssign g (fun x => zmod2ToBool (τ x)))
        (closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ))))) w c)
    (ht_le : t + (amortizedClosure (ℓ := ℓ)
        ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card ≤
      w + (closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))).card) :
    let S₀ := closure (ℓ := ℓ) ((p.clause i₀).forms : Set (LinearForm (V × Fin ℓ)))
    let ρ₀ := fullToPartial (liftAssign g (fun x => zmod2ToBool (τ x))) S₀
    let Sigma : Finset ((V × Fin ℓ) → ZMod 2) :=
      Finset.univ.filter fun σ =>
        (p.clause i₀).eval σ = false ∧
        ∀ v ∈ S₀, liftAssign g (fun x => zmod2ToBool (σ x)) v =
          liftAssign g (fun x => zmod2ToBool (τ x)) v
    let Good := @Finset.filter _ (fun σ =>
      let C := (walkResult p i₀ t σ).1
      let ρ := fullToPartial (liftAssign g (fun x => zmod2ToBool (σ x)))
        (closure (ℓ := ℓ) ((p.clause C).forms : Set (LinearForm (V × Fin ℓ))))
      ρ ∈ A ∧ gameDistance A (H.StepFrom ρ₀) ρ₀ ρ ≤ (w : WithTop ℕ))
      (fun _ => @instDecidableAnd _ _ (Classical.propDecidable _) inferInstance) Sigma
    Sigma.Nonempty ∧
      (1 : ℝ) / (2 : ℝ) ^ (c * (ℓ - 1)) ≤ (Good.card : ℝ) / (Sigma.card : ℝ) := by
  classical
  intro S₀ ρ₀ Sigma Good
  obtain ⟨hne, hnat⟩ := theorem24_random_walk_nat hg p i₀ τ hτ hA H hwin ht_le
  refine ⟨hne, ?_⟩
  have hreal : (Sigma.card : ℝ) ≤ ((2 : ℝ) ^ (c * (ℓ - 1))) * (Good.card : ℝ) := by
    exact_mod_cast hnat
  have hposSig : (0 : ℝ) < Sigma.card := Nat.cast_pos.2 hne.card_pos
  have hposPow : (0 : ℝ) < (2 : ℝ) ^ (c * (ℓ - 1)) := pow_pos (by norm_num) _
  rw [div_le_div_iff₀ hposPow hposSig]
  linarith

end Theorem24

end Papers.lipics_itcs_2026_81
