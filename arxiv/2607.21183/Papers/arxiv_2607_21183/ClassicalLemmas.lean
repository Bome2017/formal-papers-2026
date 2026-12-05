module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.ClassicalPiP2
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-!
# Classical Complexity Lemmas 4.2 and 4.4 (`arXiv:2607.21183`)

- **Lemma 4.2 (`lemma_sat_to_rep`)**: `SAT(Γ⁺) ∈ P → RepABD(Γ), RepABDsub(Γ) ∈ coNP`.
- **Lemma 4.4 (`lemma_P1ABDcoNPhard_paramM`, `lemma_P1ABDcoNPhard`)**:
  `t ∈ ⟨Γ⟩_≠ ∨ T ∈ ⟨Γ⟩_≠ → RepABD(Γ)` is `coNP`-hard (with `|M| = 0`).
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private def countOnlyFirst (A B : List ℕ) : ℕ :=
  (List.range A.length).countP fun i =>
    !((List.range i).any fun j => A.getD j 0 == A.getD i 0) && !B.contains (A.getD i 0)

private theorem countOnlyFirst_eq (A B : List ℕ) :
    countOnlyFirst A B = (A.toFinset \ B.toFinset).card := by
  classical
  unfold countOnlyFirst
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range A.length).filter fun i =>
      !((List.range i).any fun j => A.getD j 0 == A.getD i 0) &&
        !B.contains (A.getD i 0)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun i _ => A.getD i 0) ?_ ?_ ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hi
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, List.getD_eq_getElem _ _ hi.1]
    exact ⟨List.getElem_mem hi.1, by have h2 := hi.2.2; rwa [List.getD_eq_getElem _ _ hi.1] at h2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false] at hi₁ hi₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hi₂.2.1 i₁ hlt (beq_iff_eq.mpr heq)
    · exact hi₁.2.1 i₂ hgt (beq_iff_eq.mpr heq.symm)
  · intro x hx
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset] at hx
    have hex : ∃ i, i < A.length ∧ A.getD i 0 = x := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx.1
      exact ⟨i, hi, List.getD_eq_getElem _ _ hi⟩
    let i := Nat.find hex
    have hi : i < A.length ∧ A.getD i 0 = x := Nat.find_spec hex
    refine ⟨i, ?_, hi.2⟩
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem, decide_eq_false_iff_not]
    refine ⟨hi.1, fun j hj hbeq => ?_, hi.2.symm ▸ hx.2⟩
    exact Nat.find_min hex hj ⟨lt_trans hj hi.1, (beq_iff_eq.mp hbeq).trans hi.2⟩

private theorem computableInPolyTime_countOnlyFirst {α : Type} {enc : α ↪ List Bool}
    {f g : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => countOnlyFirst (f x) (g x)) enc encUnary := by
  let eAI := encPair enc encUnary
  let hf1 := hf.comp (fst enc encUnary)
  let hg1 := hg.comp (fst enc encUnary)
  let hfi := listGetDWithInput hf1 (snd enc encUnary) 0
  have hfirst : ComputableInPolyTime
      (fun p : α × ℕ => !((List.range p.2).any fun j => (f p.1).getD j 0 == (f p.1).getD p.2 0))
      eAI encBool :=
    bool_not.comp (anyWithInput (unary_range' (snd enc encUnary))
      (beq (listGetDWithInput (hf1.comp (fst eAI encUnary)) (snd eAI encUnary) 0)
        (hfi.comp (fst eAI encUnary))))
  have hnotB : ComputableInPolyTime (fun p : α × ℕ => !(g p.1).contains ((f p.1).getD p.2 0))
      eAI encBool :=
    bool_not.comp (contains hg1 hfi)
  exact countPWithInput (unary_range' ((length_list encNat).comp hf))
    (bool_and.comp (hfirst.prod hnotB))

/-- Computing `symmDiffCardList` on lists of variables is polynomial-time. -/
theorem computableInPolyTime_symmDiffCardList {α : Type} {enc : α ↪ List Bool}
    {f g : α → List ℕ}
    (hf : ComputableInPolyTime f enc (encList encNat))
    (hg : ComputableInPolyTime g enc (encList encNat)) :
    ComputableInPolyTime (fun x => symmDiffCardList (f x) (g x)) enc encUnary := by
  have hsum := unary_add' (computableInPolyTime_countOnlyFirst hf hg)
    (computableInPolyTime_countOnlyFirst hg hf)
  have heq : (fun x => symmDiffCardList (f x) (g x)) =
      (fun x => countOnlyFirst (f x) (g x) + countOnlyFirst (g x) (f x)) := by
    funext x
    rw [symmDiffCardList_eq, countOnlyFirst_eq, countOnlyFirst_eq, symmDiffCard_eq, symmDiff_def,
      Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (Finset.mem_sdiff.mp ha1).2 (Finset.mem_sdiff.mp ha2).1
  rw [heq]
  exact hsum

/-! ### Lemma 4.2 (`lemma:sat_to_rep`): `SAT(Γ⁺) ∈ P → RepABD(Γ), RepABDsub(Γ) ∈ coNP` -/

/-- **Lemma 4.2** of `arXiv:2607.21183`:
if `SAT(Γ⁺) ∈ P`, then both `RepABD(Γ)` and `RepABDsub(Γ)` belong to `coNP`. -/
theorem lemma_sat_to_rep {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hsat : CSPSAT (plusArity arity) (plusSem sem) ∈ P (encCSP (encPlusRel encRel) encNat)) :
    RepABD arity sem ∈ coNP (encRepABDInstance encRel) ∧
    RepABDsub arity sem ∈ coNP (encRepABDInstance encRel) := by
  classical
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := hsat
  -- Polynomial-time explanation tester using `dec` on `Γ⁺`:
  let mkKBE (x : RepABDInstance Rel) (E : List ℕ) : CSP (Rel ⊕ Bool) ℕ :=
    x.kb.map (fun c => ⟨Sum.inl c.rel, c.scope⟩) ++ E.map (fun v => ⟨Sum.inr true, [v]⟩)
  let checkExpl (x : RepABDInstance Rel) (E : List ℕ) : Bool :=
    dec (mkKBE x E) && x.M.all fun m => !dec (mkKBE x E ++ [⟨Sum.inr false, [m]⟩])
  have hcheckExpl_iff : ∀ (x : RepABDInstance Rel) (hWF : x.WellFormed arity) (E : List ℕ),
      E.toFinset ⊆ x.H.toFinset →
      (checkExpl x E = true ↔ IsExplanation sem x.toAbduction E.toFinset) := by
    intro x hWF E hEsub
    have hwf_kbe : CSP.WellFormed (plusArity arity) (mkKBE x E) := fun c hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1; simpa [plusArity_inl] using hWF.1.1 d hd
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    have heval_kbe : ∀ σ, (mkKBE x E).eval (plusSem sem) σ = true ↔
        x.kb.eval sem σ = true ∧ ∀ v ∈ E.toFinset, σ v = true := by
      intro σ
      simp only [mkKBE, CSP.eval, List.all_append, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_def, Constraint.eval, plusSem_inl, plusSem_inr_singleton, List.map_cons,
        List.map_nil, List.mem_toFinset]
      rfl
    simp only [checkExpl, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    simp only [ne_eq, ← hdec_iff, CSPSAT, Set.mem_ofPred_eq, CSP.Satisfiable]
    constructor
    · rintro ⟨⟨_, ⟨σ, hσ⟩⟩, hent⟩
      refine ⟨hEsub, ⟨σ, (heval_kbe σ).mp hσ⟩, fun τ hτkb hτE m hm => ?_⟩
      by_contra hτm
      have hτmf : τ m = false := Bool.eq_false_iff.mpr hτm
      have hwf_m : CSP.WellFormed (plusArity arity) (mkKBE x E ++ [⟨Sum.inr false, [m]⟩]) :=
        fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact hwf_kbe c h1
          · simp only [List.mem_singleton] at h2; subst h2; rfl
      exact hent m hm ⟨hwf_m, ⟨τ, by
        rw [CSP.eval, List.all_append, Bool.and_eq_true]
        exact ⟨(heval_kbe τ).mpr ⟨hτkb, hτE⟩,
          by simp [Constraint.eval, plusSem_inr_singleton, hτmf]⟩⟩⟩
    · rintro ⟨_, ⟨σ, hσkb, hσE⟩, hent⟩
      refine ⟨⟨hwf_kbe, ⟨σ, (heval_kbe σ).mpr ⟨hσkb, hσE⟩⟩⟩, fun m hm ⟨_, τ, hτ⟩ => ?_⟩
      rw [CSP.eval, List.all_append, Bool.and_eq_true] at hτ
      obtain ⟨hτkb, hτE⟩ := (heval_kbe τ).mp hτ.1
      have hτm : τ m = false := by simpa [Constraint.eval, plusSem_inr_singleton] using hτ.2
      have := hent τ hτkb hτE m hm
      rw [this] at hτm; exact absurd hτm (by decide)
  have hmkKBE_poly : ComputableInPolyTime
      (fun p : RepABDInstance Rel × List ℕ => mkKBE p.1 p.2)
      (encPair (encRepABDInstance encRel) (encList encNat)) (encCSP (encPlusRel encRel) encNat)
        := by
    unfold mkKBE
    let eIn := encPair (encRepABDInstance encRel) (encList encNat)
    let eC := encConstraint (encPlusRel encRel) encNat
    have h1 : ComputableInPolyTime
        (fun p : RepABDInstance Rel × List ℕ => p.1.kb.map fun c => (⟨Sum.inl c.rel,
          c.scope⟩ : Constraint (Rel ⊕ Bool) ℕ))
        eIn (encCSP (encPlusRel encRel) encNat) := by
      refine mapWithInput ((encRepABDInstance_kb_polyTime encRel).comp (fst _ _)) ?_
      have hrel : ComputableInPolyTime
          (fun q : (RepABDInstance Rel × List ℕ) × Constraint Rel ℕ => Sum.inl (β := Bool) q.2.rel)
          (encPair eIn (encConstraint encRel encNat)) (encPlusRel encRel) := by
        simpa only [Function.comp_def] using
          (of_finite (encIn := encRel) (encOut := encPlusRel encRel) Sum.inl).comp
            (encConstraint_rel_polyTime (snd _ _))
      exact encConstraint_mk_polyTime hrel (encConstraint_scope_polyTime (snd _ _))
    have h2 : ComputableInPolyTime
        (fun p : RepABDInstance Rel × List ℕ => p.2.map fun v => (⟨Sum.inr true,
          [v]⟩ : Constraint (Rel ⊕ Bool) ℕ))
        eIn (encCSP (encPlusRel encRel) encNat) :=
      mapWithInput (snd _ _)
        (encConstraint_mk_polyTime (const (Sum.inr true)) (cons' (snd _ _) (const [])))
    exact (listAppend (enc := eC)).comp (h1.prod h2)
  have hcheckExpl_poly : ComputableInPolyTime
      (fun p : RepABDInstance Rel × List ℕ => checkExpl p.1 p.2)
      (encPair (encRepABDInstance encRel) (encList encNat)) encBool := by
    let eC := encConstraint (encPlusRel encRel) encNat
    have hcm : ComputableInPolyTime
        (fun q : (RepABDInstance Rel × List ℕ) × ℕ =>
          [(⟨Sum.inr false, [q.2]⟩ : Constraint (Rel ⊕ Bool) ℕ)])
        (encPair (encPair (encRepABDInstance encRel) (encList encNat)) encNat)
        (encCSP (encPlusRel encRel) encNat) :=
      cons' (encConstraint_mk_polyTime (const (Sum.inr false)) (cons' (snd _ _) (const [])))
        (const [])
    have hstep : ComputableInPolyTime
        (fun q : (RepABDInstance Rel × List ℕ) × ℕ =>
          !dec (mkKBE q.1.1 q.1.2 ++ [⟨Sum.inr false, [q.2]⟩]))
        (encPair (encPair (encRepABDInstance encRel) (encList encNat)) encNat) encBool := by
      simpa only [Function.comp_def] using
        bool_not.comp (hdec_poly.comp
          ((listAppend (enc := eC)).comp ((hmkKBE_poly.comp (fst _ _)).prod hcm)))
    exact bool_and.comp ((hdec_poly.comp hmkKBE_poly).prod
      (allWithInput ((encRepABDInstance_M_polyTime encRel).comp (fst _ _)) hstep))
  let mkE (x : RepABDInstance Rel) (eb : List Bool) : List ℕ :=
    (List.range x.H.length).flatMap fun i => if eb.getD i false then [x.H.getD i 0] else []
  have hmkE_poly : ComputableInPolyTime (fun p : RepABDInstance Rel × List Bool => mkE p.1 p.2)
      (encPair (encRepABDInstance encRel) encBits) (encList encNat) := by
    unfold mkE
    refine flatMapWithInput (unary_range' ((length_list encNat).comp
      ((encRepABDInstance_H_polyTime encRel).comp (fst _ _)))) ?_
    exact (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false).ite
      (cons' (listGetDWithInput
        ((encRepABDInstance_H_polyTime encRel).comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)
        (const []))
      (const [])
  -- `RepABDᶜ ∈ NP` via verifier checking `¬validRepABD ∨ (∃ E' ∈ S, ¬checkExpl) ∨ (checkExpl ∧ ∀ E'
  -- ∈ S, d > k)`!
  have h1 : RepABD arity sem ∈ coNP (encRepABDInstance encRel) := by
    rw [mem_coNP]
    let V : RepABDInstance Rel × List Bool → Bool := fun ⟨x, w⟩ =>
      let E := mkE x w
      !validRepABD arity x ||
        x.S.any (fun E' => !checkExpl x E') ||
        (checkExpl x E && x.S.all fun E' => decide (x.k < symmDiffCardList E E'))
    have hV_poly : ComputableInPolyTime V (encPair (encRepABDInstance encRel) encBits) encBool := by
      have hx := fst (encRepABDInstance encRel) encBits
      have hE := hmkE_poly
      have hS := (encRepABDInstance_S_polyTime encRel).comp hx
      have hk := (encRepABDInstance_k_polyTime encRel).comp hx
      let eQ := encPair (encPair (encRepABDInstance encRel) encBits) (encList encNat)
      have hbad_body : ComputableInPolyTime
          (fun q : (RepABDInstance Rel × List Bool) × List ℕ => !checkExpl q.1.1 q.2)
          eQ encBool := by
        simpa only [Function.comp_def] using
          bool_not.comp (hcheckExpl_poly.comp ((hx.comp (fst _ _)).prod (snd _ _)))
      have hbadS := anyWithInput (test := fun p E' => !checkExpl p.1 E') hS hbad_body
      have hfarS_body : ComputableInPolyTime
          (fun q : (RepABDInstance Rel × List Bool) × List ℕ =>
            decide (q.1.1.k < symmDiffCardList (mkE q.1.1 q.1.2) q.2)) eQ encBool := by
        simpa only [Function.comp_def] using
          binary_lt.comp ((hk.comp (fst _ _)).prod
            (unary_to_binary.comp (computableInPolyTime_symmDiffCardList (hE.comp (fst _ _))
              (snd _ _))))
      have hfarS := allWithInput
        (test := fun p E' => decide (p.1.k < symmDiffCardList (mkE p.1 p.2) E')) hS hfarS_body
      exact bool_or.comp ((bool_or.comp
        ((bool_not.comp ((computableInPolyTime_validRepABD encRel arity).comp hx)).prod hbadS)).prod
        (bool_and.comp ((hcheckExpl_poly.comp (hx.prod hE)).prod hfarS)))
    refine ⟨Polynomial.X, V, hV_poly, fun x => ?_⟩
    simp only [Set.mem_compl_iff, mem_RepABD_iff, Polynomial.eval_X, V,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.eq_false_iff, decide_eq_true_eq]
    constructor
    · intro hnot
      by_cases hWF : x.WellFormed arity
      · have hS_sub : ∀ E' ∈ x.S, E'.toFinset ⊆ x.H.toFinset := fun E' hE' v hv =>
          List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv))
        by_cases hS : ∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset
        · have hnot_cov : ¬∀ E, IsExplanation sem x.toAbduction E →
              ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k := fun hc => hnot ⟨hWF, hS, hc⟩
          push Not at hnot_cov
          obtain ⟨E, hE, hfar⟩ := hnot_cov
          have hHle := (repABD_lengths_le encRel x).1
          let L := (encRepABDInstance encRel x).length
          let eb := (List.range L).map fun i => decide (x.H.getD i 0 ∈ E)
          have heb_eq : (mkE x eb).toFinset = E := by
            ext v; simp only [mkE, eb, List.mem_toFinset, List.mem_flatMap, List.mem_range]
            constructor
            · rintro ⟨i, hi, hsome⟩
              have hiL : i < L := lt_of_lt_of_le hi hHle
              rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map,
                List.getElem_range] at hsome
              split_ifs at hsome with hm
              · simp only [List.mem_singleton] at hsome; exact hsome ▸ of_decide_eq_true hm
              · exact nomatch hsome
            · intro hv
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hE.1 hv))
              have hiL : i < L := lt_of_lt_of_le hi hHle
              have hi' : i < x.H.length := hi
              refine ⟨i, hi', ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map, List.getElem_range]
              change x.H[i] ∈ if decide (x.H.getD i 0 ∈ E) = true then [x.H.getD i 0] else []
              rw [List.getD_eq_getElem _ _ hi']
              simp only [show x.H[i] ∈ E from hv, decide_true, ↓reduceIte, List.mem_singleton]
          refine ⟨eb, by simp [eb, L],
            Or.inr ⟨(hcheckExpl_iff x hWF (mkE x eb) (heb_eq ▸ hE.1)).mpr (heb_eq ▸ hE),
              fun E' hE' => ?_⟩⟩
          rw [symmDiffCardList_eq, heb_eq]; exact hfar E' hE'
        · push Not at hS; obtain ⟨E', hE', hbad⟩ := hS
          exact ⟨List.replicate (encRepABDInstance encRel x).length false, by simp,
            Or.inl (Or.inr ⟨E', hE', mt (hcheckExpl_iff x hWF E' (hS_sub E' hE')).mp hbad⟩)⟩
      · exact ⟨List.replicate (encRepABDInstance encRel x).length false, by simp,
          Or.inl (Or.inl (mt (validRepABD_eq_true_iff arity x).mp hWF))⟩
    · rintro ⟨w, _, (hbad | ⟨E', hE', hbad⟩) | ⟨hce, hfar⟩⟩
      · intro h; exact hbad ((validRepABD_eq_true_iff arity x).mpr h.1)
      · rintro ⟨hWF, hS, _⟩
        have hsub : E'.toFinset ⊆ x.H.toFinset := fun v hv =>
          List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv))
        exact hbad ((hcheckExpl_iff x hWF E' hsub).mpr (hS E' hE'))
      · rintro ⟨hWF, _, hrep⟩
        have hsub : (mkE x w).toFinset ⊆ x.H.toFinset := fun v hv => by
          obtain ⟨i, hi, hsome⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
          split_ifs at hsome
          · simp only [List.mem_singleton] at hsome; subst hsome
            rw [List.mem_toFinset, List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
            exact List.getElem_mem (List.mem_range.mp hi)
          · exact nomatch hsome
        obtain ⟨E', hE', hd⟩ :=
          hrep (mkE x w).toFinset ((hcheckExpl_iff x hWF (mkE x w) hsub).mp hce)
        have hgt := hfar E' hE'
        rw [symmDiffCardList_eq] at hgt; omega
  -- `RepABDsubᶜ ∈ NP` similarly, adding `∃ E' ∈ S, ¬isMinExpl E'`!
  have h2 : RepABDsub arity sem ∈ coNP (encRepABDInstance encRel) := by
    rw [mem_coNP]
    let checkMin (x : RepABDInstance Rel) (E : List ℕ) : Bool :=
      checkExpl x E && E.all fun h => !checkExpl x (E.filter (· != h))
    let V : RepABDInstance Rel × List Bool → Bool := fun ⟨x, w⟩ =>
      let E := mkE x w
      !validRepABD arity x ||
        x.S.any (fun E' => !checkMin x E') ||
        (checkMin x E && x.S.all fun E' => decide (x.k < symmDiffCardList E E'))
    have hcheckMin_poly :
        ComputableInPolyTime (fun p : RepABDInstance Rel × List ℕ => checkMin p.1 p.2)
        (encPair (encRepABDInstance encRel) (encList encNat)) encBool :=
      bool_and.comp (hcheckExpl_poly.prod (allWithInput (snd _ _)
        (bool_not.comp (hcheckExpl_poly.comp (((fst _ _).comp (fst _ _)).prod
          (filterWithInput ((snd _ _).comp (fst _ _))
            (ComputableInPolyTime.bne (snd _ _) ((snd _ _).comp (fst _ _)))))))))
    have hcheckMin_iff : ∀ (x : RepABDInstance Rel) (hWF : x.WellFormed arity) (E : List ℕ),
        E.toFinset ⊆ x.H.toFinset →
        (checkMin x E = true ↔ IsMinExplanation sem x.toAbduction E.toFinset) := by
      intro x hWF E hsub
      simp only [checkMin, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
        hcheckExpl_iff x hWF E hsub]
      constructor
      · rintro ⟨hE, hmin_c⟩
        refine ⟨hE, fun E' hss hE' => ?_⟩
        obtain ⟨h, hhE, hhE'⟩ : ∃ h ∈ E.toFinset, h ∉ E' := by
          by_contra hall; push Not at hall
          exact (Finset.ssubset_iff_subset_ne.mp hss).2
            (Finset.Subset.antisymm (Finset.ssubset_iff_subset_ne.mp hss).1 hall)
        have hflt_eq : (E.filter (· != h)).toFinset = E.toFinset.erase h := by
          ext v; simp [Finset.mem_erase, and_comm]
        have hflt_expl : IsExplanation sem x.toAbduction (E.filter (· != h)).toFinset := by
          rw [hflt_eq]
          refine ⟨(Finset.erase_subset h _).trans hE.1,
            let ⟨σ, h1, h2⟩ := hE.2.1; ⟨σ, h1, fun v hv => h2 v (Finset.mem_of_mem_erase hv)⟩,
            fun τ hτkb hτEh m hm => hE'.2.2 τ hτkb (fun v hv => hτEh v (Finset.mem_erase.mpr
              ⟨fun he => hhE' (he ▸ hv), (Finset.ssubset_iff_subset_ne.mp hss).1 hv⟩)) m hm⟩
        exact hmin_c h (List.mem_toFinset.mp hhE)
          ((hcheckExpl_iff x hWF _ (hflt_eq ▸ (Finset.erase_subset h _).trans hsub)).mpr hflt_expl)
      · rintro ⟨hE, hmin⟩
        refine ⟨hE, fun h hh => ?_⟩
        have hflt_eq : (E.filter (· != h)).toFinset = E.toFinset.erase h := by
          ext v; simp [Finset.mem_erase, and_comm]
        rw [ne_eq, hcheckExpl_iff x hWF _ (hflt_eq ▸ (Finset.erase_subset h _).trans hsub), hflt_eq]
        exact hmin (E.toFinset.erase h) (Finset.erase_ssubset (List.mem_toFinset.mpr hh))
    have hV_poly : ComputableInPolyTime V (encPair (encRepABDInstance encRel) encBits) encBool := by
      have hx := fst (encRepABDInstance encRel) encBits
      have hE := hmkE_poly
      have hS := (encRepABDInstance_S_polyTime encRel).comp hx
      have hk := (encRepABDInstance_k_polyTime encRel).comp hx
      let eQ := encPair (encPair (encRepABDInstance encRel) encBits) (encList encNat)
      have hbad_body : ComputableInPolyTime
          (fun q : (RepABDInstance Rel × List Bool) × List ℕ => !checkMin q.1.1 q.2)
          eQ encBool := by
        simpa only [Function.comp_def] using
          bool_not.comp (hcheckMin_poly.comp ((hx.comp (fst _ _)).prod (snd _ _)))
      have hbadS := anyWithInput (test := fun p E' => !checkMin p.1 E') hS hbad_body
      have hfarS_body : ComputableInPolyTime
          (fun q : (RepABDInstance Rel × List Bool) × List ℕ =>
            decide (q.1.1.k < symmDiffCardList (mkE q.1.1 q.1.2) q.2)) eQ encBool := by
        simpa only [Function.comp_def] using
          binary_lt.comp ((hk.comp (fst _ _)).prod
            (unary_to_binary.comp (computableInPolyTime_symmDiffCardList (hE.comp (fst _ _))
              (snd _ _))))
      have hfarS := allWithInput
        (test := fun p E' => decide (p.1.k < symmDiffCardList (mkE p.1 p.2) E')) hS hfarS_body
      exact bool_or.comp ((bool_or.comp
        ((bool_not.comp ((computableInPolyTime_validRepABD encRel arity).comp hx)).prod hbadS)).prod
        (bool_and.comp ((hcheckMin_poly.comp (hx.prod hE)).prod hfarS)))
    refine ⟨Polynomial.X, V, hV_poly, fun x => ?_⟩
    simp only [Set.mem_compl_iff, mem_RepABDsub_iff, Polynomial.eval_X, V,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      Bool.eq_false_iff, decide_eq_true_eq]
    constructor
    · intro hnot
      by_cases hWF : x.WellFormed arity
      · have hS_sub : ∀ E' ∈ x.S, E'.toFinset ⊆ x.H.toFinset := fun E' hE' v hv =>
          List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv))
        by_cases hS : ∀ E' ∈ x.S, IsMinExplanation sem x.toAbduction E'.toFinset
        · have hnot_cov : ¬∀ E, IsMinExplanation sem x.toAbduction E →
              ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k := fun hc => hnot ⟨hWF, hS, hc⟩
          push Not at hnot_cov
          obtain ⟨E, hminE, hfar⟩ := hnot_cov
          have hHle := (repABD_lengths_le encRel x).1
          let L := (encRepABDInstance encRel x).length
          let eb := (List.range L).map fun i => decide (x.H.getD i 0 ∈ E)
          have heb_eq : (mkE x eb).toFinset = E := by
            ext v; simp only [mkE, eb, List.mem_toFinset, List.mem_flatMap, List.mem_range]
            constructor
            · rintro ⟨i, hi, hsome⟩
              have hiL : i < L := lt_of_lt_of_le hi hHle
              rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map,
                List.getElem_range] at hsome
              split_ifs at hsome with hm
              · simp only [List.mem_singleton] at hsome; exact hsome ▸ of_decide_eq_true hm
              · exact nomatch hsome
            · intro hv
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hminE.1.1 hv))
              have hiL : i < L := lt_of_lt_of_le hi hHle
              have hi' : i < x.H.length := hi
              refine ⟨i, hi', ?_⟩
              rw [List.getD_eq_getElem _ _ (by simp [hiL]), List.getElem_map, List.getElem_range]
              change x.H[i] ∈ if decide (x.H.getD i 0 ∈ E) = true then [x.H.getD i 0] else []
              rw [List.getD_eq_getElem _ _ hi']
              simp only [show x.H[i] ∈ E from hv, decide_true, ↓reduceIte, List.mem_singleton]
          refine ⟨eb, by simp [eb, L],
            Or.inr ⟨(hcheckMin_iff x hWF (mkE x eb) (heb_eq ▸ hminE.1.1)).mpr (heb_eq ▸ hminE),
              fun E' hE' => ?_⟩⟩
          rw [symmDiffCardList_eq, heb_eq]; exact hfar E' hE'
        · push Not at hS; obtain ⟨E', hE', hbad⟩ := hS
          exact ⟨List.replicate (encRepABDInstance encRel x).length false, by simp,
            Or.inl (Or.inr ⟨E', hE', mt (hcheckMin_iff x hWF E' (hS_sub E' hE')).mp hbad⟩)⟩
      · exact ⟨List.replicate (encRepABDInstance encRel x).length false, by simp,
          Or.inl (Or.inl (mt (validRepABD_eq_true_iff arity x).mp hWF))⟩
    · rintro ⟨w, _, (hbad | ⟨E', hE', hbad⟩) | ⟨hce, hfar⟩⟩
      · intro h; exact hbad ((validRepABD_eq_true_iff arity x).mpr h.1)
      · rintro ⟨hWF, hS, _⟩
        have hsub : E'.toFinset ⊆ x.H.toFinset := fun v hv =>
          List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv))
        exact hbad ((hcheckMin_iff x hWF E' hsub).mpr (hS E' hE'))
      · rintro ⟨hWF, _, hrep⟩
        have hsub : (mkE x w).toFinset ⊆ x.H.toFinset := fun v hv => by
          obtain ⟨i, hi, hsome⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
          split_ifs at hsome
          · simp only [List.mem_singleton] at hsome; subst hsome
            rw [List.mem_toFinset, List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
            exact List.getElem_mem (List.mem_range.mp hi)
          · exact nomatch hsome
        obtain ⟨E', hE', hd⟩ := hrep _ ((hcheckMin_iff x hWF (mkE x w) hsub).mp hce)
        have hgt := hfar E' hE'
        rw [symmDiffCardList_eq] at hgt; omega
  exact ⟨h1, h2⟩

/-! ### Lemma 4.4 (`lem:P1ABDcoNPhard`): `t ∈ ⟨Γ⟩_≠ ∨ T ∈ ⟨Γ⟩_≠ → coNP`-hard (with `|M| = 0`) -/

/-- Symmetric-difference cardinality of bit-indicator sets over `range n` equals `hammingDist`. -/
theorem symmDiffCard_bits_eq_hammingDist (n : ℕ) (v c : List Bool)
    (hv : v.length = n) :
    symmDiffCard
      ((List.range n).filter fun i => v.getD i false).toFinset
      ((List.range n).filter fun i => c.getD i false).toFinset = hammingDist v c := by
  have hset : symmDiff
      ((List.range n).filter fun i => v.getD i false).toFinset
      ((List.range n).filter fun i => c.getD i false).toFinset =
      ((List.range n).filter fun i => v.getD i false != c.getD i false).toFinset := by
    ext i
    simp only [Finset.mem_symmDiff, List.mem_toFinset, List.mem_filter, List.mem_range]
    cases v.getD i false <;> cases c.getD i false <;> simp
  rw [symmDiffCard_eq, hset, List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← List.countP_eq_length_filter, hammingDist_eq, hv]

/-- Check in polynomial time whether a well-formed `CoveringRadiusInstance` with `radius = 0`
lies in `CoveringRadius`: by hypercube connectivity, `∃ v ∈ {0,1}^n, v ∉ C` iff `C = []` or
some `c ∈ C` has a 1-bit flip differing from every `c' ∈ C`. -/
@[expose]
def coveringRadiusZeroCheck (x : CoveringRadiusInstance) : Bool :=
  x.code.isEmpty || x.code.any fun c =>
    (List.range x.len).any fun j =>
      x.code.all fun c' =>
        (List.range x.len).any fun i =>
          (if i == j then !(c.getD i false) else c.getD i false) != c'.getD i false

/-- Correctness of `coveringRadiusZeroCheck` on well-formed instances with `radius = 0`. -/
theorem coveringRadiusZeroCheck_iff (x : CoveringRadiusInstance)
    (hWF : x.WellFormed) (hr : x.radius = 0) :
    coveringRadiusZeroCheck x = true ↔ x ∈ CoveringRadius := by
  have hd_pos : ∀ (v c : List Bool), v.length = x.len → c.length = x.len →
      (0 < hammingDist v c ↔ v ≠ c) := by
    intro v c hv hc
    constructor
    · intro h heq; subst heq; rw [hammingDist_self] at h; exact Nat.lt_irrefl 0 h
    · intro hne
      by_contra h0
      have hzero : hammingDist v c = 0 := by omega
      apply hne
      refine List.ext_getElem (hv.trans hc.symm) fun i hi _ => ?_
      have hcount := List.countP_eq_zero.mp hzero i (List.mem_range.mpr (hv ▸ hi))
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)] at hcount
      simpa using hcount
  simp only [coveringRadiusZeroCheck, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro (hnil | ⟨c, hc, j, hj, hdiff_all⟩)
    · refine ⟨hWF, List.replicate x.len false, List.length_replicate, fun c hc => ?_⟩
      rw [hnil] at hc; exact nomatch hc
    · let v := (List.range x.len).map fun i => if i == j then !(c.getD i false) else c.getD i false
      refine ⟨hWF, v, by simp [v], fun c' hc' => ?_⟩
      rw [hr, hd_pos v c' (by simp [v]) (hWF c' hc')]
      intro heq
      obtain ⟨i, hi, hne⟩ := hdiff_all c' hc'
      have hvi : v.getD i false = if i == j then !(c.getD i false) else c.getD i false := by
        rw [List.getD_eq_getElem _ _ (by simp [v, hi]), List.getElem_map, List.getElem_range]
      rw [heq] at hvi; rw [← hvi] at hne; simp at hne
  · rintro ⟨_, v, hvlen, hgt⟩
    by_cases hnil : x.code = []
    · exact Or.inl hnil
    · right
      have hne : x.code.toFinset.Nonempty := by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil x.code hnil
        exact ⟨c, List.mem_toFinset.mpr hc⟩
      obtain ⟨c, hc_mem, hc_min⟩ := Finset.exists_min_image x.code.toFinset (hammingDist v) hne
      have hc : c ∈ x.code := List.mem_toFinset.mp hc_mem
      have hpos : 0 < hammingDist v c := hr ▸ hgt c hc
      obtain ⟨j, hj, hdiff⟩ := List.countP_pos_iff.mp hpos
      have hjlt : j < x.len := hvlen ▸ List.mem_range.mp hj
      let c_flip :=
        (List.range x.len).map fun i => if i == j then !(c.getD i false) else c.getD i false
      refine ⟨c, hc, j, hjlt, fun c' hc' => ?_⟩
      have hne_flip : c_flip ≠ c' := by
        intro heq
        have hlt : hammingDist v c_flip < hammingDist v c := by
          have hsum : hammingDist v c_flip + 1 = hammingDist v c := by
            rw [hammingDist_eq, hammingDist_eq, hvlen]
            have hsub : ∀ i ∈ List.range x.len,
                (v.getD i false != c_flip.getD i false) =
                (if i == j then false else v.getD i false != c.getD i false) := by
              intro i hi
              have hilt := List.mem_range.mp hi
              rw [List.getD_eq_getElem c_flip _ (by simp [c_flip, hilt]), List.getElem_map,
                List.getElem_range]
              by_cases hij : i = j
              · subst hij; simp only [beq_self_eq_true, ↓reduceIte]
                cases hvj : v.getD i false <;> cases hcj : c.getD i false <;> simp_all
              · simp only [beq_iff_eq, hij, ↓reduceIte]
            rw [List.countP_congr fun i hi => by rw [hsub i hi]]
            have hrec : ∀ (l : List ℕ), l.Nodup → j ∈ l →
                l.countP (fun i => if i == j then false else v.getD i false != c.getD i false) + 1 =
                l.countP (fun i => v.getD i false != c.getD i false) := by
              intro l hnd hjl
              induction l with
              | nil => exact nomatch hjl
              | cons a tl ih =>
                simp only [List.countP_cons]
                rcases List.mem_cons.mp hjl with rfl | hmem
                · have hnotin : j ∉ tl := (List.nodup_cons.mp hnd).1
                  have hsame :
                      tl.countP (fun i => if i == j then false else v.getD i false !=
                        c.getD i false) =
                      tl.countP (fun i => v.getD i false != c.getD i false) :=
                    List.countP_congr fun i hi => by
                      have : i ≠ j := fun he => hnotin (he ▸ hi)
                      simp [this]
                  rw [hsame]
                  simp only [beq_self_eq_true, ↓reduceIte, hdiff, Bool.false_eq_true, add_zero]
                · have hne : a ≠ j := fun he => (List.nodup_cons.mp hnd).1 (he ▸ hmem)
                  have h1 := ih (List.nodup_cons.mp hnd).2 hmem
                  simp only [show (a == j) = false from beq_false_of_ne hne,
                    Bool.false_eq_true, ↓reduceIte]
                  omega
            exact hrec (List.range x.len) List.nodup_range (List.mem_range.mpr hjlt)
          omega
        have hge := hc_min c' (List.mem_toFinset.mpr hc')
        rw [heq] at hlt; omega
      have hpos' : 0 < hammingDist c_flip c' :=
        (hd_pos c_flip c' (by simp [c_flip]) (hWF c' hc')).mpr hne_flip
      obtain ⟨i, hi, hne_i⟩ := List.countP_pos_iff.mp hpos'
      have hilt : i < x.len := by simpa [c_flip] using List.mem_range.mp hi
      refine ⟨i, hilt, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [c_flip, hilt]), List.getElem_map,
        List.getElem_range] at hne_i
      exact hne_i

/-- `coveringRadiusZeroCheck` is polynomial-time computable. -/
theorem computableInPolyTime_coveringRadiusZeroCheck :
    ComputableInPolyTime coveringRadiusZeroCheck encCoveringRadius encBool := by
  unfold coveringRadiusZeroCheck
  have hcode := encCoveringRadius_code_polyTime (.id' (encIn := encCoveringRadius))
  have hlen := encCoveringRadius_len_polyTime (.id' (encIn := encCoveringRadius))
  have hrange := range.comp hlen
  refine bool_or.comp (((listIsEmpty' encBits).comp hcode).prod (anyWithInput hcode ?_))
  -- Given `(x, c)` with `c ∈ x.code`:
  refine anyWithInput (hrange.comp (fst _ _)) ?_
  -- Given `((x, c), j)`:
  refine allWithInput (hcode.comp ((fst _ _).comp (fst _ _))) ?_
  -- Given `(((x, c), j), c')`:
  refine anyWithInput (hrange.comp (((fst _ _).comp (fst _ _)).comp (fst _ _))) ?_
  -- Given `((((x, c), j), c'), i)`:
  let eT :=
    encPair (encPair (encPair (encPair encCoveringRadius encBits) encUnary) encBits) encUnary
  have hi : ComputableInPolyTime
      (fun t : (((CoveringRadiusInstance × List Bool) × ℕ) × List Bool) × ℕ => t.2)
      eT encUnary := snd _ _
  have hj : ComputableInPolyTime
      (fun t : (((CoveringRadiusInstance × List Bool) × ℕ) × List Bool) × ℕ => t.1.1.2)
      eT encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hc : ComputableInPolyTime
      (fun t : (((CoveringRadiusInstance × List Bool) × ℕ) × List Bool) × ℕ => t.1.1.1.2)
      eT encBits := (snd _ _).comp (((fst _ _).comp (fst _ _)).comp (fst _ _))
  have hc' : ComputableInPolyTime
      (fun t : (((CoveringRadiusInstance × List Bool) × ℕ) × List Bool) × ℕ => t.1.2)
      eT encBits := (snd _ _).comp (fst _ _)
  have hci := bitsGetDWithInput hc hi false
  have hc'i := bitsGetDWithInput hc' hi false
  have hflip := (decide_eq' hi hj).ite (bool_not.comp hci) hci
  exact ComputableInPolyTime.bne hflip hc'i

/-- **Lemma 4.4** (with `|M| = 0` for Lemma 5.6):
if `t ∈ ⟨Γ⟩_≠` or `T ∈ ⟨Γ⟩_≠`, there is a polynomial-time reduction from `CoveringRadiusᶜ`
to `RepABD(Γ)` with `|M| = 0`. -/
theorem lemma_P1ABDcoNPhard_paramM {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : trivialRel ∈ closNeq (langOf arity sem) ∨ trueRel ∈ closNeq (langOf arity sem)) :
    ∃ r : CoveringRadiusInstance → RepABDInstance Rel,
      ComputableInPolyTime r encCoveringRadius (encRepABDInstance encRel) ∧
      (∀ x, x ∈ CoveringRadiusᶜ ↔ r x ∈ RepABD arity sem) ∧
      (∀ x, paramM (r x) = 0) := by
  classical
  -- Map `CoveringRadiusᶜ` to `RepABD Unit` (where `()` is `t` or `T`) with `M = []`, then apply
  -- `lemma_baseIndneq`!
  let uAr : Unit → ℕ := fun _ => 1
  let uSem : Unit → List Bool → Bool :=
    if trivialRel ∈ closNeq (langOf arity sem) then fun _ _ => true
    else fun _ bs => match bs with | [b] => b | _ => false
  let encU : Unit ↪ List Bool :=
    Function.Embedding.trans ⟨fun _ => false, fun _ _ _ => rfl⟩ encBool
  have hsubU : langOf uAr uSem ⊆ closNeq (langOf arity sem) := by
    rintro _ ⟨⟨⟩, rfl⟩
    by_cases ht : trivialRel ∈ closNeq (langOf arity sem)
    · convert ht using 1; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change uSem () (List.ofFn a) = true ↔ True
        simp [uSem, ht]
    · have hT : trueRel ∈ closNeq (langOf arity sem) := h.resolve_left ht
      convert hT using 1; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change uSem () (List.ofFn a) = true ↔ a 0 = true
        simp [uSem, ht, List.ofFn_succ]
  obtain ⟨g, hg_poly, hg_rep, _, _, _, hg_M, _⟩ := lemma_baseIndneq encU encRel
    uAr uSem arity sem hsubU
  let r0 : CoveringRadiusInstance → RepABDInstance Unit := fun x =>
    if x.code.all (fun c => decide (c.length = x.len)) then
      if x.radius = 0 then
        if coveringRadiusZeroCheck x then repNoInstance Unit else repYesInstance Unit
      else
        ⟨(List.range x.len).map fun i => ⟨(), [i]⟩,
         List.range x.len, [],
         x.code.map fun c => (List.range x.len).filter fun i => c.getD i false,
         x.radius⟩
    else repYesInstance Unit
  have hr0_poly : ComputableInPolyTime r0 encCoveringRadius (encRepABDInstance encU) := by
    have hcode := encCoveringRadius_code_polyTime (.id' (encIn := encCoveringRadius))
    have hlen := encCoveringRadius_len_polyTime (.id' (encIn := encCoveringRadius))
    have hrad := encCoveringRadius_radius_polyTime (.id' (encIn := encCoveringRadius))
    have hwf : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => x.code.all (fun c => decide (c.length = x.len)))
        encCoveringRadius encBool := by
      refine allWithInput hcode ?_
      have hcl : ComputableInPolyTime (fun q : CoveringRadiusInstance × List Bool => q.2.length)
          (encPair encCoveringRadius encBits) encUnary := by fun_prop
      exact decide_eq' hcl (hlen.comp (fst _ _))
    have hr0_chk : ComputableInPolyTime (fun x : CoveringRadiusInstance => decide (x.radius = 0))
        encCoveringRadius encBool := decide_eq' hrad (const 0)
    have hkb : ComputableInPolyTime
        (fun x : CoveringRadiusInstance => (List.range x.len).map fun i => (⟨(),
          [i]⟩ : Constraint Unit ℕ))
        encCoveringRadius (encCSP encU encNat) :=
      mapWithInput (range.comp hlen)
        (encConstraint_mk_polyTime (const ()) (cons' (unary_to_binary.comp (snd _ _)) (const [])))
    have hH : ComputableInPolyTime (fun x : CoveringRadiusInstance => List.range x.len)
        encCoveringRadius (encList encNat) := by
      have h := mapWithInput (f := fun (_ : CoveringRadiusInstance) (i : ℕ) => i)
        (range.comp hlen)
        (by simpa only [Function.comp_def] using
          unary_to_binary.comp (snd encCoveringRadius encUnary))
      convert h using 1; funext x; simp
    have hS : ComputableInPolyTime
        (fun x : CoveringRadiusInstance =>
          x.code.map fun c => (List.range x.len).filter fun i => c.getD i false)
        encCoveringRadius (encList (encList encNat)) := by
      refine mapWithInput hcode ?_
      have hflt : ComputableInPolyTime
          (fun q : CoveringRadiusInstance × List Bool =>
            (List.range q.1.len).filter fun i => q.2.getD i false)
          (encPair encCoveringRadius encBits) (encList encUnary) :=
        filterWithInput (range.comp (hlen.comp (fst _ _)))
          (bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false)
      have h := mapWithInput (f := fun (_ : CoveringRadiusInstance × List Bool) (i : ℕ) => i)
        hflt
        (by simpa only [Function.comp_def] using
          unary_to_binary.comp (snd (encPair encCoveringRadius encBits) encUnary))
      convert h using 1; funext q; simp
    have hall := hwf.ite
      (hr0_chk.ite
        (computableInPolyTime_coveringRadiusZeroCheck.ite
          (const (repNoInstance Unit)) (const (repYesInstance Unit)))
        (encRepABDInstance_mk_polyTime encU hkb hH (const []) hS hrad))
      (const (repYesInstance Unit))
    convert hall using 1
    funext x; simp only [r0, decide_eq_true_eq]
  have hr0_iff : ∀ x, x ∈ CoveringRadiusᶜ ↔ r0 x ∈ RepABD uAr uSem := by
    intro x
    by_cases hWF : x.WellFormed
    · have hwf_t : (x.code.all fun c => decide (c.length = x.len)) = true :=
        List.all_eq_true.mpr fun c hc => decide_eq_true (hWF c hc)
      by_cases hr0 : x.radius = 0
      · simp only [r0, hwf_t, ↓reduceIte, hr0]
        rw [Set.mem_compl_iff, ← coveringRadiusZeroCheck_iff x hWF hr0]
        cases hchk : coveringRadiusZeroCheck x
        · simp [repYesInstance_mem_RepABD]
        · simp [repNoInstance_not_mem_RepABD]
      · simp only [r0, hwf_t, ↓reduceIte, hr0]
        have hpos : 1 ≤ x.radius := by omega
        have hI_WF : (⟨(List.range x.len).map fun i => ⟨(), [i]⟩,
            List.range x.len, [],
            x.code.map fun c => (List.range x.len).filter fun i => c.getD i false,
            x.radius⟩ : RepABDInstance Unit).WellFormed uAr := by
          refine ⟨⟨fun c hc => ?_, fun i hi => ?_, fun _ hm => nomatch hm⟩, hpos, fun E' hE' => ?_⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
          · exact List.mem_flatMap.mpr ⟨⟨(), [i]⟩, List.mem_map.mpr ⟨i, hi, rfl⟩, by simp⟩
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hE'
            intro i hi; exact (List.mem_filter.mp hi).1
        have hexpl_iff : ∀ E : Finset ℕ,
            IsExplanation uSem (⟨(List.range x.len).map fun i => ⟨(), [i]⟩,
              List.range x.len, [],
              x.code.map fun c => (List.range x.len).filter fun i => c.getD i false,
              x.radius⟩ : RepABDInstance Unit).toAbduction E ↔
            E ⊆ (List.range x.len).toFinset := by
          intro E
          refine ⟨fun hE => hE.1, fun hsub => ⟨hsub, ⟨fun _ => true, ?_, fun _ _ => rfl⟩,
            fun _ _ _ _ hm => nomatch hm⟩⟩
          rw [CSP.eval, List.all_eq_true]
          intro c hc; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
          simp only [Constraint.eval, List.map_cons, List.map_nil, uSem]
          split_ifs <;> rfl
        simp only [Set.mem_compl_iff, mem_CoveringRadius_iff, hWF, true_and,
          not_exists, not_and, not_forall, not_lt, mem_RepABD_iff, hI_WF, hexpl_iff]
        constructor
        · intro hcov
          refine ⟨fun E' hE' => ?_, fun E hEsub => ?_⟩
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hE'
            intro i hi; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
          · let v : List Bool := (List.range x.len).map fun i => decide (i ∈ E)
            have hvlen : v.length = x.len := by simp [v]
            have hEv : ((List.range x.len).filter fun i => v.getD i false).toFinset = E := by
              ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, v]
              constructor
              · rintro ⟨hi, hget⟩
                rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
                  List.getElem_range] at hget
                exact of_decide_eq_true hget
              · intro hi
                have hilt : i < x.len := List.mem_range.mp (List.mem_toFinset.mp (hEsub hi))
                refine ⟨hilt, ?_⟩
                rw [List.getD_eq_getElem _ _ (by simp [hilt]), List.getElem_map,
                  List.getElem_range]
                exact decide_eq_true hi
            obtain ⟨c, hc, hd⟩ := hcov v hvlen
            refine ⟨(List.range x.len).filter fun i => c.getD i false,
              List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
            rwa [← hEv, symmDiffCard_bits_eq_hammingDist x.len v c hvlen]
        · rintro ⟨_, hrep⟩ v hvlen
          let E : Finset ℕ := ((List.range x.len).filter fun i => v.getD i false).toFinset
          have hEsub : E ⊆ (List.range x.len).toFinset := fun i hi =>
            List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
          obtain ⟨E', hE', hd⟩ := hrep E hEsub
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hE'
          refine ⟨c, hc, ?_⟩
          rwa [← symmDiffCard_bits_eq_hammingDist x.len v c hvlen]
    · have hwf_f : (x.code.all fun c => decide (c.length = x.len)) = false := by
        rw [List.all_eq_false]; rw [CoveringRadiusInstance.wellFormed_iff] at hWF
        push Not at hWF; obtain ⟨c, hc, hne⟩ := hWF
        exact ⟨c, hc, by simp [hne]⟩
      simp only [r0, hwf_f, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
        mem_CoveringRadius_iff]
      exact ⟨fun _ => repYesInstance_mem_RepABD uAr uSem, fun _ h => hWF h.1⟩
  have hr0_M : ∀ x, paramM (r0 x) = 0 := by
    intro x; rw [paramM_eq]; unfold r0; split_ifs <;> simp [repYesInstance_M, repNoInstance_M]
  exact ⟨fun x => g (r0 x), hg_poly.comp hr0_poly,
    fun x => (hr0_iff x).trans (hg_rep (r0 x)),
    fun x => Nat.eq_zero_of_le_zero ((hg_M (r0 x)).trans (le_of_eq (hr0_M x)))⟩

/-- **Lemma 4.4** of `arXiv:2607.21183`:
`RepABD(Γ)` is `coNP`-hard whenever `t ∈ ⟨Γ⟩_≠` or `T ∈ ⟨Γ⟩_≠`. -/
theorem lemma_P1ABDcoNPhard {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : trivialRel ∈ closNeq (langOf arity sem) ∨ trueRel ∈ closNeq (langOf arity sem)) :
    coNPHard (encRepABDInstance encRel) (RepABD arity sem) :=
  let ⟨r, hr_poly, hr_iff, _⟩ := lemma_P1ABDcoNPhard_paramM encRel arity sem h
  CoveringRadius.npHard.compl.trans ⟨r, hr_poly, hr_iff⟩

end Papers.arxiv_2607_21183
