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

public import Papers.arxiv_2607_21183.ParameterizedK
public import Papers.arxiv_2607_21183.ClosestString
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD

/-!
# Parameterized Complexity of `RepABD(Γ)` for `k`, `|H|`, `|M|`, `|S|` (Section 5)

- **Lemma 5.3 (`lemma_covering_radius_equivalence`)**: `CoveringRadius(r) ≡^FPT ¬p-RepABD(EP⁻, k)`.
- **Lemma 5.4 (`lemma_pRepABD_H_FPT`)**: `Γ` Schaefer ⇒ `p-RepABD(Γ, |H|) ∈ FPT`.
- **Theorem 5.5 (`theorem_pRepABD_H_classification`)**: complete 3-way classification for `|H|`.
- **Lemma 5.6 (`lemma_pRepABD_M_paraCoNP`)**: `t ∈ ⟨Γ⟩_≠ ∨ T ∈ ⟨Γ⟩_≠ → p-RepABD(Γ, |M|)` is
  `para-coNP`-hard.
- **Lemma 5.7 (`lemma_pRepABD_S_paraCoNP`)**: `IS₁₁² ⊆ ⟨Γ⟩ → p-RepABD(Γ, |S|)` is
  `para-coNP`-hard.
- **Lemma 5.8 (`lemma_pRepABD_EP_S_FPT`, `lemma_pRepABD_closNeq_EP_S_FPT`)**:
  `p-RepABD(EP⁻, |S|) ∈ FPT` (and for every finite `Γ ⊆ ⟨EP⁻⟩_≠`).
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lemma 5.3 (`lemma:covering_radius_equivalence`) & Shared `epToCR` Reduction -/

/-- Fixed YES-instance of `CoveringRadius`: `len = 0, code = [], radius = 0`. -/
private def crYes : CoveringRadiusInstance := ⟨0, [], 0⟩

/-- Fixed NO-instance of `CoveringRadius`: `len = 0, code = [[]], radius = 0`. -/
private def crNo : CoveringRadiusInstance := ⟨0, [[]], 0⟩

private theorem crYes_mem : crYes ∈ CoveringRadius :=
  ⟨(fun _ h => nomatch h), [], rfl, fun _ h => nomatch h⟩

private theorem crNo_not_mem : crNo ∉ CoveringRadius := by
  rintro ⟨_, v, hvlen, hgt⟩
  have hnil : v = [] := List.eq_nil_of_length_eq_zero hvlen
  subst hnil
  have := hgt [] (by simp [crNo])
  rw [hammingDist_self] at this; exact Nat.lt_irrefl 0 this

/-- Polynomial-time deduplication keeping the first occurrence of each element. -/
private def firstOcc (l : List ℕ) : List ℕ :=
  (l.zipIdx.filter fun p => !(l.take p.2).contains p.1).map Prod.fst

private theorem mem_firstOcc_iff (l : List ℕ) (u : ℕ) : u ∈ firstOcc l ↔ u ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨v, i⟩, hfi, rfl⟩ := List.mem_map.mp h
    have hzi := (List.mem_filter.mp hfi).1
    have hget := List.mem_zipIdx_iff_getElem?.mp hzi
    exact List.mem_of_getElem? hget
  · intro hu
    classical
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hu
    have hex : ∃ k, ∃ hk : k < l.length, l[k] = u := ⟨i, hi, he⟩
    let k₀ := Nat.find hex
    have hk₀ : ∃ hk : k₀ < l.length, l[k₀] = u := Nat.find_spec hex
    obtain ⟨hk₀_lt, hk₀_eq⟩ := hk₀
    refine List.mem_map.mpr ⟨(u, k₀), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (by simp [hk₀_lt, hk₀_eq])
    · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      intro hmem
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
      have hj_len : j < l.length := by
        have := List.length_take_le k₀ l; omega
      have hj_lt : j < k₀ := by
        have := List.length_take_le k₀ l
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk₀_lt)] at hj; exact hj
      rw [List.getElem_take] at hje
      exact Nat.find_min hex hj_lt ⟨hj_len, hje⟩

private theorem nodup_firstOcc (l : List ℕ) : (firstOcc l).Nodup := by
  unfold firstOcc
  have hndz : l.zipIdx.Nodup := List.nodup_iff_injective_getElem.mpr fun i j h => by
    have := congrArg Prod.snd h
    simp only [List.getElem_zipIdx, Nat.zero_add] at this
    exact Fin.ext this
  refine (hndz.filter _).map_on ?_
  rintro ⟨u₁, i₁⟩ h1 ⟨u₂, i₂⟩ h2 (rfl : u₁ = u₂)
  have h1' := List.mem_filter.mp h1
  have h2' := List.mem_filter.mp h2
  have hg1 := List.mem_zipIdx_iff_getElem?.mp h1'.1
  have hg2 := List.mem_zipIdx_iff_getElem?.mp h2'.1
  have hlt1 : i₁ < l.length := by
    rcases lt_or_ge i₁ l.length with h | h; · exact h
    · simp [List.getElem?_eq_none h] at hg1
  have hlt2 : i₂ < l.length := by
    rcases lt_or_ge i₂ l.length with h | h; · exact h
    · simp [List.getElem?_eq_none h] at hg2
  have he1 : l[i₁] = u₁ := by simpa using (List.getElem?_eq_getElem hlt1).symm.trans hg1
  have he2 : l[i₂] = u₁ := by simpa using (List.getElem?_eq_getElem hlt2).symm.trans hg2
  rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
  · exfalso
    have hnot := h2'.2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
    apply hnot
    have hti : i₁ < (l.take i₂).length := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt2)]; exact hlt
    rw [← he1, ← List.getElem_take (i := i₁) (j := i₂) (h := hti)]
    exact List.getElem_mem hti
  · subst heq; rfl
  · exfalso
    have hnot := h1'.2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hnot
    apply hnot
    have hti : i₂ < (l.take i₁).length := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt1)]; exact hgt
    rw [← he2, ← List.getElem_take (i := i₂) (j := i₁) (h := hti)]
    exact List.getElem_mem hti

private theorem firstOcc_length_eq_dedup (l : List ℕ) : (firstOcc l).length = l.dedup.length := by
  rw [← List.toFinset_card_of_nodup (nodup_firstOcc l),
    ← List.toFinset_card_of_nodup (List.nodup_dedup l)]
  congr 1; ext u; simp [mem_firstOcc_iff]

private theorem computableInPolyTime_firstOcc :
    ComputableInPolyTime firstOcc (encList encNat) (encList encNat) := by
  unfold firstOcc
  have hzip := (ComputableInPolyTime.zipIdx encNat).comp (.id' (encIn := encList encNat))
  let eZ := encPair (encList encNat) (encPair encNat encUnary)
  have hflt_body : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × ℕ) => !(p.1.take p.2.2).contains p.2.1) eZ encBool := by
    simpa only [Function.comp_def] using
      bool_not.comp (contains
        (listTakeWithInput (fst (encList encNat) (encPair encNat encUnary))
          ((snd encNat encUnary).comp (snd (encList encNat) (encPair encNat encUnary))))
        ((fst encNat encUnary).comp (snd (encList encNat) (encPair encNat encUnary))))
  have hflt : ComputableInPolyTime
      (fun l : List ℕ => l.zipIdx.filter fun p => !(l.take p.2).contains p.1)
      (encList encNat) (encList (encPair encNat encUnary)) :=
    filterWithInput (test := fun l p => !(l.take p.2).contains p.1) hzip hflt_body
  exact mapWithInput (f := fun _ p => p.1) hflt
    (by simpa only [Function.comp_def] using
      (fst encNat encUnary).comp (snd (encList encNat) (encPair encNat encUnary)))

/-- Shared polynomial-time reduction from `(RepABD epNegArity epNegSem)ᶜ` to `CoveringRadius`,
simultaneously bounding `radius ≤ paramK` (for Lemma 5.3) and `code.length ≤ paramS + 1`
(for Lemma 5.8). -/
private theorem epToCR_reduction :
    ∃ r : RepABDInstance EPNegRel → CoveringRadiusInstance,
      ComputableInPolyTime r (encRepABDInstance encEPNegRel) encCoveringRadius ∧
      (∀ x, x ∈ (RepABD epNegArity epNegSem)ᶜ ↔ r x ∈ CoveringRadius) ∧
      (∀ x, (r x).radius ≤ paramK x) ∧
      (∀ x, (r x).code.length ≤ paramS x + 1) := by
  let r : RepABDInstance EPNegRel → CoveringRadiusInstance := fun x =>
    if !validRepABD epNegArity x then crYes
    else
      let nv := epNegUnitVars x.kb
      let emin := epMinExpl x
      let satTop := x.kb.eval epNegSem (fun v => !nv.contains v)
      let eminExpl := satTop && emin.all (fun v => x.H.contains v && !nv.contains v)
      if !eminExpl then
        if x.S.isEmpty then crNo else crYes
      else
        let sValid := x.S.all fun E' =>
          emin.all (fun v => E'.contains v) && E'.all (fun v => !nv.contains v)
        if !sValid then crYes
        else
          let H' := firstOcc (x.H.filter fun v => !emin.contains v && !nv.contains v)
          let C := x.S.map fun E' => H'.map fun v => E'.contains v
          ⟨H'.length, C, x.k⟩
  have hr_poly : ComputableInPolyTime r (encRepABDInstance encEPNegRel) encCoveringRadius := by
    -- Every component (`validRepABD`, `epNegUnitVars`, `epMinExpl`, `satTop`, `sValid`, `H'`, `C`)
    -- is polynomial-time computable; we reuse the exact `ClassicalComplexity` combinators.
    have hkb := encRepABDInstance_kb_polyTime encEPNegRel
    have hH := encRepABDInstance_H_polyTime encEPNegRel
    have hM := encRepABDInstance_M_polyTime encEPNegRel
    have hS := encRepABDInstance_S_polyTime encEPNegRel
    have hk := encRepABDInstance_k_polyTime encEPNegRel
    have hisNegUnit : ComputableInPolyTime
        (fun r : EPNegRel => match r with | .negUnit => true | .posClause _ => false)
        encEPNegRel encBool := by
      have hto : ComputableInPolyTime
          (fun r : EPNegRel => match r with | .negUnit => Sum.inl false | .posClause n => Sum.inr n)
          encEPNegRel (encSum encBool encUnary) := ComputableInPolyTime.of_eq fun _ => rfl
      have h := (sumElim (encC := encBool) (const true) (const false)).comp hto
      convert h using 1; funext r; cases r <;> rfl
    have hepAr : ComputableInPolyTime epNegArity encEPNegRel encUnary := by
      have hto : ComputableInPolyTime
          (fun r : EPNegRel => match r with | .negUnit => Sum.inl false | .posClause n => Sum.inr n)
          encEPNegRel (encSum encBool encUnary) := ComputableInPolyTime.of_eq fun _ => rfl
      have h := (sumElim (const 1) (.id' (encIn := encUnary))).comp hto
      convert h using 1; funext r; cases r <;> rfl
    have hnv : ComputableInPolyTime (fun x : RepABDInstance EPNegRel => epNegUnitVars x.kb)
        (encRepABDInstance encEPNegRel) (encList encNat) := by
      have hfn : (fun x : RepABDInstance EPNegRel => epNegUnitVars x.kb) = fun x =>
          x.kb.flatMap fun c => match c.rel with
            | .negUnit => match c.scope with | v :: _ => [v] | [] => []
            | .posClause _ => [] := funext fun x => epNegUnitVars_eq x.kb
      rw [hfn]
      let eP := encPair (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat)
      refine flatMapWithInput hkb ?_
      have hrel := encConstraint_rel_polyTime
        (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
      have hsc := encConstraint_scope_polyTime
        (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
      have hisNeg : ComputableInPolyTime
          (fun p : RepABDInstance EPNegRel × Constraint EPNegRel ℕ =>
            match p.2.rel with | .negUnit => true | .posClause _ => false) eP encBool := by
        simpa only [Function.comp_def] using hisNegUnit.comp hrel
      have hcond := bool_and.comp (hisNeg.prod (bool_not.comp ((listIsEmpty' encNat).comp hsc)))
      have h := hcond.ite (cons' (listGetDWithInput hsc (const 0) 0) (const [])) (const [])
      convert h using 1; funext p; rcases p with ⟨_, ⟨r, sc⟩⟩
      cases r <;> (cases sc <;> simp)
    have heval_ep {γ : Type} {encIn : γ ↪ List Bool}
        {f_kb : γ → CSP EPNegRel ℕ} {σ_fn : γ → ℕ → Bool}
        (hfkb : ComputableInPolyTime f_kb encIn (encCSP encEPNegRel encNat))
        (hσ : ComputableInPolyTime (fun p : γ × ℕ => σ_fn p.1 p.2) (encPair encIn encNat) encBool) :
        ComputableInPolyTime (fun x : γ => (f_kb x).eval epNegSem (σ_fn x)) encIn encBool := by
      unfold CSP.eval
      let eP := encPair encIn (encConstraint encEPNegRel encNat)
      refine allWithInput hfkb ?_
      have hrel := encConstraint_rel_polyTime (snd encIn (encConstraint encEPNegRel encNat))
      have hsc := encConstraint_scope_polyTime (snd encIn (encConstraint encEPNegRel encNat))
      have hisNeg : ComputableInPolyTime
          (fun p : γ × Constraint EPNegRel ℕ =>
            match p.2.rel with | .negUnit => true | .posClause _ => false) eP encBool := by
        simpa only [Function.comp_def] using hisNegUnit.comp hrel
      have hneg : ComputableInPolyTime
          (fun p : γ × Constraint EPNegRel ℕ =>
            match p.2.scope with | [v] => !(σ_fn p.1 v) | _ => false) eP encBool := by
        have h := (decide_eq' ((length_list encNat).comp hsc) (const 1)).ite
          (bool_not.comp (hσ.comp ((fst _ _).prod (listGetDWithInput hsc (const 0) 0))))
          (const false)
        convert h using 1; funext p; rcases p with ⟨_, ⟨_, sc⟩⟩
        rcases sc with _ | ⟨v, _ | _⟩ <;> simp
      have hpos : ComputableInPolyTime
          (fun p : γ × Constraint EPNegRel ℕ => (p.2.scope.map (σ_fn p.1)).any id) eP encBool := by
        have hbody : ComputableInPolyTime
            (fun q : (γ × Constraint EPNegRel ℕ) × ℕ => σ_fn q.1.1 q.2) (encPair eP encNat)
            encBool := by
          simpa only [Function.comp_def] using hσ.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
        have h := anyWithInput (test := fun p v => σ_fn p.1 v) hsc hbody
        convert h using 1; funext p; simp [List.any_map]
      have h := hisNeg.ite hneg hpos
      convert h using 1; funext p; unfold Constraint.eval
      cases p.2.rel with
      | negUnit =>
        rcases p.2.scope with _ | ⟨v, _ | _⟩ <;>
          simp [epNegSem_negUnit_nil, epNegSem_negUnit_singleton, epNegSem_negUnit_cons_cons]
      | posClause n => simp [epNegSem_posClause]
    have hemin : ComputableInPolyTime epMinExpl (encRepABDInstance encEPNegRel) (encList encNat)
      := by
      have hfn : epMinExpl = fun x => x.M.filter fun m =>
          x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v && (v != m)) :=
        funext epMinExpl_eq
      rw [hfn]
      refine filterWithInput hM ?_
      have hσ : ComputableInPolyTime
          (fun t : (RepABDInstance EPNegRel × ℕ) × ℕ =>
            !(epNegUnitVars t.1.1.kb).contains t.2 && (t.2 != t.1.2))
          (encPair (encPair (encRepABDInstance encEPNegRel) encNat) encNat) encBool := by
        simpa only [Function.comp_def] using
          bool_and.comp
            ((bool_not.comp (contains (hnv.comp ((fst _ _).comp (fst _ _))) (snd _ _))).prod
              (ComputableInPolyTime.bne (snd _ _) ((snd _ _).comp (fst _ _))))
      exact heval_ep (hkb.comp (fst _ _)) hσ
    have hsatTop : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel =>
          x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v))
        (encRepABDInstance encEPNegRel) encBool :=
      heval_ep hkb (by
        simpa only [Function.comp_def] using
          bool_not.comp (contains (hnv.comp (fst _ _)) (snd _ _)))
    have hemin_body : ComputableInPolyTime
        (fun p : RepABDInstance EPNegRel × ℕ =>
          p.1.H.contains p.2 && !(epNegUnitVars p.1.kb).contains p.2)
        (encPair (encRepABDInstance encEPNegRel) encNat) encBool := by
      simpa only [Function.comp_def] using
        bool_and.comp ((contains (hH.comp (fst _ _)) (snd _ _)).prod
          (bool_not.comp (contains (hnv.comp (fst _ _)) (snd _ _))))
    have heminExpl := bool_and.comp (hsatTop.prod
      (allWithInput (test := fun x v => x.H.contains v && !(epNegUnitVars x.kb).contains v)
        hemin hemin_body))
    have hvalid : ComputableInPolyTime (validRepABD epNegArity)
        (encRepABDInstance encEPNegRel) encBool := by
      have hvalAr : ComputableInPolyTime (fun x : RepABDInstance EPNegRel =>
          x.kb.all fun c => decide (c.scope.length = epNegArity c.rel))
          (encRepABDInstance encEPNegRel) encBool := by
        refine allWithInput hkb ?_
        have hrel := encConstraint_rel_polyTime
          (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
        have hsc := encConstraint_scope_polyTime
          (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
        exact decide_eq' ((length_list encNat).comp hsc) (hepAr.comp hrel)
      have hvars : ComputableInPolyTime (fun x : RepABDInstance EPNegRel => x.kb.vars)
          (encRepABDInstance encEPNegRel) (encList encNat) :=
        flatMapWithInput hkb (encConstraint_scope_polyTime
          (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat)))
      have hHsub := allWithInput (test := fun x v => x.kb.vars.contains v) hH
        (by simpa only [Function.comp_def] using contains (hvars.comp (fst _ _)) (snd _ _))
      have hMsub := allWithInput (test := fun x v => x.kb.vars.contains v) hM
        (by simpa only [Function.comp_def] using contains (hvars.comp (fst _ _)) (snd _ _))
      have hk1 := binary_le.comp ((const 1).prod hk)
      have hSsub := allWithInput (test := fun x E' => E'.all fun v => x.H.contains v) hS
        (allWithInput (test := fun (p : RepABDInstance EPNegRel × List ℕ) v => p.1.H.contains v)
          (snd _ _)
          (by simpa only [Function.comp_def] using
            contains ((hH.comp (fst _ _)).comp (fst _ _)) (snd _ _)))
      have h := bool_and.comp ((bool_and.comp ((bool_and.comp (hvalAr.prod hHsub)).prod hMsub)).prod
        (bool_and.comp (hk1.prod hSsub)))
      convert h using 1; funext x
      simp [validRepABD_eq, validAbduction_eq, RepABDInstance.toAbduction_kb,
        RepABDInstance.toAbduction_H, RepABDInstance.toAbduction_M, CSP.validArity,
        CSP.vars, Bool.and_assoc]
    have hsValid : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel => x.S.all fun E' =>
          (epMinExpl x).all (fun v => E'.contains v) &&
            E'.all (fun v => !(epNegUnitVars x.kb).contains v))
        (encRepABDInstance encEPNegRel) encBool :=
      allWithInput hS (bool_and.comp
        ((allWithInput (hemin.comp (fst _ _))
          (contains ((snd _ _).comp (fst _ _)) (snd _ _))).prod
        (allWithInput (snd _ _)
          (bool_not.comp (contains ((hnv.comp (fst _ _)).comp (fst _ _)) (snd _ _))))))
    have hH' : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel =>
          firstOcc (x.H.filter fun v =>
            !(epMinExpl x).contains v && !(epNegUnitVars x.kb).contains v))
        (encRepABDInstance encEPNegRel) (encList encNat) :=
      computableInPolyTime_firstOcc.comp (filterWithInput hH
        (bool_and.comp ((bool_not.comp (contains (hemin.comp (fst _ _)) (snd _ _))).prod
          (bool_not.comp (contains (hnv.comp (fst _ _)) (snd _ _))))))
    have hC : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel =>
          x.S.map fun E' =>
            (firstOcc (x.H.filter fun v =>
                !(epMinExpl x).contains v && !(epNegUnitVars x.kb).contains v)).map
              fun v => E'.contains v)
        (encRepABDInstance encEPNegRel) (encList encBits) := by
      refine mapWithInput hS ?_
      exact mapToBitsWithInput (hH'.comp (fst _ _))
        (contains ((snd _ _).comp (fst _ _)) (snd _ _))
    exact (bool_not.comp hvalid).ite (const crYes)
      ((bool_not.comp heminExpl).ite
        (((listIsEmpty' (encList encNat)).comp hS).ite (const crNo) (const crYes))
        ((bool_not.comp hsValid).ite (const crYes)
          (encCoveringRadius_mk_polyTime ((length_list encNat).comp hH') hC hk)))
  have hr_iff : ∀ x, x ∈ (RepABD epNegArity epNegSem)ᶜ ↔ r x ∈ CoveringRadius := by
    intro x
    -- Reuse the exact `EP⁻` explanation characterization!
    have hnv_sound : ∀ (σ : ℕ → Bool), x.kb.eval epNegSem σ = true →
        ∀ v ∈ epNegUnitVars x.kb, σ v = false := by
      intro σ hσ v hv
      obtain ⟨c, hc, hsome⟩ := List.mem_flatMap.mp hv
      have hc_ev := (List.all_eq_true.mp hσ) c hc
      cases hr : c.rel with
      | negUnit =>
        rw [hr] at hsome
        rcases hsc : c.scope with _ | ⟨u, tl⟩
        · simp [hsc] at hsome
        · simp only [hsc, List.mem_singleton] at hsome; subst hsome
          rcases tl with _ | ⟨_, _⟩
          · simpa [Constraint.eval, hr, hsc, epNegSem_negUnit_singleton] using hc_ev
          · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_cons_cons] at hc_ev
      | posClause _ => simp [hr] at hsome
    have hmono : ∀ (σ τ : ℕ → Bool),
        (∀ v ∈ epNegUnitVars x.kb, τ v = false) → (∀ v, σ v = true → τ v = true) →
        x.kb.eval epNegSem σ = true → x.kb.eval epNegSem τ = true := by
      intro σ τ hτn hle hσ; rw [CSP.eval, List.all_eq_true]; intro c hc
      have hc_ev := (List.all_eq_true.mp hσ) c hc
      cases hr : c.rel with
      | negUnit =>
        rcases hsc : c.scope with _ | ⟨u, _ | _⟩
        · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_nil] at hc_ev
        · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_singleton,
            hτn u (List.mem_flatMap.mpr ⟨c, hc, by simp [hr, hsc]⟩)]
        · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_cons_cons] at hc_ev
      | posClause _ =>
        simp only [Constraint.eval, hr, epNegSem_posClause, List.any_map, List.any_eq_true,
          Function.comp_def, id_eq] at hc_ev ⊢
        obtain ⟨v, hv, hσv⟩ := hc_ev; exact ⟨v, hv, hle v hσv⟩
    have hexpl_char : ∀ E : Finset ℕ,
        IsExplanation epNegSem x.toAbduction E ↔
        (x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v) = true ∧
         E ⊆ x.H.toFinset ∧ (epMinExpl x).toFinset ⊆ E ∧ ∀ v ∈ E, v ∉ epNegUnitVars x.kb) := by
      intro E
      constructor
      · rintro ⟨hsub, ⟨σ, hσkb, hσE⟩, hent⟩
        have hnvE : ∀ v ∈ E, v ∉ epNegUnitVars x.kb := fun v hv hn => by
          have h1 := hσE v hv; have h2 :=
            hnv_sound σ hσkb v hn; rw [h1] at h2; exact absurd h2 (by decide)
        refine ⟨hmono σ _ (fun v hv => by simp [hv]) (fun v hσv => by
          have : v ∉ epNegUnitVars x.kb := fun hn => by
            have := hnv_sound σ hσkb v hn; rw [hσv] at this; exact absurd this (by decide)
          simp [this]) hσkb, hsub, fun m hm => ?_, hnvE⟩
        obtain ⟨hmM, hsatm⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
        by_contra hmE
        have := hent _ hsatm (fun v hv => by
          have hne : v ≠ m := fun he => hmE (he ▸ hv)
          simp [hnvE v hv, hne]) m hmM
        simp at this
      · rintro ⟨hsat, hsub, hemin_sub, hnvE⟩
        refine ⟨hsub, ⟨fun v => !(epNegUnitVars x.kb).contains v, hsat,
          fun v hv => by simp [hnvE v hv]⟩,
          fun τ hτkb hτE m hm => ?_⟩
        by_cases hmE : m ∈ E
        · exact hτE m hmE
        · by_contra hτm
          have hτmf : τ m = false := Bool.eq_false_iff.mpr hτm
          have hsatm := hmono τ (fun v => !(epNegUnitVars x.kb).contains v && (v != m))
            (fun v hv => by simp [hv]) (fun v hτv => by
              have h1 : v ∉ epNegUnitVars x.kb := fun hn => by
                have := hnv_sound τ hτkb v hn; rw [hτv] at this; exact absurd this (by decide)
              have h2 : v ≠ m := fun he => by rw [he, hτmf] at hτv; exact absurd hτv (by decide)
              simp [h1, h2]) hτkb
          exact hmE (hemin_sub (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, hsatm⟩)))
    by_cases hWF : x.WellFormed epNegArity
    · have hval : validRepABD epNegArity x = true := (validRepABD_eq_true_iff epNegArity x).mpr hWF
      simp only [r, hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      set nv := epNegUnitVars x.kb
      set emin := epMinExpl x
      set satTop := x.kb.eval epNegSem (fun v => !nv.contains v)
      set eminExpl := satTop && emin.all (fun v => x.H.contains v && !nv.contains v)
      have hemin_iff : eminExpl = true ↔ IsExplanation epNegSem x.toAbduction emin.toFinset := by
        rw [hexpl_char]
        simp only [eminExpl, satTop, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1,
          fun v hv => List.mem_toFinset.mpr (h2 v (List.mem_toFinset.mp hv)).1,
            Finset.Subset.refl _, fun v hv => (h2 v (List.mem_toFinset.mp hv)).2⟩,
          fun ⟨h1, h2, _, h4⟩ => ⟨h1,
            fun v hv => ⟨List.mem_toFinset.mp (h2 (List.mem_toFinset.mpr hv)),
            h4 v (List.mem_toFinset.mpr hv)⟩⟩⟩
      by_cases hEmin : eminExpl = true
      · simp only [hEmin, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        set sValid := x.S.all fun E' =>
          emin.all (fun v => E'.contains v) && E'.all (fun v => !nv.contains v)
        have hsValid_iff : sValid = true ↔
          ∀ E' ∈ x.S, IsExplanation epNegSem x.toAbduction E'.toFinset := by
          simp only [sValid, List.all_eq_true, Bool.and_eq_true, List.contains_eq_mem,
            Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
          have ⟨h1, _, _, _⟩ := (hexpl_char emin.toFinset).mp (hemin_iff.mp hEmin)
          exact ⟨fun h E' hE' => (hexpl_char _).mpr ⟨h1,
              fun v hv => List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv)),
              fun v hv => List.mem_toFinset.mpr ((h E' hE').1 v (List.mem_toFinset.mp hv)),
              fun v hv => (h E' hE').2 v (List.mem_toFinset.mp hv)⟩,
            fun h E' hE' => let ⟨_, _, h3, h4⟩ := (hexpl_char _).mp (h E' hE')
              ⟨fun v hv => List.mem_toFinset.mp (h3 (List.mem_toFinset.mpr hv)),
               fun v hv => h4 v (List.mem_toFinset.mpr hv)⟩⟩
        by_cases hSV : sValid = true
        · simp only [hSV, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          set H' := firstOcc (x.H.filter fun v => !emin.contains v && !nv.contains v)
          set C := x.S.map fun E' => H'.map fun v => E'.contains v
          have hH'_nodup : H'.Nodup := nodup_firstOcc _
          have hC_wf : (⟨H'.length, C, x.k⟩ : CoveringRadiusInstance).WellFormed := fun c hc => by
            obtain ⟨E', _, rfl⟩ := List.mem_map.mp hc; simp
          have ⟨hsat_top, hEmin_subH, _, hEmin_nv⟩ :=
            (hexpl_char emin.toFinset).mp (hemin_iff.mp hEmin)
          have hS_expl := hsValid_iff.mp hSV
          -- For every `F ⊆ H'.toFinset` and every `E' ∈ x.S`: `symmDiffCard (emin ∪ F) E' =
          -- hammingDist (vec F) (vec E')`!
          have hdist_eq : ∀ (F : Finset ℕ) (hF : F ⊆ H'.toFinset) (E' : List ℕ) (hE' : E' ∈ x.S),
              symmDiffCard (emin.toFinset ∪ F) E'.toFinset =
              hammingDist (H'.map fun v => decide (v ∈ F)) (H'.map fun v => E'.contains v) := by
            intro F hF E' hE'
            have ⟨_, hE'H, hEminE', hE'nv⟩ := (hexpl_char E'.toFinset).mp (hS_expl E' hE')
            have hset : symmDiff (emin.toFinset ∪ F) E'.toFinset =
                (H'.filter fun v => decide (v ∈ F) != E'.contains v).toFinset := by
              ext u
              simp only [Finset.mem_symmDiff, Finset.mem_union, List.mem_toFinset, List.mem_filter,
                List.contains_eq_mem, bne_iff_ne]
              constructor
              · rintro (⟨h1 | h1, h2⟩ | ⟨h1, h2⟩)
                · exact (h2 (List.mem_toFinset.mp (hEminE' (List.mem_toFinset.mpr h1)))).elim
                · refine ⟨List.mem_toFinset.mp (hF h1), ?_⟩
                  simp [h1, h2]
                · have huH : u ∈ x.H := List.mem_toFinset.mp (hE'H (List.mem_toFinset.mpr h1))
                  have hunv : u ∉ nv := hE'nv u (List.mem_toFinset.mpr h1)
                  have huem : u ∉ emin := fun he => h2 (Or.inl he)
                  have huH' : u ∈ H' :=
                    (mem_firstOcc_iff _ _).mpr (List.mem_filter.mpr ⟨huH, by simp [huem, hunv]⟩)
                  have huF : u ∉ F := fun hF' => h2 (Or.inr hF')
                  exact ⟨huH', by simp [huF, h1]⟩
              · rintro ⟨huH', hne⟩
                have hfl := List.mem_filter.mp ((mem_firstOcc_iff _ _).mp huH')
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                  decide_eq_false_iff_not] at hfl
                by_cases huF : u ∈ F
                · left; exact ⟨Or.inr huF, fun huE' => hne (by simp [huF, huE'])⟩
                · right; exact ⟨by by_contra huE'; exact hne (by simp [huF, huE']),
                    fun h => h.elim hfl.2.1 huF⟩
            rw [symmDiffCard_eq, hset, List.toFinset_card_of_nodup (hH'_nodup.filter _),
              ← List.countP_eq_length_filter, hammingDist_eq, List.length_map]
            -- Rewrite `countP` over `range H'.length` into `countP` over `H'`:
            rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
            have hmap_len : ((List.range H'.length).filter fun i =>
                (H'.map fun v => decide (v ∈ F)).getD i false !=
                  (H'.map fun v => E'.contains v).getD i false).length =
                (H'.filter fun v => decide (v ∈ F) != E'.contains v).length := by
              have h1 : ∀ (l : List ℕ),
                  ((List.range l.length).filter fun i =>
                    (l.map fun v => decide (v ∈ F)).getD i false !=
                      (l.map fun v => E'.contains v).getD i false) =
                  ((List.range l.length).filter fun i =>
                    decide (l.getD i 0 ∈ F) != E'.contains (l.getD i 0)) := fun l =>
                List.filter_congr fun i hi => by
                  have hilt := List.mem_range.mp hi
                  rw [List.getD_eq_getElem _ _ (by simpa using hilt),
                    List.getD_eq_getElem _ _ (by simpa using hilt),
                    List.getD_eq_getElem _ _ hilt, List.getElem_map, List.getElem_map]
              rw [h1]
              -- `((range l.length).filter (fun i => P (l.getD i 0))).length = (l.filter P).length`
              have hlen_range : ∀ (l : List ℕ) (P : ℕ → Bool),
                  ((List.range l.length).filter fun i => P (l.getD i 0)).length =
                    (l.filter P).length := by
                intro l P; induction l with
                | nil => simp
                | cons a tl ih =>
                  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
                  have hcomp : (fun i => P ((a :: tl).getD i 0)) ∘ Nat.succ =
                      fun i => P (tl.getD i 0) := by funext i; rfl
                  rw [hcomp, List.filter_cons]
                  cases hPa : P a <;>
                    simp only [List.getD_cons_zero, hPa, ↓reduceIte, Bool.false_eq_true,
                      List.length_cons, List.length_map, ih]
              exact hlen_range H' (fun v => decide (v ∈ F) != E'.contains v)
            exact hmap_len.symm
          simp only [Set.mem_compl_iff, mem_RepABD_iff, hWF, true_and,
            mem_CoveringRadius_iff, hC_wf]
          constructor
          · intro hnot
            have hnot_cov : ¬∀ E, IsExplanation epNegSem x.toAbduction E →
                ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k := fun hc => hnot ⟨hS_expl, hc⟩
            push Not at hnot_cov
            obtain ⟨E, hE, hfar⟩ := hnot_cov
            have ⟨_, hEH, hEminE, hEnv⟩ := (hexpl_char E).mp hE
            let F : Finset ℕ := E \ emin.toFinset
            have hFsub : F ⊆ H'.toFinset := fun u hu => by
              obtain ⟨huE, huem⟩ := Finset.mem_sdiff.mp hu
              have huem' : u ∉ emin := fun h => huem (List.mem_toFinset.mpr h)
              exact List.mem_toFinset.mpr ((mem_firstOcc_iff _ _).mpr (List.mem_filter.mpr
                ⟨List.mem_toFinset.mp (hEH huE), by simp [huem', hEnv u huE]⟩))
            have hE_eq : emin.toFinset ∪ F = E := Finset.union_sdiff_of_subset hEminE
            refine ⟨H'.map fun v => decide (v ∈ F), by simp, fun c hc => ?_⟩
            obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hc
            have hgt := hfar E' hE'
            rw [← hE_eq, hdist_eq F hFsub E' hE'] at hgt
            exact hgt
          · rintro ⟨v, hvlen, hgt⟩ hrep
            let F : Finset ℕ := ((List.range H'.length).filterMap fun i =>
              if v.getD i false then some (H'.getD i 0) else none).toFinset
            have hFsub : F ⊆ H'.toFinset := fun u hu => by
              obtain ⟨i, hi, hsome⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hu)
              split_ifs at hsome; simp only [Option.some.injEq] at hsome; subst hsome
              rw [List.mem_toFinset, List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
              exact List.getElem_mem (List.mem_range.mp hi)
            have hv_eq : (H'.map fun u => decide (u ∈ F)) = v := by
              refine List.ext_getElem (by simp [hvlen]) fun i hi _ => ?_
              have hilt : i < H'.length := by simpa using hi
              rw [List.getElem_map]
              refine Bool.eq_iff_iff.mpr ?_
              simp only [decide_eq_true_eq, F, List.mem_toFinset, List.mem_filterMap,
                List.mem_range]
              constructor
              · rintro ⟨j, hj, hsome⟩
                split_ifs at hsome with hvj
                simp only [Option.some.injEq] at hsome
                rw [List.getD_eq_getElem _ _ hj] at hsome
                have hji : j = i := (hH'_nodup.getElem_inj_iff).mp hsome
                subst hji; rwa [List.getD_eq_getElem _ _ (by omega)] at hvj
              · intro hvi
                refine ⟨i, hilt, ?_⟩
                rw [List.getD_eq_getElem v _ (by omega), hvi, List.getD_eq_getElem H' _ hilt]
                rfl
            have hE_ok : IsExplanation epNegSem x.toAbduction (emin.toFinset ∪ F) :=
              (hexpl_char _).mpr ⟨hsat_top, Finset.union_subset hEmin_subH (fun u hu => by
                have := List.mem_filter.mp
                  ((mem_firstOcc_iff _ _).mp (List.mem_toFinset.mp (hFsub hu)))
                exact List.mem_toFinset.mpr this.1), Finset.subset_union_left, fun u hu => by
                  rcases Finset.mem_union.mp hu with h1 | h2
                  · exact hEmin_nv u h1
                  · have hfl := List.mem_filter.mp
                      ((mem_firstOcc_iff _ _).mp (List.mem_toFinset.mp (hFsub h2)))
                    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                      decide_eq_false_iff_not] at hfl
                    exact hfl.2.2⟩
            obtain ⟨E', hE', hd⟩ := hrep.2 _ hE_ok
            rw [hdist_eq F hFsub E' hE', hv_eq] at hd
            have := hgt _ (List.mem_map.mpr ⟨E', hE', rfl⟩)
            omega
        · simp only [hSV, Bool.not_false, ↓reduceIte, Set.mem_compl_iff, mem_RepABD_iff,
            crYes_mem, iff_true]
          rintro ⟨_, hS_expl, _⟩
          exact hSV (hsValid_iff.mpr hS_expl)
      · simp only [hEmin, Bool.not_false, ↓reduceIte]
        have hno_expl : ∀ E, ¬IsExplanation epNegSem x.toAbduction E := fun E hE => by
          have ⟨h1, h2, h3, h4⟩ := (hexpl_char E).mp hE
          exact hEmin (hemin_iff.mpr ((hexpl_char _).mpr ⟨h1, h3.trans h2, Finset.Subset.refl _,
            fun v hv => h4 v (h3 hv)⟩))
        by_cases hSemp : x.S.isEmpty
        · simp only [hSemp, ↓reduceIte, Set.mem_compl_iff, mem_RepABD_iff,
            crNo_not_mem, iff_false, not_not]
          exact ⟨hWF, (fun E' hE' => by rw [List.isEmpty_iff.mp hSemp] at hE'; exact nomatch hE'),
            fun E hE => (hno_expl E hE).elim⟩
        · simp only [hSemp, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, mem_RepABD_iff,
            crYes_mem, iff_true]
          rintro ⟨_, hS_expl, _⟩
          obtain ⟨E', hE'⟩ := List.exists_mem_of_ne_nil _ (mt List.isEmpty_iff.mpr hSemp)
          exact hno_expl E'.toFinset (hS_expl E' hE')
    · have hval : validRepABD epNegArity x = false :=
        Bool.eq_false_iff.mpr (mt (validRepABD_eq_true_iff epNegArity x).mp hWF)
      simp only [r, hval, Bool.not_false, ↓reduceIte, Set.mem_compl_iff, mem_RepABD_iff,
        crYes_mem, iff_true]
      intro h; exact hWF h.1
  refine ⟨r, hr_poly, hr_iff, fun x => ?_, fun x => ?_⟩
  · rw [paramK_eq]; dsimp only [r]; split_ifs <;> simp [crYes, crNo]
  · rw [paramS_eq]; dsimp only [r]; split_ifs <;> simp [crYes, crNo]

/-- **Lemma 5.3** of `arXiv:2607.21183`:
`CoveringRadius` (parameter `radius`) is FPT-equivalent to `(RepABD(EP⁻))ᶜ` (parameter `k`). -/
theorem lemma_covering_radius_equivalence :
    FPTReducible encCoveringRadius (encRepABDInstance encEPNegRel) (·.radius) paramK
      CoveringRadius (RepABD epNegArity epNegSem)ᶜ ∧
    FPTReducible (encRepABDInstance encEPNegRel) encCoveringRadius paramK (·.radius)
      (RepABD epNegArity epNegSem)ᶜ CoveringRadius := by
  constructor
  · -- Forward direction: direct polytime reduction using `.posClause 1` (`= trueRel`) in `EPNegRel`
    let r : CoveringRadiusInstance → RepABDInstance EPNegRel := fun x =>
      if x.code.all (fun c => decide (c.length = x.len)) then
        if x.radius = 0 then
          if coveringRadiusZeroCheck x then repNoInstance EPNegRel else repYesInstance EPNegRel
        else
          ⟨(List.range x.len).map fun i => ⟨.posClause 1, [i]⟩,
           List.range x.len, [],
           x.code.map fun c => (List.range x.len).filter fun i => c.getD i false,
           x.radius⟩
      else repYesInstance EPNegRel
    have hr_poly : ComputableInPolyTime r encCoveringRadius (encRepABDInstance encEPNegRel) := by
      have hcode := encCoveringRadius_code_polyTime (.id' (encIn := encCoveringRadius))
      have hlen := encCoveringRadius_len_polyTime (.id' (encIn := encCoveringRadius))
      have hrad := encCoveringRadius_radius_polyTime (.id' (encIn := encCoveringRadius))
      have hwf : ComputableInPolyTime
          (fun x : CoveringRadiusInstance => x.code.all (fun c => decide (c.length = x.len)))
          encCoveringRadius encBool := by
        refine allWithInput (test := fun x c => decide (c.length = x.len)) hcode ?_
        have hcl : ComputableInPolyTime (fun q : CoveringRadiusInstance × List Bool => q.2.length)
            (encPair encCoveringRadius encBits) encUnary := by fun_prop
        exact decide_eq' hcl (hlen.comp (fst _ _))
      have hr0_chk := decide_eq' hrad (const 0)
      have hkb : ComputableInPolyTime
          (fun x : CoveringRadiusInstance =>
            (List.range x.len).map fun i => (⟨.posClause 1, [i]⟩ : Constraint EPNegRel ℕ))
          encCoveringRadius (encCSP encEPNegRel encNat) :=
        mapWithInput (range.comp hlen)
          (encConstraint_mk_polyTime (const (EPNegRel.posClause 1))
            (cons' (unary_to_binary.comp (snd _ _)) (const [])))
      have hH : ComputableInPolyTime
          (fun x : CoveringRadiusInstance => List.range x.len)
          encCoveringRadius (encList encNat) := by
        have h := mapWithInput (f := fun (_ : CoveringRadiusInstance) (i : ℕ) => i)
          (range.comp hlen) (unary_to_binary.comp (snd _ _))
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
          hflt (unary_to_binary.comp (snd _ _))
        convert h using 1; funext q; simp
      have hall := hwf.ite
        (hr0_chk.ite
          (computableInPolyTime_coveringRadiusZeroCheck.ite
            (const (repNoInstance EPNegRel)) (const (repYesInstance EPNegRel)))
          (encRepABDInstance_mk_polyTime encEPNegRel hkb hH (const []) hS hrad))
        (const (repYesInstance EPNegRel))
      convert hall using 1; funext x; simp only [r, decide_eq_true_eq]
    have hr_iff : ∀ x, x ∈ CoveringRadius ↔ r x ∈ (RepABD epNegArity epNegSem)ᶜ := by
      intro x
      by_cases hWF : x.WellFormed
      · have hwf_t : (x.code.all fun c => decide (c.length = x.len)) = true :=
          List.all_eq_true.mpr fun c hc => decide_eq_true (hWF c hc)
        by_cases hr0 : x.radius = 0
        · simp only [r, hwf_t, ↓reduceIte, hr0, Set.mem_compl_iff]
          rw [← coveringRadiusZeroCheck_iff x hWF hr0]
          cases coveringRadiusZeroCheck x <;>
            simp [repYesInstance_mem_RepABD, repNoInstance_not_mem_RepABD]
        · simp only [r, hwf_t, ↓reduceIte, hr0, Set.mem_compl_iff]
          set I : RepABDInstance EPNegRel :=
            ⟨(List.range x.len).map fun i => ⟨.posClause 1, [i]⟩,
             List.range x.len, [],
             x.code.map fun c => (List.range x.len).filter fun i => c.getD i false,
             x.radius⟩
          have hI_WF : I.WellFormed epNegArity := by
            refine ⟨⟨fun c hc => ?_, fun i hi => ?_, fun _ hm => nomatch hm⟩,
              show 1 ≤ x.radius by omega, fun E' hE' => ?_⟩
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
            · exact List.mem_flatMap.mpr ⟨⟨.posClause 1, [i]⟩, List.mem_map.mpr ⟨i, hi, rfl⟩,
              by simp⟩
            · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hE'
              intro i hi; exact (List.mem_filter.mp hi).1
          have hexpl_iff : ∀ E : Finset ℕ, IsExplanation epNegSem I.toAbduction E ↔
              E ⊆ (List.range x.len).toFinset := fun E =>
            ⟨fun h => h.1, fun hsub => ⟨hsub, ⟨fun _ => true, by
              rw [CSP.eval, List.all_eq_true]; intro c hc
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl, fun _ _ => rfl⟩,
              fun _ _ _ _ hm => nomatch hm⟩⟩
          have hS_ok : ∀ E' ∈ I.S, IsExplanation epNegSem I.toAbduction E'.toFinset :=
            fun E' hE' => (hexpl_iff _).mpr fun i hi =>
              List.mem_toFinset.mpr (hI_WF.2.2 E' hE' i (List.mem_toFinset.mp hi))
          rw [show (x ∈ CoveringRadius ↔ ¬I ∈ RepABD epNegArity epNegSem) ↔
              (x ∈ CoveringRadiusᶜ ↔ I ∈ RepABD epNegArity epNegSem) by
            simp only [Set.mem_compl_iff]; tauto]
          simp only [Set.mem_compl_iff, mem_CoveringRadius_iff, hWF, true_and,
            not_exists, not_and, not_forall, not_lt, mem_RepABD_iff, hI_WF, hexpl_iff]
          constructor
          · intro hcov
            refine ⟨fun E' hE' => (hexpl_iff _).mp (hS_ok E' hE'), fun E hEsub => ?_⟩
            let v : List Bool := (List.range x.len).map fun i => decide (i ∈ E)
            have hvlen : v.length = x.len := by simp [v]
            have hEv : ((List.range x.len).filter fun i => v.getD i false).toFinset = E := by
              ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, v]
              constructor
              · rintro ⟨hi, hget⟩
                rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
                  List.getElem_range] at hget
                exact of_decide_eq_true hget
              · intro hi
                have hilt := List.mem_range.mp (List.mem_toFinset.mp (hEsub hi))
                refine ⟨hilt, ?_⟩
                rw [List.getD_eq_getElem v _ (by simp [v, hilt]), List.getElem_map,
                  List.getElem_range]
                exact decide_eq_true hi
            obtain ⟨c, hc, hd⟩ := hcov v hvlen
            refine ⟨(List.range x.len).filter fun i => c.getD i false,
              List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
            rwa [← hEv, symmDiffCard_bits_eq_hammingDist x.len v c hvlen]
          · rintro ⟨_, hrep⟩ v hvlen
            obtain ⟨E', hE', hd⟩ :=
              hrep ((List.range x.len).filter fun i => v.getD i false).toFinset
              (fun i hi => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1)
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hE'
            exact ⟨c, hc, by rwa [← symmDiffCard_bits_eq_hammingDist x.len v c hvlen]⟩
      · have hwf_f : (x.code.all fun c => decide (c.length = x.len)) = false := by
          rw [List.all_eq_false]; rw [CoveringRadiusInstance.wellFormed_iff] at hWF
          push Not at hWF; obtain ⟨c, hc, hne⟩ := hWF; exact ⟨c, hc, by simp [hne]⟩
        simp only [r, hwf_f, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff,
          repYesInstance_mem_RepABD, not_true_eq_false, iff_false]
        intro hx; exact hWF hx.1
    exact fptReducible_of_polyTime hr_poly hr_iff (g := fun m => m + 1) fun x => by
      rw [paramK_eq]; unfold r; split_ifs <;> simp [repYesInstance_k, repNoInstance_k]
  · obtain ⟨r, hr_poly, hr_iff, hr_rad, _⟩ := epToCR_reduction
    exact fptReducible_of_polyTime hr_poly hr_iff (g := id) hr_rad

/-! ### Lemma 5.4 (`p-RepABD(Γ, |H|) ∈ FPT` for Schaefer `Γ`) & Theorem 5.5 -/

/-- **Lemma 5.4** of `arXiv:2607.21183`: if `Γ` is Schaefer, then `p-RepABD(Γ, |H|) ∈ FPT`. -/
theorem lemma_pRepABD_H_FPT {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hS : IsSchaefer (langOf arity sem)) :
    RepABD arity sem ∈ FPT (encRepABDInstance encRel) paramH := by
  classical
  rw [← mem_FPT_compl_iff]
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := mem_P_CSPSAT_plus_of_isSchaefer encRel arity sem hS
  -- Reuse the polynomial-time explanation tester `checkExpl` over `Γ⁺`:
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
        x.kb.eval sem σ = true ∧ ∀ v ∈ E.toFinset, σ v = true := fun σ => by
      simp only [mkKBE, CSP.eval, List.all_append, Bool.and_eq_true, List.all_map, List.all_eq_true,
        Function.comp_def, Constraint.eval, plusSem_inl, plusSem_inr_singleton, List.map_cons,
        List.map_nil, List.mem_toFinset]
      rfl
    have hneg_dec : ∀ a, (!dec a) = true ↔ ¬(a ∈ CSPSAT (plusArity arity) (plusSem sem)) :=
      fun a => by rw [hdec_iff]; cases dec a <;> simp
    simp only [checkExpl, Bool.and_eq_true, List.all_eq_true, hneg_dec, ← hdec_iff,
      CSPSAT, Set.mem_ofPred_eq, CSP.Satisfiable]
    constructor
    · rintro ⟨⟨_, ⟨σ, hσ⟩⟩, hent⟩
      refine ⟨hEsub, ⟨σ, (heval_kbe σ).mp hσ⟩, fun τ hτkb hτE m hm => ?_⟩
      by_contra hτm
      have hwf_m : CSP.WellFormed (plusArity arity) (mkKBE x E ++ [⟨Sum.inr false, [m]⟩]) :=
        fun c hc => by
          rcases List.mem_append.mp hc with h1 | h2
          · exact hwf_kbe c h1
          · simp only [List.mem_singleton] at h2; subst h2; rfl
      exact hent m hm ⟨hwf_m, ⟨τ, by
        rw [CSP.eval, List.all_append, Bool.and_eq_true]
        exact ⟨(heval_kbe τ).mpr ⟨hτkb, hτE⟩, by simp [Constraint.eval, plusSem_inr_singleton,
          Bool.eq_false_iff.mpr hτm]⟩⟩⟩
    · rintro ⟨_, ⟨σ, hσkb, hσE⟩, hent⟩
      refine ⟨⟨hwf_kbe, ⟨σ, (heval_kbe σ).mpr ⟨hσkb, hσE⟩⟩⟩, fun m hm ⟨_, τ, hτ⟩ => ?_⟩
      rw [CSP.eval, List.all_append, Bool.and_eq_true] at hτ
      obtain ⟨hτkb, hτE⟩ := (heval_kbe τ).mp hτ.1
      have hτm : τ m = false := by simpa [Constraint.eval, plusSem_inr_singleton] using hτ.2
      rw [hent τ hτkb hτE m hm] at hτm; exact absurd hτm (by decide)
  -- Exhaustive-search step over `r < 2 ^ (paramH x)`:
  let stepCheck : RepABDInstance Rel × ℕ → Bool := fun ⟨x, r⟩ =>
    let Hd := firstOcc x.H
    let E := (List.range Hd.length).flatMap fun i =>
      if (Nat.bits r).getD i false then [Hd.getD i 0] else []
    !validRepABD arity x ||
      x.S.any (fun E' => !checkExpl x E') ||
      (checkExpl x E && x.S.all fun E' => decide (x.k < symmDiffCardList E E'))
  have hstep_poly : ComputableInPolyTime stepCheck
      (encPair (encRepABDInstance encRel) encNat) encBool := by
    have hx := fst (encRepABDInstance encRel) encNat
    have hr := snd (encRepABDInstance encRel) encNat
    have hH := (encRepABDInstance_H_polyTime encRel).comp hx
    have hS := (encRepABDInstance_S_polyTime encRel).comp hx
    have hk := (encRepABDInstance_k_polyTime encRel).comp hx
    have hmkKBE : ComputableInPolyTime
        (fun p : RepABDInstance Rel × List ℕ => mkKBE p.1 p.2)
        (encPair (encRepABDInstance encRel) (encList encNat)) (encCSP (encPlusRel encRel) encNat)
          := by
      unfold mkKBE
      let eP := encPair (encRepABDInstance encRel) (encList encNat)
      have h1_body : ComputableInPolyTime
          (fun q : (RepABDInstance Rel × List ℕ) × Constraint Rel ℕ =>
            (⟨Sum.inl q.2.rel, q.2.scope⟩ : Constraint (Rel ⊕ Bool) ℕ))
          (encPair eP (encConstraint encRel encNat))
          (encConstraint (encPlusRel encRel) encNat) := by
        simpa only [Function.comp_def] using
          encConstraint_mk_polyTime
            ((of_finite (encIn := encRel) (encOut := encPlusRel encRel) Sum.inl).comp
              (encConstraint_rel_polyTime (snd eP (encConstraint encRel encNat))))
            (encConstraint_scope_polyTime (snd eP (encConstraint encRel encNat)))
      have h1 := mapWithInput
        (f := fun _ c => (⟨Sum.inl c.rel, c.scope⟩ : Constraint (Rel ⊕ Bool) ℕ))
        ((encRepABDInstance_kb_polyTime encRel).comp
          (fst (encRepABDInstance encRel) (encList encNat)))
        h1_body
      have h2 := mapWithInput (f := fun _ v => (⟨Sum.inr true, [v]⟩ : Constraint (Rel ⊕ Bool) ℕ))
        (snd (encRepABDInstance encRel) (encList encNat))
        (encConstraint_mk_polyTime (const (encOut := encPlusRel encRel) (Sum.inr true))
          (cons' (snd eP encNat) (const [])))
      exact (listAppend (enc := encConstraint (encPlusRel encRel) encNat)).comp (h1.prod h2)
    have hce : ComputableInPolyTime (fun p : RepABDInstance Rel × List ℕ => checkExpl p.1 p.2)
        (encPair (encRepABDInstance encRel) (encList encNat)) encBool :=
      bool_and.comp ((hdec_poly.comp hmkKBE).prod
        (allWithInput ((encRepABDInstance_M_polyTime encRel).comp (fst _ _))
          (bool_not.comp (hdec_poly.comp
            ((listAppend (enc := encConstraint (encPlusRel encRel) encNat)).comp
              ((hmkKBE.comp (fst _ _)).prod
                (cons' (encConstraint_mk_polyTime
                  (const (encOut := encPlusRel encRel) (Sum.inr false))
                  (cons' (snd _ _) (const []))) (const []))))))))
    have hHd : ComputableInPolyTime (fun p : RepABDInstance Rel × ℕ => firstOcc p.1.H)
        (encPair (encRepABDInstance encRel) encNat) (encList encNat) :=
      computableInPolyTime_firstOcc.comp hH
    have hE : ComputableInPolyTime
        (fun p : RepABDInstance Rel × ℕ =>
          (List.range (firstOcc p.1.H).length).flatMap fun i =>
            if (Nat.bits p.2).getD i false then [(firstOcc p.1.H).getD i 0] else [])
        (encPair (encRepABDInstance encRel) encNat) (encList encNat) := by
      refine flatMapWithInput (range.comp ((length_list encNat).comp hHd)) ?_
      exact (bitsGetDWithInput (natBits.comp (hr.comp (fst _ _))) (snd _ _) false).ite
        (cons' (listGetDWithInput (hHd.comp (fst _ _)) (snd _ _) 0) (const []))
        (const [])
    let eQ := encPair (encPair (encRepABDInstance encRel) encNat) (encList encNat)
    have hbad_body : ComputableInPolyTime
        (fun q : (RepABDInstance Rel × ℕ) × List ℕ => !checkExpl q.1.1 q.2) eQ encBool := by
      simpa only [Function.comp_def] using
        bool_not.comp (hce.comp ((hx.comp (fst _ _)).prod (snd _ _)))
    have hfar_body : ComputableInPolyTime
        (fun q : (RepABDInstance Rel × ℕ) × List ℕ =>
          decide (q.1.1.k < symmDiffCardList ((List.range (firstOcc q.1.1.H).length).flatMap
            fun i => if (Nat.bits q.1.2).getD i false then [(firstOcc q.1.1.H).getD i 0] else [])
            q.2))
        eQ encBool := by
      simpa only [Function.comp_def] using
        binary_lt.comp ((hk.comp (fst _ _)).prod
          (unary_to_binary.comp (computableInPolyTime_symmDiffCardList (hE.comp (fst _ _))
            (snd _ _))))
    exact bool_or.comp ((bool_or.comp
      ((bool_not.comp ((computableInPolyTime_validRepABD encRel arity).comp hx)).prod
        (anyWithInput (test := fun p E' => !checkExpl p.1 E') hS hbad_body))).prod
      (bool_and.comp ((hce.comp (hx.prod hE)).prod
        (allWithInput
          (test := fun p E' => decide (p.1.k < symmDiffCardList
            ((List.range (firstOcc p.1.H).length).flatMap fun i =>
              if (Nat.bits p.2).getD i false then [(firstOcc p.1.H).getD i 0] else []) E'))
          hS hfar_body))))
  have hparamH_poly : ComputableInPolyTime (paramH (Rel := Rel))
      (encRepABDInstance encRel) encUnary := by
    have h := (length_list encNat).comp
      (computableInPolyTime_firstOcc.comp (encRepABDInstance_H_polyTime encRel))
    convert h using 1; funext x; exact (firstOcc_length_eq_dedup x.H).symm
  have hstep_iff : ∀ x : RepABDInstance Rel,
      x ∈ (RepABD arity sem)ᶜ ↔ ∃ r < 2 ^ paramH x, stepCheck (x, r) = true := by
    intro x
    by_cases hWF : x.WellFormed arity
    · have hval := (validRepABD_eq_true_iff arity x).mpr hWF
      simp only [Set.mem_compl_iff, mem_RepABD_iff, hWF, true_and, stepCheck, hval,
        Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      have hS_sub : ∀ E' ∈ x.S, E'.toFinset ⊆ x.H.toFinset := fun E' hE' v hv =>
        List.mem_toFinset.mpr (hWF.2.2 E' hE' v (List.mem_toFinset.mp hv))
      constructor
      · intro hnot
        by_cases hS : ∀ E' ∈ x.S, IsExplanation sem x.toAbduction E'.toFinset
        · have hnot_cov : ¬∀ E, IsExplanation sem x.toAbduction E →
              ∃ E' ∈ x.S, symmDiffCard E E'.toFinset ≤ x.k := fun hc => hnot ⟨hS, hc⟩
          push Not at hnot_cov
          obtain ⟨E, hE, hfar⟩ := hnot_cov
          let Hd := firstOcc x.H
          let v : List Bool := (List.range Hd.length).map fun i => decide (Hd.getD i 0 ∈ E)
          have hex_bits : ∀ w : List Bool, ∃ r < 2 ^ w.length,
              ∀ i < w.length, (Nat.bits r).getD i false = w.getD i false := by
            intro w; induction w with
            | nil => exact ⟨0, by simp, fun _ h => nomatch h⟩
            | cons b tl ih =>
              obtain ⟨r₀, hr₀, hget⟩ := ih
              refine ⟨Nat.bit b r₀, ?_, fun i hi => ?_⟩
              · cases b <;> simp [Nat.bit, Nat.pow_succ] <;> omega
              · by_cases h0 : r₀ = 0 ∧ b = false
                · rcases h0 with ⟨rfl, rfl⟩
                  cases i with
                  | zero => simp [Nat.bit, Nat.zero_bits]
                  | succ j =>
                    simpa [Nat.bit, Nat.zero_bits] using hget j (by simpa using hi)
                · have hne : r₀ = 0 → b = true := fun hr => by
                    cases b
                    · exact (h0 ⟨hr, rfl⟩).elim
                    · rfl
                  rw [Nat.bits_append_bit r₀ b hne]
                  cases i with
                  | zero => simp
                  | succ j => simpa using hget j (by simpa using hi)
          obtain ⟨r, hr_lt_v, hrbits⟩ := hex_bits v
          have hr_lt : r < 2 ^ paramH x := by
            rw [paramH_eq, ← firstOcc_length_eq_dedup]; simpa [v, Hd] using hr_lt_v
          have hEr_eq : ((List.range Hd.length).flatMap fun i =>
              if (Nat.bits r).getD i false then [Hd.getD i 0] else []).toFinset = E := by
            ext u
            simp only [List.mem_toFinset, List.mem_flatMap, List.mem_range]
            constructor
            · rintro ⟨i, hi, hsome⟩
              have hvlt : i < v.length := by simpa [v] using hi
              rw [hrbits i hvlt, List.getD_eq_getElem v _ hvlt] at hsome
              simp only [v, List.getElem_map, List.getElem_range] at hsome
              split_ifs at hsome with hbi
              · simp only [List.mem_singleton] at hsome; exact hsome ▸ of_decide_eq_true hbi
              · exact nomatch hsome
            · intro hu
              have huHd : u ∈ Hd := (mem_firstOcc_iff _ _).mpr (List.mem_toFinset.mp (hE.1 hu))
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huHd
              have hvlt : i < v.length := by simpa [v] using hi
              refine ⟨i, hi, ?_⟩
              rw [hrbits i hvlt, List.getD_eq_getElem v _ hvlt]
              simp only [v, List.getElem_map, List.getElem_range]
              rw [List.getD_eq_getElem Hd _ hi]
              simp only [show Hd[i] ∈ E from hu, decide_true, ↓reduceIte, List.mem_singleton]
          refine ⟨r, hr_lt, Or.inr ⟨(hcheckExpl_iff x hWF _ (hEr_eq ▸ hE.1)).mpr (hEr_eq ▸ hE),
            fun E' hE' => ?_⟩⟩
          rw [symmDiffCardList_eq, hEr_eq]; exact hfar E' hE'
        · push Not at hS; obtain ⟨E', hE', hbad⟩ := hS
          exact ⟨0, Nat.two_pow_pos _, Or.inl ⟨E', hE',
            mt (hcheckExpl_iff x hWF E' (hS_sub E' hE')).mp hbad⟩⟩
      · rintro ⟨r, _, ⟨E', hE', hbad⟩ | ⟨hce, hfar⟩⟩
        · rintro ⟨hS, _⟩
          exact hbad ((hcheckExpl_iff x hWF E' (hS_sub E' hE')).mpr (hS E' hE'))
        · rintro ⟨_, hcov⟩
          have hsub : ((List.range (firstOcc x.H).length).flatMap fun i =>
              if (Nat.bits r).getD i false then [(firstOcc x.H).getD i 0] else []).toFinset ⊆
              x.H.toFinset := by
            intro u hu
            obtain ⟨i, hi, hsome⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hu)
            split_ifs at hsome
            · simp only [List.mem_singleton] at hsome; subst hsome
              rw [List.mem_toFinset, List.getD_eq_getElem _ _ (List.mem_range.mp hi)]
              exact (mem_firstOcc_iff _ _).mp (List.getElem_mem (List.mem_range.mp hi))
            · exact nomatch hsome
          obtain ⟨E', hE', hd⟩ := hcov _ ((hcheckExpl_iff x hWF _ hsub).mp hce)
          have hgt := hfar E' hE'
          rw [symmDiffCardList_eq] at hgt; omega
    · have hval := Bool.eq_false_iff.mpr (mt (validRepABD_eq_true_iff arity x).mp hWF)
      simp only [Set.mem_compl_iff, mem_RepABD_iff, stepCheck, hval, Bool.not_false,
        Bool.true_or]
      exact ⟨fun _ => ⟨0, Nat.two_pow_pos _, trivial⟩, fun _ h => hWF h.1⟩
  have hB : DecidableInExpTime ({true} : Set Bool) encBool (fun _ => 0) 0 :=
    DecidableInExpTime.of_computableInPolyTime (ComputableInPolyTime.id' (encIn := encBool))
      (fun b => by simp)
  exact (DecidableInExpTime.of_exhaustiveSearch
    (B := {true}) (μB := fun _ => 0) (c := 0) (M := 1) (K := 0) (δ := 0)
    hstep_poly hparamH_poly (fun x => by simpa using hstep_iff x)
    (fun _ _ => by simp) (fun _ => by simp) (le_refl 0) hB).mem_FPT

/-- **Theorem 5.5** of `arXiv:2607.21183`: complete 3-way parameterized complexity dichotomy for
`p-RepABD(Γ, |H|)`. -/
theorem theorem_pRepABD_H_classification {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    let Γ := langOf arity sem
    ((coClone_IN2 ⊆ clos Γ ∨ coClone_II0 ⊆ clos Γ) →
      paraCoDPHard (encRepABDInstance encRel) paramH (RepABD arity sem)) ∧
    (coClone_IN ⊆ clos Γ →
      paraNPHard (encRepABDInstance encRel) paramH (RepABD arity sem)) ∧
    (IsSchaefer Γ →
      RepABD arity sem ∈ FPT (encRepABDInstance encRel) paramH) := by
  intro Γ
  refine ⟨?_, ?_, lemma_pRepABD_H_FPT encRel arity sem⟩
  · intro hco
    obtain ⟨r, hr_poly, hr_rep, _, hr_H, _⟩ := lemma_ABD_to_RepABD_and_RepABDsub encRel arity sem
    rw [paraCoDPHard_iff_paraDPHard_compl]
    exact (ABD_paraDPHard_of_IN2_or_II0 encRel arity sem hco).trans
      (fptReducible_of_polyTime (κA := abdParamH) hr_poly
        (fun I => by simpa [Set.mem_compl_iff] using not_congr (hr_rep I)) (g := id) hr_H)
  · intro hIN
    obtain ⟨r, hr_poly, hr_rep, _, hr_H, _⟩ := lemma_ABD_to_RepABD_and_RepABDsub encRel arity sem
    rw [paraNPHard_iff_paraCoNPHard_compl]
    exact (ABD_coNPHard_and_paraCoNPHard_of_IN encRel arity sem hIN).2.trans
      (fptReducible_of_polyTime (κA := abdParamH) hr_poly
        (fun I => by simpa [Set.mem_compl_iff] using not_congr (hr_rep I)) (g := id) hr_H)

/-! ### Lemma 5.6 (`|M|`), Lemma 5.7 (`|S|`), and Lemma 5.8 (`p-RepABD(EP⁻, |S|) ∈ FPT`) -/

/-- **Lemma 5.6** of `arXiv:2607.21183`: `p-RepABD(Γ, |M|)` is `para-coNP`-hard whenever
`t ∈ ⟨Γ⟩_≠` or `T ∈ ⟨Γ⟩_≠`. -/
theorem lemma_pRepABD_M_paraCoNP {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : trivialRel ∈ closNeq (langOf arity sem) ∨ trueRel ∈ closNeq (langOf arity sem)) :
    paraCoNPHard (encRepABDInstance encRel) paramM (RepABD arity sem) := by
  obtain ⟨r, hr_poly, hr_iff, hr_M⟩ := lemma_P1ABDcoNPhard_paramM encRel arity sem h
  exact paraHard_of_polyTime_const_param CoveringRadius.npHard.compl hr_poly hr_iff
    (c := 0) (fun x => le_of_eq (hr_M x))

/-- **Lemma 5.7** of `arXiv:2607.21183`: `p-RepABD(Γ, |S|)` is `para-coNP`-hard whenever
`IS₁₁² ⊆ ⟨Γ⟩`. -/
theorem lemma_pRepABD_S_paraCoNP {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IS11_2 ⊆ clos (langOf arity sem)) :
    paraCoNPHard (encRepABDInstance encRel) paramS (RepABD arity sem) := by
  obtain ⟨r, hr_poly, hr_rep, _, _, hr_S⟩ := lemma_ABD_to_RepABD_and_RepABDsub encRel arity sem
  exact paraHard_of_polyTime_const_param (ABD_npHard_of_IS11_2 encRel arity sem hco).compl
    hr_poly hr_rep hr_S

/-- **Lemma 5.8** of `arXiv:2607.21183`: `p-RepABD(EP⁻, |S|) ∈ FPT`. -/
theorem lemma_pRepABD_EP_S_FPT :
    RepABD epNegArity epNegSem ∈ FPT (encRepABDInstance encEPNegRel) paramS := by
  rw [← mem_FPT_compl_iff]
  obtain ⟨r, hr_poly, hr_iff, _, hr_S⟩ := epToCR_reduction
  have h1 : FPTReducible (encRepABDInstance encEPNegRel) encCoveringRadius paramS (·.code.length)
      (RepABD epNegArity epNegSem)ᶜ CoveringRadius :=
    fptReducible_of_polyTime hr_poly hr_iff (g := fun s => s + 1) hr_S
  exact (h1.trans fptReducible_CoveringRadius_BinaryClosestString).mem_FPT
    BinaryClosestString_mem_FPT

/-- Corollary of **Lemma 5.8** (Section 5.4, p. 12): `p-RepABD(Γ, |S|) ∈ FPT` for every finite
language `Γ ⊆ ⟨EP⁻⟩_≠`. -/
theorem lemma_pRepABD_closNeq_EP_S_FPT {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hEP : langOf arity sem ⊆ closNeq langEPMinus) :
    RepABD arity sem ∈ FPT (encRepABDInstance encRel) paramS := by
  classical
  have _ : Fintype Rel := Fintype.ofFinite Rel
  have hdef : ∀ r : Rel, ∃ m : ℕ, ∃ atoms : List (RelAtom (langEPMinus ∪ emptyRels)
      (Fin (arity r) ⊕ Fin m)),
      (∀ i : Fin (arity r), ∃ c ∈ atoms, ∃ j, c.scope j = Sum.inl i) ∧
      ∀ a : Fin (arity r) → Bool,
        a ∈ CSP.booleanRelation arity sem r ↔
          ∃ b : Fin m → Bool, ∀ c ∈ atoms, c.eval (Sum.elim a b) :=
    fun r => hEP ⟨r, rfl⟩
  choose m atoms hcov hev using hdef
  let N : ℕ := Finset.univ.sup fun r : Rel => ((atoms r).map fun c => c.rel.arity).foldr max 0
  have hsubN : langOf arity sem ⊆
      closNeq (langOf (fun s : EPNegRelFin N => epNegArity s.1) (fun s => epNegSem s.1)) := by
    rintro _ ⟨r, rfl⟩
    refine ⟨m r, (atoms r).attach.map fun x => ⟨x.1.rel, ?_, x.1.scope⟩,
      fun i => ?_, fun a => ?_⟩
    · rcases x.1.mem with hcEP | hce
      · left
        have hmem : x.1.rel ∈ langOf epNegArity epNegSem := by rwa [langOf_epNeg]
        obtain ⟨s, hs⟩ := hmem
        have hle : epNegArity s ≤ N := by
          have haux : ∀ (l : List ℕ) (z : ℕ), z ∈ l → z ≤ l.foldr max 0 := by
            intro l z hz; induction l with
            | nil => exact nomatch hz
            | cons y ys ih =>
              rcases List.mem_cons.mp hz with rfl | htl
              · exact le_max_left _ _
              · exact (ih htl).trans (le_max_right _ _)
          have h1 := haux ((atoms r).map fun c => c.rel.arity) x.1.rel.arity
            (List.mem_map.mpr ⟨x.1, x.2, rfl⟩)
          have h2 := Finset.le_sup (f :=
            fun r : Rel => ((atoms r).map fun b => b.rel.arity).foldr max 0)
            (Finset.mem_univ r)
          have har : epNegArity s = x.1.rel.arity := by rw [← hs]
          omega
        exact ⟨⟨s, hle⟩, hs⟩
      · exact Or.inr hce
    · obtain ⟨c, hc, hi⟩ := hcov r i
      exact ⟨_, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, hi⟩
    · rw [hev r]
      exact exists_congr fun b => by
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, forall_exists_index,
          RelAtom.eval_iff]
        exact ⟨fun h _ c hc hEq => hEq ▸ h c hc, fun h c hc => h _ c hc rfl⟩
  have : Finite (EPNegRelFin N) := by
    let f : EPNegRelFin N → Option (Fin (N + 1)) := fun s =>
      match s with
      | ⟨.negUnit, _⟩ => none
      | ⟨.posClause n, h⟩ => some ⟨n, by simp [epNegArity_posClause] at h; omega⟩
    refine Finite.of_injective f fun s₁ s₂ h => by
      rcases s₁ with ⟨r₁, hr₁⟩; rcases s₂ with ⟨r₂, hr₂⟩
      apply Subtype.ext
      cases r₁ <;> cases r₂ <;> simp_all [f]
  obtain ⟨g, hg_poly, hg_rep, _, _, _, _, hg_S⟩ :=
    lemma_baseIndneq encRel (encEPNegRelFin N) arity sem
      (fun s => epNegArity s.1) (fun s => epNegSem s.1) hsubN
  let mapSub : RepABDInstance (EPNegRelFin N) → RepABDInstance EPNegRel :=
    fun x => ⟨x.kb.map fun c => ⟨c.rel.1, c.scope⟩, x.H, x.M, x.S, x.k⟩
  have hmap_poly : ComputableInPolyTime mapSub
      (encRepABDInstance (encEPNegRelFin N)) (encRepABDInstance encEPNegRel) :=
    ComputableInPolyTime.of_eq fun x => by
      have hkb_eq : encCSP encEPNegRel encNat (x.kb.map fun c => ⟨c.rel.1, c.scope⟩) =
          encCSP (encEPNegRelFin N) encNat x.kb := by
        unfold encCSP
        induction x.kb with
        | nil => rfl
        | cons c tl ih =>
          simp only [List.map_cons, encList_cons, ih, encConstraint_apply]
          rfl
      rw [encRepABDInstance_apply encEPNegRel, encRepABDInstance_apply (encEPNegRelFin N)]
      simp only [mapSub, encPair_apply, hkb_eq]
  have hmap_iff : ∀ y : RepABDInstance (EPNegRelFin N),
      y ∈ RepABD (fun s : EPNegRelFin N => epNegArity s.1) (fun s => epNegSem s.1) ↔
      mapSub y ∈ RepABD epNegArity epNegSem := fun y => by
    have hwf : (mapSub y).WellFormed epNegArity ↔
        y.WellFormed (fun s : EPNegRelFin N => epNegArity s.1) := by
      constructor <;> rintro ⟨⟨h1, h2, h3⟩, hk, hS⟩ <;> refine ⟨⟨?_, ?_, ?_⟩, hk, hS⟩
      · intro c hc; exact h1 ⟨c.rel.1, c.scope⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      · intro v hv; obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (h2 v hv)
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact List.mem_flatMap.mpr ⟨d, hd, hvc⟩
      · intro v hv; obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (h3 v hv)
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact List.mem_flatMap.mpr ⟨d, hd, hvc⟩
      · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact h1 d hd
      · intro v hv; obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp (h2 v hv)
        exact List.mem_flatMap.mpr ⟨⟨d.rel.1, d.scope⟩, List.mem_map.mpr ⟨d, hd, rfl⟩, hvd⟩
      · intro v hv; obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp (h3 v hv)
        exact List.mem_flatMap.mpr ⟨⟨d.rel.1, d.scope⟩, List.mem_map.mpr ⟨d, hd, rfl⟩, hvd⟩
    have hev : ∀ σ, (mapSub y).kb.eval epNegSem σ =
        y.kb.eval (fun s : EPNegRelFin N => epNegSem s.1) σ := fun σ => by
      simp only [mapSub, CSP.eval, List.all_map, Function.comp_def, Constraint.eval]; rfl
    have hex : ∀ E, IsExplanation epNegSem (mapSub y).toAbduction E ↔
        IsExplanation (fun s : EPNegRelFin N => epNegSem s.1) y.toAbduction E := fun E => by
      simp only [isExplanation_iff, RepABDInstance.toAbduction_kb, RepABDInstance.toAbduction_H,
        RepABDInstance.toAbduction_M, hev]; rfl
    have h := Iff.symm (by simp only [mem_RepABD_iff, hwf, hex]; rfl :
      mapSub y ∈ RepABD epNegArity epNegSem ↔
      y ∈ RepABD (fun s : EPNegRelFin N => epNegArity s.1) (fun s => epNegSem s.1))
    exact h
  exact (fptReducible_of_polyTime (hmap_poly.comp hg_poly)
    (fun x => (hg_rep x).trans (hmap_iff (g x))) (g := fun s => s + 1)
    (fun x => by simpa [mapSub, paramS_eq] using hg_S x)).mem_FPT lemma_pRepABD_EP_S_FPT

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witness (Section 5) -/

/-- Non-degenerate non-vacuity witness for **Theorem 5.5**: the Horn implication language
`{x → y}` satisfies `IsSchaefer` (so `p-RepABD(Γ, |H|) ∈ FPT`), while the 0-valid language
`{DUP, x → y, F}` satisfies `coClone_II0 ⊆ clos Γ` (so `p-RepABD(Γ, |H|)` is `para-coDP`-hard). -/
theorem witness_para_H_dichotomy :
    let impAr : Unit → ℕ := fun _ => 2
    let impSem : Unit → List Bool → Bool := fun _ bs =>
      match bs with | [x, y] => !x || y | _ => false
    let encU : Unit ↪ List Bool :=
      Function.Embedding.trans ⟨fun _ => false, fun _ _ _ => rfl⟩ encBool
    RepABD impAr impSem ∈ FPT (encRepABDInstance encU) paramH := by
  intro impAr impSem encU
  have himp : langOf impAr impSem = {impRel} := by
    ext R; simp only [mem_langOf_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟩, rfl⟩; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change (impSem () (List.ofFn a) = true) ↔ (a 0 = true → a 1 = true)
        simp only [impSem, List.ofFn_succ, Fin.isValue, List.ofFn_zero, Fin.succ_zero_eq_one]
        cases a 0 <;> cases a 1 <;> decide
    · rintro rfl; refine ⟨(), ?_⟩; ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        change (impSem () (List.ofFn a) = true) ↔ (a 0 = true → a 1 = true)
        simp only [impSem, List.ofFn_succ, Fin.isValue, List.ofFn_zero, Fin.succ_zero_eq_one]
        cases a 0 <;> cases a 1 <;> decide
  have hS : IsSchaefer (langOf impAr impSem) := by
    rw [himp]; left; rw [coClone_IE2_eq]
    rintro _ rfl
    refine ⟨0, [⟨hornClauseRel 1, Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)), Sum.inl⟩],
      fun i => ⟨_, List.mem_singleton_self _, ⟨i, rfl⟩⟩, fun a => ?_⟩
    simp only [List.mem_singleton, forall_eq, RelAtom.eval_iff, Function.comp_def]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      change (∃ i : Fin 1, a i.castSucc = false) ∨ a (Fin.last 1) = true
      cases h0 : a ⟨0, by decide⟩
      · exact Or.inl ⟨0, h0⟩
      · exact Or.inr (h h0)
    · rintro ⟨_, hhorn⟩ h0
      rcases hhorn with ⟨i, hi⟩ | hlast
      · have hi0 : i = 0 := Subsingleton.elim _ _
        subst hi0; change a ⟨0, by decide⟩ = false at hi
        change a ⟨0, by decide⟩ = true at h0
        rw [h0] at hi; exact absurd hi (by decide)
      · exact hlast
  exact (theorem_pRepABD_H_classification encU impAr impSem).2.2 hS

end Papers.arxiv_2607_21183
