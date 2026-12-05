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

public import Papers.arxiv_2607_21183.ABDHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import Mathlib.Data.List.GetD

/-!
# Concrete Hardness Proofs for `ABD(Γ)` (`IS₁₁²`, `IN`, `IN₂`, `II₀`)

This module proves directly under standard Lean axioms (with no external megatheorems):

- `ABD_npHard_of_IS11_2`: `IS₁₁² ⊆ ⟨Γ⟩ → NPHard (ABD Γ)`.
- `ABD_coNPHard_and_paraCoNPHard_of_IN`: `IN ⊆ ⟨Γ⟩ → coNPHard` and `paraCoNPHard`
  (with `|H| = 1`) for `ABD(Γ)`.
- `ABD_paraDPHard_of_IN2_or_II0`: `IN₂ ⊆ ⟨Γ⟩ ∨ II₀ ⊆ ⟨Γ⟩ → paraDPHard` (with `|H| = 1`).
(See `ABDSigmaP2Hardness.lean` for `ABD_sigmaP2Hard_of_IN2_or_II0`.)
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Hypothesis-count parameter `|H|` for `AbductionInstance`. -/
@[expose]
def abdParamH {Rel : Type} (I : AbductionInstance Rel) : ℕ := I.H.dedup.length

/-! ### Shared 3-CNF Clause Guard Helper -/

/-- Sign triple of a width-≤ 3 clause (padding shorter clauses by repeating the first literal). -/
@[expose]
def clause3Signs (c : Clause ℕ) : Bool × Bool × Bool :=
  match c with
  | [(_, b1), (_, b2), (_, b3)] => (b1, b2, b3)
  | [(_, b1), (_, b2)] => (b1, b2, b1)
  | [(_, b1)] => (b1, b1, b1)
  | _ => (false, false, false)

/-- `clause3Signs` on a 3-literal clause. -/
theorem clause3Signs_three (v1 v2 v3 : ℕ) (b1 b2 b3 : Bool) :
    clause3Signs [(v1, b1), (v2, b2), (v3, b3)] = (b1, b2, b3) := rfl

/-- Explicit match formula for `clause3Signs`. -/
theorem clause3Signs_eq (c : Clause ℕ) :
    clause3Signs c =
      match c with
      | [(_, b1), (_, b2), (_, b3)] => (b1, b2, b3)
      | [(_, b1), (_, b2)] => (b1, b2, b1)
      | [(_, b1)] => (b1, b1, b1)
      | _ => (false, false, false) := rfl

/-- Variable triple of a width-≤ 3 clause (padding shorter clauses by repeating the first var). -/
@[expose]
def clause3Vars (c : Clause ℕ) : ℕ × ℕ × ℕ :=
  match c with
  | [(v1, _), (v2, _), (v3, _)] => (v1, v2, v3)
  | [(v1, _), (v2, _)] => (v1, v2, v1)
  | [(v1, _)] => (v1, v1, v1)
  | _ => (0, 0, 0)

/-- `clause3Vars` on a 3-literal clause. -/
theorem clause3Vars_three (v1 v2 v3 : ℕ) (b1 b2 b3 : Bool) :
    clause3Vars [(v1, b1), (v2, b2), (v3, b3)] = (v1, v2, v3) := rfl

/-- Explicit match formula for `clause3Vars`. -/
theorem clause3Vars_eq (c : Clause ℕ) :
    clause3Vars c =
      match c with
      | [(v1, _), (v2, _), (v3, _)] => (v1, v2, v3)
      | [(v1, _), (v2, _)] => (v1, v2, v1)
      | [(v1, _)] => (v1, v1, v1)
      | _ => (0, 0, 0) := rfl

/-- Evaluate a 3-literal clause with polarity triple `(b1, b2, b3)` on `(x1, x2, x3)`. -/
@[expose]
def evalClause3 (s : Bool × Bool × Bool) (x1 x2 x3 : Bool) : Bool :=
  (x1 == s.1) || (x2 == s.2.1) || (x3 == s.2.2)

theorem evalClause3_eq_clause_eval {c : Clause ℕ} (hne : c ≠ []) (hlen : c.length ≤ 3)
    (σ : ℕ → Bool) :
    let v := clause3Vars c
    evalClause3 (clause3Signs c) (σ v.1) (σ v.2.1) (σ v.2.2) = c.eval σ := by
  rcases c with _ | ⟨⟨v1, b1⟩, _ | ⟨⟨v2, b2⟩, _ | ⟨⟨v3, b3⟩, _ | _⟩⟩⟩
  · exact (hne rfl).elim
  · simp [clause3Vars, clause3Signs, evalClause3, Clause.eval, Literal.eval]
  · simp only [clause3Vars, clause3Signs, evalClause3, Clause.eval, Literal.eval, List.any_cons,
      List.any_nil, Bool.or_false]
    cases (σ v1 == b1) <;> cases (σ v2 == b2) <;> rfl
  · simp only [clause3Vars, clause3Signs, evalClause3, Clause.eval, Literal.eval, List.any_cons,
      List.any_nil, Bool.or_false, Bool.or_assoc]
  · simp at hlen; omega

private theorem evalClause3_not (s : Bool × Bool × Bool) (x1 x2 x3 : Bool) :
    evalClause3 s (!x1) (!x2) (!x3) =
      evalClause3 (!s.1, !s.2.1, !s.2.2) x1 x2 x3 := by
  rcases s with ⟨s1, s2, s3⟩
  cases s1 <;> cases s2 <;> cases s3 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl

/-- Binary encoding of `Bool × Bool × Bool`. -/
@[expose]
def encBool3 : (Bool × Bool × Bool) ↪ List Bool :=
  encPair encBool (encPair encBool encBool)

/-! ### 1. `IS₁₁² ⊆ ⟨Γ⟩` ⇒ `ABD(Γ)` is `NP`-hard -/

/-- Two-symbol alphabet `{imp, nand}` generating `coClone_IS11_2`. -/
private inductive IS11Rel | imp | nand deriving DecidableEq, Repr

private instance : Fintype IS11Rel :=
  Fintype.ofList [.imp, .nand] (fun x => by cases x <;> simp)

private def encIS11Rel : IS11Rel ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun r => match r with | .imp => false | .nand => true,
     fun a b h => by cases a <;> cases b <;> simp_all⟩
    encBool

private def is11Arity : IS11Rel → ℕ | _ => 2

private def is11Sem : IS11Rel → List Bool → Bool
  | .imp, [x, y] => !x || y
  | .nand, [x, y] => !x || !y
  | _, _ => false

private theorem langOf_is11_subset : langOf is11Arity is11Sem ⊆ coClone_IS11_2 := by
  rintro _ ⟨r, rfl⟩
  cases r with
  | imp =>
    have hEq : (⟨is11Arity .imp, CSP.booleanRelation is11Arity is11Sem .imp⟩ :
        BooleanRelation) = impRel := by
      ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        dsimp only [is11Arity] at a ⊢
        change (is11Sem .imp (List.ofFn a) = true) ↔ (a 0 = true → a 1 = true)
        simp only [is11Sem, List.ofFn_succ, Fin.isValue, List.ofFn_zero]
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        cases a 0 <;> cases a 1 <;> decide
    change (⟨is11Arity .imp, CSP.booleanRelation is11Arity is11Sem .imp⟩ :
      BooleanRelation) ∈ coClone_IS11_2
    rw [hEq]; exact subset_clos _ (Or.inl rfl)
  | nand =>
    have hEq : (⟨is11Arity .nand, CSP.booleanRelation is11Arity is11Sem .nand⟩ :
        BooleanRelation) = nandRel := by
      ext; · rfl
      · refine heq_of_eq (Set.ext fun a => ?_)
        dsimp only [is11Arity] at a ⊢
        change (is11Sem .nand (List.ofFn a) = true) ↔ (a 0 = false ∨ a 1 = false)
        simp only [is11Sem, List.ofFn_succ, Fin.isValue, List.ofFn_zero]
        rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
        cases a 0 <;> cases a 1 <;> decide
    change (⟨is11Arity .nand, CSP.booleanRelation is11Arity is11Sem .nand⟩ :
      BooleanRelation) ∈ coClone_IS11_2
    rw [hEq]; exact subset_clos _ (Or.inr rfl)

/-- **NP-hardness of `ABD(Γ)`** for `IS₁₁² ⊆ ⟨Γ⟩` (Nordh & Zanuttini 2008). -/
theorem ABD_npHard_of_IS11_2 {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IS11_2 ⊆ clos (langOf arity sem)) :
    NPHard (encAbductionInstance encRel) (ABD arity sem) := by
  classical
  have htwo := exists_two_tuples_of_coClone (Or.inl hco)
  obtain ⟨g, hg_poly, hg_iff, _⟩ := lemma_ABD_baseInd encIS11Rel encRel
    is11Arity is11Sem arity sem (langOf_is11_subset.trans hco) htwo
  -- Reduce `ThreeSAT` to `ABD is11Arity is11Sem`.
  let r : CNF ℕ → AbductionInstance IS11Rel := fun φ =>
    if φ.all (fun c => decide (c.length ≤ 3) && !c.isEmpty) then
      if φ.isEmpty then abdYesInstance IS11Rel
      else
        let V := φ.vars
        let kb :=
          (V.map fun v => ⟨IS11Rel.nand, [3 * v, 3 * v + 1]⟩) ++
          ((List.range φ.length).flatMap fun j =>
            (φ.getD j []).map fun lit =>
              ⟨IS11Rel.imp, [if lit.2 then 3 * lit.1 else 3 * lit.1 + 1, 3 * j + 2]⟩)
        ⟨kb, V.flatMap (fun v => [3 * v, 3 * v + 1]),
          (List.range φ.length).map (fun j => 3 * j + 2)⟩
    else abdNoInstance IS11Rel
  have hr_poly : ComputableInPolyTime r encCNF (encAbductionInstance encIS11Rel) := by
    let eCl := encClause encNat
    let eLit := encPair encNat encBool
    let eC := encConstraint encIS11Rel encNat
    have hchk : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.all (fun c => decide (c.length ≤ 3) && !c.isEmpty)) encCNF encBool :=
      allWithInput (.id')
        (bool_and.comp
          ((unary_le.comp (((length_list eLit).comp (snd encCNF eCl)).prod (const 3))).prod
            (bool_not.comp ((listIsEmpty' eLit).comp (snd encCNF eCl)))))
    have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) :=
      CNF.computableInPolyTime_vars encNat
    have hkb1 : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.vars.map fun v => (⟨IS11Rel.nand, [3 * v, 3 * v +
          1]⟩ : Constraint IS11Rel ℕ))
        encCNF (encCSP encIS11Rel encNat) :=
      mapWithInput hV (encConstraint_mk_polyTime (const IS11Rel.nand)
        (cons' (binary_mul' (const 3) (snd encCNF encNat))
          (cons' (binary_add' (binary_mul' (const 3) (snd encCNF encNat)) (const 1)) (const []))))
    have hkb2 : ComputableInPolyTime
        (fun φ : CNF ℕ => (List.range φ.length).flatMap fun j =>
          (φ.getD j []).map fun lit => (⟨IS11Rel.imp, [if lit.2 then 3 * lit.1 else 3 * lit.1 + 1,
            3 * j + 2]⟩ : Constraint IS11Rel ℕ))
        encCNF (encCSP encIS11Rel encNat) := by
      refine flatMapWithInput (unary_range' ((length_list eCl).comp .id')) ?_
      have hcl : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.getD p.2 [])
          (encPair encCNF encUnary) eCl :=
        listGetDWithInput (fst encCNF encUnary) (snd encCNF encUnary) []
      refine mapWithInput hcl ?_
      have hlit : ComputableInPolyTime
          (fun t : (CNF ℕ × ℕ) × Literal ℕ =>
            if t.2.2 then 3 * t.2.1 else 3 * t.2.1 + 1) _ encNat :=
        ((snd encNat encBool).comp (snd (encPair encCNF encUnary) eLit)).ite
          (binary_mul' (const 3) ((fst encNat encBool).comp (snd (encPair encCNF encUnary) eLit)))
          (binary_add' (binary_mul' (const 3)
            ((fst encNat encBool).comp (snd (encPair encCNF encUnary) eLit))) (const 1))
      have hj : ComputableInPolyTime
          (fun t : (CNF ℕ × ℕ) × Literal ℕ => 3 * t.1.2 + 2) _ encNat :=
        binary_add' (binary_mul' (const 3)
          (unary_to_binary.comp ((snd encCNF encUnary).comp (fst (encPair encCNF encUnary) eLit))))
          (const 2)
      exact encConstraint_mk_polyTime (const IS11Rel.imp) (cons' hlit (cons' hj (const [])))
    have hH : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.vars.flatMap fun v => [3 * v, 3 * v + 1]) encCNF (encList encNat) :=
      flatMapWithInput hV
        (cons' (binary_mul' (const 3) (snd encCNF encNat))
          (cons' (binary_add' (binary_mul' (const 3) (snd encCNF encNat)) (const 1)) (const [])))
    have hM : ComputableInPolyTime
        (fun φ : CNF ℕ => (List.range φ.length).map fun j => 3 * j + 2) encCNF (encList encNat) :=
      mapWithInput (unary_range' ((length_list eCl).comp .id'))
        (binary_add' (binary_mul' (const 3) (unary_to_binary.comp (snd encCNF encUnary))) (const 2))
    have hkb : ComputableInPolyTime
        (fun φ : CNF ℕ =>
          (φ.vars.map fun v => (⟨IS11Rel.nand, [3 * v, 3 * v + 1]⟩ : Constraint IS11Rel ℕ)) ++
          ((List.range φ.length).flatMap fun j =>
            (φ.getD j []).map fun lit =>
              ⟨IS11Rel.imp, [if lit.2 then 3 * lit.1 else 3 * lit.1 + 1, 3 * j + 2]⟩))
        encCNF (encCSP encIS11Rel encNat) := by
      simpa only [Function.comp_def] using (listAppend (enc := eC)).comp (hkb1.prod hkb2)
    exact hchk.ite
      (((listIsEmpty' eCl).comp .id').ite (const (abdYesInstance IS11Rel))
        (encAbductionInstance_mk_polyTime encIS11Rel hkb hH hM))
      (const (abdNoInstance IS11Rel))
  have hr_iff : ∀ φ, φ ∈ ThreeSAT ↔ r φ ∈ ABD is11Arity is11Sem := by
    intro φ
    by_cases hvalid : ∀ c ∈ φ, c.length ≤ 3 ∧ c ≠ []
    · have hchk : (φ.all fun c => decide (c.length ≤ 3) && !c.isEmpty) = true :=
        List.all_eq_true.mpr fun c hc => by
          simp [(hvalid c hc).1, (hvalid c hc).2]
      by_cases hemp : φ.isEmpty
      · have hnil : φ = [] := List.isEmpty_iff.mp hemp
        simp only [r, hchk, hemp, ↓reduceIte]
        exact ⟨fun _ => abdYesInstance_mem_ABD _ _,
          fun _ => ⟨(fun _ h => by rw [hnil] at h; exact nomatch h),
            ⟨fun _ => false, by simp [hnil, CNF.eval]⟩⟩⟩
      · have hne : φ ≠ [] := mt List.isEmpty_iff.mpr hemp
        simp only [r, hchk, hemp, Bool.false_eq_true, ↓reduceIte]
        set V := φ.vars
        have hWF : (⟨(V.map fun v => ⟨IS11Rel.nand, [3 * v, 3 * v + 1]⟩) ++
            ((List.range φ.length).flatMap fun j =>
              (φ.getD j []).map fun lit =>
                ⟨IS11Rel.imp, [if lit.2 then 3 * lit.1 else 3 * lit.1 + 1, 3 * j + 2]⟩),
            V.flatMap (fun v => [3 * v, 3 * v + 1]),
            (List.range φ.length).map (fun j => 3 * j +
              2)⟩ : AbductionInstance IS11Rel).WellFormed is11Arity := by
          refine ⟨fun c hc => ?_, fun u hu => ?_, fun u hu => ?_⟩
          · rcases List.mem_append.mp hc with h1 | h2
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
            · obtain ⟨_, _, h3⟩ := List.mem_flatMap.mp h2
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; rfl
          · obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp hu
            exact List.mem_flatMap.mpr ⟨⟨IS11Rel.nand, [3 * v, 3 * v + 1]⟩,
              List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), hmem⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
            have hjlt := List.mem_range.mp hj
            obtain ⟨lit, hlit⟩ :=
              List.exists_mem_of_ne_nil φ[j] (hvalid _ (List.getElem_mem hjlt)).2
            refine List.mem_flatMap.mpr ⟨⟨IS11Rel.imp, [if lit.2 then 3 * lit.1 else 3 * lit.1 +
              1, 3 * j + 2]⟩,
              List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, hj,
                List.mem_map.mpr ⟨lit, by rwa [List.getD_eq_getElem _ _ hjlt], rfl⟩⟩),
              by simp⟩
        constructor
        · rintro ⟨_, σ, hσ⟩
          let E : Finset ℕ := (V.map fun v => if σ v then 3 * v else 3 * v + 1).toFinset
          refine ⟨hWF, E, ?_, ?_, ?_⟩
          · intro u hu
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
            rw [List.mem_toFinset]; refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
            split_ifs <;> simp
          · refine ⟨fun u => if u % 3 = 0 then σ (u / 3) else if u % 3 =
            1 then !(σ (u / 3)) else true, ?_, ?_⟩
            · rw [CSP.eval, List.all_append, Bool.and_eq_true]
              refine ⟨List.all_eq_true.mpr fun c hc => ?_, List.all_eq_true.mpr fun c hc => ?_⟩
              · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
                simp [Constraint.eval, is11Sem, show (3 * v) % 3 = 0 by omega,
                  show (3 * v + 1) % 3 = 1 by omega, show (3 * v) / 3 = v by omega,
                  show (3 * v + 1) / 3 = v by omega]
              · obtain ⟨j, _, h3⟩ := List.mem_flatMap.mp hc
                obtain ⟨lit, _, rfl⟩ := List.mem_map.mp h3
                simp [Constraint.eval, is11Sem, show (3 * j + 2) % 3 = 2 by omega]
            · intro u hu
              obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
              cases hσv : σ v <;> simp [hσv, show (3 * v) % 3 = 0 by omega,
                show (3 * v + 1) % 3 = 1 by omega, show (3 * v) / 3 = v by omega,
                show (3 * v + 1) / 3 = v by omega]
          · intro τ hτkb hτE m hm
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
            have hjlt := List.mem_range.mp hj
            have hcl : φ[j].eval σ = true := (List.all_eq_true.mp hσ) φ[j] (List.getElem_mem hjlt)
            obtain ⟨lit, hlit, hlite⟩ := List.any_eq_true.mp hcl
            have hlit_var : lit.1 ∈ V :=
              CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hjlt, lit.2, hlit⟩
            have hmemE : (if lit.2 then 3 * lit.1 else 3 * lit.1 + 1) ∈ E := by
              rw [List.mem_toFinset]
              refine List.mem_map.mpr ⟨lit.1, hlit_var, ?_⟩
              have heq : σ lit.1 = lit.2 := by simpa [Literal.eval] using hlite
              rw [heq]
            have hτlit := hτE _ hmemE
            have himp := (List.all_eq_true.mp hτkb)
              ⟨IS11Rel.imp, [if lit.2 then 3 * lit.1 else 3 * lit.1 + 1, 3 * j + 2]⟩
              (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, hj,
                List.mem_map.mpr ⟨lit, by rwa [List.getD_eq_getElem _ _ hjlt], rfl⟩⟩))
            simp only [Constraint.eval, List.map_cons, List.map_nil, is11Sem, hτlit,
              Bool.not_true, Bool.false_or] at himp
            exact himp
        · rintro ⟨_, E, hsubE, ⟨σ, hσkb, hσE⟩, hentE⟩
          refine ⟨fun c hc => (hvalid c hc).1, fun v => decide (3 * v ∈ E), ?_⟩
          rw [CNF.eval, List.all_eq_true]
          intro c hc
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
          by_contra hunsat
          have hno_lit : ∀ lit ∈ φ[j], (if lit.2 then 3 * lit.1 else 3 * lit.1 + 1) ∉ E := by
            intro lit hlit hmem
            have htrue : Clause.eval (fun v => decide (3 * v ∈ E)) φ[j] = true := by
              rw [Clause.eval, List.any_eq_true]
              refine ⟨lit, hlit, ?_⟩
              cases hb : lit.2
              · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmem
                have hnot3 : 3 * lit.1 ∉ E := by
                  intro h3
                  have hnand := (List.all_eq_true.mp hσkb) ⟨IS11Rel.nand, [3 * lit.1, 3 * lit.1 +
                    1]⟩
                    (List.mem_append_left _ (List.mem_map.mpr ⟨lit.1,
                      CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, lit.2, hlit⟩, rfl⟩))
                  simp [Constraint.eval, is11Sem, hσE _ h3, hσE _ hmem] at hnand
                simp [Literal.eval, hb, hnot3]
              · simp only [hb, ↓reduceIte] at hmem
                simp [Literal.eval, hb, hmem]
            exact hunsat htrue
          let τ : ℕ → Bool := fun u =>
            if u = 3 * j + 2 then false else if u % 3 = 2 then true else decide (u ∈ E)
          have hτkb : (r φ).kb.eval is11Sem τ = true := by
            simp only [r, hchk, hemp, Bool.false_eq_true, ↓reduceIte]
            rw [CSP.eval, List.all_append, Bool.and_eq_true]
            refine ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
              have hne0 : 3 * v ≠ 3 * j + 2 := by omega
              have hne1 : 3 * v + 1 ≠ 3 * j + 2 := by omega
              have hm0 : (3 * v) % 3 ≠ 2 := by omega
              have hm1 : (3 * v + 1) % 3 ≠ 2 := by omega
              by_cases h0 : 3 * v ∈ E
              · by_cases h1 : 3 * v + 1 ∈ E
                · have := (List.all_eq_true.mp hσkb) ⟨IS11Rel.nand, [3 * v, 3 * v + 1]⟩
                    (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
                  simp [Constraint.eval, is11Sem, hσE _ h0, hσE _ h1] at this
                · simp [Constraint.eval, is11Sem, τ, hne0, h1]
              · simp [Constraint.eval, is11Sem, τ, hne0, h0]
            · obtain ⟨k, hk, h3⟩ := List.mem_flatMap.mp hd
              have hklt := List.mem_range.mp hk
              obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp h3
              rw [List.getD_eq_getElem _ _ hklt] at hlit
              by_cases hkj : k = j
              · subst hkj
                have hnl := hno_lit lit hlit
                have hne_lit : (if lit.2 then 3 * lit.1 else 3 * lit.1 + 1) ≠ 3 * k + 2 := by
                  split_ifs <;> omega
                have hm_lit : (if lit.2 then 3 * lit.1 else 3 * lit.1 + 1) % 3 ≠ 2 := by
                  split_ifs <;> omega
                simp [Constraint.eval, is11Sem, τ, hne_lit, hm_lit, hnl]
              · have hm_k : (3 * k + 2) % 3 = 2 := by omega
                simp [Constraint.eval, is11Sem, τ, hkj, hm_k]
          have hτE : ∀ u ∈ E, τ u = true := fun u hu => by
            have := hsubE hu; rw [List.mem_toFinset] at this
            obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp this
            have hne : u ≠ 3 * j + 2 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl <;> omega
            have hm : u % 3 ≠ 2 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl <;> omega
            simp [τ, hne, hm, hu]
          simp only [r, hchk, hemp, Bool.false_eq_true, ↓reduceIte] at hτkb
          have := hentE τ hτkb hτE (3 * j + 2) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
          simp [τ] at this
    · -- `φ` has a clause of length > 3 or an empty clause: `φ ∉ ThreeSAT`, `r φ = abdNoInstance`.
      have hchk : (φ.all fun c => decide (c.length ≤ 3) && !c.isEmpty) = false := by
        rw [List.all_eq_false]; push Not at hvalid; obtain ⟨c, hc, hbad⟩ := hvalid
        refine ⟨c, hc, ?_⟩
        by_cases hl : c.length ≤ 3
        · simp [hbad hl]
        · simp [hl]
      simp only [r, hchk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun ⟨h3, σ, hσ⟩ => ?_, fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
      exfalso; push Not at hvalid; obtain ⟨c, hc, hbad⟩ := hvalid
      have hne : c ≠ [] := fun hnil => by
        have := (List.all_eq_true.mp hσ) c hc; simp [hnil, Clause.eval] at this
      exact hne (hbad (h3 c hc))
  exact ThreeSAT_npHard.trans ⟨fun φ => g (r φ), hg_poly.comp hr_poly,
    fun φ => (hr_iff φ).trans (hg_iff (r φ))⟩

/-! ### 2. `IN ⊆ ⟨Γ⟩` ⇒ `ABD(Γ)` is `coNP`-hard & `p-ABD(Γ, |H|)` is `para-coNP`-hard -/

/-- `INRel`: 5-ary complementive 0/1-valid guard `G_C(ℓ₁, ℓ₂, ℓ₃, h, m)` for each sign triple. -/
private def inArity : (Bool × Bool × Bool) → ℕ := fun _ => 5

/-- Semantics of the 5-ary complementive 0- and 1-valid guard `G_C(ℓ₁, ℓ₂, ℓ₃, h, m)`. -/
@[expose]
def inSem : (Bool × Bool × Bool) → List Bool → Bool
  | s, [x1, x2, x3, h, m] =>
    (!(h && !m) || evalClause3 s x1 x2 x3) &&
    (!(!h && m) || evalClause3 s (!x1) (!x2) (!x3))
  | _, _ => false

/-- Formula for `inSem` on a 5-element argument list. -/
theorem inSem_five (s : Bool × Bool × Bool) (x1 x2 x3 h m : Bool) :
    inSem s [x1, x2, x3, h, m] =
      ((!(h && !m) || evalClause3 s x1 x2 x3) &&
        (!(!h && m) || evalClause3 s (!x1) (!x2) (!x3))) := rfl

private theorem langOf_in_subset : langOf inArity inSem ⊆ coClone_IN := by
  rintro _ ⟨s, rfl⟩
  refine mem_coClone_IN_of_zero_one_comp ?_ ?_ ?_
  · change inSem s (List.ofFn (fun _ : Fin 5 => false)) = true; simp [inSem, List.ofFn_succ]
  · change inSem s (List.ofFn (fun _ : Fin 5 => true)) = true; simp [inSem, List.ofFn_succ]
  · intro a ha
    dsimp only [inArity] at a ha ⊢
    change inSem s (List.ofFn fun i : Fin 5 => !a i) = true
    change inSem s (List.ofFn (a : Fin 5 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, inSem, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      Bool.not_not] at ha ⊢
    exact ⟨ha.2, ha.1⟩

/-- **coNP-hardness and para-coNP-hardness (`|H| = 1`) of `ABD(Γ)`** for `IN ⊆ ⟨Γ⟩`. -/
theorem ABD_coNPHard_and_paraCoNPHard_of_IN {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IN ⊆ clos (langOf arity sem)) :
    coNPHard (encAbductionInstance encRel) (ABD arity sem) ∧
    paraCoNPHard (encAbductionInstance encRel) abdParamH (ABD arity sem) := by
  classical
  have htwo := exists_two_tuples_of_coClone (Or.inr (Or.inl hco))
  obtain ⟨g, hg_poly, hg_iff, hg_H⟩ := lemma_ABD_baseInd encBool3 encRel
    inArity inSem arity sem (langOf_in_subset.trans hco) htwo
  -- Reduce `UNSAT` (via `toThreeSAT`) to `ABD inArity inSem` with `|H| = 1`!
  let r : CNF ℕ → AbductionInstance (Bool × Bool × Bool) := fun φ =>
    let ψ := toThreeSAT φ
    if ψ.any List.isEmpty then abdYesInstance (Bool × Bool × Bool)
    else if ψ.isEmpty then abdNoInstance (Bool × Bool × Bool)
    else
      let kb := ψ.map fun c =>
        let v := clause3Vars c
        ⟨clause3Signs c, [2 * v.1 + 2, 2 * v.2.1 + 2, 2 * v.2.2 + 2, 0, 1]⟩
      ⟨kb, [0], [1]⟩
  have hr_poly : ComputableInPolyTime r encCNF (encAbductionInstance encBool3) := by
    let eLit := encPair encNat encBool
    let eCl := encClause encNat
    have hψ := computableInPolyTime_toThreeSAT
    have hany : ComputableInPolyTime (fun φ : CNF ℕ => (toThreeSAT φ).any List.isEmpty)
        encCNF encBool :=
      anyWithInput hψ ((listIsEmpty' eLit).comp (snd encCNF eCl))
    have hemp : ComputableInPolyTime (fun φ : CNF ℕ => (toThreeSAT φ).isEmpty) encCNF encBool :=
      (listIsEmpty' eCl).comp hψ
    have hkb : ComputableInPolyTime
        (fun φ : CNF ℕ => (toThreeSAT φ).map fun c =>
          let v := clause3Vars c
          (⟨clause3Signs c, [2 * v.1 + 2, 2 * v.2.1 + 2, 2 * v.2.2 + 2, 0, 1]⟩ :
            Constraint (Bool × Bool × Bool) ℕ))
        encCNF (encCSP encBool3 encNat) := by
      let eP := encPair encCNF eCl
      refine mapWithInput hψ ?_
      have hc := snd encCNF eCl
      have hs :
          ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => clause3Signs p.2) eP encBool3 := by
        have hlen := (length_list eLit).comp hc
        have hb0 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => (p.2.getD 0 (0, false)).2)
            eP encBool := (snd encNat encBool).comp (listGetDWithInput hc (const 0) (0, false))
        have hb1 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => (p.2.getD 1 (0, false)).2)
            eP encBool := (snd encNat encBool).comp (listGetDWithInput hc (const 1) (0, false))
        have hb2 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => (p.2.getD 2 (0, false)).2)
            eP encBool := (snd encNat encBool).comp (listGetDWithInput hc (const 2) (0, false))
        have h3 := (decide_eq' hlen (const 3)).ite (hb0.prod (hb1.prod hb2))
          ((decide_eq' hlen (const 2)).ite (hb0.prod (hb1.prod hb0))
            ((decide_eq' hlen (const 1)).ite (hb0.prod (hb0.prod hb0))
              (const (false, false, false))))
        convert h3 using 1
        · funext p; rcases p with ⟨_, cl⟩
          rcases cl with _ | ⟨⟨v1, b1⟩, _ | ⟨⟨v2, b2⟩, _ | ⟨⟨v3, b3⟩, _ | ⟨_, tl⟩⟩⟩⟩ <;>
            simp only [clause3Signs, Function.comp_def, List.length_cons, List.length_nil,
              List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] <;>
            split_ifs <;> first | rfl | omega
        · rfl
      have hv : ComputableInPolyTime
          (fun p : CNF ℕ × Clause ℕ =>
            let v := clause3Vars p.2
            [2 * v.1 + 2, 2 * v.2.1 + 2, 2 * v.2.2 + 2, 0, 1])
          eP (encList encNat) := by
        have hlen := (length_list eLit).comp hc
        have hv0 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => (p.2.getD 0 (0, false)).1)
            eP encNat := (fst encNat encBool).comp (listGetDWithInput hc (const 0) (0, false))
        have hv1 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => (p.2.getD 1 (0, false)).1)
            eP encNat := (fst encNat encBool).comp (listGetDWithInput hc (const 1) (0, false))
        have hv2 : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => (p.2.getD 2 (0, false)).1)
            eP encNat := (fst encNat encBool).comp (listGetDWithInput hc (const 2) (0, false))
        have hmk (a b c : CNF ℕ × Clause ℕ → ℕ)
            (ha : ComputableInPolyTime a eP encNat)
            (hb : ComputableInPolyTime b eP encNat)
            (hc' : ComputableInPolyTime c eP encNat) :
            ComputableInPolyTime (fun p => [2 * a p + 2, 2 * b p + 2, 2 * c p + 2, 0, 1])
              eP (encList encNat) :=
          cons' (binary_add' (binary_mul' (const 2) ha) (const 2))
            (cons' (binary_add' (binary_mul' (const 2) hb) (const 2))
              (cons' (binary_add' (binary_mul' (const 2) hc') (const 2))
                (cons' (const 0) (cons' (const 1) (const [])))))
        have h3 := (decide_eq' hlen (const 3)).ite (hmk _ _ _ hv0 hv1 hv2)
          ((decide_eq' hlen (const 2)).ite (hmk _ _ _ hv0 hv1 hv0)
            ((decide_eq' hlen (const 1)).ite (hmk _ _ _ hv0 hv0 hv0)
              (const [2, 2, 2, 0, 1])))
        convert h3 using 1
        funext p; rcases p with ⟨_, cl⟩
        rcases cl with _ | ⟨⟨v1, b1⟩, _ | ⟨⟨v2, b2⟩, _ | ⟨⟨v3, b3⟩, _ | ⟨_, tl⟩⟩⟩⟩ <;>
          simp only [clause3Vars, Function.comp_def, List.length_cons, List.length_nil,
            List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] <;>
          split_ifs <;> first | rfl | omega
      exact encConstraint_mk_polyTime hs hv
    exact hany.ite (const (abdYesInstance _))
      (hemp.ite (const (abdNoInstance _))
        (encAbductionInstance_mk_polyTime encBool3 hkb (const [0]) (const [1])))
  have hr_iff : ∀ φ, φ ∈ UNSAT ↔ r φ ∈ ABD inArity inSem := by
    intro φ
    have hsat_iff : φ ∈ UNSAT ↔ ¬(toThreeSAT φ).Satisfiable := by
      have h3 := mem_ThreeSAT_toThreeSAT_iff φ
      simp only [UNSAT, SAT, ThreeSAT, Set.mem_ofPred_eq] at h3 ⊢
      have hlen : ∀ c ∈ toThreeSAT φ, c.length ≤ 3 := fun c hc => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        simpa using CNF.length_le_three_of_mem_to3CNF hd
      exact not_congr ⟨fun h => (h3.mpr h).2, fun h => h3.mp ⟨hlen, h⟩⟩
    rw [hsat_iff]
    set ψ := toThreeSAT φ
    have hψ_eq : toThreeSAT φ = ψ := rfl
    have h3 : ∀ c ∈ ψ, c.length ≤ 3 := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      simpa using CNF.length_le_three_of_mem_to3CNF hd
    by_cases hany : ψ.any List.isEmpty
    · simp only [r, hψ_eq, hany, ↓reduceIte]
      refine ⟨fun _ => abdYesInstance_mem_ABD _ _, fun _ ⟨σ, hσ⟩ => ?_⟩
      obtain ⟨c, hc, hemp⟩ := List.any_eq_true.mp hany
      have := (List.all_eq_true.mp hσ) c hc
      simp [List.isEmpty_iff.mp hemp, Clause.eval] at this
    · by_cases hemp : ψ.isEmpty
      · simp only [r, hψ_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte]
        have hnil : ψ = [] := List.isEmpty_iff.mp hemp
        exact ⟨fun h => (h ⟨fun _ => false, by simp [hnil, CNF.eval]⟩).elim,
          fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
      · simp only [r, hψ_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte]
        have hne : ψ ≠ [] := mt List.isEmpty_iff.mpr hemp
        have hWF : (⟨ψ.map fun c =>
            let v := clause3Vars c
            ⟨clause3Signs c, [2 * v.1 + 2, 2 * v.2.1 + 2, 2 * v.2.2 + 2, 0, 1]⟩,
            [0], [1]⟩ : AbductionInstance (Bool × Bool × Bool)).WellFormed inArity := by
          obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil ψ hne
          refine ⟨fun d hd => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd; rfl,
            fun u hu => by
              simp only [List.mem_singleton] at hu; subst hu
              exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨c₀, hc₀, rfl⟩, by simp⟩,
            fun u hu => by
              simp only [List.mem_singleton] at hu; subst hu
              exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨c₀, hc₀, rfl⟩, by simp⟩⟩
        have hcomp : ∀ σ, (r φ).kb.eval inSem σ = true →
          (r φ).kb.eval inSem (fun u => !(σ u)) = true := by
          intro σ hσ
          simp only [r, hψ_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte] at hσ ⊢
          rw [CSP.eval, List.all_eq_true] at hσ ⊢
          intro d hd
          have := hσ d hd
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
          simp only [Constraint.eval, List.map_cons, List.map_nil, inSem, Bool.and_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
            Bool.not_not] at this ⊢
          exact ⟨this.2, this.1⟩
        have h1valid : (r φ).kb.eval inSem (fun _ => true) = true := by
          simp only [r, hψ_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte, CSP.eval, List.all_map,
            List.all_eq_true, Function.comp_def, Constraint.eval, List.map_cons, List.map_nil,
            inSem]
          intro c _; simp
        simp only [r, hψ_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte] at hcomp h1valid
        constructor
        · intro hunsat
          refine ⟨hWF, {0}, by simp, ⟨fun _ => true, h1valid, by simp⟩, fun σ hσkb hσE m hm => ?_⟩
          simp only [List.mem_singleton] at hm; subst hm
          have hσ0 : σ 0 = true := hσE 0 (Finset.mem_singleton_self 0)
          by_contra hσ1
          have hσ1f : σ 1 = false := Bool.eq_false_iff.mpr hσ1
          apply hunsat
          refine ⟨fun v => σ (2 * v + 2), ?_⟩
          rw [CNF.eval, List.all_eq_true]
          intro c hc
          have hne_c : c ≠ [] := fun hnil => hany (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
          have hce := (List.all_eq_true.mp hσkb) _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
          simp only [Constraint.eval, List.map_cons, List.map_nil, inSem, hσ0, hσ1f,
            Bool.not_false, Bool.and_self, Bool.not_true, Bool.true_or, Bool.and_true] at hce
          rwa [← evalClause3_eq_clause_eval hne_c (h3 c hc) (fun v => σ (2 * v + 2))]
        · rintro ⟨_, E, hsubE, ⟨σ, hσkb, hσE⟩, hentE⟩ ⟨τ, hτ⟩
          have h0in : 0 ∈ E := by
            by_contra h0
            have hE0 : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
              have := hsubE hu
              simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                Finset.mem_singleton] at this
              exact h0 (this ▸ hu)
            have h1t : σ 1 = true := hentE σ hσkb hσE 1 (List.mem_singleton_self 1)
            have h1f : (!σ 1) = true := hentE (fun u => !(σ u)) (hcomp σ hσkb)
              (by simp [hE0]) 1 (List.mem_singleton_self 1)
            simp [h1t] at h1f
          let ρ : ℕ → Bool := fun u =>
            if u = 0 then true else if u = 1 then false else τ ((u - 2) / 2)
          have hρkb : (⟨ψ.map fun c => let v := clause3Vars c;
              ⟨clause3Signs c, [2 * v.1 + 2, 2 * v.2.1 + 2, 2 * v.2.2 + 2, 0, 1]⟩,
              [0], [1]⟩ : AbductionInstance (Bool × Bool × Bool)).kb.eval inSem ρ = true := by
            simp only [CSP.eval, List.all_map, List.all_eq_true, Function.comp_def, Constraint.eval,
              List.map_cons, List.map_nil, inSem, ρ, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega,
              Bool.not_false, Bool.and_self, Bool.not_true, Bool.true_or, Bool.and_true]
            intro c hc
            have hne_c : c ≠ [] := fun hnil => hany (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
            have hce := (List.all_eq_true.mp hτ) c hc
            rw [← evalClause3_eq_clause_eval hne_c (h3 c hc) τ] at hce
            simpa [show ∀ v, 2 * v + 2 ≠ 0 by omega, show ∀ v, 2 * v + 2 ≠ 1 by omega,
              show ∀ v, (2 * v + 2 - 2) / 2 = v by omega] using hce
          have hρE : ∀ u ∈ E, ρ u = true := fun u hu => by
            have := hsubE hu
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_singleton] at this
            subst this; simp [ρ]
          have := hentE ρ hρkb hρE 1 (List.mem_singleton_self 1)
          simp [ρ] at this
  have hr_H : ∀ φ, abdParamH (r φ) ≤ 1 := by
    intro φ; unfold r abdParamH; dsimp only; split_ifs <;> simp [abdYesInstance_H, abdNoInstance_H]
  refine ⟨CookLevin.UNSAT_coNPComplete.2.trans ⟨fun φ => g (r φ), hg_poly.comp hr_poly,
      fun φ => (hr_iff φ).trans (hg_iff (r φ))⟩,
    paraHard_of_polyTime_const_param CookLevin.UNSAT_coNPComplete.2
      (hg_poly.comp hr_poly)
      (fun φ => (hr_iff φ).trans (hg_iff (r φ)))
      (c := 1) (fun φ => (hg_H (r φ)).trans (hr_H φ))⟩

/-! ### 3. `IN₂ ⊆ ⟨Γ⟩ ∨ II₀ ⊆ ⟨Γ⟩` ⇒ `para-DP`-hard (`|H| = 1`) and `Σ^P_2`-hard -/

-- (Both `IN₂` and `II₀` proofs share the same clean 3-CNF guard pattern!)

/-- Concrete alphabet for `IN₂` `para-DP` reduction: `inl` guards `φ₁`, `inr` guards `φ₂`. -/
private def in2DPArity : (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool) → ℕ
  | .inl _ => 4
  | .inr _ => 5

private def in2DPSem : (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool) → List Bool → Bool
  | .inl s, [x1, x2, x3, h] =>
    (!h || evalClause3 s x1 x2 x3) && (h || evalClause3 s (!x1) (!x2) (!x3))
  | .inr s, [x1, x2, x3, h, m] => inSem s [x1, x2, x3, h, m]
  | _, _ => false

private theorem langOf_in2DP_subset : langOf in2DPArity in2DPSem ⊆ coClone_IN2 := by
  rintro _ ⟨r, rfl⟩
  refine mem_coClone_IN2_of_comp fun a ha => ?_
  cases r with
  | inl s =>
    dsimp only [in2DPArity] at a ha ⊢
    change in2DPSem (.inl s) (List.ofFn fun i : Fin 4 => !a i) = true
    change in2DPSem (.inl s) (List.ofFn (a : Fin 4 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, in2DPSem, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.not_not] at ha ⊢
    exact ⟨ha.2, ha.1⟩
  | inr s =>
    dsimp only [in2DPArity] at a ha ⊢
    change in2DPSem (.inr s) (List.ofFn fun i : Fin 5 => !a i) = true
    change in2DPSem (.inr s) (List.ofFn (a : Fin 5 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, in2DPSem, inSem, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
      Bool.not_not] at ha ⊢
    exact ⟨ha.2, ha.1⟩

/-- Concrete alphabet for `II₀` `para-DP` reduction (all 0-valid relations). -/
private def ii0DPArity : (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool) → ℕ
  | .inl _ => 4
  | .inr _ => 5

private def ii0DPSem : (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool) → List Bool → Bool
  | .inl s, [x1, x2, x3, h] => !h || evalClause3 s x1 x2 x3
  | .inr s, [x1, x2, x3, h, m] => !h || m || evalClause3 s x1 x2 x3
  | _, _ => false

private theorem langOf_ii0DP_subset : langOf ii0DPArity ii0DPSem ⊆ coClone_II0 := by
  rintro _ ⟨r, rfl⟩
  refine mem_coClone_II0_of_zero_valid ?_
  cases r with
  | inl s =>
    change ii0DPSem (.inl s) (List.ofFn (fun _ : Fin 4 => false)) = true
    simp [ii0DPSem, List.ofFn_succ]
  | inr s =>
    change ii0DPSem (.inr s) (List.ofFn (fun _ : Fin 5 => false)) = true
    simp [ii0DPSem, List.ofFn_succ]

/-- **para-DP-hardness (`|H| = 1`) of `ABD(Γ)`** for `IN₂ ⊆ ⟨Γ⟩ ∨ II₀ ⊆ ⟨Γ⟩`. -/
theorem ABD_paraDPHard_of_IN2_or_II0 {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IN2 ⊆ clos (langOf arity sem) ∨ coClone_II0 ⊆ clos (langOf arity sem)) :
    paraDPHard (encAbductionInstance encRel) abdParamH (ABD arity sem) := by
  classical
  have htwo := exists_two_tuples_of_coClone (Or.inr (Or.inr hco))
  let encDP : (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool) ↪ List Bool := encSum encBool3 encBool3
  -- Unified reduction from `SATUNSAT` (`φ₁, φ₂`) using either `in2DPSem` or `ii0DPSem`.
  -- Variables: `h = 0`, `m = 1`, `φ₁`'s vars = `4*v + 2`, `φ₂`'s vars = `4*v + 3` (disjoint).
  let red (p : CNF ℕ × CNF ℕ) : AbductionInstance ((Bool × Bool × Bool) ⊕ (Bool × Bool × Bool)) :=
    let ψ₁ := toThreeSAT p.1
    let ψ₂ := toThreeSAT p.2
    if ψ₁.any List.isEmpty || ψ₂.isEmpty then abdNoInstance _
    else
      let ψ₁' := if ψ₁.isEmpty then [[(0, true)]] else ψ₁
      let ψ₂' := if ψ₂.any List.isEmpty then [[(0, true)], [(0, false)]] else ψ₂
      let kb₁ := ψ₁'.map fun c =>
        let v := clause3Vars c
        ⟨Sum.inl (clause3Signs c), [4 * v.1 + 2, 4 * v.2.1 + 2, 4 * v.2.2 + 2, 0]⟩
      let kb₂ := ψ₂'.map fun c =>
        let v := clause3Vars c
        ⟨Sum.inr (clause3Signs c), [4 * v.1 + 3, 4 * v.2.1 + 3, 4 * v.2.2 + 3, 0, 1]⟩
      ⟨kb₁ ++ kb₂, [0], [1]⟩
  -- Prove `red` is polynomial-time and works for BOTH `in2DPSem` and `ii0DPSem`!
  have hred_poly : ComputableInPolyTime red (encPair encCNF encCNF) (encAbductionInstance encDP)
    := by
    let eLit := encPair encNat encBool
    let eCl := encClause encNat
    let eCC := encPair encCNF encCNF
    let eP := encPair eCC eCl
    let eC := encConstraint encDP encNat
    have h1 := computableInPolyTime_toThreeSAT.comp (fst encCNF encCNF)
    have h2 := computableInPolyTime_toThreeSAT.comp (snd encCNF encCNF)
    have hcond : ComputableInPolyTime
        (fun p : CNF ℕ × CNF ℕ => (toThreeSAT p.1).any List.isEmpty || (toThreeSAT p.2).isEmpty)
        eCC encBool :=
      bool_or.comp ((anyWithInput h1 ((listIsEmpty' eLit).comp (snd eCC eCl))).prod
        ((listIsEmpty' eCl).comp h2))
    have hψ1' : ComputableInPolyTime
        (fun p : CNF ℕ × CNF ℕ => if (toThreeSAT p.1).isEmpty then [[(0,
          true)]] else toThreeSAT p.1) eCC encCNF :=
      ((listIsEmpty' eCl).comp h1).ite (const [[(0, true)]]) h1
    have hψ2' : ComputableInPolyTime
        (fun p : CNF ℕ × CNF ℕ => if (toThreeSAT p.2).any List.isEmpty then [[(0, true)], [(0,
          false)]] else toThreeSAT p.2) eCC encCNF :=
      (anyWithInput h2 ((listIsEmpty' eLit).comp (snd eCC eCl))).ite
        (const [[(0, true)], [(0, false)]]) h2
    have hsigns : ComputableInPolyTime clause3Signs eCl encBool3 := by
      have hlen := (length_list eLit).comp (.id' (encIn := eCl))
      have hb0 : ComputableInPolyTime (fun c : Clause ℕ => (c.getD 0 (0, false)).2) eCl encBool :=
        (snd encNat encBool).comp (listGetDWithInput .id' (const 0) (0, false))
      have hb1 : ComputableInPolyTime (fun c : Clause ℕ => (c.getD 1 (0, false)).2) eCl encBool :=
        (snd encNat encBool).comp (listGetDWithInput .id' (const 1) (0, false))
      have hb2 : ComputableInPolyTime (fun c : Clause ℕ => (c.getD 2 (0, false)).2) eCl encBool :=
        (snd encNat encBool).comp (listGetDWithInput .id' (const 2) (0, false))
      have h3 := (decide_eq' hlen (const 3)).ite (hb0.prod (hb1.prod hb2))
        ((decide_eq' hlen (const 2)).ite (hb0.prod (hb1.prod hb0))
          ((decide_eq' hlen (const 1)).ite (hb0.prod (hb0.prod hb0))
            (const (false, false, false))))
      convert h3 using 1
      · funext c; rcases c with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, tl⟩⟩⟩⟩ <;>
          simp only [clause3Signs, Function.comp_def, List.length_cons, List.length_nil,
            List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] <;>
          split_ifs <;> first | rfl | omega
      · rfl
    have hkb1 : ComputableInPolyTime
        (fun p : CNF ℕ × CNF ℕ =>
          (if (toThreeSAT p.1).isEmpty then [[(0, true)]] else toThreeSAT p.1).map fun c =>
            let v := clause3Vars c
            (⟨Sum.inl (clause3Signs c), [4 * v.1 + 2, 4 * v.2.1 + 2, 4 * v.2.2 + 2, 0]⟩ :
              Constraint _ ℕ))
        eCC (encCSP encDP encNat) := by
      refine mapWithInput hψ1' ?_
      have hc := snd eCC eCl
      have hlen := (length_list eLit).comp hc
      have hv0 : ComputableInPolyTime (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => (q.2.getD 0 (0,
        false)).1) eP encNat :=
        (fst encNat encBool).comp (listGetDWithInput hc (const 0) (0, false))
      have hv1 : ComputableInPolyTime (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => (q.2.getD 1 (0,
        false)).1) eP encNat :=
        (fst encNat encBool).comp (listGetDWithInput hc (const 1) (0, false))
      have hv2 : ComputableInPolyTime (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => (q.2.getD 2 (0,
        false)).1) eP encNat :=
        (fst encNat encBool).comp (listGetDWithInput hc (const 2) (0, false))
      have hmk (a b c : (CNF ℕ × CNF ℕ) × Clause ℕ → ℕ)
          (ha : ComputableInPolyTime a eP encNat) (hb : ComputableInPolyTime b eP encNat)
          (hc' : ComputableInPolyTime c eP encNat) :
          ComputableInPolyTime (fun q => [4 * a q + 2, 4 * b q + 2, 4 * c q +
            2, 0]) eP (encList encNat) :=
        cons' (binary_add' (binary_mul' (const 4) ha) (const 2))
          (cons' (binary_add' (binary_mul' (const 4) hb) (const 2))
            (cons' (binary_add' (binary_mul' (const 4) hc') (const 2))
              (cons' (const 0) (const []))))
      have hsc : ComputableInPolyTime
          (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ =>
            let v := clause3Vars q.2
            [4 * v.1 + 2, 4 * v.2.1 + 2, 4 * v.2.2 + 2, 0]) eP (encList encNat) := by
        have h3 := (decide_eq' hlen (const 3)).ite (hmk _ _ _ hv0 hv1 hv2)
          ((decide_eq' hlen (const 2)).ite (hmk _ _ _ hv0 hv1 hv0)
            ((decide_eq' hlen (const 1)).ite (hmk _ _ _ hv0 hv0 hv0)
              (const [2, 2, 2, 0])))
        convert h3 using 1
        funext q; rcases q with ⟨_, cl⟩
        rcases cl with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩ <;> simp [clause3Vars]
      have hinl : ComputableInPolyTime
          (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => Sum.inl (clause3Signs q.2)) eP encDP := by
        simpa only [Function.comp_def] using
          (of_finite (encIn := encBool3) (encOut := encDP) Sum.inl).comp (hsigns.comp hc)
      exact encConstraint_mk_polyTime hinl hsc
    have hkb2 : ComputableInPolyTime
        (fun p : CNF ℕ × CNF ℕ =>
          (if (toThreeSAT p.2).any List.isEmpty then [[(0, true)], [(0,
            false)]] else toThreeSAT p.2).map fun c =>
            let v := clause3Vars c
            (⟨Sum.inr (clause3Signs c), [4 * v.1 + 3, 4 * v.2.1 + 3, 4 * v.2.2 + 3, 0, 1]⟩ :
              Constraint _ ℕ))
        eCC (encCSP encDP encNat) := by
      refine mapWithInput hψ2' ?_
      have hc := snd eCC eCl
      have hlen := (length_list eLit).comp hc
      have hv0 : ComputableInPolyTime (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => (q.2.getD 0 (0,
        false)).1) eP encNat :=
        (fst encNat encBool).comp (listGetDWithInput hc (const 0) (0, false))
      have hv1 : ComputableInPolyTime (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => (q.2.getD 1 (0,
        false)).1) eP encNat :=
        (fst encNat encBool).comp (listGetDWithInput hc (const 1) (0, false))
      have hv2 : ComputableInPolyTime (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => (q.2.getD 2 (0,
        false)).1) eP encNat :=
        (fst encNat encBool).comp (listGetDWithInput hc (const 2) (0, false))
      have hmk (a b c : (CNF ℕ × CNF ℕ) × Clause ℕ → ℕ)
          (ha : ComputableInPolyTime a eP encNat) (hb : ComputableInPolyTime b eP encNat)
          (hc' : ComputableInPolyTime c eP encNat) :
          ComputableInPolyTime (fun q => [4 * a q + 3, 4 * b q + 3, 4 * c q +
            3, 0, 1]) eP (encList encNat) :=
        cons' (binary_add' (binary_mul' (const 4) ha) (const 3))
          (cons' (binary_add' (binary_mul' (const 4) hb) (const 3))
            (cons' (binary_add' (binary_mul' (const 4) hc') (const 3))
              (cons' (const 0) (cons' (const 1) (const [])))))
      have hsc : ComputableInPolyTime
          (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ =>
            let v := clause3Vars q.2
            [4 * v.1 + 3, 4 * v.2.1 + 3, 4 * v.2.2 + 3, 0, 1]) eP (encList encNat) := by
        have h3 := (decide_eq' hlen (const 3)).ite (hmk _ _ _ hv0 hv1 hv2)
          ((decide_eq' hlen (const 2)).ite (hmk _ _ _ hv0 hv1 hv0)
            ((decide_eq' hlen (const 1)).ite (hmk _ _ _ hv0 hv0 hv0)
              (const [3, 3, 3, 0, 1])))
        convert h3 using 1
        funext q; rcases q with ⟨_, cl⟩
        rcases cl with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩ <;> simp [clause3Vars]
      have hinr : ComputableInPolyTime
          (fun q : (CNF ℕ × CNF ℕ) × Clause ℕ => Sum.inr (clause3Signs q.2)) eP encDP := by
        simpa only [Function.comp_def] using
          (of_finite (encIn := encBool3) (encOut := encDP) Sum.inr).comp (hsigns.comp hc)
      exact encConstraint_mk_polyTime hinr hsc
    have hkb : ComputableInPolyTime
        (fun p : CNF ℕ × CNF ℕ =>
          ((if (toThreeSAT p.1).isEmpty then [[(0, true)]] else toThreeSAT p.1).map fun c =>
            let v := clause3Vars c
            (⟨Sum.inl (clause3Signs c), [4 * v.1 + 2, 4 * v.2.1 + 2, 4 * v.2.2 + 2, 0]⟩ :
              Constraint _ ℕ)) ++
          ((if (toThreeSAT p.2).any List.isEmpty then [[(0, true)], [(0, false)]] else
            toThreeSAT p.2).map fun c =>
            let v := clause3Vars c
            (⟨Sum.inr (clause3Signs c), [4 * v.1 + 3, 4 * v.2.1 + 3, 4 * v.2.2 + 3, 0, 1]⟩ :
              Constraint _ ℕ))) eCC (encCSP encDP encNat) := by
      simpa only [Function.comp_def] using (listAppend (enc := eC)).comp (hkb1.prod hkb2)
    exact hcond.ite (const (abdNoInstance _))
      (encAbductionInstance_mk_polyTime encDP hkb (const [0]) (const [1]))
  have hred_H : ∀ p, abdParamH (red p) ≤ 1 := by
    intro p; unfold red abdParamH; dsimp only; split_ifs <;> simp [abdNoInstance_H]
  -- Shared semantic correctness proof for any `dpSem` that equals `in2DPSem` or `ii0DPSem`!
  have hred_correct : ∀ (dpSem : (Bool × Bool × Bool) ⊕ (Bool × Bool × Bool) → List Bool → Bool),
      (dpSem = in2DPSem ∨ dpSem = ii0DPSem) →
      ∀ p : CNF ℕ × CNF ℕ, p ∈ SATUNSAT ↔ red p ∈ ABD in2DPArity dpSem := by
    intro dpSem hsem p
    have hsat1 : p.1 ∈ SAT ↔ (toThreeSAT p.1).Satisfiable := by
      have h3 := mem_ThreeSAT_toThreeSAT_iff p.1
      have hlen : ∀ c ∈ toThreeSAT p.1, c.length ≤ 3 := fun c hc => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        simpa using CNF.length_le_three_of_mem_to3CNF hd
      exact ⟨fun h => (h3.mpr h).2, fun h => h3.mp ⟨hlen, h⟩⟩
    have hsat2 : p.2 ∈ UNSAT ↔ ¬(toThreeSAT p.2).Satisfiable := by
      have h3 := mem_ThreeSAT_toThreeSAT_iff p.2
      have hlen : ∀ c ∈ toThreeSAT p.2, c.length ≤ 3 := fun c hc => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        simpa using CNF.length_le_three_of_mem_to3CNF hd
      exact not_congr ⟨fun h => (h3.mpr h).2, fun h => h3.mp ⟨hlen, h⟩⟩
    change p.1 ∈ SAT ∧ p.2 ∈ UNSAT ↔ _
    rw [hsat1, hsat2]
    set ψ₁ := toThreeSAT p.1
    set ψ₂ := toThreeSAT p.2
    have hψ₁ : toThreeSAT p.1 = ψ₁ := rfl
    have hψ₂ : toThreeSAT p.2 = ψ₂ := rfl
    have hlen1 : ∀ c ∈ ψ₁, c.length ≤ 3 := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      simpa using CNF.length_le_three_of_mem_to3CNF hd
    have hlen2 : ∀ c ∈ ψ₂, c.length ≤ 3 := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      simpa using CNF.length_le_three_of_mem_to3CNF hd
    by_cases hcond : ψ₁.any List.isEmpty || ψ₂.isEmpty
    · simp only [red, hψ₁, hψ₂, hcond, ↓reduceIte]
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
      exfalso
      rcases Bool.or_eq_true_iff.mp hcond with ha | hb
      · obtain ⟨c, hc, hemp⟩ := List.any_eq_true.mp ha
        obtain ⟨σ, hσ⟩ := h1
        have := (List.all_eq_true.mp hσ) c hc
        simp [List.isEmpty_iff.mp hemp, Clause.eval] at this
      · exact h2 ⟨fun _ => false, by simp [List.isEmpty_iff.mp hb, CNF.eval]⟩
    · simp only [red, hψ₁, hψ₂, hcond, Bool.false_eq_true, ↓reduceIte]
      have hno1 : ∀ c ∈ ψ₁, c ≠ [] := fun c hc hnil => by
        have : ψ₁.any List.isEmpty = true := List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩
        simp [this] at hcond
      have hne2 : ψ₂ ≠ [] := fun hnil => by simp [hnil] at hcond
      set ψ₁' : CNF ℕ := if ψ₁.isEmpty then [[(0, true)]] else ψ₁
      set ψ₂' : CNF ℕ := if ψ₂.any List.isEmpty then [[(0, true)], [(0, false)]] else ψ₂
      have hsat1' : ψ₁'.Satisfiable ↔ ψ₁.Satisfiable := by
        dsimp only [ψ₁']; split_ifs with h
        · simp only [List.isEmpty_iff.mp h]
          exact ⟨fun _ => ⟨fun _ => true, by simp [CNF.eval]⟩,
            fun _ => ⟨fun _ => true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩⟩
        · rfl
      have hsat2' : ψ₂'.Satisfiable ↔ ψ₂.Satisfiable := by
        dsimp only [ψ₂']; split_ifs with h
        · constructor
          · rintro ⟨σ, hσ⟩; exfalso
            have h1 := (List.all_eq_true.mp hσ) [(0, true)] (by simp)
            have h2 := (List.all_eq_true.mp hσ) [(0, false)] (by simp)
            simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
              beq_true, beq_false] at h1 h2
            rw [h1] at h2; exact absurd h2 (by decide)
          · rintro ⟨σ, hσ⟩; exfalso
            obtain ⟨c, hc, hemp⟩ := List.any_eq_true.mp h
            have := (List.all_eq_true.mp hσ) c hc
            simp [List.isEmpty_iff.mp hemp, Clause.eval] at this
        · rfl
      have hne1' : ψ₁' ≠ [] := by
        dsimp only [ψ₁']; split_ifs with h
        · simp
        · exact mt List.isEmpty_iff.mpr h
      have hne2' : ψ₂' ≠ [] := by
        dsimp only [ψ₂']; split_ifs with h
        · simp
        · exact hne2
      have hno1' : ∀ c ∈ ψ₁', c ≠ [] := by
        dsimp only [ψ₁']; split_ifs
        · intro c hc; simp only [List.mem_singleton] at hc; simp [hc]
        · exact hno1
      have hno2' : ∀ c ∈ ψ₂', c ≠ [] := by
        dsimp only [ψ₂']; split_ifs with h
        · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp
        · intro c hc hnil; exact h (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
      have hlen1' : ∀ c ∈ ψ₁', c.length ≤ 3 := by
        dsimp only [ψ₁']; split_ifs
        · intro c hc; simp only [List.mem_singleton] at hc; simp [hc]
        · exact hlen1
      have hlen2' : ∀ c ∈ ψ₂', c.length ≤ 3 := by
        dsimp only [ψ₂']; split_ifs
        · intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp
        · exact hlen2
      have hWF : (⟨(ψ₁'.map fun c =>
            let v := clause3Vars c
            ⟨Sum.inl (clause3Signs c), [4*v.1+2, 4*v.2.1+2, 4*v.2.2+2, 0]⟩) ++
          (ψ₂'.map fun c =>
            let v := clause3Vars c
            ⟨Sum.inr (clause3Signs c), [4*v.1+3, 4*v.2.1+3, 4*v.2.2+3, 0, 1]⟩),
          [0], [1]⟩ : AbductionInstance _).WellFormed in2DPArity := by
        obtain ⟨c1, hc1⟩ := List.exists_mem_of_ne_nil ψ₁' hne1'
        obtain ⟨c2, hc2⟩ := List.exists_mem_of_ne_nil ψ₂' hne2'
        refine ⟨fun d hd => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · rcases List.mem_append.mp hd with h | h <;> (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
        · simp only [List.mem_singleton] at hu; subst hu
          exact List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨c1, hc1, rfl⟩),
            by simp⟩
        · simp only [List.mem_singleton] at hu; subst hu
          exact List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨c2, hc2, rfl⟩),
            by simp⟩
      rw [← hsat1', ← hsat2']
      -- Check `{0}` is the ONLY possible explanation (`E = ∅` never entails `1` for BOTH `in2DPSem`
      -- and `ii0DPSem`!).
      let kb : CSP ((Bool × Bool × Bool) ⊕ (Bool × Bool × Bool)) ℕ :=
        (ψ₁'.map fun c =>
            let v := clause3Vars c
            ⟨Sum.inl (clause3Signs c), [4*v.1+2, 4*v.2.1+2, 4*v.2.2+2, 0]⟩) ++
        (ψ₂'.map fun c =>
            let v := clause3Vars c
            ⟨Sum.inr (clause3Signs c), [4*v.1+3, 4*v.2.1+3, 4*v.2.2+3, 0, 1]⟩)
      have hE0_not : ∀ σ : ℕ → Bool, kb.eval dpSem σ = true →
          ∃ τ : ℕ → Bool, kb.eval dpSem τ = true ∧ τ 1 = false := by
        intro σ hσ
        rcases hsem with rfl | rfl
        · by_cases h1 : σ 1 = false
          · exact ⟨σ, hσ, h1⟩
          · refine ⟨fun u => !(σ u), ?_, by simp [Bool.eq_true_of_not_eq_false h1]⟩
            rw [CSP.eval, List.all_append, Bool.and_eq_true] at hσ ⊢
            refine ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
            · have := (List.all_eq_true.mp hσ.1) d hd
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
              simp only [Constraint.eval, List.map_cons, List.map_nil, in2DPSem, Bool.and_eq_true,
                Bool.or_eq_true, Bool.not_eq_true', Bool.not_not] at this ⊢
              exact ⟨this.2, this.1⟩
            · have := (List.all_eq_true.mp hσ.2) d hd
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
              simp only [Constraint.eval, List.map_cons, List.map_nil, in2DPSem, inSem,
                Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
                Bool.not_eq_false', Bool.not_not] at this ⊢
              exact ⟨this.2, this.1⟩
        · refine ⟨fun _ => false, ?_, rfl⟩
          rw [CSP.eval, List.all_append, Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩ <;>
            (obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd; simp [Constraint.eval, ii0DPSem])
      constructor
      · rintro ⟨⟨σ₁, hσ₁⟩, hunsat₂⟩
        let σ : ℕ → Bool :=
          fun u => if u = 0 then true else if u = 1 then true else σ₁ ((u - 2) / 4)
        have hσkb : kb.eval dpSem σ = true := by
          rw [CSP.eval, List.all_append, Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
            have hce := (List.all_eq_true.mp hσ₁) c hc
            rw [← evalClause3_eq_clause_eval (hno1' c hc) (hlen1' c hc) σ₁] at hce
            rcases hsem with rfl | rfl <;>
              simpa [Constraint.eval, in2DPSem, ii0DPSem, σ, show ∀ v, 4*v+2 ≠ 0 by omega,
                show ∀ v, 4*v+2 ≠ 1 by omega, show ∀ v, (4*v+2-2)/4 = v by omega] using hce
          · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
            rcases hsem with rfl | rfl <;> simp [Constraint.eval, in2DPSem, inSem, ii0DPSem, σ]
        refine ⟨hWF, {0}, by simp, ⟨σ, hσkb, by simp [σ]⟩, fun τ hτkb hτE m hm => ?_⟩
        simp only [List.mem_singleton] at hm; subst hm
        have hτ0 : τ 0 = true := hτE 0 (Finset.mem_singleton_self 0)
        by_contra hτ1
        have hτ1f : τ 1 = false := Bool.eq_false_iff.mpr hτ1
        apply hunsat₂
        refine ⟨fun v => τ (4 * v + 3), ?_⟩
        rw [CNF.eval, List.all_eq_true]
        intro c hc
        have hce := (List.all_eq_true.mp hτkb) _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, hc,
          rfl⟩))
        rcases hsem with rfl | rfl
        · simp only [Constraint.eval, List.map_cons, List.map_nil, in2DPSem, inSem, hτ0, hτ1f,
            Bool.not_false, Bool.and_self, Bool.not_true, Bool.true_or, Bool.and_true] at hce
          rwa [← evalClause3_eq_clause_eval (hno2' c hc) (hlen2' c hc) (fun v => τ (4 * v + 3))]
        · simp only [Constraint.eval, List.map_cons, List.map_nil, ii0DPSem, hτ0, hτ1f,
            Bool.not_true, Bool.false_or] at hce
          rwa [← evalClause3_eq_clause_eval (hno2' c hc) (hlen2' c hc) (fun v => τ (4 * v + 3))]
      · rintro ⟨_, E, hsubE, ⟨σ, hσkb, hσE⟩, hentE⟩
        have h0in : 0 ∈ E := by
          by_contra h0
          have hE0 : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
            have := hsubE hu
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_singleton] at this
            exact h0 (this ▸ hu)
          obtain ⟨τ, hτkb, hτ1⟩ := hE0_not σ hσkb
          have := hentE τ hτkb (by simp [hE0]) 1 (List.mem_singleton_self 1)
          rw [hτ1] at this; exact absurd this (by decide)
        have hσ0 : σ 0 = true := hσE 0 h0in
        refine ⟨⟨fun v => σ (4 * v + 2), ?_⟩, fun ⟨τ₂, hτ₂⟩ => ?_⟩
        · rw [CNF.eval, List.all_eq_true]
          intro c hc
          have hce := (List.all_eq_true.mp hσkb) _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc,
            rfl⟩))
          rcases hsem with rfl | rfl
          · simp only [Constraint.eval, List.map_cons, List.map_nil, in2DPSem, hσ0, Bool.not_true,
              Bool.false_or, Bool.true_or, Bool.and_true] at hce
            rwa [← evalClause3_eq_clause_eval (hno1' c hc) (hlen1' c hc) (fun v => σ (4 * v + 2))]
          · simp only [Constraint.eval, List.map_cons, List.map_nil, ii0DPSem, hσ0, Bool.not_true,
              Bool.false_or] at hce
            rwa [← evalClause3_eq_clause_eval (hno1' c hc) (hlen1' c hc) (fun v => σ (4 * v + 2))]
        · let ρ : ℕ → Bool := fun u =>
            if u = 0 then true else if u = 1 then false
            else if u % 4 = 2 then σ u else τ₂ ((u - 3) / 4)
          have hρkb : kb.eval dpSem ρ = true := by
            rw [CSP.eval, List.all_append, Bool.and_eq_true]
            refine ⟨List.all_eq_true.mpr fun d hd => ?_, List.all_eq_true.mpr fun d hd => ?_⟩
            · have hce := (List.all_eq_true.mp hσkb) d (List.mem_append_left _ hd)
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
              rcases hsem with rfl | rfl <;>
                simpa [Constraint.eval, in2DPSem, ii0DPSem, ρ, hσ0, show ∀ v, 4*v+2 ≠ 0 by omega,
                  show ∀ v, 4*v+2 ≠ 1 by omega, show ∀ v, (4*v+2) % 4 = 2 by omega] using hce
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
              have hce := (List.all_eq_true.mp hτ₂) c hc
              rw [← evalClause3_eq_clause_eval (hno2' c hc) (hlen2' c hc) τ₂] at hce
              rcases hsem with rfl | rfl <;>
                simpa [Constraint.eval, in2DPSem, inSem, ii0DPSem, ρ, show ∀ v, 4*v+3 ≠ 0 by omega,
                  show ∀ v, 4*v+3 ≠ 1 by omega, show ∀ v, (4*v+3) % 4 ≠ 2 by omega,
                  show ∀ v, (4*v+3-3)/4 = v by omega] using hce
          have hρE : ∀ u ∈ E, ρ u = true := fun u hu => by
            have := hsubE hu
            simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_singleton] at this
            subst this; simp [ρ]
          have := hentE ρ hρkb hρE 1 (List.mem_singleton_self 1)
          simp [ρ] at this
  rcases hco with hco | hco
  · obtain ⟨g, hg_poly, hg_iff, hg_H⟩ := lemma_ABD_baseInd encDP encRel
      in2DPArity in2DPSem arity sem (langOf_in2DP_subset.trans hco) htwo
    exact paraHard_of_polyTime_const_param SATUNSAT_dpComplete.2
      (hg_poly.comp hred_poly)
      (fun p => (hred_correct in2DPSem (Or.inl rfl) p).trans (hg_iff _))
      (c := 1) (fun p => (hg_H _).trans (hred_H p))
  · obtain ⟨g, hg_poly, hg_iff, hg_H⟩ := lemma_ABD_baseInd encDP encRel
      ii0DPArity ii0DPSem arity sem (langOf_ii0DP_subset.trans hco) htwo
    exact paraHard_of_polyTime_const_param SATUNSAT_dpComplete.2
      (hg_poly.comp hred_poly)
      (fun p => (hred_correct ii0DPSem (Or.inr rfl) p).trans (hg_iff _))
      (c := 1) (fun p => (hg_H _).trans (hred_H p))

end Papers.arxiv_2607_21183
