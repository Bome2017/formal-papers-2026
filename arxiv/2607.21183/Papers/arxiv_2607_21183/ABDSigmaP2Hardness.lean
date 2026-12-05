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

public import Papers.arxiv_2607_21183.ABDConcreteHardness
public import CslibFrontier.Computability.Complexity.Classes.PH.Reduction
import CslibFrontier.Computability.Complexity.Classes.PH.Projection
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.CookLevin.Correctness
import CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import Mathlib.Data.List.GetD

/-!
# Σ^P_2-Hardness of `ABD(Γ)` for `IN₂ ⊆ ⟨Γ⟩ ∨ II₀ ⊆ ⟨Γ⟩`

This module proves `ABD_sigmaP2Hard_of_IN2_or_II0` directly under standard Lean axioms via the
Cook–Levin tableau construction on the negated `Σ^P_2` verifier followed by `CNF.to3CNF` and a
unified gadget encoding for `IN₂` and `II₀`.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Concrete alphabet for `Σ^P_2`-hardness of both `ABD(IN₂)` and `ABD(II₀)`. -/
private inductive SigRel
  | eqHM
  | naeU
  | dU
  | guard (s : Bool × Bool × Bool)
  deriving DecidableEq, Repr

private instance : Fintype SigRel :=
  Fintype.ofList ([SigRel.eqHM, .naeU, .dU] ++
    ([false, true].flatMap fun b1 => [false, true].flatMap fun b2 =>
      [false, true].map fun b3 => SigRel.guard (b1, b2, b3))) (fun r => by
    cases r with
    | eqHM | naeU | dU => simp
    | guard s => rcases s with ⟨b1, b2, b3⟩; cases b1 <;> cases b2 <;> cases b3 <;> simp)

private def encSigRel : SigRel ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun r => match r with
      | .eqHM => Sum.inl (false, false)
      | .naeU => Sum.inl (false, true)
      | .dU => Sum.inl (true, false)
      | .guard s => Sum.inr s,
     fun r₁ r₂ h => by cases r₁ <;> cases r₂ <;> simp_all⟩
    (encSum (encPair encBool encBool) encBool3)

private def sigArity : SigRel → ℕ
  | .eqHM => 2
  | .naeU => 3
  | .dU => 4
  | .guard _ => 5

private def in2SigSem : SigRel → List Bool → Bool
  | .eqHM, [h, mh] => h == mh
  | .naeU, [u, ubar, h] => !(u && ubar && h) && (u || ubar || h)
  | .dU, [u, ubar, h, mi] => (h == mi) || (h && !u && !ubar) || (!h && u && ubar)
  | .guard s, [x1, x2, x3, h, mout] => inSem s [x1, x2, x3, h, mout]
  | _, _ => false

private def ii0SigSem : SigRel → List Bool → Bool
  | .eqHM, [h, mh] => !h || mh
  | .naeU, [u, ubar, _] => !u || !ubar
  | .dU, [u, ubar, _, mi] => (!u || mi) && (!ubar || mi)
  | .guard s, [x1, x2, x3, h, mout] => !h || mout || evalClause3 s x1 x2 x3
  | _, _ => false

private theorem langOf_in2Sig_subset : langOf sigArity in2SigSem ⊆ coClone_IN2 := by
  rintro _ ⟨r, rfl⟩
  refine mem_coClone_IN2_of_comp fun a ha => ?_
  cases r with
  | eqHM =>
    dsimp only [sigArity] at a ha ⊢
    change in2SigSem .eqHM (List.ofFn fun i : Fin 2 => !a i) = true
    change in2SigSem .eqHM (List.ofFn (a : Fin 2 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, in2SigSem] at ha ⊢
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl] at ha ⊢
    cases h0 : a 0 <;> cases h1 : a 1 <;> simp_all
  | naeU =>
    dsimp only [sigArity] at a ha ⊢
    change in2SigSem .naeU (List.ofFn fun i : Fin 3 => !a i) = true
    change in2SigSem .naeU (List.ofFn (a : Fin 3 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, in2SigSem] at ha ⊢
    rw [show (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) from rfl,
      show Fin.succ (0 : Fin 2) = (1 : Fin 3) from rfl] at ha ⊢
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> simp_all
  | dU =>
    dsimp only [sigArity] at a ha ⊢
    change in2SigSem .dU (List.ofFn fun i : Fin 4 => !a i) = true
    change in2SigSem .dU (List.ofFn (a : Fin 4 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, in2SigSem] at ha ⊢
    rw [show (Fin.succ (0 : Fin 1)).succ.succ = (3 : Fin 4) from rfl,
      show (Fin.succ (0 : Fin 2)).succ = (2 : Fin 4) from rfl,
      show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl] at ha ⊢
    cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;> simp_all
  | guard s =>
    dsimp only [sigArity] at a ha ⊢
    change in2SigSem (.guard s) (List.ofFn fun i : Fin 5 => !a i) = true
    change in2SigSem (.guard s) (List.ofFn (a : Fin 5 → Bool)) = true at ha
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, in2SigSem, inSem_five,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.not_eq_false', Bool.not_not] at ha ⊢
    exact ⟨ha.2, ha.1⟩

private theorem langOf_ii0Sig_subset : langOf sigArity ii0SigSem ⊆ coClone_II0 := by
  rintro _ ⟨r, rfl⟩
  refine mem_coClone_II0_of_zero_valid ?_
  cases r <;> simp [CSP.booleanRelation, sigArity, ii0SigSem] <;> tauto

/-- **Σ^P_2-hardness of `ABD(Γ)`** for `IN₂ ⊆ ⟨Γ⟩ ∨ II₀ ⊆ ⟨Γ⟩` (Mahmood, Meier & Schmidt 2021). -/
theorem ABD_sigmaP2Hard_of_IN2_or_II0 {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hco : coClone_IN2 ⊆ clos (langOf arity sem) ∨ coClone_II0 ⊆ clos (langOf arity sem)) :
    SigmaPHard 2 (encAbductionInstance encRel) (ABD arity sem) := by
  classical
  have htwo := exists_two_tuples_of_coClone (Or.inr (Or.inr hco))
  -- Reduce ANY `A ∈ SigmaP 2 enc` directly via `CookLevin.tableau` on the negated verifier +
  -- `toThreeSAT`!
  intro α enc A hA
  obtain ⟨p, V, hV, hAV⟩ := exists_replicate_of_mem_SigmaP hA
  let p' := p + 1
  let trim (x : α × List Bool) :=
    trimUniformBlocks (List.replicate 2 p) (enc x.1).length (2 * p'.eval (enc x.1).length) x.2
  have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encPair enc encBits) encUnary := (encoding_length enc).comp (fst _ _)
  let W (x : α × List Bool) : Bool := !(V (x.1, trim x))
  have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
    bool_not.comp (hV.comp ((fst _ _).prod (computableInPolyTime_trimUniformBlocks _ hn
      (unary_mul.comp ((const 2).prod ((unary_eval p').comp hn))) (snd _ _))))
  obtain ⟨c, d, k, State, hfin, tm, htm⟩ :=
    Turing.MultiTapeTM.Internal.NormalForm.polyTime hW
  have _ : Fintype State := Fintype.ofFinite State
  let halfW (a : α) : ℕ := 2 * p'.eval (enc a).length
  let fullW (a : α) : ℕ := 2 * halfW a
  let time (a : α) : ℕ := c * (2 * (enc a).length + fullW a + 2) ^ d
  let tab (a : α) := CookLevin.tableau tm (frame (enc a)) (fullW a) (time a)
  let rawCNF (a : α) : CNF ℕ := (tab a).relabel TQBF.tabVar
  let threeCNF (a : α) : CNF ℕ := toThreeSAT (rawCNF a)
  let uVars (a : α) : List ℕ :=
    (List.range (halfW a)).map fun j => 2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
      State) j)
  -- Check: `a ∈ A ↔ ∃ w₁ (length halfW a), ¬∃ σ, (∀ j < halfW a, σ (uVars a)[j] = w₁[j]) ∧
  -- (threeCNF a).eval σ = true`.
  have htab_iff : ∀ (a : α),
      a ∈ A ↔
      ∃ w₁ : List Bool, w₁.length = halfW a ∧
        ¬∃ σ : ℕ → Bool,
          (∀ (j : ℕ) (hj : j < halfW a),
            σ (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
              State) j)) = w₁.getD j false) ∧
          (threeCNF a).eval σ = true := by
    intro a
    have hVtrim : a ∈ A ↔ Alternation true (List.replicate 2 (halfW a))
        (fun w => V (a, trim (a, w)) = true) := by
      rw [hAV a]
      simpa only [List.length_replicate, List.map_replicate, trim, halfW] using
        (alternation_trimUniformBlocks (q := true) (ps := List.replicate 2 p) (n := (enc a).length)
          (M := halfW a) (P := fun w => V (a, w) = true) fun p₀ hp₀ => by
            obtain rfl := List.eq_of_mem_replicate hp₀
            simp only [halfW, p', Polynomial.eval_add, Polynomial.eval_one]; omega).symm
    rw [hVtrim]
    simp only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
      alternation_false_cons, alternation_nil, List.append_nil]
    refine exists_congr fun w₁ => and_congr_right fun hw₁ => ?_
    constructor
    · rintro hall ⟨σ, hσu, hσF⟩
      -- Extract `σ_raw` on `CookLevin.Var k State` satisfying `tab a` and matching `w₁` on first
      -- `halfW a` cert bits!
      have hraw : (rawCNF a).eval (fun v => σ (2 * v)) = true :=
        CNF.eval_comp_inl_of_eval_to3CNF (by
          simpa [threeCNF, toThreeSAT, CNF.eval_relabel] using hσF)
      have htab_sat : (tab a).eval (fun v => σ (2 * TQBF.tabVar v)) = true := by
        simpa [rawCNF, CNF.eval_relabel, Function.comp_def] using hraw
      let w₂ : List Bool := (List.range (halfW a)).map fun j =>
        σ (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) (halfW a + j)))
      have hw₂ : w₂.length = halfW a := by simp [w₂]
      have hcw : CookLevin.certWord (k := k) (State := State)
          (fun v => σ (2 * TQBF.tabVar v)) (fullW a) = w₁ ++ w₂ := by
        refine List.ext_getElem (by simp [hw₁, hw₂, fullW, two_mul]) fun j hj _ => ?_
        simp only [CookLevin.certWord, List.getElem_map, List.getElem_range]
        by_cases hlt : j < halfW a
        · rw [List.getElem_append_left (by omega), ← List.getD_eq_getElem w₁ _ (by omega),
            hσu j hlt]
        · rw [List.getElem_append_right (by omega)]
          simp only [w₂, List.getElem_map, List.getElem_range]
          rw [hw₁, show halfW a + (j - halfW a) = j by omega]
      have hlen_z : (w₁ ++ w₂).length = fullW a := by simp [hw₁, hw₂, fullW, two_mul]
      have hrun_tm := (htm (a, w₁ ++ w₂)).runFrom_initCfg
      have hlen_enc : (encPair enc encBits (a, w₁ ++ w₂)).length =
          2 * (enc a).length + fullW a + 1 := by
        simp only [length_encPair, encBits_apply, hlen_z]; omega
      rw [hlen_enc, encPair_apply, encBits_apply] at hrun_tm
      have hrun := (CookLevin.exists_eval_tableau_iff (tm := tm) (u := frame (enc a))
        (T := time a) (z := w₁ ++ w₂)).mp ⟨fun v => σ (2 * TQBF.tabVar v), by
          rw [hlen_z]; exact hcw, by rw [hlen_z]; exact htab_sat⟩
      have hWtrue : W (a, w₁ ++ w₂) = true := by
        have h1 := hrun.2
        rw [show time a = c * (2 * (enc a).length + fullW a + 1 + 1) ^ d from rfl, hrun_tm.2] at h1
        simpa [encBool_apply] using h1
      have hVtrue := hall w₂ hw₂
      simp [W, hVtrue] at hWtrue
    · intro hno w₂ hw₂
      by_contra hVfalse
      have hWtrue : W (a, w₁ ++ w₂) = true := by
        simp only [W, Bool.not_eq_true', Bool.eq_false_iff]; exact hVfalse
      have hlen_w : (w₁ ++ w₂).length = fullW a := by simp [hw₁, hw₂, fullW, two_mul]
      have hrun_tm := (htm (a, w₁ ++ w₂)).runFrom_initCfg
      have hlen_enc : (encPair enc encBits (a, w₁ ++ w₂)).length =
          2 * (enc a).length + fullW a + 1 := by
        simp only [length_encPair, encBits_apply, hlen_w]; omega
      rw [hlen_enc, encPair_apply, encBits_apply] at hrun_tm
      obtain ⟨σ₀, hcw, hsat0⟩ := (CookLevin.exists_eval_tableau_iff (tm := tm) (u := frame (enc a))
        (T := time a) (z := w₁ ++ w₂)).mpr ⟨by
          rw [show time a =
            c * (2 * (enc a).length + fullW a + 1 + 1) ^ d from rfl]; exact hrun_tm.1,
          by rw [show time a = c * (2 * (enc a).length + fullW a + 1 + 1) ^ d from rfl,
            hrun_tm.2, hWtrue]; rfl⟩
      rw [hlen_w] at hcw hsat0
      -- Lift `σ₀` through `TQBF.tabVar` and `CNF.to3CNFAssignment` to `threeCNF a`!
      let σ₁ : ℕ → Bool := fun v =>
        if h : ∃ u : CookLevin.Var k State, TQBF.tabVar u = v then σ₀ h.choose else false
      have hσ₁_tab : ∀ u, σ₁ (TQBF.tabVar u) = σ₀ u := fun u => by
        have hex : ∃ u' : CookLevin.Var k State, TQBF.tabVar u' = TQBF.tabVar u := ⟨u, rfl⟩
        simp only [σ₁, hex, ↓reduceDIte]
        rw [TQBF.tabVar_injective hex.choose_spec]
      have hraw1 : (rawCNF a).eval σ₁ = true := by
        rw [show rawCNF a = (tab a).relabel TQBF.tabVar from rfl, CNF.eval_relabel]
        simpa [Function.comp_def, hσ₁_tab] using hsat0
      let σ₂ : ℕ → Bool := fun v =>
        if h : ∃ x : ℕ ⊕ (ℕ × ℕ), splitVarToNat x = v then
          CNF.to3CNFAssignment (rawCNF a) σ₁ h.choose
        else false
      have hσ₂_split : ∀ x, σ₂ (splitVarToNat x) = CNF.to3CNFAssignment (rawCNF a) σ₁ x :=
        fun x => by
        have hex : ∃ x', splitVarToNat x' = splitVarToNat x := ⟨x, rfl⟩
        simp only [σ₂, hex, ↓reduceDIte]
        rw [splitVarToNat_injective hex.choose_spec]
      apply hno
      refine ⟨σ₂, fun j hj => ?_, ?_⟩
      · have h2 : 2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j) =
            splitVarToNat (Sum.inl (TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
              State) j))) := rfl
        rw [h2, hσ₂_split, CNF.to3CNFAssignment, Sum.elim_inl, hσ₁_tab]
        have := congrArg (fun l => l[j]?) hcw
        simp only [CookLevin.certWord, List.getElem?_map, List.getElem?_range,
          show j < fullW a by unfold fullW; omega,
          List.getElem?_append_left (by omega : j < w₁.length),
          List.getElem?_eq_getElem (by omega : j < w₁.length),
          Option.map_some, Option.some.injEq] at this
        rw [List.getD_eq_getElem w₁ _ (by omega)]
        exact this
      · rw [show threeCNF a = (rawCNF a).to3CNF.relabel splitVarToNat from rfl, CNF.eval_relabel]
        simpa [Function.comp_def, hσ₂_split] using CNF.eval_to3CNF_to3CNFAssignment hraw1
  -- Build the unified reduction `sigRed` to `ABD sigArity (in2SigSem | ii0SigSem)`.
  let sigRed (a : α) : AbductionInstance SigRel :=
    let F := threeCNF a
    let U := uVars a
    if F.any List.isEmpty then abdYesInstance SigRel
    else if F.isEmpty then abdNoInstance SigRel
    else
      let kb :=
        [⟨SigRel.eqHM, [0, 1]⟩] ++
        (U.flatMap fun v =>
          [⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩,
           ⟨SigRel.dU, [4 * v + 4, 4 * v + 5, 0, 4 * v + 6]⟩]) ++
        (F.map fun cl =>
          let vs := clause3Vars cl
          ⟨SigRel.guard (clause3Signs cl),
            [4 * vs.1 + 4, 4 * vs.2.1 + 4, 4 * vs.2.2 + 4, 0, 2]⟩)
      ⟨kb, 0 :: U.flatMap (fun v => [4 * v + 4, 4 * v + 5]),
        [1, 2] ++ U.map (fun v => 4 * v + 6)⟩
  have hsig_poly : ComputableInPolyTime sigRed enc (encAbductionInstance encSigRel) := by
    have hhw : ComputableInPolyTime halfW enc encUnary :=
      unary_mul.comp ((const 2).prod ((unary_eval p').comp (encoding_length enc)))
    have hfw : ComputableInPolyTime fullW enc encUnary :=
      unary_mul.comp ((const 2).prod hhw)
    have htab : ComputableInPolyTime tab enc (encCNFOver CookLevin.encVar) := by
      have hframe : ComputableInPolyTime (fun a => frame (enc a)) enc encBits :=
        ComputableInPolyTime.frame.comp (ComputableInPolyTime.of_eq fun _ => rfl)
      have hbase : ComputableInPolyTime (fun a => 2 * (enc a).length + fullW a + 2) enc encUnary :=
        unary_add.comp ((unary_add.comp
          ((unary_mul.comp ((const 2).prod (encoding_length enc))).prod hfw)).prod (const 2))
      have hpow : ∀ n : ℕ, ComputableInPolyTime (fun a => (2 * (enc a).length + fullW a + 2) ^ n)
          enc encUnary := by
        intro n; induction n with
        | zero => simpa using const (encIn := enc) (encOut := encUnary) 1
        | succ n ih =>
          simpa only [Function.comp_def, pow_succ] using unary_mul.comp (ih.prod hbase)
      have htime : ComputableInPolyTime time enc encUnary :=
        unary_mul.comp ((const c).prod (hpow d))
      simpa only [Function.comp_def, tab] using
        (CookLevin.computableInPolyTime_tableau tm).comp (hframe.prod (hfw.prod htime))
    have hraw : ComputableInPolyTime rawCNF enc encCNF :=
      (CNF.computableInPolyTime_relabel (TQBF.computableInPolyTime_tabVar (k := k) (State :=
        State))).comp htab
    have hF : ComputableInPolyTime threeCNF enc encCNF :=
      computableInPolyTime_toThreeSAT.comp hraw
    have hU : ComputableInPolyTime uVars enc (encList encNat) := by
      have hc := CookLevin.computableInPolyTime_cert (k := k) (State := State)
      have htv := TQBF.computableInPolyTime_tabVar (k := k) (State := State)
      unfold uVars
      exact mapWithInput (unary_range' hhw)
        (binary_mul' (const 2) (htv.comp (hc.comp (snd _ _))))
    let eLit := encPair encNat encBool
    let eCl := encClause encNat
    let eC := encConstraint encSigRel encNat
    have hany : ComputableInPolyTime (fun a => (threeCNF a).any List.isEmpty) enc encBool :=
      anyWithInput hF ((listIsEmpty' eLit).comp (snd enc eCl))
    have hemp : ComputableInPolyTime (fun a => (threeCNF a).isEmpty) enc encBool :=
      (listIsEmpty' eCl).comp hF
    have hkbU : ComputableInPolyTime
        (fun a => (uVars a).flatMap fun v =>
          [(⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩ : Constraint SigRel ℕ),
           ⟨SigRel.dU, [4 * v + 4, 4 * v + 5, 0, 4 * v + 6]⟩])
        enc (encCSP encSigRel encNat) := by
      refine flatMapWithInput hU ?_
      have hv := snd enc encNat
      have hv4 := binary_add' (binary_mul' (const 4) hv) (const 4)
      have hv5 := binary_add' (binary_mul' (const 4) hv) (const 5)
      have hv6 := binary_add' (binary_mul' (const 4) hv) (const 6)
      have hc1 : ComputableInPolyTime
          (fun p : α × ℕ => (⟨SigRel.naeU, [4 * p.2 + 4, 4 * p.2 + 5, 0]⟩ : Constraint SigRel ℕ))
          (encPair enc encNat) eC :=
        encConstraint_mk_polyTime (const SigRel.naeU)
          (cons' hv4 (cons' hv5 (cons' (const 0) (const []))))
      have hc2 : ComputableInPolyTime
          (fun p : α × ℕ => (⟨SigRel.dU, [4 * p.2 + 4, 4 * p.2 + 5, 0, 4 * p.2 +
            6]⟩ : Constraint SigRel ℕ))
          (encPair enc encNat) eC :=
        encConstraint_mk_polyTime (const SigRel.dU)
          (cons' hv4 (cons' hv5 (cons' (const 0) (cons' hv6 (const [])))))
      exact cons' hc1 (cons' hc2 (const []))
    have hkbF : ComputableInPolyTime
        (fun a => (threeCNF a).map fun cl =>
          let vs := clause3Vars cl
          (⟨SigRel.guard (clause3Signs cl),
            [4 * vs.1 + 4, 4 * vs.2.1 + 4, 4 * vs.2.2 + 4, 0, 2]⟩ : Constraint SigRel ℕ))
        enc (encCSP encSigRel encNat) := by
      let eP := encPair enc eCl
      refine mapWithInput hF ?_
      have hc := snd enc eCl
      have hlen := (length_list eLit).comp hc
      have hb0 : ComputableInPolyTime (fun q : α × Clause ℕ => (q.2.getD 0 (0, false)).2)
          eP encBool := (snd encNat encBool).comp (listGetDWithInput hc (const 0) (0, false))
      have hb1 : ComputableInPolyTime (fun q : α × Clause ℕ => (q.2.getD 1 (0, false)).2)
          eP encBool := (snd encNat encBool).comp (listGetDWithInput hc (const 1) (0, false))
      have hb2 : ComputableInPolyTime (fun q : α × Clause ℕ => (q.2.getD 2 (0, false)).2)
          eP encBool := (snd encNat encBool).comp (listGetDWithInput hc (const 2) (0, false))
      have hs : ComputableInPolyTime (fun q : α × Clause ℕ => clause3Signs q.2) eP encBool3 := by
        have h3 := (decide_eq' hlen (const 3)).ite (hb0.prod (hb1.prod hb2))
          ((decide_eq' hlen (const 2)).ite (hb0.prod (hb1.prod hb0))
            ((decide_eq' hlen (const 1)).ite (hb0.prod (hb0.prod hb0))
              (const (false, false, false))))
        convert h3 using 1
        · funext q; rcases q with ⟨_, cl⟩
          rcases cl with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, tl⟩⟩⟩⟩ <;>
            simp only [clause3Signs_eq, Function.comp_def, List.length_cons, List.length_nil,
              List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] <;>
            split_ifs <;> first | rfl | omega
        · rfl
      have hr_guard : ComputableInPolyTime (fun q : α × Clause ℕ => SigRel.guard (clause3Signs q.2))
          eP encSigRel := by
        simpa only [Function.comp_def] using
          (of_finite (encIn := encBool3) (encOut := encSigRel) SigRel.guard).comp hs
      have hv0 : ComputableInPolyTime (fun q : α × Clause ℕ => (q.2.getD 0 (0, false)).1)
          eP encNat := (fst encNat encBool).comp (listGetDWithInput hc (const 0) (0, false))
      have hv1 : ComputableInPolyTime (fun q : α × Clause ℕ => (q.2.getD 1 (0, false)).1)
          eP encNat := (fst encNat encBool).comp (listGetDWithInput hc (const 1) (0, false))
      have hv2 : ComputableInPolyTime (fun q : α × Clause ℕ => (q.2.getD 2 (0, false)).1)
          eP encNat := (fst encNat encBool).comp (listGetDWithInput hc (const 2) (0, false))
      have hmk (x y z : α × Clause ℕ → ℕ)
          (hx : ComputableInPolyTime x eP encNat) (hy : ComputableInPolyTime y eP encNat)
          (hz : ComputableInPolyTime z eP encNat) :
          ComputableInPolyTime (fun q => [4 * x q + 4, 4 * y q + 4, 4 * z q + 4, 0, 2])
            eP (encList encNat) :=
        cons' (binary_add' (binary_mul' (const 4) hx) (const 4))
          (cons' (binary_add' (binary_mul' (const 4) hy) (const 4))
            (cons' (binary_add' (binary_mul' (const 4) hz) (const 4))
              (cons' (const 0) (cons' (const 2) (const [])))))
      have hsc : ComputableInPolyTime
          (fun q : α × Clause ℕ =>
            let vs := clause3Vars q.2
            [4 * vs.1 + 4, 4 * vs.2.1 + 4, 4 * vs.2.2 + 4, 0, 2]) eP (encList encNat) := by
        have h3 := (decide_eq' hlen (const 3)).ite (hmk _ _ _ hv0 hv1 hv2)
          ((decide_eq' hlen (const 2)).ite (hmk _ _ _ hv0 hv1 hv0)
            ((decide_eq' hlen (const 1)).ite (hmk _ _ _ hv0 hv0 hv0)
              (const [4, 4, 4, 0, 2])))
        convert h3 using 1
        funext q; rcases q with ⟨_, cl⟩
        rcases cl with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, tl⟩⟩⟩⟩ <;>
          simp only [clause3Vars_eq, Function.comp_def, List.length_cons, List.length_nil,
            List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] <;>
          split_ifs <;> first | rfl | omega
      exact encConstraint_mk_polyTime hr_guard hsc
    have hkb : ComputableInPolyTime
        (fun a => ([(⟨SigRel.eqHM, [0, 1]⟩ : Constraint SigRel ℕ)] ++
          (uVars a).flatMap fun v =>
            [⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩,
             ⟨SigRel.dU, [4 * v + 4, 4 * v + 5, 0, 4 * v + 6]⟩]) ++
          (threeCNF a).map fun cl =>
            let vs := clause3Vars cl
            ⟨SigRel.guard (clause3Signs cl),
              [4 * vs.1 + 4, 4 * vs.2.1 + 4, 4 * vs.2.2 + 4, 0, 2]⟩)
        enc (encCSP encSigRel encNat) := by
      have h0 : ComputableInPolyTime
          (fun _ : α => ([(⟨SigRel.eqHM, [0, 1]⟩ : Constraint SigRel ℕ)] : CSP SigRel ℕ))
          enc (encCSP encSigRel encNat) := const _
      simpa only [Function.comp_def] using
        (listAppend (enc := eC)).comp (((listAppend (enc := eC)).comp (h0.prod hkbU)).prod hkbF)
    have hH : ComputableInPolyTime
        (fun a => 0 :: (uVars a).flatMap fun v => [4 * v + 4, 4 * v + 5]) enc (encList encNat) :=
      cons' (const 0) (flatMapWithInput hU
        (cons' (binary_add' (binary_mul' (const 4) (snd _ _)) (const 4))
          (cons' (binary_add' (binary_mul' (const 4) (snd _ _)) (const 5)) (const []))))
    have hM : ComputableInPolyTime
        (fun a => [1, 2] ++ (uVars a).map fun v => 4 * v + 6) enc (encList encNat) := by
      simpa only [Function.comp_def] using
        (listAppend (enc := encNat)).comp
          ((const [1, 2]).prod (mapWithInput hU
            (binary_add' (binary_mul' (const 4) (snd _ _)) (const 6))))
    unfold sigRed
    exact hany.ite (const (abdYesInstance SigRel))
      (hemp.ite (const (abdNoInstance SigRel))
        (encAbductionInstance_mk_polyTime encSigRel hkb hH hM))
  have hsig_correct : ∀ (sigSem : SigRel → List Bool → Bool),
      (sigSem = in2SigSem ∨ sigSem = ii0SigSem) →
      ∀ a : α, a ∈ A ↔ sigRed a ∈ ABD sigArity sigSem := by
    intro sigSem hsem a
    rw [htab_iff a]
    set F := threeCNF a
    set U := uVars a
    have hF_eq : threeCNF a = F := rfl
    have hU_eq : uVars a = U := rfl
    have hF3 : ∀ cl ∈ F, cl.length ≤ 3 := fun cl hcl => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hcl
      simpa using CNF.length_le_three_of_mem_to3CNF hd
    have hU_nodup : U.Nodup := by
      unfold U uVars
      refine List.nodup_range.map fun j₁ j₂ h => ?_
      have h1 : TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j₁) =
          TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j₂) := by omega
      have h2 := TQBF.tabVar_injective h1
      simpa using h2
    by_cases hany : F.any List.isEmpty
    · simp only [sigRed, hF_eq, hany, ↓reduceIte]
      refine ⟨fun _ => abdYesInstance_mem_ABD _ _, fun _ => ?_⟩
      refine ⟨List.replicate (halfW a) false, by simp, fun ⟨σ, _, hσF⟩ => ?_⟩
      obtain ⟨cl, hcl, hemp⟩ := List.any_eq_true.mp hany
      have := (List.all_eq_true.mp hσF) cl hcl
      simp [List.isEmpty_iff.mp hemp, Clause.eval] at this
    · by_cases hemp : F.isEmpty
      · simp only [sigRed, hF_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte]
        have hnil : F = [] := List.isEmpty_iff.mp hemp
        refine ⟨fun ⟨w₁, hw₁, hno⟩ => (hno ⟨fun u =>
            if h : ∃ j, j < halfW a ∧
                2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j) = u
            then w₁.getD h.choose false else false,
            fun j hj => ?_, by simp [hnil]⟩).elim,
          fun h => (abdNoInstance_not_mem_ABD _ _ h).elim⟩
        dsimp only
        split_ifs with h
        · have hch : h.choose = j := by
            have h1 : TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) h.choose) =
                TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j) := by
              have := h.choose_spec.2; omega
            have h2 := TQBF.tabVar_injective h1
            simpa using h2
          rw [hch]
        · exact (h ⟨j, hj, rfl⟩).elim
      · let kbI : CSP SigRel ℕ :=
          [⟨SigRel.eqHM, [0, 1]⟩] ++
          (U.flatMap fun v =>
            [⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩,
             ⟨SigRel.dU, [4 * v + 4, 4 * v + 5, 0, 4 * v + 6]⟩]) ++
          (F.map fun cl =>
            let vs := clause3Vars cl
            ⟨SigRel.guard (clause3Signs cl),
              [4 * vs.1 + 4, 4 * vs.2.1 + 4, 4 * vs.2.2 + 4, 0, 2]⟩)
        have hI_def : sigRed a =
            ⟨kbI, 0 :: U.flatMap (fun v => [4 * v + 4, 4 * v + 5]),
              [1, 2] ++ U.map (fun v => 4 * v + 6)⟩ := by
          simp only [sigRed, kbI, hF_eq, hU_eq, hany, hemp, Bool.false_eq_true, ↓reduceIte]
        rw [hI_def]
        have hFne : F ≠ [] := mt List.isEmpty_iff.mpr hemp
        have hFno : ∀ cl ∈ F, cl ≠ [] := fun cl hcl hnil =>
          hany (List.any_eq_true.mpr ⟨cl, hcl, by simp [hnil]⟩)
        have hWF : (⟨[⟨SigRel.eqHM, [0, 1]⟩] ++
            (U.flatMap fun v =>
              [⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩,
               ⟨SigRel.dU, [4 * v + 4, 4 * v + 5, 0, 4 * v + 6]⟩]) ++
            (F.map fun cl =>
              let vs := clause3Vars cl
              ⟨SigRel.guard (clause3Signs cl),
                [4 * vs.1 + 4, 4 * vs.2.1 + 4, 4 * vs.2.2 + 4, 0, 2]⟩),
            0 :: U.flatMap (fun v => [4 * v + 4, 4 * v + 5]),
            [1, 2] ++ U.map (fun v => 4 * v +
              6)⟩ : AbductionInstance SigRel).WellFormed sigArity := by
          obtain ⟨cl₀, hcl₀⟩ := List.exists_mem_of_ne_nil F hFne
          refine ⟨fun d hd => ?_, fun u hu => ?_, fun u hu => ?_⟩
          · rcases List.mem_append.mp hd with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · simp only [List.mem_singleton] at h1a; subst h1a; rfl
              · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h1b
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl <;> rfl
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
          · rcases List.mem_cons.mp hu with rfl | hu
            · exact List.mem_flatMap.mpr ⟨⟨SigRel.eqHM, [0, 1]⟩, by simp, by simp⟩
            · obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp hu
              refine List.mem_flatMap.mpr ⟨⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩,
                List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨v, hv, by simp⟩)), by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢; omega⟩
          · rcases List.mem_append.mp hu with h1 | h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl
              · exact List.mem_flatMap.mpr ⟨⟨SigRel.eqHM, [0, 1]⟩, by simp, by simp⟩
              · exact List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨cl₀, hcl₀,
                rfl⟩), by simp⟩
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
              exact List.mem_flatMap.mpr ⟨⟨SigRel.dU, [4 * v + 4, 4 * v + 5, 0, 4 * v + 6]⟩,
                List.mem_append_left _ (List.mem_append_right _
                  (List.mem_flatMap.mpr ⟨v, hv, by simp⟩)), by simp⟩
        constructor
        · rintro ⟨w₁, hw₁, hno⟩
          let E : Finset ℕ := insert 0 ((List.range (halfW a)).map fun j =>
            let v := 2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)
            if w₁.getD j false then 4 * v + 4 else 4 * v + 5).toFinset
          refine ⟨hWF, E, ?_, ?_, ?_⟩
          · intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu
            · simp
            · rw [List.mem_toFinset] at hu ⊢
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
              have hjlt := List.mem_range.mp hj
              refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩,
                ?_⟩)
              split_ifs <;> simp
          · -- Consistency: set `h = m_h = m_out = 1`, `m_v = 1`, `u = w₁[j]`, `ū = !w₁[j]`!
            let σ : ℕ → Bool := fun u =>
              if u = 0 ∨ u = 1 ∨ u = 2 ∨ u % 4 = 2 then true
              else decide (u ∈ E)
            refine ⟨σ, ?_, ?_⟩
            · rw [CSP.eval, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rcases hsem with rfl | rfl <;> simp [Constraint.eval, in2SigSem, ii0SigSem, σ]
              · rw [List.all_eq_true]; intro d hd
                obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp hd
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
                have hjlt := List.mem_range.mp hj
                let v₀ : ℕ := 2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)
                have hnotboth : ¬(4 * v₀ + 4 ∈ E ∧ 4 * v₀ + 5 ∈ E) := by
                  rintro ⟨h1, h2⟩
                  simp only [E, Finset.mem_insert, List.mem_toFinset, List.mem_map,
                    List.mem_range] at h1 h2
                  rcases h1 with h0 | ⟨j1, hj1, he1⟩; · omega
                  rcases h2 with h0 | ⟨j2, hj2, he2⟩; · omega
                  have hveq : ∀ {a : Bool} {b : ℕ},
                      (if a then 4 * b + 4 else 4 * b + 5) = 4 * v₀ + 4 → a = true ∧ b = v₀ := by
                    intro a b h; cases a <;> simp only [↓reduceIte, Bool.false_eq_true] at h
                    · omega
                    · exact ⟨rfl, by omega⟩
                  have hveq2 : ∀ {a : Bool} {b : ℕ},
                      (if a then 4 * b + 4 else 4 * b + 5) = 4 * v₀ + 5 → a = false ∧ b = v₀ := by
                    intro a b h; cases a <;> simp only [↓reduceIte, Bool.false_eq_true] at h
                    · exact ⟨rfl, by omega⟩
                    · omega
                  obtain ⟨ha1, hb1⟩ := hveq he1
                  obtain ⟨ha2, hb2⟩ := hveq2 he2
                  have hjeq1 : j1 = j := by
                    have htv := TQBF.tabVar_injective (by omega :
                      TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j1) =
                      TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j))
                    simpa using htv
                  have hjeq2 : j2 = j := by
                    have htv := TQBF.tabVar_injective (by omega :
                      TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j2) =
                      TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j))
                    simpa using htv
                  subst hjeq1 hjeq2; rw [ha1] at ha2; exact absurd ha2 (by decide)
                have hmem_one : 4 * v₀ + 4 ∈ E ∨ 4 * v₀ + 5 ∈ E := by
                  cases hw : w₁.getD j false
                  · right
                    refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                      (List.mem_map.mpr ⟨j, hj, ?_⟩))
                    dsimp only; rw [hw]; rfl
                  · left
                    refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                      (List.mem_map.mpr ⟨j, hj, ?_⟩))
                    dsimp only; rw [hw]; rfl
                have hm0 : (4 * v₀ + 4) % 4 ≠ 2 := by omega
                have hm1 : (4 * v₀ + 5) % 4 ≠ 2 := by omega
                have hn0 : 4 * v₀ + 4 ≠ 0 ∧ 4 * v₀ + 4 ≠ 1 ∧ 4 * v₀ + 4 ≠ 2 := by omega
                have hn1 : 4 * v₀ + 5 ≠ 0 ∧ 4 * v₀ + 5 ≠ 1 ∧ 4 * v₀ + 5 ≠ 2 := by omega
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl <;> (rcases hsem with rfl | rfl)
                · simp only [Constraint.eval, List.map_cons, List.map_nil, in2SigSem, σ]
                  change (!((if 4 * v₀ + 4 = 0 ∨ 4 * v₀ + 4 = 1 ∨ 4 * v₀ + 4 = 2 ∨
                      (4 * v₀ + 4) % 4 = 2 then true else decide (4 * v₀ + 4 ∈ E)) &&
                    (if 4 * v₀ + 5 = 0 ∨ 4 * v₀ + 5 = 1 ∨ 4 * v₀ + 5 = 2 ∨
                      (4 * v₀ + 5) % 4 = 2 then true else decide (4 * v₀ + 5 ∈ E)) && true) &&
                    ((if 4 * v₀ + 4 = 0 ∨ 4 * v₀ + 4 = 1 ∨ 4 * v₀ + 4 = 2 ∨
                      (4 * v₀ + 4) % 4 = 2 then true else decide (4 * v₀ + 4 ∈ E)) ||
                    (if 4 * v₀ + 5 = 0 ∨ 4 * v₀ + 5 = 1 ∨ 4 * v₀ + 5 = 2 ∨
                      (4 * v₀ + 5) % 4 = 2 then true else decide (4 * v₀ + 5 ∈ E)) || true)) = true
                  simp only [hn0, hn1, hm0, hm1, or_self, ↓reduceIte]
                  rcases hmem_one with h1 | h2
                  · have h2 : 4 * v₀ + 5 ∉ E := fun h2 => hnotboth ⟨h1, h2⟩; simp [h1, h2]
                  · have h1 : 4 * v₀ + 4 ∉ E := fun h1 => hnotboth ⟨h1, h2⟩; simp [h1, h2]
                · simp only [Constraint.eval, List.map_cons, List.map_nil, ii0SigSem, σ]
                  change (!(if 4 * v₀ + 4 = 0 ∨ 4 * v₀ + 4 = 1 ∨ 4 * v₀ + 4 = 2 ∨
                      (4 * v₀ + 4) % 4 = 2 then true else decide (4 * v₀ + 4 ∈ E)) ||
                    !(if 4 * v₀ + 5 = 0 ∨ 4 * v₀ + 5 = 1 ∨ 4 * v₀ + 5 = 2 ∨
                      (4 * v₀ + 5) % 4 = 2 then true else decide (4 * v₀ + 5 ∈ E))) = true
                  simp only [hn0, hn1, hm0, hm1, or_self, ↓reduceIte]
                  rcases hmem_one with h1 | h2
                  · have h2 : 4 * v₀ + 5 ∉ E := fun h2 => hnotboth ⟨h1, h2⟩; simp [h1, h2]
                  · have h1 : 4 * v₀ + 4 ∉ E := fun h1 => hnotboth ⟨h1, h2⟩; simp [h1, h2]
                · simp [Constraint.eval, in2SigSem, σ, show ∀ v, (4 * v + 6) % 4 = 2 by omega]
                · simp [Constraint.eval, ii0SigSem, σ, show ∀ v, (4 * v + 6) % 4 = 2 by omega]
              · rw [List.all_eq_true]; intro d hd
                obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hd
                rcases hsem with rfl | rfl <;> simp [Constraint.eval, in2SigSem, inSem_five,
                  ii0SigSem, σ]
            · intro u hu; simp only [σ, hu, decide_true]; split_ifs <;> rfl
          · -- Entailment of `[1, 2] ++ U.map (4*v + 6)`:
            intro τ hτkb hτE m hm
            have hτ0 : τ 0 = true := hτE 0 (Finset.mem_insert_self 0 _)
            rcases List.mem_append.mp hm with hm12 | hmU
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm12
              rcases hm12 with rfl | rfl
              · have heq := (List.all_eq_true.mp hτkb) ⟨SigRel.eqHM, [0, 1]⟩ (by simp [kbI])
                rcases hsem with rfl | rfl <;> simpa [Constraint.eval, in2SigSem, ii0SigSem,
                  hτ0] using heq
              · by_contra hτ2
                have hτ2f : τ 2 = false := Bool.eq_false_iff.mpr hτ2
                apply hno
                refine ⟨fun v => τ (4 * v + 4), fun j hj => ?_, ?_⟩
                · cases hw : w₁.getD j false
                  · have hmem5 : 4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
                    State) j)) + 5 ∈ E := by
                      refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))
                      dsimp only; rw [hw]; rfl
                    have hτ5 := hτE _ hmem5
                    have hnae := (List.all_eq_true.mp hτkb)
                      ⟨SigRel.naeU,
                        [4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 4,
                         4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 5,
                         0]⟩
                      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
                        ⟨_, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, by simp⟩)))
                    rcases hsem with rfl | rfl <;>
                      simpa [Constraint.eval, in2SigSem, ii0SigSem, hτ0, hτ5] using hnae
                  · have hmem4 : 4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
                    State) j)) + 4 ∈ E := by
                      refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                        (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))
                      dsimp only; rw [hw]; rfl
                    exact hτE _ hmem4
                · rw [CNF.eval, List.all_eq_true]
                  intro cl hcl
                  have hce := (List.all_eq_true.mp hτkb) _
                    (List.mem_append_right _ (List.mem_map.mpr ⟨cl, hcl, rfl⟩))
                  rcases hsem with rfl | rfl
                  · simp only [Constraint.eval, List.map_cons, List.map_nil, in2SigSem, inSem_five,
                      hτ0, hτ2f, Bool.not_false, Bool.and_self, Bool.not_true, Bool.true_or,
                      Bool.and_true] at hce
                    rwa [← evalClause3_eq_clause_eval (hFno cl hcl) (hF3 cl hcl)
                      (fun v => τ (4 * v + 4))]
                  · simp only [Constraint.eval, List.map_cons, List.map_nil, ii0SigSem, hτ0, hτ2f,
                      Bool.not_true, Bool.false_or] at hce
                    rwa [← evalClause3_eq_clause_eval (hFno cl hcl) (hF3 cl hcl)
                      (fun v => τ (4 * v + 4))]
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmU
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
              have hmem_one : 4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
                State) j)) + 4 ∈ E ∨
                  4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
                    State) j)) + 5 ∈ E := by
                cases hw : w₁.getD j false
                · right
                  refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                    (List.mem_map.mpr ⟨j, hj, ?_⟩))
                  dsimp only; rw [hw]; rfl
                · left
                  refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr
                    (List.mem_map.mpr ⟨j, hj, ?_⟩))
                  dsimp only; rw [hw]; rfl
              have hdU := (List.all_eq_true.mp hτkb)
                ⟨SigRel.dU,
                  [4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 4,
                  4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 5, 0,
                  4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 6]⟩
                (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
                  ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, by simp⟩)))
              rcases hmem_one with h1 | h2
              · have hτ4 := hτE _ h1
                rcases hsem with rfl | rfl
                · simpa [Constraint.eval, in2SigSem, hτ0, hτ4] using hdU
                · have h := hdU
                  simp only [Constraint.eval, List.map_cons, List.map_nil, ii0SigSem, hτ0, hτ4,
                    Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.false_or] at h
                  exact h.1
              · have hτ5 := hτE _ h2
                rcases hsem with rfl | rfl
                · simpa [Constraint.eval, in2SigSem, hτ0, hτ5] using hdU
                · have h := hdU
                  simp only [Constraint.eval, List.map_cons, List.map_nil, ii0SigSem, hτ0, hτ5,
                    Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.false_or] at h
                  exact h.2
        · rintro ⟨_, E, hsubE, ⟨σ, hσkb, hσE⟩, hentE⟩
          -- First prove `0 ∈ E`!
          have h0in : 0 ∈ E := by
            by_contra h0
            rcases hsem with rfl | rfl
            · let ρ₁ : ℕ → Bool :=
              fun u => if u = 0 ∨ u = 1 ∨ u = 2 ∨ u % 4 = 2 then false else true
              have hρkb : kbI.eval in2SigSem ρ₁ = true := by
                rw [CSP.eval, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
                refine ⟨⟨by simp [Constraint.eval, in2SigSem, ρ₁], ?_⟩, ?_⟩
                · rw [List.all_eq_true]; intro d hd
                  obtain ⟨v, _, hmem⟩ := List.mem_flatMap.mp hd
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl <;>
                    simp [Constraint.eval, in2SigSem, ρ₁, show (4*v+6)%4 = 2 by omega,
                      show 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧ 4*v+4 ≠ 2 by omega,
                      show 4*v+5 ≠ 0 ∧ 4*v+5 ≠ 1 ∧ 4*v+5 ≠ 2 by omega]
                · rw [List.all_eq_true]; intro d hd
                  obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hd
                  simp [Constraint.eval, in2SigSem, inSem_five, ρ₁]
              have hρE : ∀ u ∈ E, ρ₁ u = true := fun u hu => by
                have := hsubE hu; rw [List.mem_toFinset] at this
                rcases List.mem_cons.mp this with rfl | hrest
                · exact (h0 hu).elim
                · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hrest
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl <;>
                    simp [ρ₁, show 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧ 4*v+4 ≠ 2 by omega,
                      show 4*v+5 ≠ 0 ∧ 4*v+5 ≠ 1 ∧ 4*v+5 ≠ 2 by omega]
              have := hentE ρ₁ hρkb hρE 1 (by simp)
              simp [ρ₁] at this
            · let ρ₂ : ℕ → Bool := fun u =>
                if u = 0 ∨ u = 1 ∨ u = 2 then false else if u % 4 = 2 then true else decide (u ∈ E)
              have hρkb : kbI.eval ii0SigSem ρ₂ = true := by
                rw [CSP.eval, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
                refine ⟨⟨by simp [Constraint.eval, ii0SigSem, ρ₂], ?_⟩, ?_⟩
                · rw [List.all_eq_true]; intro d hd
                  obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp hd
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  rcases hmem with rfl | rfl
                  · by_cases h1 : 4 * v + 4 ∈ E
                    · by_cases h2 : 4 * v + 5 ∈ E
                      · have := (List.all_eq_true.mp hσkb) ⟨SigRel.naeU, [4 * v + 4, 4 * v + 5, 0]⟩
                          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,
                            hv, by simp⟩)))
                        simp [Constraint.eval, ii0SigSem, hσE _ h1, hσE _ h2] at this
                      · simp [Constraint.eval, ii0SigSem, ρ₂, h2, show 4*v+5 ≠ 0 ∧ 4*v+5 ≠ 1 ∧
                        4*v+5 ≠ 2 by omega]
                    · simp [Constraint.eval, ii0SigSem, ρ₂, h1, show 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧
                      4*v+4 ≠ 2 by omega]
                  · simp [Constraint.eval, ii0SigSem, ρ₂, show (4*v+6)%4 =
                    2 by omega, show 4*v+6 ≠ 0 ∧ 4*v+6 ≠ 1 ∧ 4*v+6 ≠ 2 by omega]
                · rw [List.all_eq_true]; intro d hd
                  obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hd
                  simp [Constraint.eval, ii0SigSem, ρ₂]
              have hρE : ∀ u ∈ E, ρ₂ u = true := fun u hu => by
                have := hsubE hu; rw [List.mem_toFinset] at this
                rcases List.mem_cons.mp this with rfl | hrest
                · exact (h0 hu).elim
                · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hrest
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                  rcases hv with rfl | rfl <;>
                    simp [ρ₂, hu,
                      show 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧ 4*v+4 ≠ 2 by omega,
                      show 4*v+5 ≠ 0 ∧ 4*v+5 ≠ 1 ∧ 4*v+5 ≠ 2 by omega]
              have := hentE ρ₂ hρkb hρE 1 (by simp)
              simp [ρ₂] at this
          -- Next prove that for every `v ∈ U`, at least one of `4*v + 4, 4*v + 5` is in `E`!
          have hU_cov : ∀ v ∈ U, 4 * v + 4 ∈ E ∨ 4 * v + 5 ∈ E := by
            intro v hv
            by_contra hnone
            push Not at hnone
            let ρ : ℕ → Bool := fun u =>
              if u = 4 * v + 4 ∨ u = 4 * v + 5 ∨ u = 4 * v + 6 then false
              else if u = 0 ∨ u = 1 ∨ u = 2 ∨ u % 4 = 2 then true
              else decide (u ∈ E)
            have hρkb : kbI.eval sigSem ρ = true := by
              rw [CSP.eval, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
              refine ⟨⟨by rcases hsem with rfl | rfl <;>
                simp [Constraint.eval, in2SigSem, ii0SigSem, ρ], ?_⟩, ?_⟩
              · rw [List.all_eq_true]; intro d hd
                obtain ⟨v', hv', hmem⟩ := List.mem_flatMap.mp hd
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                by_cases hvv : v' = v
                · subst hvv
                  rcases hmem with rfl | rfl <;> (rcases hsem with rfl | rfl) <;>
                    simp [Constraint.eval, in2SigSem, ii0SigSem, ρ]
                · rcases hmem with rfl | rfl
                  · have hne_all : 4*v'+4 ≠ 4*v+4 ∧ 4*v'+4 ≠ 4*v+5 ∧ 4*v'+4 ≠ 4*v+6 ∧
                        4*v'+5 ≠ 4*v+4 ∧ 4*v'+5 ≠ 4*v+5 ∧ 4*v'+5 ≠ 4*v+6 := by omega
                    by_cases h1 : 4 * v' + 4 ∈ E
                    · by_cases h2 : 4 * v' + 5 ∈ E
                      · have := (List.all_eq_true.mp hσkb) ⟨SigRel.naeU, [4 * v' + 4, 4 * v' +
                        5, 0]⟩
                          (List.mem_append_left _ (List.mem_append_right _
                            (List.mem_flatMap.mpr ⟨v', hv', by simp⟩)))
                        rcases hsem with rfl | rfl <;> simp [Constraint.eval, in2SigSem, ii0SigSem,
                          hσE _ h0in, hσE _ h1, hσE _ h2] at this
                      · rcases hsem with rfl | rfl <;>
                          simp [Constraint.eval, in2SigSem, ii0SigSem, ρ, hne_all, h1, h2,
                            show 4*v'+4 ≠ 0 ∧ 4*v'+4 ≠ 1 ∧ 4*v'+4 ≠ 2 ∧ (4*v'+4)%4 ≠ 2 by omega,
                            show 4*v'+5 ≠ 0 ∧ 4*v'+5 ≠ 1 ∧ 4*v'+5 ≠ 2 ∧ (4*v'+5)%4 ≠ 2 by omega]
                    · rcases hsem with rfl | rfl <;>
                        simp [Constraint.eval, in2SigSem, ii0SigSem, ρ, hne_all, h1,
                          show 4*v'+4 ≠ 0 ∧ 4*v'+4 ≠ 1 ∧ 4*v'+4 ≠ 2 ∧ (4*v'+4)%4 ≠ 2 by omega,
                          show 4*v'+5 ≠ 0 ∧ 4*v'+5 ≠ 1 ∧ 4*v'+5 ≠ 2 ∧ (4*v'+5)%4 ≠ 2 by omega]
                  · rcases hsem with rfl | rfl <;>
                      simp [Constraint.eval, in2SigSem, ii0SigSem, ρ, hvv,
                        show 4*v'+6 ≠ 4*v+4 ∧ 4*v'+6 ≠ 4*v+5 ∧ 4*v'+6 ≠ 4*v+6 by omega,
                        show (4*v'+6)%4 = 2 by omega]
              · rw [List.all_eq_true]; intro d hd
                obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hd
                rcases hsem with rfl | rfl <;>
                  simp [Constraint.eval, in2SigSem, inSem_five, ii0SigSem, ρ]
            have hρE : ∀ u ∈ E, ρ u = true := fun u hu => by
              have hne_u : ¬(u = 4 * v + 4 ∨ u = 4 * v + 5 ∨ u = 4 * v + 6) := by
                rintro (rfl | rfl | rfl)
                · exact hnone.1 hu
                · exact hnone.2 hu
                · have := hsubE hu; rw [List.mem_toFinset] at this
                  rcases List.mem_cons.mp this with h0 | hrest; · omega
                  obtain ⟨v', _, hv'⟩ := List.mem_flatMap.mp hrest
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'; omega
              simp only [ρ, hne_u, ↓reduceIte, hu, decide_true]; split_ifs <;> rfl
            have := hentE ρ hρkb hρE (4 * v +
              6) (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
            simp [ρ] at this
          -- Construct `w₁` of length `halfW a` from `E`:
          let w₁ : List Bool := (List.range (halfW a)).map fun j =>
            decide (4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 4 ∈ E)
          refine ⟨w₁, by simp [w₁], fun ⟨τ, hτu, hτF⟩ => ?_⟩
          let ρ : ℕ → Bool := fun u =>
            if u = 0 ∨ u = 1 then true else if u = 2 then false
            else if u % 4 = 2 then true
            else if u % 4 = 0 then τ ((u - 4) / 4)
            else if u % 4 = 1 then !(τ ((u - 5) / 4))
            else false
          have hρkb : kbI.eval sigSem ρ = true := by
            rw [CSP.eval, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨by rcases hsem with rfl | rfl <;> simp [Constraint.eval, in2SigSem, ii0SigSem,
              ρ], ?_⟩, ?_⟩
            · rw [List.all_eq_true]; intro d hd
              obtain ⟨v, _, hmem⟩ := List.mem_flatMap.mp hd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> (rcases hsem with rfl | rfl) <;>
                simp [Constraint.eval, in2SigSem, ii0SigSem, ρ,
                  show 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧ 4*v+4 ≠ 2 ∧ (4*v+4)%4 = 0 ∧ (4*v+4-4)/4 = v by omega,
                  show 4*v+5 ≠ 0 ∧ 4*v+5 ≠ 1 ∧ 4*v+5 ≠ 2 ∧ (4*v+5)%4 = 1 ∧ (4*v+5-5)/4 = v by omega,
                  show 4*v+6 ≠ 0 ∧ 4*v+6 ≠ 1 ∧ 4*v+6 ≠ 2 ∧ (4*v+6)%4 = 2 by omega]
            · rw [List.all_eq_true]; intro d hd
              obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hd
              have hce := (List.all_eq_true.mp hτF) cl hcl
              rw [← evalClause3_eq_clause_eval (hFno cl hcl) (hF3 cl hcl) τ] at hce
              rcases hsem with rfl | rfl <;>
                simpa [Constraint.eval, in2SigSem, inSem_five, ii0SigSem, ρ,
                  show ∀ v, 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧ 4*v+4 ≠ 2 ∧ (4*v+4)%4 = 0 ∧
                    (4*v+4-4)/4 = v by intro v; omega] using hce
          have hρE : ∀ u ∈ E, ρ u = true := fun u hu => by
            have := hsubE hu; rw [List.mem_toFinset] at this
            rcases List.mem_cons.mp this with rfl | hrest
            · simp [ρ]
            · obtain ⟨v, hv, hmem⟩ := List.mem_flatMap.mp hrest
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
              have hjlt := List.mem_range.mp hj
              have hτj := hτu j hjlt
              rw [List.getD_eq_getElem w₁ _ (by simp [w₁, hjlt]), List.getElem_map,
                List.getElem_range] at hτj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl
              · simp [ρ, hu, hτj, show ∀ v, 4*v+4 ≠ 0 ∧ 4*v+4 ≠ 1 ∧ 4*v+4 ≠ 2 ∧ (4*v+4)%4 = 0 ∧
                (4*v+4-4)/4 = v by intro v; omega]
              · have hnot4 : 4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State :=
                State) j)) + 4 ∉ E := by
                  intro h4
                  have hnae := (List.all_eq_true.mp hσkb)
                    ⟨SigRel.naeU,
                      [4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 4,
                       4 * (2 * TQBF.tabVar (CookLevin.Var.cert (k := k) (State := State) j)) + 5,
                       0]⟩
                    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
                      ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, by simp⟩)))
                  rcases hsem with rfl | rfl <;>
                    simp [Constraint.eval, in2SigSem, ii0SigSem, hσE _ h0in, hσE _ h4,
                      hσE _ hu] at hnae
                simp [ρ, hnot4, hτj, show ∀ v, 4*v+5 ≠ 0 ∧ 4*v+5 ≠ 1 ∧ 4*v+5 ≠ 2 ∧ (4*v+5)%4 = 1 ∧
                  (4*v+5-5)/4 = v by intro v; omega]
          have := hentE ρ hρkb hρE 2 (by simp)
          simp [ρ] at this
  rcases hco with hco | hco
  · obtain ⟨g, hg_poly, hg_iff, _⟩ := lemma_ABD_baseInd encSigRel encRel
      sigArity in2SigSem arity sem (langOf_in2Sig_subset.trans hco) htwo
    exact ⟨fun a => g (sigRed a), hg_poly.comp hsig_poly,
      fun a => (hsig_correct in2SigSem (Or.inl rfl) a).trans (hg_iff _)⟩
  · obtain ⟨g, hg_poly, hg_iff, _⟩ := lemma_ABD_baseInd encSigRel encRel
      sigArity ii0SigSem arity sem (langOf_ii0Sig_subset.trans hco) htwo
    exact ⟨fun a => g (sigRed a), hg_poly.comp hsig_poly,
      fun a => (hsig_correct ii0SigSem (Or.inr rfl) a).trans (hg_iff _)⟩

end Papers.arxiv_2607_21183
