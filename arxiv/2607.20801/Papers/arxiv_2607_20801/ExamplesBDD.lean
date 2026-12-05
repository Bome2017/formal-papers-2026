module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Liell-Cock, Sam Staton, "Imprecise
   Probabilistic Programming, Precisely: Credal Sets via Graded Monads, BDDs, and
   Semiring-Parametric Inference (Functional Pearl)", arXiv:2607.20801 (v1),
   https://arxiv.org/abs/2607.20801v1, DOI: https://doi.org/10.1145/3828698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20801.Examples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiled BDD Structure and Interval Dependency Looseness (§4.1, Fig. 3, §5.3)

Formalizes the compiled-BDD structural comparison between `dependent` and `independent`
(`fig3_bdd_R_characterization`, `pearl.tex` §4.1 `Fig. 3`) and the exact interval expectation
looseness witness (`dependent_intervalExpectationApprox_looseness`, `§5.3`).

## Main declarations

- `Papers.arxiv_2607_20801.fig3_bdd_R_characterization`: exact Boolean evaluation and continuous
  real WMC characterization of the compiled `.R` guards for `dependent` and `independent`.
- `Papers.arxiv_2607_20801.rgbScore`,
  `Papers.arxiv_2607_20801.dependent_intervalExpectationApprox_looseness`: interval dependency
  looseness `[-5, 5]` vs. exact `[0, 0]`.

## Source correspondence

- `pearl.tex` §4.1 (`\label{fig:bdd}`, Figure 3) and §5.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_20801

private lemma ne_a1_a2 : ("a1" : KnightName) ≠ "a2" := by
  intro h
  have := congrArg String.toList h
  simp at this

private lemma mkVar_length_le (mgr : BDDManager) (v : VarLabel) :
    mgr.length ≤ (mkVar mgr v).2.length := by
  rw [mkVar_def]
  exact mkNode_length_ge mgr v .bddFalse .bddTrue

private lemma evalBDD_mkVar_other (mgr : BDDManager) (v : VarLabel) {b : BDD}
    (hb : b.allRefsLt mgr.length = true) (env : VarLabel → Bool) :
    evalBDD (mkVar mgr v).2 b env = evalBDD mgr b env := by
  rw [mkVar_def]
  exact evalBDD_mkNode_other mgr v .bddFalse .bddTrue hb env

private lemma wmc_mkNode_other {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (v : VarLabel) (lo hi : BDD) {b : BDD}
    (hb : b.allRefsLt mgr.length = true) :
    wmc w (mkNode mgr v lo hi).2 b = wmc w mgr b := by
  rw [mkNode_def]
  split_ifs
  · rfl
  · exact wmc_append w ⟨v, lo, hi⟩ hb

private lemma wmc_mkVar_other {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (v : VarLabel) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w (mkVar mgr v).2 b = wmc w mgr b := by
  rw [mkVar_def]
  exact wmc_mkNode_other w mgr v .bddFalse .bddTrue hb

private lemma wmc_buildOrderedBDD_other {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (f : (VarLabel → Bool) → Bool) (env : VarLabel → Bool)
    (vs : List VarLabel) {b : BDD} (hb : b.allRefsLt mgr.length = true) :
    wmc w (buildOrderedBDD mgr f env vs).2 b = wmc w mgr b := by
  induction vs generalizing mgr env with
  | nil =>
    rw [buildOrderedBDD_nil]
  | cons v vs ih =>
    rw [buildOrderedBDD_cons]
    have hlen1 := buildOrderedBDD_length_le mgr f (Function.update env v false) vs
    have hlen2 := buildOrderedBDD_length_le
      (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
      (Function.update env v true) vs
    have hb1 : b.allRefsLt (buildOrderedBDD mgr f (Function.update env v false) vs).2.length =
        true := BDD.allRefsLt_mono hlen1 hb
    have hb2 : b.allRefsLt
        (buildOrderedBDD (buildOrderedBDD mgr f (Function.update env v false) vs).2 f
          (Function.update env v true) vs).2.length = true :=
      BDD.allRefsLt_mono hlen2 hb1
    rw [wmc_mkNode_other w _ v _ _ hb2, ih _ _ hb1, ih _ _ hb]

private lemma wmc_andBDD_other {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (mgr : BDDManager) (numVars : ℕ) (b1 b2 : BDD) {b : BDD}
    (hb : b.allRefsLt mgr.length = true) :
    wmc w (andBDD mgr numVars b1 b2).2 b = wmc w mgr b := by
  rw [andBDD_def]
  exact wmc_buildOrderedBDD_other w mgr _ _ _ hb

private lemma wmc_mkNode_of_sum_one {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr) {v : VarLabel}
    (hwv : (w v).1 + (w v).2 = 1) {lo hi : BDD}
    (hlo : lo.allRefsLt mgr.length = true) (hhi : hi.allRefsLt mgr.length = true) :
    wmc w (mkNode mgr v lo hi).2 (mkNode mgr v lo hi).1 =
      (w v).1 * wmc w mgr lo + (w v).2 * wmc w mgr hi := by
  rw [mkNode_def]
  split_ifs with heq
  · subst heq
    calc wmc w mgr lo = 1 * wmc w mgr lo := (one_mul _).symm
      _ = ((w v).1 + (w v).2) * wmc w mgr lo := by rw [hwv]
      _ = (w v).1 * wmc w mgr lo + (w v).2 * wmc w mgr lo := add_mul _ _ _
  · let nd : BDDNode := ⟨v, lo, hi⟩
    have hmgr' := isValidMgr_append hmgr nd hlo hhi
    have hid : mgr.length < (mgr ++ [nd]).length := by simp
    rw [wmc_bddRef_of_lt w hmgr' hid]
    have hget : (mgr ++ [nd])[mgr.length] = nd := by simp
    simp only [hget, nd]
    rw [wmc_append w nd hlo, wmc_append w nd hhi]

private lemma wmc_mkNode_bool {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    {mgr : BDDManager} (hmgr : IsValidMgr mgr) (v : VarLabel) (b₀ b₁ : Bool) :
    wmc w (mkNode mgr v (if b₀ then .bddTrue else .bddFalse)
        (if b₁ then .bddTrue else .bddFalse)).2
        (mkNode mgr v (if b₀ then .bddTrue else .bddFalse)
        (if b₁ then .bddTrue else .bddFalse)).1 =
      if b₀ = b₁ then (if b₀ then 1 else 0)
      else (w v).1 * (if b₀ then 1 else 0) + (w v).2 * (if b₁ then 1 else 0) := by
  by_cases heq : b₀ = b₁
  · subst heq
    rw [mkNode_def]
    simp only [↓reduceIte]
    cases b₀ <;> simp
  · have hneq : (if b₀ then BDD.bddTrue else BDD.bddFalse) ≠
        (if b₁ then BDD.bddTrue else BDD.bddFalse) := by
      cases b₀ <;> cases b₁ <;> simp at heq ⊢
    rw [mkNode_def]
    simp only [hneq, ↓reduceIte, heq]
    let lo := if b₀ then BDD.bddTrue else BDD.bddFalse
    let hi := if b₁ then BDD.bddTrue else BDD.bddFalse
    have hlo : lo.allRefsLt mgr.length = true := by cases b₀ <;> rfl
    have hhi : hi.allRefsLt mgr.length = true := by cases b₁ <;> rfl
    let nd : BDDNode := ⟨v, lo, hi⟩
    have hmgr' := isValidMgr_append hmgr nd hlo hhi
    have hid : mgr.length < (mgr ++ [nd]).length := by simp
    change wmc w (mgr ++ [nd]) (.bddRef mgr.length) = _
    rw [wmc_bddRef_of_lt w hmgr' hid]
    have hget : (mgr ++ [nd])[mgr.length] = nd := by simp
    simp only [hget, nd]
    rw [wmc_append w nd hlo, wmc_append w nd hhi]
    cases b₀ <;> cases b₁ <;> simp [lo, hi] at heq ⊢

private def BDDMatches (N : ℕ) (mgr : BDDManager) (b : BDD)
    (f : (VarLabel → Bool) → Bool) : Prop :=
  IsValidMgr mgr ∧ b.allRefsLt mgr.length = true ∧
    ∀ env : VarLabel → Bool, (∀ u, N ≤ u → env u = false) → evalBDD mgr b env = f env

private lemma bddMatches_bddTrue (N : ℕ) {mgr : BDDManager} (hmgr : IsValidMgr mgr) :
    BDDMatches N mgr .bddTrue (fun _ ↦ true) :=
  ⟨hmgr, rfl, fun env _ ↦ evalBDD_bddTrue mgr env⟩

private lemma bddMatches_bddNot {N : ℕ} {mgr : BDDManager} {b : BDD}
    {f : (VarLabel → Bool) → Bool} (hb : BDDMatches N mgr b f) :
    BDDMatches N mgr (bddNot b) (fun env ↦ !(f env)) :=
  ⟨hb.1, by simpa using hb.2.1, fun env he ↦ by rw [evalBDD_bddNot, hb.2.2 env he]⟩

private lemma bddMatches_mkVar (N : ℕ) {mgr : BDDManager} (hmgr : IsValidMgr mgr) (v : VarLabel) :
    BDDMatches N (mkVar mgr v).2 (mkVar mgr v).1 (fun env ↦ env v) :=
  ⟨mkVar_isValidMgr hmgr v, mkVar_allRefsLt mgr v, fun env _ ↦ evalBDD_mkVar hmgr v env⟩

private lemma bddMatches_mkVar_other {N : ℕ} {mgr : BDDManager} {b : BDD}
    {f : (VarLabel → Bool) → Bool} (v : VarLabel) (hb : BDDMatches N mgr b f) :
    BDDMatches N (mkVar mgr v).2 b f :=
  ⟨mkVar_isValidMgr hb.1 v, BDD.allRefsLt_mono (mkVar_length_le mgr v) hb.2.1,
    fun env he ↦ by rw [evalBDD_mkVar_other mgr v hb.2.1, hb.2.2 env he]⟩

private lemma bddMatches_andBDD {N : ℕ} {mgr : BDDManager} {g1 g2 : BDD}
    {f1 f2 : (VarLabel → Bool) → Bool}
    (h1 : BDDMatches N mgr g1 f1) (h2 : BDDMatches N mgr g2 f2) :
    BDDMatches N (andBDD mgr N g1 g2).2 (andBDD mgr N g1 g2).1
      (fun env ↦ f1 env && f2 env) :=
  ⟨andBDD_isValidMgr h1.1 N g1 g2, andBDD_allRefsLt mgr N g1 g2, fun env he ↦ by
    rw [evalBDD_andBDD h1.1 N g1 g2 he, h1.2.2 env he, h2.2.2 env he]⟩

private lemma bddMatches_andBDD_other {N : ℕ} {mgr : BDDManager} (numVars : ℕ) (g1 g2 : BDD)
    {b : BDD} {f : (VarLabel → Bool) → Bool} (hb : BDDMatches N mgr b f) :
    BDDMatches N (andBDD mgr numVars g1 g2).2 b f :=
  ⟨andBDD_isValidMgr hb.1 numVars g1 g2,
    BDD.allRefsLt_mono (andBDD_length_le mgr numVars g1 g2) hb.2.1,
    fun env he ↦ by rw [evalBDD_andBDD_other mgr numVars g1 g2 hb.2.1, hb.2.2 env he]⟩

private lemma wmc_andBDD_two {S : Type*} [CommSemiring S] (w : SemiringWeights S)
    (hw0 : (w 0).1 + (w 0).2 = 1) {mgr : BDDManager} {g1 g2 : BDD}
    {f1 f2 : (VarLabel → Bool) → Bool}
    (h1 : BDDMatches 2 mgr g1 f1) (h2 : BDDMatches 2 mgr g2 f2) :
    let e00 : VarLabel → Bool := fun _ ↦ false
    let e01 : VarLabel → Bool := fun u ↦ decide (u = 1)
    let e10 : VarLabel → Bool := fun u ↦ decide (u = 0)
    let e11 : VarLabel → Bool := fun u ↦ decide (u = 0 ∨ u = 1)
    let b00 := f1 e00 && f2 e00
    let b01 := f1 e01 && f2 e01
    let b10 := f1 e10 && f2 e10
    let b11 := f1 e11 && f2 e11
    wmc w (andBDD mgr 2 g1 g2).2 (andBDD mgr 2 g1 g2).1 =
      (w 0).1 * (if b00 = b01 then (if b00 then 1 else 0)
        else (w 1).1 * (if b00 then 1 else 0) + (w 1).2 * (if b01 then 1 else 0)) +
      (w 0).2 * (if b10 = b11 then (if b10 then 1 else 0)
        else (w 1).1 * (if b10 then 1 else 0) + (w 1).2 * (if b11 then 1 else 0)) := by
  dsimp only
  have hrng : List.range 2 = [0, 1] := by decide
  rw [andBDD_def, hrng]
  simp_rw [buildOrderedBDD_cons, buildOrderedBDD_nil]
  have hf_eq : ∀ env : VarLabel → Bool, (∀ u, 2 ≤ u → env u = false) →
      (evalBDD mgr g1 env && evalBDD mgr g2 env) = (f1 env && f2 env) := fun env he ↦ by
    rw [h1.2.2 env he, h2.2.2 env he]
  have hf00 : (evalBDD mgr g1 (Function.update (Function.update (fun _ ↦ false) 0 false) 1 false)
      && evalBDD mgr g2 (Function.update (Function.update (fun _ ↦ false) 0 false) 1 false)) =
      (f1 (fun _ ↦ false) && f2 (fun _ ↦ false)) := by
    have hupd : Function.update (Function.update (fun _ : VarLabel ↦ false) 0 false) 1 false =
        fun _ ↦ false := by
      funext u; by_cases hu1 : u = 1 <;> by_cases hu0 : u = 0 <;> simp [hu1, hu0]
    rw [hupd]
    exact hf_eq _ fun _ _ ↦ rfl
  have hf01 : (evalBDD mgr g1 (Function.update (Function.update (fun _ ↦ false) 0 false) 1 true)
      && evalBDD mgr g2 (Function.update (Function.update (fun _ ↦ false) 0 false) 1 true)) =
      (f1 (fun u ↦ decide (u = 1)) && f2 (fun u ↦ decide (u = 1))) := by
    have hupd : Function.update (Function.update (fun _ : VarLabel ↦ false) 0 false) 1 true =
        fun u ↦ decide (u = 1) := by
      funext u; by_cases hu1 : u = 1 <;> by_cases hu0 : u = 0 <;> simp [hu1, hu0]
    rw [hupd]
    exact hf_eq _ fun u hu ↦ by
      have hu1 : u ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hu)
      simp [hu1]
  have hf10 : (evalBDD mgr g1 (Function.update (Function.update (fun _ ↦ false) 0 true) 1 false)
      && evalBDD mgr g2 (Function.update (Function.update (fun _ ↦ false) 0 true) 1 false)) =
      (f1 (fun u ↦ decide (u = 0)) && f2 (fun u ↦ decide (u = 0))) := by
    have hupd : Function.update (Function.update (fun _ : VarLabel ↦ false) 0 true) 1 false =
        fun u ↦ decide (u = 0) := by
      funext u; by_cases hu1 : u = 1 <;> by_cases hu0 : u = 0 <;> simp [hu1, hu0]
    rw [hupd]
    exact hf_eq _ fun u hu ↦ by
      have hu0 : u ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hu)
      simp [hu0]
  have hf11 : (evalBDD mgr g1 (Function.update (Function.update (fun _ ↦ false) 0 true) 1 true)
      && evalBDD mgr g2 (Function.update (Function.update (fun _ ↦ false) 0 true) 1 true)) =
      (f1 (fun u ↦ decide (u = 0 ∨ u = 1)) && f2 (fun u ↦ decide (u = 0 ∨ u = 1))) := by
    have hupd : Function.update (Function.update (fun _ : VarLabel ↦ false) 0 true) 1 true =
        fun u ↦ decide (u = 0 ∨ u = 1) := by
      funext u; by_cases hu1 : u = 1 <;> by_cases hu0 : u = 0 <;> simp [hu1, hu0]
    rw [hupd]
    exact hf_eq _ fun u hu ↦ by
      have hu0 : u ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hu)
      have hu1 : u ≠ 1 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hu)
      simp [hu0, hu1]
  rw [hf00, hf01, hf10, hf11]
  set b00 := f1 (fun _ ↦ false) && f2 (fun _ ↦ false)
  set b01 := f1 (fun u ↦ decide (u = 1)) && f2 (fun u ↦ decide (u = 1))
  set b10 := f1 (fun u ↦ decide (u = 0)) && f2 (fun u ↦ decide (u = 0))
  set b11 := f1 (fun u ↦ decide (u = 0 ∨ u = 1)) && f2 (fun u ↦ decide (u = 0 ∨ u = 1))
  set loNode := mkNode mgr 1 (if b00 then .bddTrue else .bddFalse)
    (if b01 then .bddTrue else .bddFalse)
  have hlo_lt : loNode.1.allRefsLt loNode.2.length = true :=
    mkNode_allRefsLt (by cases b00 <;> rfl)
  have hmgr1 : IsValidMgr loNode.2 :=
    mkNode_isValidMgr h1.1 1 (by cases b00 <;> rfl) (by cases b01 <;> rfl)
  set hiNode := mkNode loNode.2 1 (if b10 then .bddTrue else .bddFalse)
    (if b11 then .bddTrue else .bddFalse)
  have hlo_lt2 : loNode.1.allRefsLt hiNode.2.length = true :=
    BDD.allRefsLt_mono (mkNode_length_ge _ _ _ _) hlo_lt
  have hhi_lt2 : hiNode.1.allRefsLt hiNode.2.length = true :=
    mkNode_allRefsLt (by cases b10 <;> rfl)
  have hmgr2 : IsValidMgr hiNode.2 :=
    mkNode_isValidMgr hmgr1 1 (by cases b10 <;> rfl) (by cases b11 <;> rfl)
  rw [wmc_mkNode_of_sum_one w hmgr2 hw0 hlo_lt2 hhi_lt2]
  rw [wmc_mkNode_other w loNode.2 1 _ _ hlo_lt]
  rw [wmc_mkNode_bool w h1.1 1 b00 b01, wmc_mkNode_bool w hmgr1 1 b10 b11]

private lemma compileImp_none_impKnight (st : CompileState) (n : KnightName) :
    compileImp none st (Imp.impKnight n) =
      ([(true, (knightVar st n).1), (false, bddNot (knightVar st n).1)],
        (knightVar st n).2) := by
  simp [compileImp_impKnight]

private lemma compileImp_knight_ret {α : Type} (st : CompileState) (n : KnightName)
    (cT cF : α) {g : List KnightName} (hm : mergeGrades [n] [] = some g) :
    let (bk, stk) := knightVar st n
    let p1 := andBDD stk.mgr stk.nextVar bk .bddTrue
    let p2 := andBDD p1.2 stk.nextVar (bddNot bk) .bddTrue
    compileImp none st (Imp.impBind hm (knight n) fun y ↦ Imp.impReturn (if y then cT else cF)) =
      ([(cT, p1.1), (cF, p2.1)], ⟨p2.2, stk.nextVar, stk.probWeights, stk.knightVars⟩) := by
  simp [knight_def, compileImp_impBind, compileImp_impKnight, compileImp_impReturn]

private lemma compileImp_knight_const {α : Type} (st : CompileState) (n : KnightName)
    (c : α) {g : List KnightName} (hm : mergeGrades [n] [] = some g) :
    let (bk, stk) := knightVar st n
    let p1 := andBDD stk.mgr stk.nextVar bk .bddTrue
    let p2 := andBDD p1.2 stk.nextVar (bddNot bk) .bddTrue
    compileImp none st (Imp.impBind hm (knight n) fun _ ↦ Imp.impReturn c) =
      ([(c, p1.1), (c, p2.1)], ⟨p2.2, stk.nextVar, stk.probWeights, stk.knightVars⟩) := by
  simp [knight_def, compileImp_impBind, compileImp_impKnight, compileImp_impReturn]

private lemma compile_dependent_char :
    let (depW, depSt) := compile dependent
    depSt.nextVar = 2 ∧
      depSt.probWeights = [(0, (2 : ℝ)⁻¹)] ∧
      depSt.knightVars = [("a1", 1)] ∧
      ∃ gR1 gG gR2 gB,
        depW = [(.R, gR1), (.G, gG), (.R, gR2), (.B, gB)] ∧
        BDDMatches 2 depSt.mgr gR1 (fun env ↦ env 0 && env 1) ∧
        BDDMatches 2 depSt.mgr gG (fun env ↦ env 0 && !(env 1)) ∧
        BDDMatches 2 depSt.mgr gR2 (fun env ↦ !(env 0) && env 1) ∧
        BDDMatches 2 depSt.mgr gB (fun env ↦ !(env 0) && !(env 1)) ∧
        wmc (intervalWeights depSt) depSt.mgr gG = ⟨0, (2 : ℝ)⁻¹⟩ ∧
        wmc (intervalWeights depSt) depSt.mgr gB = ⟨0, (2 : ℝ)⁻¹⟩ := by
  let mgr1 := (mkVar [] 0).2
  let bx := (mkVar [] 0).1
  let st1 : CompileState := ⟨mgr1, 1, [(0, (2 : ℝ)⁻¹)], []⟩
  let mgr2 := (mkVar mgr1 1).2
  let by1 := (mkVar mgr1 1).1
  let pR1 := andBDD mgr2 2 by1 .bddTrue
  let pG1 := andBDD pR1.2 2 (bddNot by1) .bddTrue
  let qR1 := andBDD pG1.2 2 bx pR1.1
  let qG1 := andBDD qR1.2 2 bx pG1.1
  let mgr4 := (mkVar qG1.2 1).2
  let by2 := (mkVar qG1.2 1).1
  let pR2 := andBDD mgr4 2 by2 .bddTrue
  let pB2 := andBDD pR2.2 2 (bddNot by2) .bddTrue
  let qR2 := andBDD pB2.2 2 (bddNot bx) pR2.1
  let qB2 := andBDD qR2.2 2 (bddNot bx) pB2.1
  let depStFin : CompileState := ⟨qB2.2, 2, [(0, (2 : ℝ)⁻¹)], [("a1", 1)]⟩
  have hcomp : compile dependent =
      ([(.R, qR1.1), (.G, qG1.1), (.R, qR2.1), (.B, qB2.1)], depStFin) := by
    rw [compile_def, dependent_def, bindG_def, flip_def, compileImp_impBind]
    have hflip : compileImp none initCompileState (Imp.impFlip (1 / 2)) =
        ([(true, bx), (false, bddNot bx)], st1) := by
      simp [compileImp_impFlip, flipVar_def, initCompileState_def, clamp01_inv_two, bx, st1, mgr1]
    rw [hflip]
    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte, bindG_def]
    rw [compileImp_knight_ret st1 "a1" Three.R Three.G]
    have hkv1 : knightVar st1 "a1" = (by1, ⟨mgr2, 2, [(0, (2 : ℝ)⁻¹)], [("a1", 1)]⟩) := by
      simp [knightVar_def, st1, by1, mgr2]
    rw [hkv1]
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append,
      Bool.false_eq_true, ↓reduceIte]
    rw [compileImp_knight_ret ⟨qG1.2, 2, [(0, (2 : ℝ)⁻¹)], [("a1", 1)]⟩ "a1" Three.R Three.B]
    have hkv2 : knightVar ⟨qG1.2, 2, [(0, (2 : ℝ)⁻¹)], [("a1", 1)]⟩ "a1" =
        (by2, ⟨mgr4, 2, [(0, (2 : ℝ)⁻¹)], [("a1", 1)]⟩) := by
      simp [knightVar_def, by2, mgr4]
    rw [hkv2]
    rfl
  rw [hcomp]
  dsimp only
  refine ⟨rfl, rfl, rfl, qR1.1, qG1.1, qR2.1, qB2.1, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbx1 : BDDMatches 2 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 2 isValidMgr_nil 0
    have hbx2 : BDDMatches 2 mgr2 bx (fun env ↦ env 0) := bddMatches_mkVar_other 1 hbx1
    have hby1 : BDDMatches 2 mgr2 by1 (fun env ↦ env 1) := bddMatches_mkVar 2 hbx1.1 1
    have hpR1 : BDDMatches 2 pR1.2 pR1.1 (fun env ↦ env 1 && true) :=
      bddMatches_andBDD hby1 (bddMatches_bddTrue 2 hby1.1)
    have hbx3 := bddMatches_andBDD_other 2 by1 .bddTrue hbx2
    have hpR1_4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hpR1
    have hbx4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hbx3
    have hqR1 := bddMatches_andBDD hbx4 hpR1_4
    have hqR1_6 := bddMatches_andBDD_other 2 bx pG1.1 hqR1
    have hqR1_7 := bddMatches_mkVar_other 1 hqR1_6
    have hqR1_8 := bddMatches_andBDD_other 2 by2 .bddTrue hqR1_7
    have hqR1_9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hqR1_8
    have hqR1_10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hqR1_9
    have hqR1_11 := bddMatches_andBDD_other 2 (bddNot bx) pB2.1 hqR1_10
    refine ⟨hqR1_11.1, hqR1_11.2.1, fun env he ↦ ?_⟩
    rw [hqR1_11.2.2 env he]; simp
  · have hbx1 : BDDMatches 2 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 2 isValidMgr_nil 0
    have hbx2 := bddMatches_mkVar_other 1 hbx1
    have hby1 := bddMatches_mkVar 2 hbx1.1 1
    have hby1_3 := bddMatches_andBDD_other 2 by1 .bddTrue hby1
    have hbx3 := bddMatches_andBDD_other 2 by1 .bddTrue hbx2
    have hpG1 : BDDMatches 2 pG1.2 pG1.1 (fun env ↦ !(env 1) && true) :=
      bddMatches_andBDD (bddMatches_bddNot hby1_3) (bddMatches_bddTrue 2 hby1_3.1)
    have hbx4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hbx3
    have hpG1_5 := bddMatches_andBDD_other 2 bx pR1.1 hpG1
    have hbx5 := bddMatches_andBDD_other 2 bx pR1.1 hbx4
    have hqG1 := bddMatches_andBDD hbx5 hpG1_5
    have hqG1_7 := bddMatches_mkVar_other 1 hqG1
    have hqG1_8 := bddMatches_andBDD_other 2 by2 .bddTrue hqG1_7
    have hqG1_9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hqG1_8
    have hqG1_10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hqG1_9
    have hqG1_11 := bddMatches_andBDD_other 2 (bddNot bx) pB2.1 hqG1_10
    refine ⟨hqG1_11.1, hqG1_11.2.1, fun env he ↦ ?_⟩
    rw [hqG1_11.2.2 env he]; simp
  · have hbx1 : BDDMatches 2 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 2 isValidMgr_nil 0
    have hbx2 := bddMatches_mkVar_other 1 hbx1
    have hbx3 := bddMatches_andBDD_other 2 by1 .bddTrue hbx2
    have hbx4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hbx3
    have hbx5 := bddMatches_andBDD_other 2 bx pR1.1 hbx4
    have hbx6 := bddMatches_andBDD_other 2 bx pG1.1 hbx5
    have hbx7 := bddMatches_mkVar_other 1 hbx6
    have hby2 := bddMatches_mkVar 2 hbx6.1 1
    have hpR2 := bddMatches_andBDD hby2 (bddMatches_bddTrue 2 hby2.1)
    have hbx8 := bddMatches_andBDD_other 2 by2 .bddTrue hbx7
    have hpR2_9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hpR2
    have hbx9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hbx8
    have hqR2 := bddMatches_andBDD (bddMatches_bddNot hbx9) hpR2_9
    have hqR2_11 := bddMatches_andBDD_other 2 (bddNot bx) pB2.1 hqR2
    refine ⟨hqR2_11.1, hqR2_11.2.1, fun env he ↦ ?_⟩
    rw [hqR2_11.2.2 env he]; simp
  · have hbx1 : BDDMatches 2 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 2 isValidMgr_nil 0
    have hbx2 := bddMatches_mkVar_other 1 hbx1
    have hbx3 := bddMatches_andBDD_other 2 by1 .bddTrue hbx2
    have hbx4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hbx3
    have hbx5 := bddMatches_andBDD_other 2 bx pR1.1 hbx4
    have hbx6 := bddMatches_andBDD_other 2 bx pG1.1 hbx5
    have hbx7 := bddMatches_mkVar_other 1 hbx6
    have hby2 := bddMatches_mkVar 2 hbx6.1 1
    have hby2_8 := bddMatches_andBDD_other 2 by2 .bddTrue hby2
    have hbx8 := bddMatches_andBDD_other 2 by2 .bddTrue hbx7
    have hpB2 := bddMatches_andBDD (bddMatches_bddNot hby2_8) (bddMatches_bddTrue 2 hby2_8.1)
    have hbx9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hbx8
    have hpB2_10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hpB2
    have hbx10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hbx9
    have hqB2 := bddMatches_andBDD (bddMatches_bddNot hbx10) hpB2_10
    refine ⟨hqB2.1, hqB2.2.1, fun env he ↦ ?_⟩
    rw [hqB2.2.2 env he]; simp
  · have hbx1 : BDDMatches 2 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 2 isValidMgr_nil 0
    have hbx2 := bddMatches_mkVar_other 1 hbx1
    have hby1 := bddMatches_mkVar 2 hbx1.1 1
    have hby1_3 := bddMatches_andBDD_other 2 by1 .bddTrue hby1
    have hbx3 := bddMatches_andBDD_other 2 by1 .bddTrue hbx2
    have hpG1 := bddMatches_andBDD (bddMatches_bddNot hby1_3) (bddMatches_bddTrue 2 hby1_3.1)
    have hbx4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hbx3
    have hpG1_5 := bddMatches_andBDD_other 2 bx pR1.1 hpG1
    have hbx5 := bddMatches_andBDD_other 2 bx pR1.1 hbx4
    have hqG1 := bddMatches_andBDD hbx5 hpG1_5
    have hqG1_7 := bddMatches_mkVar_other 1 hqG1
    have hqG1_8 := bddMatches_andBDD_other 2 by2 .bddTrue hqG1_7
    have hqG1_9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hqG1_8
    have hqG1_10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hqG1_9
    let w := intervalWeights depStFin
    have hw0 : (w 0).1 + (w 0).2 = 1 := by
      ext <;> simp [w, intervalWeights_def, depStFin]
    have hw0_val : w 0 = (⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹⟩, ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹⟩) := by
      simp only [w, intervalWeights_def, depStFin, List.find?_cons, decide_true]
      ext <;> norm_num
    have hw1_val : w 1 = (⟨0, 1⟩, ⟨0, 1⟩) := by
      simp [w, intervalWeights_def, depStFin]
    rw [wmc_andBDD_other w _ 2 _ _ hqG1_10.2.1,
        wmc_andBDD_other w _ 2 _ _ hqG1_9.2.1,
        wmc_andBDD_other w _ 2 _ _ hqG1_8.2.1,
        wmc_andBDD_other w _ 2 _ _ hqG1_7.2.1,
        wmc_mkVar_other w _ 1 hqG1.2.1]
    rw [wmc_andBDD_two w hw0 hbx5 hpG1_5]
    simp only [hw0_val, hw1_val]
    ext <;> norm_num
  · have hbx1 : BDDMatches 2 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 2 isValidMgr_nil 0
    have hbx2 := bddMatches_mkVar_other 1 hbx1
    have hbx3 := bddMatches_andBDD_other 2 by1 .bddTrue hbx2
    have hbx4 := bddMatches_andBDD_other 2 (bddNot by1) .bddTrue hbx3
    have hbx5 := bddMatches_andBDD_other 2 bx pR1.1 hbx4
    have hbx6 := bddMatches_andBDD_other 2 bx pG1.1 hbx5
    have hbx7 := bddMatches_mkVar_other 1 hbx6
    have hby2 := bddMatches_mkVar 2 hbx6.1 1
    have hby2_8 := bddMatches_andBDD_other 2 by2 .bddTrue hby2
    have hbx8 := bddMatches_andBDD_other 2 by2 .bddTrue hbx7
    have hpB2 := bddMatches_andBDD (bddMatches_bddNot hby2_8) (bddMatches_bddTrue 2 hby2_8.1)
    have hbx9 := bddMatches_andBDD_other 2 (bddNot by2) .bddTrue hbx8
    have hpB2_10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hpB2
    have hbx10 := bddMatches_andBDD_other 2 (bddNot bx) pR2.1 hbx9
    let w := intervalWeights depStFin
    have hw0 : (w 0).1 + (w 0).2 = 1 := by
      ext <;> simp [w, intervalWeights_def, depStFin]
    have hw0_val : w 0 = (⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹⟩, ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹⟩) := by
      simp only [w, intervalWeights_def, depStFin, List.find?_cons, decide_true]
      ext <;> norm_num
    have hw1_val : w 1 = (⟨0, 1⟩, ⟨0, 1⟩) := by
      simp [w, intervalWeights_def, depStFin]
    rw [wmc_andBDD_two w hw0 (bddMatches_bddNot hbx10) hpB2_10]
    simp only [hw0_val, hw1_val]
    ext <;> norm_num

private lemma compile_independent_char :
    let (indW, indSt) := compile independent
    indSt.nextVar = 3 ∧
      indSt.probWeights = [(0, (2 : ℝ)⁻¹)] ∧
      indSt.knightVars = [("a2", 2), ("a1", 1)] ∧
      ∃ r1 r2 g1 g2 r3 b1 r4 b2,
        indW = [(.R, r1), (.R, r2), (.G, g1), (.G, g2),
                (.R, r3), (.B, b1), (.R, r4), (.B, b2)] ∧
        BDDMatches 3 indSt.mgr r1 (fun env ↦ env 0 && (env 1 && env 2)) ∧
        BDDMatches 3 indSt.mgr r2 (fun env ↦ env 0 && (env 1 && !(env 2))) ∧
        BDDMatches 3 indSt.mgr r3 (fun env ↦ !(env 0) && (env 1 && env 2)) ∧
        BDDMatches 3 indSt.mgr r4 (fun env ↦ !(env 0) && (!(env 1) && env 2)) := by
  have h12 : ("a1" : KnightName) ≠ "a2" := ne_a1_a2
  have h21 : ("a2" : KnightName) ≠ "a1" := h12.symm
  let mgr1 := (mkVar [] 0).2
  let bx := (mkVar [] 0).1
  let st1 : CompileState := ⟨mgr1, 1, [(0, (2 : ℝ)⁻¹)], []⟩
  let mgr2 := (mkVar mgr1 1).2
  let ba1 := (mkVar mgr1 1).1
  let st2 : CompileState := ⟨mgr2, 2, [(0, (2 : ℝ)⁻¹)], [("a1", 1)]⟩
  let mgr3 := (mkVar mgr2 2).2
  let ba2_1 := (mkVar mgr2 2).1
  let pTT1 := andBDD mgr3 3 ba2_1 .bddTrue
  let pTT2 := andBDD pTT1.2 3 (bddNot ba2_1) .bddTrue
  let qTT1 := andBDD pTT2.2 3 ba1 pTT1.1
  let qTT2 := andBDD qTT1.2 3 ba1 pTT2.1
  let mgr4 := (mkVar qTT2.2 2).2
  let ba2_2 := (mkVar qTT2.2 2).1
  let pTF1 := andBDD mgr4 3 ba2_2 .bddTrue
  let pTF2 := andBDD pTF1.2 3 (bddNot ba2_2) .bddTrue
  let qTF1 := andBDD pTF2.2 3 (bddNot ba1) pTF1.1
  let qTF2 := andBDD qTF1.2 3 (bddNot ba1) pTF2.1
  let r1 := andBDD qTF2.2 3 bx qTT1.1
  let r2 := andBDD r1.2 3 bx qTT2.1
  let g1 := andBDD r2.2 3 bx qTF1.1
  let g2 := andBDD g1.2 3 bx qTF2.1
  let mgr5 := (mkVar g2.2 1).2
  let ba1' := (mkVar g2.2 1).1
  let mgr6 := (mkVar mgr5 2).2
  let ba2_3 := (mkVar mgr5 2).1
  let pFT1 := andBDD mgr6 3 ba2_3 .bddTrue
  let pFT2 := andBDD pFT1.2 3 (bddNot ba2_3) .bddTrue
  let qFT1 := andBDD pFT2.2 3 ba1' pFT1.1
  let qFT2 := andBDD qFT1.2 3 ba1' pFT2.1
  let mgr7 := (mkVar qFT2.2 2).2
  let ba2_4 := (mkVar qFT2.2 2).1
  let pFF1 := andBDD mgr7 3 ba2_4 .bddTrue
  let pFF2 := andBDD pFF1.2 3 (bddNot ba2_4) .bddTrue
  let qFF1 := andBDD pFF2.2 3 (bddNot ba1') pFF1.1
  let qFF2 := andBDD qFF1.2 3 (bddNot ba1') pFF2.1
  let r3 := andBDD qFF2.2 3 (bddNot bx) qFT1.1
  let b1 := andBDD r3.2 3 (bddNot bx) qFT2.1
  let r4 := andBDD b1.2 3 (bddNot bx) qFF1.1
  let b2 := andBDD r4.2 3 (bddNot bx) qFF2.1
  let indStFin : CompileState := ⟨b2.2, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩
  have hcomp : compile independent =
      ([(.R, r1.1), (.R, r2.1), (.G, g1.1), (.G, g2.1),
        (.R, r3.1), (.B, b1.1), (.R, r4.1), (.B, b2.1)], indStFin) := by
    have hm12 : mergeGrades ["a1"] ["a2"] = some ["a1", "a2"] := by
      have hlt : ("a1" : KnightName) < "a2" := by rw [String.lt_iff_toList_lt]; decide
      simp only [mergeGrades_cons_cons, mergeGrades_nil_left, hlt, ↓reduceIte, Option.map_some]
    rw [compile_def, independent_def hm12, bindG_def, flip_def, compileImp_impBind]
    have hflip : compileImp none initCompileState (Imp.impFlip (1 / 2)) =
        ([(true, bx), (false, bddNot bx)], st1) := by
      simp [compileImp_impFlip, flipVar_def, initCompileState_def, clamp01_inv_two, bx, st1, mgr1]
    rw [hflip]
    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte, bindG_def]
    rw [compileImp_impBind]
    rw [show knight "a1" = Imp.impKnight "a1" from knight_def "a1"]
    rw [compileImp_none_impKnight]
    have hkv1 : knightVar st1 "a1" = (ba1, st2) := by
      simp [knightVar_def, st1, ba1, mgr2, st2]
    rw [hkv1]
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append, ↓reduceIte]
    rw [compileImp_knight_const st2 "a2" Three.R]
    have hkv2 : knightVar st2 "a2" =
        (ba2_1, ⟨mgr3, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩) := by
      simp [knightVar_def, st2, h12, ba2_1, mgr3]
    rw [hkv2]
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append,
      Bool.false_eq_true, ↓reduceIte]
    rw [compileImp_knight_const ⟨qTT2.2, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩
      "a2" Three.G]
    have hkv3 : knightVar ⟨qTT2.2, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩ "a2" =
        (ba2_2, ⟨mgr4, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩) := by
      simp [knightVar_def, ba2_2, mgr4]
    rw [hkv3]
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
    rw [compileImp_impBind, compileImp_none_impKnight]
    have hkv4 : knightVar ⟨g2.2, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩ "a1" =
        (ba1', ⟨mgr5, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩) := by
      simp [knightVar_def, h21, ba1', mgr5]
    rw [hkv4]
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append]
    rw [compileImp_knight_ret ⟨mgr5, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩
      "a2" Three.R Three.B]
    have hkv5 : knightVar ⟨mgr5, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩ "a2" =
        (ba2_3, ⟨mgr6, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩) := by
      simp [knightVar_def, ba2_3, mgr6]
    rw [hkv5]
    simp only [List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append]
    rw [compileImp_knight_ret ⟨qFT2.2, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩
      "a2" Three.R Three.B]
    have hkv6 : knightVar ⟨qFT2.2, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩ "a2" =
        (ba2_4, ⟨mgr7, 3, [(0, (2 : ℝ)⁻¹)], [("a2", 2), ("a1", 1)]⟩) := by
      simp [knightVar_def, ba2_4, mgr7]
    rw [hkv6]
    rfl
  rw [hcomp]
  dsimp only
  refine ⟨rfl, rfl, rfl, r1.1, r2.1, g1.1, g2.1, r3.1, b1.1, r4.1, b2.1, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    have hbx_1 : BDDMatches 3 mgr1 bx (fun env ↦ env 0) := bddMatches_mkVar 3 isValidMgr_nil 0
    have hba1_2 : BDDMatches 3 mgr2 ba1 (fun env ↦ env 1) := bddMatches_mkVar 3 hbx_1.1 1
    have hbx_2 := bddMatches_mkVar_other 1 hbx_1
    have hba2_1_3 : BDDMatches 3 mgr3 ba2_1 (fun env ↦ env 2) := bddMatches_mkVar 3 hbx_2.1 2
    have hba1_3 := bddMatches_mkVar_other 2 hba1_2
    have hbx_3 := bddMatches_mkVar_other 2 hbx_2
    have hpTT1 := bddMatches_andBDD hba2_1_3 (bddMatches_bddTrue 3 hba2_1_3.1)
    have hba2_1_4 := bddMatches_andBDD_other 3 ba2_1 .bddTrue hba2_1_3
    have hba1_4 := bddMatches_andBDD_other 3 ba2_1 .bddTrue hba1_3
    have hbx_4 := bddMatches_andBDD_other 3 ba2_1 .bddTrue hbx_3
    have hpTT2 := bddMatches_andBDD (bddMatches_bddNot hba2_1_4) (bddMatches_bddTrue 3 hba2_1_4.1)
    have hpTT1_5 := bddMatches_andBDD_other 3 (bddNot ba2_1) .bddTrue hpTT1
    have hba1_5 := bddMatches_andBDD_other 3 (bddNot ba2_1) .bddTrue hba1_4
    have hbx_5 := bddMatches_andBDD_other 3 (bddNot ba2_1) .bddTrue hbx_4
    have hqTT1 := bddMatches_andBDD hba1_5 hpTT1_5
    have hpTT2_6 := bddMatches_andBDD_other 3 ba1 pTT1.1 hpTT2
    have hba1_6 := bddMatches_andBDD_other 3 ba1 pTT1.1 hba1_5
    have hbx_6 := bddMatches_andBDD_other 3 ba1 pTT1.1 hbx_5
    have hqTT2 := bddMatches_andBDD hba1_6 hpTT2_6
    have hqTT1_7 := bddMatches_andBDD_other 3 ba1 pTT2.1 hqTT1
    have hbx_7 := bddMatches_andBDD_other 3 ba1 pTT2.1 hbx_6
    have hqTT1_8 := bddMatches_mkVar_other 2 hqTT1_7
    have hqTT2_8 := bddMatches_mkVar_other 2 hqTT2
    have hbx_8 := bddMatches_mkVar_other 2 hbx_7
    have hqTT1_9 := bddMatches_andBDD_other 3 ba2_2 .bddTrue hqTT1_8
    have hqTT2_9 := bddMatches_andBDD_other 3 ba2_2 .bddTrue hqTT2_8
    have hbx_9 := bddMatches_andBDD_other 3 ba2_2 .bddTrue hbx_8
    have hqTT1_10 := bddMatches_andBDD_other 3 (bddNot ba2_2) .bddTrue hqTT1_9
    have hqTT2_10 := bddMatches_andBDD_other 3 (bddNot ba2_2) .bddTrue hqTT2_9
    have hbx_10 := bddMatches_andBDD_other 3 (bddNot ba2_2) .bddTrue hbx_9
    have hqTT1_11 := bddMatches_andBDD_other 3 (bddNot ba1) pTF1.1 hqTT1_10
    have hqTT2_11 := bddMatches_andBDD_other 3 (bddNot ba1) pTF1.1 hqTT2_10
    have hbx_11 := bddMatches_andBDD_other 3 (bddNot ba1) pTF1.1 hbx_10
    have hqTT1_12 := bddMatches_andBDD_other 3 (bddNot ba1) pTF2.1 hqTT1_11
    have hqTT2_12 := bddMatches_andBDD_other 3 (bddNot ba1) pTF2.1 hqTT2_11
    have hbx_12 := bddMatches_andBDD_other 3 (bddNot ba1) pTF2.1 hbx_11
    have hr1 := bddMatches_andBDD hbx_12 hqTT1_12
    have hqTT2_13 := bddMatches_andBDD_other 3 bx qTT1.1 hqTT2_12
    have hbx_13 := bddMatches_andBDD_other 3 bx qTT1.1 hbx_12
    have hr2 := bddMatches_andBDD hbx_13 hqTT2_13
    have hr1_14 := bddMatches_andBDD_other 3 bx qTT2.1 hr1
    have hbx_14 := bddMatches_andBDD_other 3 bx qTT2.1 hbx_13
    have hr1_15 := bddMatches_andBDD_other 3 bx qTF1.1 hr1_14
    have hr2_15 := bddMatches_andBDD_other 3 bx qTF1.1 hr2
    have hbx_15 := bddMatches_andBDD_other 3 bx qTF1.1 hbx_14
    have hr1_16 := bddMatches_andBDD_other 3 bx qTF2.1 hr1_15
    have hr2_16 := bddMatches_andBDD_other 3 bx qTF2.1 hr2_15
    have hbx_16 := bddMatches_andBDD_other 3 bx qTF2.1 hbx_15
    have hba1'_17 := bddMatches_mkVar 3 hbx_16.1 1
    have hr1_17 := bddMatches_mkVar_other 1 hr1_16
    have hr2_17 := bddMatches_mkVar_other 1 hr2_16
    have hbx_17 := bddMatches_mkVar_other 1 hbx_16
    have hba2_3_18 := bddMatches_mkVar 3 hbx_17.1 2
    have hba1'_18 := bddMatches_mkVar_other 2 hba1'_17
    have hr1_18 := bddMatches_mkVar_other 2 hr1_17
    have hr2_18 := bddMatches_mkVar_other 2 hr2_17
    have hbx_18 := bddMatches_mkVar_other 2 hbx_17
    have hpFT1 := bddMatches_andBDD hba2_3_18 (bddMatches_bddTrue 3 hba2_3_18.1)
    have hba1'_19 := bddMatches_andBDD_other 3 ba2_3 .bddTrue hba1'_18
    have hr1_19 := bddMatches_andBDD_other 3 ba2_3 .bddTrue hr1_18
    have hr2_19 := bddMatches_andBDD_other 3 ba2_3 .bddTrue hr2_18
    have hbx_19 := bddMatches_andBDD_other 3 ba2_3 .bddTrue hbx_18
    have hpFT1_20 := bddMatches_andBDD_other 3 (bddNot ba2_3) .bddTrue hpFT1
    have hba1'_20 := bddMatches_andBDD_other 3 (bddNot ba2_3) .bddTrue hba1'_19
    have hr1_20 := bddMatches_andBDD_other 3 (bddNot ba2_3) .bddTrue hr1_19
    have hr2_20 := bddMatches_andBDD_other 3 (bddNot ba2_3) .bddTrue hr2_19
    have hbx_20 := bddMatches_andBDD_other 3 (bddNot ba2_3) .bddTrue hbx_19
    have hqFT1 := bddMatches_andBDD hba1'_20 hpFT1_20
    have hba1'_21 := bddMatches_andBDD_other 3 ba1' pFT1.1 hba1'_20
    have hr1_21 := bddMatches_andBDD_other 3 ba1' pFT1.1 hr1_20
    have hr2_21 := bddMatches_andBDD_other 3 ba1' pFT1.1 hr2_20
    have hbx_21 := bddMatches_andBDD_other 3 ba1' pFT1.1 hbx_20
    have hqFT1_22 := bddMatches_andBDD_other 3 ba1' pFT2.1 hqFT1
    have hba1'_22 := bddMatches_andBDD_other 3 ba1' pFT2.1 hba1'_21
    have hr1_22 := bddMatches_andBDD_other 3 ba1' pFT2.1 hr1_21
    have hr2_22 := bddMatches_andBDD_other 3 ba1' pFT2.1 hr2_21
    have hbx_22 := bddMatches_andBDD_other 3 ba1' pFT2.1 hbx_21
    have hba2_4_23 := bddMatches_mkVar 3 hbx_22.1 2
    have hqFT1_23 := bddMatches_mkVar_other 2 hqFT1_22
    have hba1'_23 := bddMatches_mkVar_other 2 hba1'_22
    have hr1_23 := bddMatches_mkVar_other 2 hr1_22
    have hr2_23 := bddMatches_mkVar_other 2 hr2_22
    have hbx_23 := bddMatches_mkVar_other 2 hbx_22
    have hpFF1 := bddMatches_andBDD hba2_4_23 (bddMatches_bddTrue 3 hba2_4_23.1)
    have hqFT1_24 := bddMatches_andBDD_other 3 ba2_4 .bddTrue hqFT1_23
    have hba1'_24 := bddMatches_andBDD_other 3 ba2_4 .bddTrue hba1'_23
    have hr1_24 := bddMatches_andBDD_other 3 ba2_4 .bddTrue hr1_23
    have hr2_24 := bddMatches_andBDD_other 3 ba2_4 .bddTrue hr2_23
    have hbx_24 := bddMatches_andBDD_other 3 ba2_4 .bddTrue hbx_23
    have hpFF1_25 := bddMatches_andBDD_other 3 (bddNot ba2_4) .bddTrue hpFF1
    have hqFT1_25 := bddMatches_andBDD_other 3 (bddNot ba2_4) .bddTrue hqFT1_24
    have hba1'_25 := bddMatches_andBDD_other 3 (bddNot ba2_4) .bddTrue hba1'_24
    have hr1_25 := bddMatches_andBDD_other 3 (bddNot ba2_4) .bddTrue hr1_24
    have hr2_25 := bddMatches_andBDD_other 3 (bddNot ba2_4) .bddTrue hr2_24
    have hbx_25 := bddMatches_andBDD_other 3 (bddNot ba2_4) .bddTrue hbx_24
    have hqFF1 := bddMatches_andBDD (bddMatches_bddNot hba1'_25) hpFF1_25
    have hqFT1_26 := bddMatches_andBDD_other 3 (bddNot ba1') pFF1.1 hqFT1_25
    have hr1_26 := bddMatches_andBDD_other 3 (bddNot ba1') pFF1.1 hr1_25
    have hr2_26 := bddMatches_andBDD_other 3 (bddNot ba1') pFF1.1 hr2_25
    have hbx_26 := bddMatches_andBDD_other 3 (bddNot ba1') pFF1.1 hbx_25
    have hqFF1_27 := bddMatches_andBDD_other 3 (bddNot ba1') pFF2.1 hqFF1
    have hqFT1_27 := bddMatches_andBDD_other 3 (bddNot ba1') pFF2.1 hqFT1_26
    have hr1_27 := bddMatches_andBDD_other 3 (bddNot ba1') pFF2.1 hr1_26
    have hr2_27 := bddMatches_andBDD_other 3 (bddNot ba1') pFF2.1 hr2_26
    have hbx_27 := bddMatches_andBDD_other 3 (bddNot ba1') pFF2.1 hbx_26
    have hr3 := bddMatches_andBDD (bddMatches_bddNot hbx_27) hqFT1_27
    have hqFF1_28 := bddMatches_andBDD_other 3 (bddNot bx) qFT1.1 hqFF1_27
    have hr1_28 := bddMatches_andBDD_other 3 (bddNot bx) qFT1.1 hr1_27
    have hr2_28 := bddMatches_andBDD_other 3 (bddNot bx) qFT1.1 hr2_27
    have hbx_28 := bddMatches_andBDD_other 3 (bddNot bx) qFT1.1 hbx_27
    have hqFF1_29 := bddMatches_andBDD_other 3 (bddNot bx) qFT2.1 hqFF1_28
    have hr3_29 := bddMatches_andBDD_other 3 (bddNot bx) qFT2.1 hr3
    have hr1_29 := bddMatches_andBDD_other 3 (bddNot bx) qFT2.1 hr1_28
    have hr2_29 := bddMatches_andBDD_other 3 (bddNot bx) qFT2.1 hr2_28
    have hbx_29 := bddMatches_andBDD_other 3 (bddNot bx) qFT2.1 hbx_28
    have hr4 := bddMatches_andBDD (bddMatches_bddNot hbx_29) hqFF1_29
    have hr3_30 := bddMatches_andBDD_other 3 (bddNot bx) qFF1.1 hr3_29
    have hr1_30 := bddMatches_andBDD_other 3 (bddNot bx) qFF1.1 hr1_29
    have hr2_30 := bddMatches_andBDD_other 3 (bddNot bx) qFF1.1 hr2_29
    have hr4_31 := bddMatches_andBDD_other 3 (bddNot bx) qFF2.1 hr4
    have hr3_31 := bddMatches_andBDD_other 3 (bddNot bx) qFF2.1 hr3_30
    have hr1_31 := bddMatches_andBDD_other 3 (bddNot bx) qFF2.1 hr1_30
    have hr2_31 := bddMatches_andBDD_other 3 (bddNot bx) qFF2.1 hr2_30
    first
    | exact ⟨hr1_31.1, hr1_31.2.1, fun env he ↦ by rw [hr1_31.2.2 env he]; simp⟩
    | exact ⟨hr2_31.1, hr2_31.2.1, fun env he ↦ by rw [hr2_31.2.2 env he]; simp⟩
    | exact ⟨hr3_31.1, hr3_31.2.1, fun env he ↦ by rw [hr3_31.2.2 env he]; simp⟩
    | exact ⟨hr4_31.1, hr4_31.2.1, fun env he ↦ by rw [hr4_31.2.2 env he]; simp⟩

private lemma sum_fin_succ_bool {S : Type*} [AddCommMonoid S] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → S) :
    (∑ α : Fin (n + 1) → Bool, f α) =
      (∑ α : Fin n → Bool, f (Fin.cons true α)) +
      (∑ α : Fin n → Bool, f (Fin.cons false α)) := by
  have heq : (∑ α : Fin (n + 1) → Bool, f α) =
      ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
    (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool))
      (fun p : Bool × (Fin n → Bool) ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl)).symm
  rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]

private lemma sum_fin_zero_bool {S : Type*} [AddCommMonoid S] (f : (Fin 0 → Bool) → S) :
    (∑ α : Fin 0 → Bool, f α) = f finZeroElim :=
  Fintype.sum_unique f

private lemma wmc_of_bddMatches_two (w : SemiringWeights ℝ)
    (hw1 : ∀ i < 2, (w i).1 + (w i).2 = 1) {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {b : BDD} (hord : IsOrderedAbove mgr hmgr 0 2 b) {f : (VarLabel → Bool) → Bool}
    (hf : BDDMatches 2 mgr b f) :
    wmc w mgr b =
      (if f (fun u ↦ decide (u = 0 ∨ u = 1)) then (w 0).2 * (w 1).2 else 0) +
      (if f (fun u ↦ decide (u = 0)) then (w 0).2 * (w 1).1 else 0) +
      (if f (fun u ↦ decide (u = 1)) then (w 0).1 * (w 1).2 else 0) +
      (if f (fun _ ↦ false) then (w 0).1 * (w 1).1 else 0) := by
  rw [wmc_eq_sum_assignments w hw1 hord]
  have hpt : ∀ α : Fin 2 → Bool,
      (if evalBDD mgr b (extendAssign α) then assignmentWeight w 2 α else 0) =
      if f (extendAssign α) then assignmentWeight w 2 α else 0 := fun α ↦ by
    rw [hf.2.2 (extendAssign α) fun u hu ↦ extendAssign_of_le α hu]
  simp_rw [hpt, sum_fin_succ_bool, sum_fin_zero_bool]
  have h00 : extendAssign (Fin.cons false (Fin.cons false finZeroElim)) = fun _ ↦ false := by
    funext u
    match u with
    | 0 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | 1 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | k + 2 => rw [extendAssign_of_le _ (Nat.le_add_left 2 k)]
  have h01 : extendAssign (Fin.cons false (Fin.cons true finZeroElim)) =
      fun u ↦ decide (u = 1) := by
    funext u
    match u with
    | 0 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | 1 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | k + 2 =>
      rw [extendAssign_of_le _ (Nat.le_add_left 2 k)]
      have hne : k + 2 ≠ 1 := Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ k))
      simp [hne]
  have h10 : extendAssign (Fin.cons true (Fin.cons false finZeroElim)) =
      fun u ↦ decide (u = 0) := by
    funext u
    match u with
    | 0 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | 1 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | k + 2 =>
      rw [extendAssign_of_le _ (Nat.le_add_left 2 k)]
      simp [Nat.add_eq_zero_iff]
  have h11 : extendAssign (Fin.cons true (Fin.cons true finZeroElim)) =
      fun u ↦ decide (u = 0 ∨ u = 1) := by
    funext u
    match u with
    | 0 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | 1 => rw [extendAssign_of_lt _ (by decide)]; rfl
    | k + 2 =>
      rw [extendAssign_of_le _ (Nat.le_add_left 2 k)]
      have hne1 : k + 2 ≠ 1 := Nat.ne_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ k))
      simp [hne1]
  rw [h00, h01, h10, h11]
  simp only [assignmentWeight_def, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, mul_one, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma extendAssign_fin3_eq (b0 b1 b2 : Bool) :
    extendAssign (Fin.cons b0 (Fin.cons b1 (Fin.cons b2 finZeroElim))) =
      fun u ↦ match u with | 0 => b0 | 1 => b1 | 2 => b2 | _ + 3 => false := by
  funext u
  match u with
  | 0 => rw [extendAssign_of_lt _ (by decide)]; rfl
  | 1 => rw [extendAssign_of_lt _ (by decide)]; rfl
  | 2 => rw [extendAssign_of_lt _ (by decide)]; rfl
  | k + 3 => rw [extendAssign_of_le _ (Nat.le_add_left 3 k)]

private lemma fin3_eval (b0 b1 b2 : Bool) :
    (Fin.cons b0 (Fin.cons b1 (Fin.cons b2 finZeroElim)) : Fin 3 → Bool) 0 = b0 ∧
    (Fin.cons b0 (Fin.cons b1 (Fin.cons b2 finZeroElim)) : Fin 3 → Bool) 1 = b1 ∧
    (Fin.cons b0 (Fin.cons b1 (Fin.cons b2 finZeroElim)) : Fin 3 → Bool) 2 = b2 :=
  ⟨rfl, rfl, rfl⟩

private lemma wmc_of_bddMatches_three (w : SemiringWeights ℝ)
    (hw1 : ∀ i < 3, (w i).1 + (w i).2 = 1) {mgr : BDDManager} {hmgr : IsValidMgr mgr}
    {b : BDD} (hord : IsOrderedAbove mgr hmgr 0 3 b) {f : (VarLabel → Bool) → Bool}
    (hf : BDDMatches 3 mgr b f) :
    wmc w mgr b =
      ∑ α : Fin 3 → Bool,
        if f (extendAssign α) then
          (if α 0 then (w 0).2 else (w 0).1) *
          (if α 1 then (w 1).2 else (w 1).1) *
          (if α 2 then (w 2).2 else (w 2).1)
        else 0 := by
  rw [wmc_eq_sum_assignments w hw1 hord]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hf.2.2 (extendAssign α) fun u hu ↦ extendAssign_of_le α hu]
  simp only [assignmentWeight_def, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Fin.val_zero, Fin.val_succ, Nat.zero_add, mul_one, mul_assoc]
  rfl

/-- Figure 3 BDD characterization (`pearl.tex:799-839`): for outcome `.R` of `dependent`, the
compiled world guards evaluate to the single Knightian variable `a₁` (independent of flip `x`) with
continuous WMC `clamp01 (θ "a1")`; for `independent`, they evaluate to `if env 0 then env 1 else
env 2` with continuous WMC `(1/2) * clamp01 (θ "a1") + (1/2) * clamp01 (θ "a2")`. -/
theorem fig3_bdd_R_characterization (env : VarLabel → Bool) (θ : KnightName → ℝ) :
    let (depW, depSt) := compile dependent
    let (indW, indSt) := compile independent
    ("a1", 1) ∈ depSt.knightVars ∧
      (depW.filter fun w ↦ decide (w.1 = .R)).any (fun w ↦ evalBDD depSt.mgr w.2 env) = env 1 ∧
      ((depW.filter fun w ↦ decide (w.1 = .R)).map fun w ↦
        wmc (continuousRealWeights depSt θ) depSt.mgr w.2).sum = clamp01 (θ "a1") ∧
    (0, 1 / 2) ∈ indSt.probWeights ∧ ("a1", 1) ∈ indSt.knightVars ∧
      ("a2", 2) ∈ indSt.knightVars ∧
      (indW.filter fun w ↦ decide (w.1 = .R)).any (fun w ↦ evalBDD indSt.mgr w.2 env) =
        (if env 0 then env 1 else env 2) ∧
      ((indW.filter fun w ↦ decide (w.1 = .R)).map fun w ↦
        wmc (continuousRealWeights indSt θ) indSt.mgr w.2).sum =
        (1 / 2) * clamp01 (θ "a1") + (1 / 2) * clamp01 (θ "a2") := by
  have h12 : ("a1" : KnightName) ≠ "a2" := ne_a1_a2
  have h21 : ("a2" : KnightName) ≠ "a1" := h12.symm
  have hdep := compile_dependent_char
  have hind := compile_independent_char
  have hdep_ord := compile_isOrderedBDD dependent
  have hind_ord := compile_isOrderedBDD independent
  dsimp only at hdep hind hdep_ord hind_ord ⊢
  rcases hdep with ⟨hd_nv, hd_pw, hd_kv, gR1, gG, gR2, gB, hd_eq, hgR1, _, hgR2, _, _, _⟩
  rcases hind with ⟨hi_nv, hi_pw, hi_kv, r1, r2, g1, g2, r3, b1, r4, b2, hi_eq,
    hr1, hr2, hr3, hr4⟩
  have hmem_dep : ("a1", 1) ∈ (compile dependent).2.knightVars := by rw [hd_kv]; simp
  have hmem_ind_p : (0, (1 / 2 : ℝ)) ∈ (compile independent).2.probWeights := by
    rw [hi_pw]; norm_num
  have hmem_ind_a1 : ("a1", 1) ∈ (compile independent).2.knightVars := by rw [hi_kv]; simp
  have hmem_ind_a2 : ("a2", 2) ∈ (compile independent).2.knightVars := by rw [hi_kv]; simp
  let env2 : VarLabel → Bool := fun u ↦ if u < 2 then env u else false
  let env3 : VarLabel → Bool := fun u ↦ if u < 3 then env u else false
  have hgR1_ord : IsOrderedAbove (compile dependent).2.mgr hdep_ord.1.validMgr 0 2 gR1 := by
    have hm := (hdep_ord.2 (.R, gR1) (by rw [hd_eq]; simp)).2
    rcases hm with ⟨hvm, hbdd⟩
    rw [← hd_nv]
    exact isOrderedAbove_of_isOrderedBDD hbdd
  have hgR2_ord : IsOrderedAbove (compile dependent).2.mgr hdep_ord.1.validMgr 0 2 gR2 := by
    have hm := (hdep_ord.2 (.R, gR2) (by rw [hd_eq]; simp)).2
    rcases hm with ⟨hvm, hbdd⟩
    rw [← hd_nv]
    exact isOrderedAbove_of_isOrderedBDD hbdd
  have hr1_ord : IsOrderedAbove (compile independent).2.mgr hind_ord.1.validMgr 0 3 r1 := by
    have hm := (hind_ord.2 (.R, r1) (by rw [hi_eq]; simp)).2
    rcases hm with ⟨hvm, hbdd⟩
    rw [← hi_nv]
    exact isOrderedAbove_of_isOrderedBDD hbdd
  have hr2_ord : IsOrderedAbove (compile independent).2.mgr hind_ord.1.validMgr 0 3 r2 := by
    have hm := (hind_ord.2 (.R, r2) (by rw [hi_eq]; simp)).2
    rcases hm with ⟨hvm, hbdd⟩
    rw [← hi_nv]
    exact isOrderedAbove_of_isOrderedBDD hbdd
  have hr3_ord : IsOrderedAbove (compile independent).2.mgr hind_ord.1.validMgr 0 3 r3 := by
    have hm := (hind_ord.2 (.R, r3) (by rw [hi_eq]; simp)).2
    rcases hm with ⟨hvm, hbdd⟩
    rw [← hi_nv]
    exact isOrderedAbove_of_isOrderedBDD hbdd
  have hr4_ord : IsOrderedAbove (compile independent).2.mgr hind_ord.1.validMgr 0 3 r4 := by
    have hm := (hind_ord.2 (.R, r4) (by rw [hi_eq]; simp)).2
    rcases hm with ⟨hvm, hbdd⟩
    rw [← hi_nv]
    exact isOrderedAbove_of_isOrderedBDD hbdd
  have hfilt_dep : (([(.R, gR1), (.G, gG), (.R, gR2), (.B, gB)] : List (World Three)).filter
      fun w ↦ decide (w.1 = .R)) = [(.R, gR1), (.R, gR2)] := rfl
  have hfilt_ind : (([(.R, r1), (.R, r2), (.G, g1), (.G, g2),
      (.R, r3), (.B, b1), (.R, r4), (.B, b2)] : List (World Three)).filter
      fun w ↦ decide (w.1 = .R)) =
      [(.R, r1), (.R, r2), (.R, r3), (.R, r4)] := rfl
  refine ⟨hmem_dep, ?_, ?_, hmem_ind_p, hmem_ind_a1, hmem_ind_a2, ?_, ?_⟩
  · rw [hd_eq, hfilt_dep]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalBDD_congr_of_isOrderedAbove hgR1_ord (env₁ := env) (env₂ := env2)
          (fun v _ hv ↦ by simp only [env2, hv, ↓reduceIte]),
        evalBDD_congr_of_isOrderedAbove hgR2_ord (env₁ := env) (env₂ := env2)
          (fun v _ hv ↦ by simp only [env2, hv, ↓reduceIte]),
        hgR1.2.2 env2 (fun u hu ↦ by
          dsimp only [env2]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)),
        hgR2.2.2 env2 (fun u hu ↦ by
          dsimp only [env2]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu))]
    simp only [env2, show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide, ↓reduceIte]
    cases env 0 <;> cases env 1 <;> rfl
  · rw [hd_eq, hfilt_dep]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [wmc_of_bddMatches_two (continuousRealWeights (compile dependent).2 θ)
          (fun i _ ↦ continuousRealWeights_sum_one _ θ i) hgR1_ord hgR1,
        wmc_of_bddMatches_two (continuousRealWeights (compile dependent).2 θ)
          (fun i _ ↦ continuousRealWeights_sum_one _ θ i) hgR2_ord hgR2]
    have hw0 : continuousRealWeights (compile dependent).2 θ 0 = (1 - (2 : ℝ)⁻¹, (2 : ℝ)⁻¹) := by
      simp [continuousRealWeights_def, hd_pw]
    have hw1 : continuousRealWeights (compile dependent).2 θ 1 =
        (1 - clamp01 (θ "a1"), clamp01 (θ "a1")) := by
      simp [continuousRealWeights_def, hd_pw, hd_kv]
    simp [hw0, hw1]; ring
  · rw [hi_eq, hfilt_ind]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalBDD_congr_of_isOrderedAbove hr1_ord (env₁ := env) (env₂ := env3)
          (fun v _ hv ↦ by simp only [env3, hv, ↓reduceIte]),
        evalBDD_congr_of_isOrderedAbove hr2_ord (env₁ := env) (env₂ := env3)
          (fun v _ hv ↦ by simp only [env3, hv, ↓reduceIte]),
        evalBDD_congr_of_isOrderedAbove hr3_ord (env₁ := env) (env₂ := env3)
          (fun v _ hv ↦ by simp only [env3, hv, ↓reduceIte]),
        evalBDD_congr_of_isOrderedAbove hr4_ord (env₁ := env) (env₂ := env3)
          (fun v _ hv ↦ by simp only [env3, hv, ↓reduceIte]),
        hr1.2.2 env3 (fun u hu ↦ by
          dsimp only [env3]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)),
        hr2.2.2 env3 (fun u hu ↦ by
          dsimp only [env3]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)),
        hr3.2.2 env3 (fun u hu ↦ by
          dsimp only [env3]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)),
        hr4.2.2 env3 (fun u hu ↦ by
          dsimp only [env3]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu))]
    simp only [env3, show (0 : ℕ) < 3 by decide, show (1 : ℕ) < 3 by decide,
      show (2 : ℕ) < 3 by decide, ↓reduceIte]
    cases env 0 <;> cases env 1 <;> cases env 2 <;> rfl
  · rw [hi_eq, hfilt_ind]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [wmc_of_bddMatches_three (continuousRealWeights (compile independent).2 θ)
          (fun i _ ↦ continuousRealWeights_sum_one _ θ i) hr1_ord hr1,
        wmc_of_bddMatches_three (continuousRealWeights (compile independent).2 θ)
          (fun i _ ↦ continuousRealWeights_sum_one _ θ i) hr2_ord hr2,
        wmc_of_bddMatches_three (continuousRealWeights (compile independent).2 θ)
          (fun i _ ↦ continuousRealWeights_sum_one _ θ i) hr3_ord hr3,
        wmc_of_bddMatches_three (continuousRealWeights (compile independent).2 θ)
          (fun i _ ↦ continuousRealWeights_sum_one _ θ i) hr4_ord hr4]
    have hw0 : continuousRealWeights (compile independent).2 θ 0 = (1 - (2 : ℝ)⁻¹, (2 : ℝ)⁻¹) := by
      simp [continuousRealWeights_def, hi_pw]
    have hw1 : continuousRealWeights (compile independent).2 θ 1 =
        (1 - clamp01 (θ "a1"), clamp01 (θ "a1")) := by
      simp [continuousRealWeights_def, hi_pw, hi_kv]
    have hw2 : continuousRealWeights (compile independent).2 θ 2 =
        (1 - clamp01 (θ "a2"), clamp01 (θ "a2")) := by
      simp [continuousRealWeights_def, hi_pw, hi_kv]
    simp_rw [sum_fin_succ_bool, sum_fin_zero_bool, extendAssign_fin3_eq]
    simp [hw0, hw1, hw2, fin3_eval]
    ring

/-- Scoring function `R ↦ 0, G ↦ 10, B ↦ -10` illustrating the interval dependency problem
(`§5.3`). -/
def rgbScore : Three → ℝ
  | .R => 0
  | .G => 10
  | .B => -10

theorem rgbScore_def :
    rgbScore = fun c ↦ match c with | .R => 0 | .G => 10 | .B => -10 := by
  funext c; cases c <;> rfl

/-- Dependency problem looseness (`§5.3`): every distribution in `credalSet dependent` has exact
expected `rgbScore` equal to `0`, whereas `intervalExpectationApprox dependent rgbScore` yields
`[-5, 5]`. -/
theorem dependent_intervalExpectationApprox_looseness :
    (∀ p ∈ credalSet dependent, p .R * rgbScore .R + p .G * rgbScore .G + p .B * rgbScore .B = 0) ∧
      intervalExpectationApprox dependent rgbScore = ⟨-5, 5⟩ := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hsub : { q : Three → ℝ | ∃ v : KnightValuation,
        totalMassOfImp dependent v ≠ 0 ∧ q = condProbOfImp dependent v } ⊆
        { q : Three → ℝ | q .R * rgbScore .R + q .G * rgbScore .G + q .B * rgbScore .B = 0 } := by
      rintro q ⟨v, _, rfl⟩
      simp only [Set.mem_ofPred_eq, condProbOfImp_def, totalMassOfImp_dependent, one_ne_zero,
        ↓reduceIte, div_one, massOfImp_dependent, rgbScore]
      cases v "a1" <;> norm_num
    rw [mem_credalSet_iff] at hp
    exact convexHull_min hsub (fun x hx y hy a b _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      linear_combination a * hx + b * hy) hp
  · have hdep := compile_dependent_char
    dsimp only at hdep
    rcases hdep with ⟨_, _, _, gR1, gG, gR2, gB, hd_eq, _, _, _, _, hwG, hwB⟩
    rw [intervalExpectationApprox_def]
    dsimp only
    rw [hd_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rgbScore,
      show (0 : ℝ) ≤ 0 by norm_num, show (0 : ℝ) ≤ 10 by norm_num,
      show ¬((0 : ℝ) ≤ -10) by norm_num, ↓reduceIte, hwG, hwB]
    ext <;> norm_num

@[simp] theorem rgbScore_R : rgbScore .R = 0 := by rfl
@[simp] theorem rgbScore_G : rgbScore .G = 10 := by rfl
@[simp] theorem rgbScore_B : rgbScore .B = -10 := by rfl

end Papers.arxiv_2607_20801
