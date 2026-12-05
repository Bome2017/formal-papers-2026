module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingLIND
public import Papers.arxiv_2602_19934.WitnessingBBModel
import Mathlib.Tactic.FinCases

/-!
# Standard `ℕ`-Model and Dynamic-Cursor Student Interpreter for `PV_j(→, α, b)`

This module constructs the standard `ℕ`-models of `PVSeqTheory i b tBound` and defines the
deterministic dynamic-cursor Student interpreter for Section 3.3 (`witnessing.tex:137-205`):

* `evalPVRelQF`, `pvSeqStageFunMap`, `pvSeqStageNatStructure`, `pvSeqNatStructure`, and
  `pvSeqNatStructure_models`.
* `SeqEvalState`, `boundedNatToUnary`, `evalSeqVecAux`, `evalStageTermAux`, `evalStageQFAux`,
  `evalStageFunc`, `evalSeqTerm`, and `seqStudent`.
* `TraceStep`, `HistPrefix`, and `PrefixResult`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity FirstOrder FirstOrder.Language

/-! ### Standard `ℕ`-models of `PVSeqTheory` -/

/-- Decidable Boolean evaluator of a bounded formula on `ℕ` (returning `false` on quantifiers;
exact on every quantifier-free formula when `PVRel.le` is interpreted by `≤`). -/
@[expose]
def evalPVRelQF {Funcs : ℕ → Type} (S : (FirstOrder.Language.mk Funcs PVRel).Structure ℕ)
    {α : Type} :
    ∀ {r : ℕ}, (FirstOrder.Language.mk Funcs PVRel).BoundedFormula α r →
      (α → ℕ) → (Fin r → ℕ) → Bool
  | _, .falsum, _, _ => false
  | _, .equal t₁ t₂, v, xs =>
    decide (@Term.realize _ ℕ S _ (Sum.elim v xs) t₁ = @Term.realize _ ℕ S _ (Sum.elim v xs) t₂)
  | _, .rel PVRel.le ts, v, xs =>
    decide (@Term.realize _ ℕ S _ (Sum.elim v xs) (ts 0) ≤
      @Term.realize _ ℕ S _ (Sum.elim v xs) (ts 1))
  | _, .imp φ₁ φ₂, v, xs => !evalPVRelQF S φ₁ v xs || evalPVRelQF S φ₂ v xs
  | _, .all _, _, _ => false

theorem evalPVRelQF_iff {Funcs : ℕ → Type} (S : (FirstOrder.Language.mk Funcs PVRel).Structure ℕ)
    (hRel : ∀ v : Fin 2 → ℕ, S.RelMap PVRel.le v ↔ v 0 ≤ v 1)
    {α : Type} {r : ℕ} (φ : (FirstOrder.Language.mk Funcs PVRel).BoundedFormula α r) (hφ : φ.IsQF)
    (v : α → ℕ) (xs : Fin r → ℕ) :
    evalPVRelQF S φ v xs = true ↔
      @BoundedFormula.Realize (FirstOrder.Language.mk Funcs PVRel) ℕ S α r φ v xs := by
  induction hφ with
  | falsum => simp [evalPVRelQF, BoundedFormula.Realize]
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      change (decide (@Term.realize _ ℕ S _ (Sum.elim v xs) t₁ =
          @Term.realize _ ℕ S _ (Sum.elim v xs) t₂) = true) ↔
        (@Term.realize _ ℕ S _ (Sum.elim v xs) t₁ = @Term.realize _ ℕ S _ (Sum.elim v xs) t₂)
      exact decide_eq_true_iff
    | rel R ts =>
      cases R
      change (decide (@Term.realize _ ℕ S _ (Sum.elim v xs) (ts 0) ≤
          @Term.realize _ ℕ S _ (Sum.elim v xs) (ts 1)) = true) ↔
        S.RelMap PVRel.le (fun j => @Term.realize _ ℕ S _ (Sum.elim v xs) (ts j))
      simpa only [decide_eq_true_eq] using
        (hRel (fun j => @Term.realize _ ℕ S _ (Sum.elim v xs) (ts j))).symm
  | imp h1 h2 ih1 ih2 =>
    simp only [evalPVRelQF, Bool.or_eq_true, Bool.not_eq_true', BoundedFormula.realize_imp]
    rw [← ih1, ← ih2]
    cases evalPVRelQF S _ v xs <;> simp

/-- Standard `ℕ`-interpretation of stage-`k` function symbols of `PVSeqLangStage i k`. -/
@[expose]
def pvSeqStageFunMap (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) :
    ∀ (k m : ℕ), PVSeqFuncStage i k m → (Fin m → ℕ) → ℕ
  | 0, _, .pv f, v => f.fn v
  | 0, _, .alpha, v => αFn (v 0) (v 1)
  | k + 1, _, .lift f, v => pvSeqStageFunMap i b αFn k _ f v
  | k + 1, _, @PVSeqFuncStep.iter _ _ m stepT bndT, v =>
    let S : (PVSeqLangStage i k).Structure ℕ :=
      ⟨fun f u => pvSeqStageFunMap i b αFn k _ f u, fun | .le, u => u 0 ≤ u 1⟩
    let a : Fin m → ℕ := fun j => v j.castSucc.castSucc.castSucc
    let x := v (Fin.last m).castSucc.castSucc
    let w₀ := v (Fin.last (m + 1)).castSucc
    let n := v (Fin.last (m + 2))
    if n ≤ b.fn ![x.size] then
      (iterFun n (fun p : ℕ × ℕ =>
        let sv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1, p.2]) stepT
        let bv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1 + 1]) bndT
        (p.1 + 1, min sv bv)) (0, w₀)).2
    else 0
  | k + 1, _, @PVSeqFuncStep.search _ _ m ψ _, v =>
    let S : (PVSeqLangStage i k).Structure ℕ :=
      ⟨fun f u => pvSeqStageFunMap i b αFn k _ f u, fun | .le, u => u 0 ≤ u 1⟩
    let a : Fin m → ℕ := fun j => v j.castSucc
    let x := v (Fin.last m)
    let B := b.fn ![x.size]
    findFirstNat B fun n => evalPVRelQF S ψ a ![n] && !evalPVRelQF S ψ a ![n + 1]

/-- Standard `PVSeqLangStage i k`-structure on `ℕ`. -/
@[expose, instance_reducible]
def pvSeqStageNatStructure (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) (k : ℕ) :
    (PVSeqLangStage i k).Structure ℕ where
  funMap f v := pvSeqStageFunMap i b αFn k _ f v
  RelMap | .le, v => v 0 ≤ v 1

/-- Standard `PVSeqLang i`-structure on `ℕ`. -/
@[expose, instance_reducible]
def pvSeqNatStructure (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) :
    (PVSeqLang i).Structure ℕ where
  funMap f v := match f with
    | .mk k g => pvSeqStageFunMap i b αFn k _ g v
  RelMap | .le, v => v 0 ≤ v 1

theorem pvSeqNatStructure_reduct_eq (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) :
    @LHom.reduct (PVLang i) (PVSeqLang i) (pvToSeqHom i) ℕ (pvSeqNatStructure i b αFn) =
      pvNatStructure i := by
  ext k f v
  · exact (pvNatStructure_funMap f v).symm
  · cases f; exact (pvNatStructure_relMap_le v).symm

theorem pvSeqNatStructure_stage_reduct_eq (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) (k : ℕ) :
    @LHom.reduct (PVSeqLangStage i k) (PVSeqLang i) (pvSeqStageToFull i k) ℕ
        (pvSeqNatStructure i b αFn) =
      pvSeqStageNatStructure i b αFn k := by
  ext m f v
  · rfl
  · cases f; rfl

private theorem iterFun_fst_eq (n w₀ : ℕ) (f : ℕ × ℕ → ℕ) :
    (iterFun n (fun p : ℕ × ℕ => (p.1 + 1, f p)) (0, w₀)).1 = n := by
  induction n with
  | zero => rw [iterFun_zero]
  | succ k ih => rw [iterFun_succ]; dsimp only; rw [ih]

private theorem exists_transition_of_true_false (P : ℕ → Bool) :
    ∀ B : ℕ, P 0 = true → P B = false → ∃ n < B, P n = true ∧ P (n + 1) = false
  | 0, h0, hB => by rw [h0] at hB; cases hB
  | B + 1, h0, hB => by
    cases hPB : P B
    · obtain ⟨n, hn, h1, h2⟩ := exists_transition_of_true_false P B h0 hPB
      exact ⟨n, by omega, h1, h2⟩
    · exact ⟨B, Nat.lt_succ_self B, hPB, hB⟩

theorem pvSeqNatStructure_models {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {αFn : ℕ → ℕ → ℕ} (hα : ∀ x y : ℕ, αFn x y ≤ tBound.fn ![x, y]) :
    @Theory.Model (PVSeqLang i) ℕ (pvSeqNatStructure i b αFn) (PVSeqTheory i b tBound) := by
  let _ : (PVSeqLang i).Structure ℕ := pvSeqNatStructure i b αFn
  have hfun0 : ∀ {m} (f : PVFunc 0 m) (v : Fin m → ℕ),
      Structure.funMap (L := PVSeqLang i) ((pv0ToSeqHom i).onFunction f) v = f.fn v := by
    intro m f v
    rw [pv0ToSeqHom_onFunction]
    exact pvFuncLift_fn (Nat.zero_le i) f v
  have hrel : ∀ v : Fin 2 → ℕ,
      Structure.RelMap (L := PVSeqLang i) PVRel.le v ↔ v 0 ≤ v 1 := fun _ => Iff.rfl
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with (((hTPV | hLift) | hIter) | hSearch) | hAlpha
  · rcases hTPV with ⟨τ, hτ, rfl⟩
    let _ : (PVLang i).Structure ℕ := (pvToSeqHom i).reduct ℕ
    rw [(pvToSeqHom i).realize_onSentence (M := ℕ)]
    change @Sentence.Realize (PVLang i) ℕ ((pvToSeqHom i).reduct ℕ) τ
    rw [pvSeqNatStructure_reduct_eq]
    exact hτ.2
  · rcases hLift with ⟨k, m, f, rfl⟩
    rw [realize_pvSeqLiftAxiom]
    intro v; rfl
  · rcases hIter with ⟨k, m, stepT, bndT, rfl | rfl | rfl⟩
    · rw [realize_pvSeqIterAxiom1]
      intro v
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize]
      have hvec : ∀ d0 : Fin 0 → ℕ, (fun r : Fin (m + 3) =>
          (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last m).castSucc))
            (Term.var (Sum.inl (Fin.last (m + 1))))
            (pvZeroT (pv0ToSeqHom i)) r).realize (Sum.elim v d0)) =
          iterArgVec (fun j : Fin m => v j.castSucc.castSucc)
            (v (Fin.last m).castSucc) (v (Fin.last (m + 1))) 0 := fun d0 => by
        ext r
        refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r
        · simp [iterArgVec_n, realize_pvZeroT, hfun0, pvZero_fn]
        · simp [iterArgVec_w0]
        · simp [iterArgVec_x]
        · simp [iterArgVec_cast]
      change pvSeqStageFunMap i b αFn (k + 1) _ (.iter stepT bndT) _ = v (Fin.last (m + 1))
      rw [hvec _]
      simp [pvSeqStageFunMap, iterArgVec_n, iterArgVec_w0, iterFun_zero]
    · rw [realize_pvSeqIterAxiom2]
      intro v
      let a : Fin m → ℕ := fun j => v j.castSucc.castSucc.castSucc
      let x := v (Fin.last m).castSucc.castSucc
      let w₀ := v (Fin.last (m + 1)).castSucc
      let n := v (Fin.last (m + 2))
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvLe,
        pv0ToSeqHom_onRelation, hrel]
      intro hlt
      have hlt' : n < b.fn ![x.size] := by
        have h1 : n ≤ b.fn ![x.size] := by
          simpa [realize_pvBitLenT, realize_pvFuncT1, hfun0, pvBitLen_fn, x, n,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hlt.1
        have h2 : n ≠ b.fn ![x.size] := by
          simpa [realize_pvBitLenT, realize_pvFuncT1, hfun0, pvBitLen_fn, x, n] using hlt.2
        omega
      let S : (PVSeqLangStage i k).Structure ℕ := pvSeqStageNatStructure i b αFn k
      let stepF : ℕ × ℕ → ℕ × ℕ := fun p =>
        let sv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1, p.2]) stepT
        let bv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1 + 1]) bndT
        (p.1 + 1, min sv bv)
      have hcur : ∀ d0 : Fin 0 → ℕ, (Term.func (.mk (k + 1) (.iter stepT bndT))
          (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
            (Term.var (Sum.inl (Fin.last (m + 2))))) :
          (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize (Sum.elim v d0) =
          (iterFun n stepF (0, w₀)).2 := fun d0 => by
        simp only [Term.realize]
        have hvec : (fun r : Fin (m + 3) =>
            (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
              (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
              (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
              (Term.var (Sum.inl (Fin.last (m + 2)))) r :
              (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize
              (Sum.elim v d0)) = iterArgVec a x w₀ n := by
          ext r
          refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r <;>
            simp [iterArgVec_n, iterArgVec_w0, iterArgVec_x, iterArgVec_cast, a, x, w₀, n]
        change pvSeqStageFunMap i b αFn (k + 1) _ (.iter stepT bndT) _ = _
        rw [hvec]
        have hle : n ≤ b.fn ![x.size] := Nat.le_of_lt hlt'
        simp [pvSeqStageFunMap, iterArgVec_n, iterArgVec_w0, iterArgVec_x, iterArgVec_cast,
          hle, stepF, S]
      have hnxt : ∀ d0 : Fin 0 → ℕ, (Term.func (.mk (k + 1) (.iter stepT bndT))
          (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
            (pvSuccT (pv0ToSeqHom i) (Term.var (Sum.inl (Fin.last (m + 2)))))) :
          (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize (Sum.elim v d0) =
          (iterFun (n + 1) stepF (0, w₀)).2 := fun d0 => by
        simp only [Term.realize]
        have hvec : (fun r : Fin (m + 3) =>
            (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
              (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
              (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
              (pvSuccT (pv0ToSeqHom i) (Term.var (Sum.inl (Fin.last (m + 2))))) r).realize
              (Sum.elim v d0)) = iterArgVec a x w₀ (n + 1) := by
          ext r
          refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r
          · simp [iterArgVec_n, realize_pvSuccT, hfun0, pvSucc_fn, n]
          · simp [iterArgVec_w0, w₀]
          · simp [iterArgVec_x, x]
          · simp [iterArgVec_cast, a]
        change pvSeqStageFunMap i b αFn (k + 1) _ (.iter stepT bndT) _ = _
        rw [hvec]
        have hle : n + 1 ≤ b.fn ![x.size] := hlt'
        simp [pvSeqStageFunMap, iterArgVec_n, iterArgVec_w0, iterArgVec_x, iterArgVec_cast,
          hle, stepF, S]
      have hstepR : ∀ d0 : Fin 0 → ℕ, (((pvSeqStageToFull i k).onTerm stepT).subst (Sum.elim
          (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
          ![Term.var (Sum.inl (Fin.last (m + 2))),
            Term.func (.mk (k + 1) (.iter stepT bndT))
              (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
                (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
                (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
                (Term.var (Sum.inl (Fin.last (m + 2)))))])).realize
          (Sum.elim v d0) =
          @Term.realize (PVSeqLangStage i k) ℕ S _
            (Sum.elim a ![n, (iterFun n stepF (0, w₀)).2]) stepT := fun d0 => by
        rw [Term.realize_subst]
        let _ : (PVSeqLangStage i k).Structure ℕ := (pvSeqStageToFull i k).reduct ℕ
        rw [(pvSeqStageToFull i k).realize_onTerm]
        change @Term.realize (PVSeqLangStage i k) ℕ ((pvSeqStageToFull i k).reduct ℕ) _ _ stepT = _
        rw [pvSeqNatStructure_stage_reduct_eq]
        congr 1; ext (j | r)
        · simp [a]
        · fin_cases r
          · simp [n]
          · exact hcur d0
      have hbndR : ∀ d0 : Fin 0 → ℕ, (((pvSeqStageToFull i k).onTerm bndT).subst (Sum.elim
          (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
          ![pvSuccT (pv0ToSeqHom i) (Term.var (Sum.inl (Fin.last (m + 2))))])).realize
          (Sum.elim v d0) =
          @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![n + 1]) bndT := fun d0 => by
        rw [Term.realize_subst]
        let _ : (PVSeqLangStage i k).Structure ℕ := (pvSeqStageToFull i k).reduct ℕ
        rw [(pvSeqStageToFull i k).realize_onTerm]
        change @Term.realize (PVSeqLangStage i k) ℕ ((pvSeqStageToFull i k).reduct ℕ) _ _ bndT = _
        rw [pvSeqNatStructure_stage_reduct_eq]
        congr 1; ext (j | r)
        · simp [a]
        · fin_cases r; simp [realize_pvSuccT, hfun0, pvSucc_fn, n]
      rw [hnxt _, hstepR _, hbndR _, iterFun_succ]
      have hfst : (iterFun n stepF (0, w₀)).1 = n := iterFun_fst_eq n w₀ _
      dsimp only [stepF]
      rw [hfst]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro hle; exact Nat.min_eq_left hle
      · intro hgt; exact Nat.min_eq_right (Nat.le_of_not_ge hgt)
    · rw [realize_pvSeqIterAxiom3]
      intro v
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
        realize_pvLt, pv0ToSeqHom_onRelation, hrel, realize_pvBitLenT, realize_pvFuncT1,
          realize_pvZeroT,
        Term.realize, Sum.elim_inl, hfun0, pvBitLen_fn, pvZero_fn,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hlt
      have hgt : ¬ v (Fin.last (m + 2)) ≤ b.fn ![(v (Fin.last m).castSucc.castSucc).size] := by
        omega
      have hvec : ∀ d0 : Fin 0 → ℕ, (fun r : Fin (m + 3) =>
          (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
            (Term.var (Sum.inl (Fin.last (m + 2)))) r :
            (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize (Sum.elim v d0)) = v := fun d0 => by
        ext r
        refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r <;>
          simp [iterArgVec_n, iterArgVec_w0, iterArgVec_x, iterArgVec_cast]
      change pvSeqStageFunMap i b αFn (k + 1) _ (.iter stepT bndT) _ = 0
      rw [hvec _]
      simp [pvSeqStageFunMap, hgt]
  · rcases hSearch with ⟨k, m, ψ, hψ, rfl⟩
    rw [realize_pvSeqSearchAxiom]
    intro v
    let a : Fin m → ℕ := fun j => v j.castSucc
    let x := v (Fin.last m)
    let B := b.fn ![x.size]
    let S : (PVSeqLangStage i k).Structure ℕ := pvSeqStageNatStructure i b αFn k
    have hψReal : ∀ t : (PVSeqLang i).Term (Fin (m + 1)),
        Formula.Realize (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula.subst
            (Sum.elim (fun j : Fin m => Term.var j.castSucc) ![t])) v ↔
          evalPVRelQF S ψ a ![t.realize v] = true := fun t => by
      rw [Formula.Realize, BoundedFormula.realize_subst]
      change (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula).Realize _ ↔ _
      rw [BoundedFormula.realize_toFormula]
      let _ : (PVSeqLangStage i k).Structure ℕ := (pvSeqStageToFull i k).reduct ℕ
      rw [(pvSeqStageToFull i k).realize_onBoundedFormula]
      change @BoundedFormula.Realize (PVSeqLangStage i k) ℕ ((pvSeqStageToFull i k).reduct ℕ)
          _ _ ψ _ _ ↔ _
      rw [pvSeqNatStructure_stage_reduct_eq, evalPVRelQF_iff S (fun _ => Iff.rfl) ψ hψ]
      refine iff_of_eq (congrArg₂ (@BoundedFormula.Realize (PVSeqLangStage i k) ℕ S _ _ ψ) ?_ ?_)
      · ext j; simp [a]
      · ext r; fin_cases r; rfl
    have hsEq : (Term.func (.mk (k + 1) (.search ψ hψ))
        (Fin.snoc (fun j : Fin m => Term.var j.castSucc) (Term.var (Fin.last m))) :
        (PVSeqLang i).Term (Fin (m + 1))).realize v =
        findFirstNat B fun n => evalPVRelQF S ψ a ![n] && !evalPVRelQF S ψ a ![n + 1] := by
      simp only [Term.realize]
      have hvec : (fun r : Fin (m + 1) =>
          Term.realize v
            (Fin.snoc (α := fun _ => (PVSeqLang i).Term (Fin (m + 1)))
              (fun j : Fin m => Term.var j.castSucc) (Term.var (Fin.last m)) r)) = v := by
        ext r; refine Fin.lastCases ?_ (fun j => ?_) r <;> simp
      change pvSeqStageFunMap i b αFn (k + 1) _ (.search ψ hψ) _ = _
      rw [hvec]; rfl
    have hbxEq : (pvFuncT (pv0ToSeqHom i) b
        ![pvBitLenT (pv0ToSeqHom i) (Term.var (Fin.last m))]).realize v = B := by
      simp [realize_pvBitLenT, realize_pvFuncT1, hfun0, pvBitLen_fn, B, x]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_pvLt, pv0ToSeqHom_onRelation, hrel,
      Term.realize_relabel, Sum.elim_comp_inl,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rintro ⟨h0, hEnd⟩
    have h0' : evalPVRelQF S ψ a ![0] = true := by
      have := (hψReal (pvZeroT (pv0ToSeqHom i))).mp h0
      simpa [realize_pvZeroT, hfun0, pvZero_fn] using this
    have hEnd' : evalPVRelQF S ψ a ![B] = false := by
      have hne : evalPVRelQF S ψ a ![B] ≠ true := by
        intro ht
        apply hEnd
        change Formula.Realize _ v
        rw [hψReal, hbxEq]; exact ht
      cases hval : evalPVRelQF S ψ a ![B]
      · rfl
      · exact (hne hval).elim
    obtain ⟨n₀, hn₀lt, hn₀T, hn₀F⟩ :=
      exists_transition_of_true_false (fun n => evalPVRelQF S ψ a ![n]) B h0' hEnd'
    have hsLt : findFirstNat B (fun n =>
        evalPVRelQF S ψ a ![n] && !evalPVRelQF S ψ a ![n + 1]) < B :=
      findFirstNat_lt_iff.mpr ⟨n₀, hn₀lt, by simp [hn₀T, hn₀F]⟩
    have hspec := findFirstNat_spec hsLt
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hspec
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hsEq, hbxEq]; exact ⟨Nat.le_of_lt hsLt, Nat.ne_of_lt hsLt⟩
    · change Formula.Realize _ v
      rw [hψReal, hsEq]; exact hspec.1
    · intro hbad
      have hb' := (hψReal _).mp hbad
      simp only [realize_pvSuccT, hfun0, pvSucc_fn, hsEq,
        Matrix.cons_val_zero] at hb'
      rw [hspec.2] at hb'; cases hb'
  · rw [Set.mem_singleton_iff] at hAlpha
    subst hAlpha
    rw [realize_pvSeqAlphaBoundAxiom]
    exact hα

/-! ### Dynamic-cursor sequential Student interpreter -/

/-- State threaded through the dynamic-cursor interpreter for `PVSeqLang i`:
`(round, cache, emitted)`, where `round` counts executed `.alpha(x₀, _)` queries, `cache` stores
first-occurrence-wins `(v, zVal)` entries, and `emitted` is `some q` once `round` reaches
`hist.length`. -/
abbrev SeqEvalState := ℕ × List (ℕ × ℕ) × Option (List Bool)

/-- Convert a bounded natural `m ≤ bound` to unary via counting `< m` in `0, …, bound`. -/
@[expose]
def boundedNatToUnary (bound m : ℕ) : ℕ :=
  (List.range (bound + 1)).countP fun k => decide (k < m)

theorem boundedNatToUnary_eq {bound m : ℕ} (h : m ≤ bound) :
    boundedNatToUnary bound m = m := by
  have aux : ∀ r : ℕ, (List.range r).countP (fun k => decide (k < m)) = min r m := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.countP_append, ih, List.countP_cons, List.countP_nil]
      by_cases hr : r < m <;> simp [hr] <;> omega
  rw [boundedNatToUnary, aux (bound + 1)]
  omega

/-- Auxiliary left-to-right evaluator of a `Fin k`-tuple of child terms, threading `SeqEvalState`.
-/
@[expose]
def evalSeqVecAux : ∀ {k : ℕ},
    (Fin k → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState) →
    ℕ → List (List (List Bool)) → SeqEvalState → (Fin k → ℕ) × SeqEvalState
  | 0, _, _, _, st => (Fin.elim0, st)
  | _ + 1, es, x₀, hist, st =>
    if st.2.2.isSome then (fun _ => 0, st)
    else
      let r0 := es 0 x₀ hist st
      let rest := evalSeqVecAux (fun j => es j.succ) x₀ hist r0.2
      (Fin.cons r0.1 rest.1, rest.2)

/-- Dynamic-cursor evaluation of a stage-`k` term given a stage-`k` function evaluator `evalF`. -/
@[expose]
def evalStageTermAux {i k : ℕ}
    (evalF : ∀ {m : ℕ}, PVSeqFuncStage i k m → ℕ → List (List (List Bool)) →
      SeqEvalState → (Fin m → ℕ) → ℕ × SeqEvalState)
    {α : Type} (v : α → ℕ) :
    (PVSeqLangStage i k).Term α → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState
  | .var a, _, _, st => if st.2.2.isSome then (0, st) else (v a, st)
  | .func f ts, x₀, hist, st =>
    if st.2.2.isSome then (0, st)
    else
      let rArgs := evalSeqVecAux (fun j => evalStageTermAux evalF v (ts j)) x₀ hist st
      if rArgs.2.2.2.isSome then (0, rArgs.2)
      else evalF f x₀ hist rArgs.2 rArgs.1

/-- Dynamic-cursor evaluation of a bounded formula of stage `k` (exact on QF formulas). -/
@[expose]
def evalStageQFAux {i k : ℕ}
    (evalF : ∀ {m : ℕ}, PVSeqFuncStage i k m → ℕ → List (List (List Bool)) →
      SeqEvalState → (Fin m → ℕ) → ℕ × SeqEvalState)
    {α : Type} (v : α → ℕ) :
    ∀ {r : ℕ}, (PVSeqLangStage i k).BoundedFormula α r →
      (Fin r → ℕ) → ℕ → List (List (List Bool)) → SeqEvalState → Bool × SeqEvalState
  | _, .falsum, _, _, _, st => (false, st)
  | _, .equal t₁ t₂, xs, x₀, hist, st =>
    if st.2.2.isSome then (false, st)
    else
      let r1 := evalStageTermAux evalF (Sum.elim v xs) t₁ x₀ hist st
      let r2 := evalStageTermAux evalF (Sum.elim v xs) t₂ x₀ hist r1.2
      (decide (r1.1 = r2.1), r2.2)
  | _, .rel PVRel.le ts, xs, x₀, hist, st =>
    if st.2.2.isSome then (false, st)
    else
      let r1 := evalStageTermAux evalF (Sum.elim v xs) (ts 0) x₀ hist st
      let r2 := evalStageTermAux evalF (Sum.elim v xs) (ts 1) x₀ hist r1.2
      (decide (r1.1 ≤ r2.1), r2.2)
  | _, .imp φ₁ φ₂, xs, x₀, hist, st =>
    if st.2.2.isSome then (false, st)
    else
      let r1 := evalStageQFAux evalF v φ₁ xs x₀ hist st
      let r2 := evalStageQFAux evalF v φ₂ xs x₀ hist r1.2
      (!r1.1 || r2.1, r2.2)
  | _, .all _, _, _, _, st => (false, st)

/-- Dynamic-cursor evaluation of stage-`k` function symbols of `PVSeqLangStage i k`, clamping
oracle replies by `tBound` so bit-size bounds hold unconditionally on all histories. -/
@[expose]
def evalStageFunc {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2) :
    ∀ (k : ℕ) {m : ℕ}, PVSeqFuncStage i k m → ℕ → List (List (List Bool)) →
      SeqEvalState → (Fin m → ℕ) → ℕ × SeqEvalState
  | 0, _, .pv f, _, _, st, args =>
    if st.2.2.isSome then (0, st) else (f.fn args, st)
  | 0, _, .alpha, x₀, hist, st, args =>
    if st.2.2.isSome then (0, st)
    else if args 0 = x₀ then
      if st.1 < hist.length then
        let rawZ := bitsToCode0 ((hist.getD st.1 []).getD 0 [])
        let zVal := min rawZ (tBound.fn ![x₀, args 1])
        let c' := st.2.1 ++ [(args 1, zVal)]
        (min ((cacheLookup c' (args 1)).getD 0) (tBound.fn ![x₀, args 1]),
          (st.1 + 1, c', none))
      else
        (0, (st.1 + 1, st.2.1, some (codeToBits0 (args 1))))
    else (0, st)
  | k + 1, _, .lift f, x₀, hist, st, args =>
    evalStageFunc b tBound k f x₀ hist st args
  | k + 1, _, @PVSeqFuncStep.iter _ _ m stepT bndT, x₀, hist, st, args =>
    if st.2.2.isSome then (0, st)
    else
      let a : Fin m → ℕ := fun j => args j.castSucc.castSucc.castSucc
      let x := args (Fin.last m).castSucc.castSucc
      let w₀ := args (Fin.last (m + 1)).castSucc
      let n := args (Fin.last (m + 2))
      if n ≤ b.fn ![x.size] then
        let cnt := boundedNatToUnary x.size n
        let final := iterFun cnt (fun s : ℕ × ℕ × SeqEvalState =>
          if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
          else
            let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
              stepT x₀ hist s.2.2
            let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
              bndT x₀ hist r1.2
            (s.1 + 1, min r1.1 r2.1, r2.2)) (0, w₀, st)
        if final.2.2.2.2.isSome then (0, final.2.2) else (final.2.1, final.2.2)
      else (0, st)
  | k + 1, _, @PVSeqFuncStep.search _ _ m ψ _, x₀, hist, st, args =>
    if st.2.2.isSome then (0, st)
    else
      let a : Fin m → ℕ := fun j => args j.castSucc
      let x := args (Fin.last m)
      let B := boundedNatToUnary x.size (b.fn ![x.size])
      let final := iterFun B (fun s : ℕ × Option ℕ × SeqEvalState =>
        if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
        else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
        else
          let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ ![s.1] x₀ hist s.2.2
          let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ ![s.1 + 1] x₀ hist r0.2
          if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
          else
            let found := if r0.1 && !r1.1 then some s.1 else none
            (s.1 + 1, found, r1.2)) (0, none, st)
      if final.2.2.2.2.isSome then (0, final.2.2) else (final.2.1.getD B, final.2.2)

/-- Dynamic-cursor evaluation of a colimit `PVSeqLang i`-term on `x₀`. -/
@[expose]
def evalSeqTerm {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2) :
    (PVSeqLang i).Term (Fin 1) → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState
  | .var _, x₀, _, st => if st.2.2.isSome then (0, st) else (x₀, st)
  | .func (.mk k f) ts, x₀, hist, st =>
    if st.2.2.isSome then (0, st)
    else
      let rArgs := evalSeqVecAux (fun j => evalSeqTerm b tBound (ts j)) x₀ hist st
      if rArgs.2.2.2.isSome then (0, rArgs.2)
      else evalStageFunc b tBound k f x₀ hist rArgs.2 rArgs.1

/-- Compiled sequential Student strategy (`ST^{Σ^p_i}[poly(b), 1]`) for a `PVSeqLang i`-term `s`.
-/
@[expose]
def seqStudent {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) :
    List Bool × ℕ × List (List (List Bool)) → List (List Bool) :=
  fun p =>
    let res := evalSeqTerm b tBound s (bitsToCode0 p.1) p.2.2 (0, [], none)
    match res.2.2.2 with
    | some q => [q]
    | none => [codeToBits0 res.1]

/-- Trace invariant between input state `st` and output state `st'`. -/
@[expose]
def TraceStep {i : ℕ} (tBound : PVFunc i 2) (x₀ : ℕ) (hist : List (List (List Bool)))
    (st st' : SeqEvalState) : Prop :=
  st.1 ≤ st'.1 ∧
  (∃ suf : List (ℕ × ℕ), st'.2.1 = st.2.1 ++ suf ∧
    suf.length ≤ hist.length - st.1 ∧
    (∀ p ∈ suf, p.2 ≤ tBound.fn ![x₀, p.1]) ∧
    (st.2.2 = none → st'.2.2 = none → st'.1 = st.1 + suf.length)) ∧
  (st.2.2.isSome = true → st' = st) ∧
  (st.2.2 = none → st'.1 ≤ max st.1 hist.length + 1)

/-- Prefix-agreement predicate between short history `hist` and full history `fullHist`. -/
@[expose]
def HistPrefix (hist fullHist : List (List (List Bool))) : Prop :=
  hist.length ≤ fullHist.length ∧ ∀ t < hist.length, hist.getD t [] = fullHist.getD t []

/-- Provenance conclusion comparing a short run `rS` on `hist` with a completed full run `rF` on
`fullHist`. -/
@[expose]
def PrefixResult {i : ℕ} {β : Type} (tBound : PVFunc i 2) (x₀ : ℕ)
    (hist fullHist : List (List (List Bool))) (rS rF : β × SeqEvalState) : Prop :=
  match rS.2.2.2 with
  | none => rS = rF ∧ rF.2.1 ≤ hist.length
  | some q =>
    hist.length < rF.2.1 ∧
    let e := rF.2.2.1.getD hist.length (0, 0)
    codeToBits0 e.1 = q ∧
    e.2 = min (bitsToCode0 ((fullHist.getD hist.length []).getD 0 [])) (tBound.fn ![x₀, e.1])

theorem boundedNatToUnary_eq_countP_le (bound m : ℕ) :
    boundedNatToUnary bound m = (List.range (bound + 1)).countP (fun k => decide (k + 1 ≤ m)) := by
  simp only [boundedNatToUnary, Nat.lt_iff_add_one_le]

theorem pvSeqStageFunMap_pv (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) {m : ℕ}
    (f : PVFunc i m) (v : Fin m → ℕ) :
    pvSeqStageFunMap i b αFn 0 m (.pv f) v = f.fn v := rfl

theorem pvSeqStageFunMap_alpha (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) (v : Fin 2 → ℕ) :
    pvSeqStageFunMap i b αFn 0 2 .alpha v = αFn (v 0) (v 1) := rfl

theorem pvSeqStageFunMap_lift (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) {k m : ℕ}
    (f : PVSeqFuncStage i k m) (v : Fin m → ℕ) :
    pvSeqStageFunMap i b αFn (k + 1) m (.lift f) v = pvSeqStageFunMap i b αFn k m f v := rfl

theorem pvSeqStageFunMap_iter (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) {k m : ℕ}
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)) (v : Fin (m + 3) → ℕ) :
    pvSeqStageFunMap i b αFn (k + 1) (m + 3) (.iter stepT bndT) v =
      (let S : (PVSeqLangStage i k).Structure ℕ :=
        ⟨fun f u => pvSeqStageFunMap i b αFn k _ f u, fun | .le, u => u 0 ≤ u 1⟩
       let a : Fin m → ℕ := fun j => v j.castSucc.castSucc.castSucc
       let x := v (Fin.last m).castSucc.castSucc
       let w₀ := v (Fin.last (m + 1)).castSucc
       let n := v (Fin.last (m + 2))
       if n ≤ b.fn ![x.size] then
         (iterFun n (fun p : ℕ × ℕ =>
           let sv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1, p.2]) stepT
           let bv := @Term.realize (PVSeqLangStage i k) ℕ S _ (Sum.elim a ![p.1 + 1]) bndT
           (p.1 + 1, min sv bv)) (0, w₀)).2
       else 0) := rfl

theorem pvSeqStageFunMap_search (i : ℕ) (b : PVFunc 0 1) (αFn : ℕ → ℕ → ℕ) {k m : ℕ}
    (ψ : (PVSeqLangStage i k).BoundedFormula (Fin m) 1) (hψ : ψ.IsQF) (v : Fin (m + 1) → ℕ) :
    pvSeqStageFunMap i b αFn (k + 1) (m + 1) (.search ψ hψ) v =
      (let S : (PVSeqLangStage i k).Structure ℕ :=
        ⟨fun f u => pvSeqStageFunMap i b αFn k _ f u, fun | .le, u => u 0 ≤ u 1⟩
       let a : Fin m → ℕ := fun j => v j.castSucc
       let x := v (Fin.last m)
       let B := b.fn ![x.size]
       findFirstNat B fun n => evalPVRelQF S ψ a ![n] && !evalPVRelQF S ψ a ![n + 1]) := rfl

theorem evalSeqVecAux_zero
    (es : Fin 0 → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalSeqVecAux es x₀ hist st = (Fin.elim0, st) := rfl

theorem evalSeqVecAux_succ {k : ℕ}
    (es : Fin (k + 1) → ℕ → List (List (List Bool)) → SeqEvalState → ℕ × SeqEvalState)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalSeqVecAux es x₀ hist st =
      (if st.2.2.isSome then (fun _ => 0, st)
       else
         let r0 := es 0 x₀ hist st
         let rest := evalSeqVecAux (fun j => es j.succ) x₀ hist r0.2
         (Fin.cons r0.1 rest.1, rest.2)) := rfl

theorem evalStageTermAux_var {i k : ℕ} (evalF) {α : Type} (v : α → ℕ) (a : α)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageTermAux (i := i) (k := k) evalF v (Term.var a) x₀ hist st =
      if st.2.2.isSome then (0, st) else (v a, st) := rfl

theorem evalStageTermAux_func {i k m : ℕ} (evalF) {α : Type} (v : α → ℕ)
    (f : PVSeqFuncStage i k m) (ts : Fin m → (PVSeqLangStage i k).Term α)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageTermAux evalF v (Term.func f ts) x₀ hist st =
      (if st.2.2.isSome then (0, st)
       else
         let rArgs := evalSeqVecAux (fun j => evalStageTermAux evalF v (ts j)) x₀ hist st
         if rArgs.2.2.2.isSome then (0, rArgs.2) else evalF f x₀ hist rArgs.2 rArgs.1) := rfl

theorem evalStageQFAux_falsum {i k r : ℕ} (evalF) {α : Type} (v : α → ℕ)
    (xs : Fin r → ℕ) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageQFAux (i := i) (k := k) evalF v (.falsum : (PVSeqLangStage i k).BoundedFormula α r)
      xs x₀ hist st = (false, st) := rfl

theorem evalStageQFAux_equal {i k r : ℕ} (evalF) {α : Type} (v : α → ℕ)
    (t₁ t₂ : (PVSeqLangStage i k).Term (α ⊕ Fin r))
    (xs : Fin r → ℕ) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageQFAux evalF v (.equal t₁ t₂) xs x₀ hist st =
      (if st.2.2.isSome then (false, st)
       else
         let r1 := evalStageTermAux evalF (Sum.elim v xs) t₁ x₀ hist st
         let r2 := evalStageTermAux evalF (Sum.elim v xs) t₂ x₀ hist r1.2
         (decide (r1.1 = r2.1), r2.2)) := rfl

theorem evalStageQFAux_rel {i k r : ℕ} (evalF) {α : Type} (v : α → ℕ)
    (ts : Fin 2 → (PVSeqLangStage i k).Term (α ⊕ Fin r))
    (xs : Fin r → ℕ) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageQFAux evalF v (.rel PVRel.le ts) xs x₀ hist st =
      (if st.2.2.isSome then (false, st)
       else
         let r1 := evalStageTermAux evalF (Sum.elim v xs) (ts 0) x₀ hist st
         let r2 := evalStageTermAux evalF (Sum.elim v xs) (ts 1) x₀ hist r1.2
         (decide (r1.1 ≤ r2.1), r2.2)) := rfl

theorem evalStageQFAux_imp {i k r : ℕ} (evalF) {α : Type} (v : α → ℕ)
    (φ₁ φ₂ : (PVSeqLangStage i k).BoundedFormula α r)
    (xs : Fin r → ℕ) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageQFAux evalF v (.imp φ₁ φ₂) xs x₀ hist st =
      (if st.2.2.isSome then (false, st)
       else
         let r1 := evalStageQFAux evalF v φ₁ xs x₀ hist st
         let r2 := evalStageQFAux evalF v φ₂ xs x₀ hist r1.2
         (!r1.1 || r2.1, r2.2)) := rfl

theorem evalStageQFAux_all {i k r : ℕ} (evalF) {α : Type} (v : α → ℕ)
    (φ : (PVSeqLangStage i k).BoundedFormula α (r + 1))
    (xs : Fin r → ℕ) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalStageQFAux evalF v (.all φ) xs x₀ hist st = (false, st) := rfl

theorem evalStageFunc_pv {i m : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (f : PVFunc i m) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState)
    (args : Fin m → ℕ) :
    evalStageFunc b tBound 0 (.pv f) x₀ hist st args =
      if st.2.2.isSome then (0, st) else (f.fn args, st) := rfl

theorem evalStageFunc_alpha {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) (args : Fin 2 → ℕ) :
    evalStageFunc b tBound 0 .alpha x₀ hist st args =
      (if st.2.2.isSome then (0, st)
       else if args 0 = x₀ then
         if st.1 < hist.length then
           let rawZ := bitsToCode0 ((hist.getD st.1 []).getD 0 [])
           let zVal := min rawZ (tBound.fn ![x₀, args 1])
           let c' := st.2.1 ++ [(args 1, zVal)]
           (min ((cacheLookup c' (args 1)).getD 0) (tBound.fn ![x₀, args 1]),
             (st.1 + 1, c', none))
         else (0, (st.1 + 1, st.2.1, some (codeToBits0 (args 1))))
       else (0, st)) := rfl

theorem evalStageFunc_lift {i k m : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (f : PVSeqFuncStage i k m) (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState)
    (args : Fin m → ℕ) :
    evalStageFunc b tBound (k + 1) (.lift f) x₀ hist st args =
      evalStageFunc b tBound k f x₀ hist st args := rfl

theorem evalStageFunc_iter {i k m : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1))
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) (args : Fin (m + 3) → ℕ) :
    evalStageFunc b tBound (k + 1) (.iter stepT bndT) x₀ hist st args =
      (if st.2.2.isSome then (0, st)
       else
         let a : Fin m → ℕ := fun j => args j.castSucc.castSucc.castSucc
         let x := args (Fin.last m).castSucc.castSucc
         let w₀ := args (Fin.last (m + 1)).castSucc
         let n := args (Fin.last (m + 2))
         if n ≤ b.fn ![x.size] then
           let cnt := boundedNatToUnary x.size n
           let final := iterFun cnt (fun s : ℕ × ℕ × SeqEvalState =>
             if s.2.2.2.2.isSome then (s.1 + 1, 0, s.2.2)
             else
               let r1 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1, s.2.1])
                 stepT x₀ hist s.2.2
               let r2 := evalStageTermAux (evalStageFunc b tBound k) (Sum.elim a ![s.1 + 1])
                 bndT x₀ hist r1.2
               (s.1 + 1, min r1.1 r2.1, r2.2)) (0, w₀, st)
           if final.2.2.2.2.isSome then (0, final.2.2) else (final.2.1, final.2.2)
         else (0, st)) := rfl

theorem evalStageFunc_search {i k m : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (ψ : (PVSeqLangStage i k).BoundedFormula (Fin m) 1) (hψ : ψ.IsQF)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) (args : Fin (m + 1) → ℕ) :
    evalStageFunc b tBound (k + 1) (.search ψ hψ) x₀ hist st args =
      (if st.2.2.isSome then (0, st)
       else
         let a : Fin m → ℕ := fun j => args j.castSucc
         let x := args (Fin.last m)
         let B := boundedNatToUnary x.size (b.fn ![x.size])
         let final := iterFun B (fun s : ℕ × Option ℕ × SeqEvalState =>
           if s.2.2.2.2.isSome then (s.1 + 1, s.2.1, s.2.2)
           else if s.2.1.isSome then (s.1 + 1, s.2.1, s.2.2)
           else
             let r0 := evalStageQFAux (evalStageFunc b tBound k) a ψ ![s.1] x₀ hist s.2.2
             let r1 := evalStageQFAux (evalStageFunc b tBound k) a ψ ![s.1 + 1] x₀ hist r0.2
             if r1.2.2.2.isSome then (s.1 + 1, none, r1.2)
             else
               let found := if r0.1 && !r1.1 then some s.1 else none
               (s.1 + 1, found, r1.2)) (0, none, st)
         if final.2.2.2.2.isSome then (0, final.2.2) else (final.2.1.getD B, final.2.2)) := rfl

theorem evalSeqTerm_var {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2) (a : Fin 1)
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalSeqTerm (i := i) b tBound (Term.var a) x₀ hist st =
      if st.2.2.isSome then (0, st) else (x₀, st) := rfl

theorem evalSeqTerm_func {i k m : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (f : PVSeqFuncStage i k m) (ts : Fin m → (PVSeqLang i).Term (Fin 1))
    (x₀ : ℕ) (hist : List (List (List Bool))) (st : SeqEvalState) :
    evalSeqTerm b tBound (Term.func (.mk k f) ts) x₀ hist st =
      (if st.2.2.isSome then (0, st)
       else
         let rArgs := evalSeqVecAux (fun j => evalSeqTerm b tBound (ts j)) x₀ hist st
         if rArgs.2.2.2.isSome then (0, rArgs.2)
         else evalStageFunc b tBound k f x₀ hist rArgs.2 rArgs.1) := rfl

theorem seqStudent_of_some {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) (p : List Bool × ℕ × List (List (List Bool))) {q : List Bool}
    (hq : (evalSeqTerm b tBound s (bitsToCode0 p.1) p.2.2 (0, [], none)).2.2.2 = some q) :
    seqStudent b tBound s p = [q] := by
  simp only [seqStudent, hq]

theorem seqStudent_of_none {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (s : (PVSeqLang i).Term (Fin 1)) (p : List Bool × ℕ × List (List (List Bool)))
    (hn : (evalSeqTerm b tBound s (bitsToCode0 p.1) p.2.2 (0, [], none)).2.2.2 = none) :
    seqStudent b tBound s p =
      [codeToBits0 (evalSeqTerm b tBound s (bitsToCode0 p.1) p.2.2 (0, [], none)).1] := by
  simp only [seqStudent, hn]

theorem PrefixResult_of_none {i : ℕ} {β : Type} {tBound : PVFunc i 2} {x₀ : ℕ}
    {hist fullHist : List (List (List Bool))} {rS rF : β × SeqEvalState}
    (h : rS.2.2.2 = none) :
    PrefixResult tBound x₀ hist fullHist rS rF ↔ rS = rF ∧ rF.2.1 ≤ hist.length := by
  simp only [PrefixResult, h]

theorem PrefixResult_of_some {i : ℕ} {β : Type} {tBound : PVFunc i 2} {x₀ : ℕ}
    {hist fullHist : List (List (List Bool))} {rS rF : β × SeqEvalState} {q : List Bool}
    (h : rS.2.2.2 = some q) :
    PrefixResult tBound x₀ hist fullHist rS rF ↔
      hist.length < rF.2.1 ∧
      let e := rF.2.2.1.getD hist.length (0, 0)
      codeToBits0 e.1 = q ∧
      e.2 = min (bitsToCode0 ((fullHist.getD hist.length []).getD 0 [])) (tBound.fn ![x₀,
        e.1]) := by
  simp only [PrefixResult, h]

theorem PrefixResult_mk_of_none {i : ℕ} {β : Type} {tBound : PVFunc i 2} {x₀ : ℕ}
    {hist fullHist : List (List (List Bool))} {a : β} {st : SeqEvalState} {rF : β × SeqEvalState}
    (h : st.2.2 = none) :
    PrefixResult tBound x₀ hist fullHist (a, st) rF ↔ (a, st) = rF ∧ rF.2.1 ≤ hist.length := by
  simp only [PrefixResult, h]

theorem PrefixResult_mk_of_some {i : ℕ} {β : Type} {tBound : PVFunc i 2} {x₀ : ℕ}
    {hist fullHist : List (List (List Bool))} {a : β} {st : SeqEvalState} {rF : β × SeqEvalState}
    {q : List Bool} (h : st.2.2 = some q) :
    PrefixResult tBound x₀ hist fullHist (a, st) rF ↔
      hist.length < rF.2.1 ∧
      let e := rF.2.2.1.getD hist.length (0, 0)
      codeToBits0 e.1 = q ∧
      e.2 = min (bitsToCode0 ((fullHist.getD hist.length []).getD 0 [])) (tBound.fn ![x₀,
        e.1]) := by
  simp only [PrefixResult, h]

end Papers.arxiv_2602_19934
