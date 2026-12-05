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

public import Papers.arxiv_2602_19934.WitnessingUtils
public import Papers.arxiv_2602_19934.BoundedArithmeticStrict
public import Papers.arxiv_2602_19934.HerbrandSaturation
import Mathlib.Tactic.FinCases

/-!
# Witnessing for Length `b`-Induction: `PV_j(→, α, b)` and `lemma_pv_llind`

This module formalizes the staged sequential-oracle language `PVSeqLang i` (`PV_{i+1}(→, α, b)`),
the universal theory `PVSeqTheory i b tBound`, `lemma_pv_llind`, and term-extraction witnessing
from Section 3.3 (`witnessing.tex:137-205`):

* `PVSeqFuncStage i k`, `PVSeqLangStage i k`, `PVSeqFunc i`, `PVSeqLang i`.
* `PVSeqTheory i b tBound`: universal theory extending `TPV i` with clamped `b(|x|)`-step
  iteration symbols `iter`, open `LIND(_, b)` witness symbols `search`, lift axioms, and
  `α(x, y) ≤ tBound(x, y)`.
* `lemma_pv_llind` (`witnessing.tex:171-191`): `∀∃`-conservativity of
  `PVSeqTheory i b tBound ∪ U ∪ LIND(sΣ^b_{i+1}(α), b) ∪ LIND(sΣ^b_{i+1}, b)` over
  `PVSeqTheory i b tBound ∪ U`.
* `thm_lind_term_witness`: extracts a single unary `PVSeqLang i`-term `s(x)` witnessing any
  `∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)` consequence of `TPV i + LIND(sΣ^b_{i+1}, b)`.
-/

public section

namespace Papers.arxiv_2602_19934

open FirstOrder FirstOrder.Language

/-! ### Staged sequential-oracle language `PVSeqLang i` (`witnessing.tex:141-156`) -/

/-- Stage-0 function symbols of `PV_{i+1}(→, α, b)`: all `PV_{i+1}` symbols plus binary oracle `α`.
-/
inductive PVSeqFuncBase (i : ℕ) : ℕ → Type
  | pv {m : ℕ} (f : PVFunc i m) : PVSeqFuncBase i m
  | alpha : PVSeqFuncBase i 2

/-- Stage-`(k + 1)` function symbols built from stage-`k` symbols `Prev`: lifted stage-`k` symbols,
clamped `b(|x|)`-step iteration symbols `iter stepT bndT`, and open-`LIND(_, b)` witness symbols
`search ψ hψ`. -/
inductive PVSeqFuncStep (i : ℕ) (Prev : ℕ → Type) : ℕ → Type
  | lift {m : ℕ} (f : Prev m) : PVSeqFuncStep i Prev m
  | iter {m : ℕ}
      (stepT : (FirstOrder.Language.mk Prev PVRel).Term (Fin m ⊕ Fin 2))
      (bndT : (FirstOrder.Language.mk Prev PVRel).Term (Fin m ⊕ Fin 1)) :
      PVSeqFuncStep i Prev (m + 3)
  | search {m : ℕ}
      (ψ : (FirstOrder.Language.mk Prev PVRel).BoundedFormula (Fin m) 1)
      (hψ : ψ.IsQF) :
      PVSeqFuncStep i Prev (m + 1)

/-- Function symbols at stage `k` of `PV_{i+1}(→, α, b)`. -/
@[expose]
def PVSeqFuncStage (i : ℕ) : ℕ → ℕ → Type
  | 0 => PVSeqFuncBase i
  | k + 1 => PVSeqFuncStep i (PVSeqFuncStage i k)

/-- First-order language at stage `k` of `PV_{i+1}(→, α, b)`. -/
@[expose]
def PVSeqLangStage (i k : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := PVSeqFuncStage i k
  Relations := PVRel

/-- Function symbols of the colimit language `PVSeqLang i` (`⋃_k PV_{i+1}(→, α, b)_k`). -/
inductive PVSeqFunc (i : ℕ) : ℕ → Type
  | mk (k : ℕ) {m : ℕ} (f : PVSeqFuncStage i k m) : PVSeqFunc i m

/-- First-order language of `PV_{i+1}(→, α, b)` (`witnessing.tex:141-161`). -/
@[expose]
def PVSeqLang (i : ℕ) : FirstOrder.Language.{0, 0} where
  Functions := PVSeqFunc i
  Relations := PVRel

/-- Lift a stage-`k` function symbol to any stage `K ≥ k`. -/
@[expose]
def pvSeqLiftFunc {i : ℕ} : ∀ {k K : ℕ}, k ≤ K → ∀ {m : ℕ},
    PVSeqFuncStage i k m → PVSeqFuncStage i K m
  | 0, 0, _, _, f => f
  | _ + 1, 0, h, _, _ => absurd h (Nat.not_succ_le_zero _)
  | k, K + 1, h, _, f =>
    if hEq : k = K + 1 then hEq ▸ f
    else PVSeqFuncStep.lift (pvSeqLiftFunc (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) f)

theorem pvSeqLiftFunc_refl {i k m : ℕ} (f : PVSeqFuncStage i k m) :
    pvSeqLiftFunc (le_refl k) f = f := by
  cases k <;> simp [pvSeqLiftFunc]

theorem pvSeqLiftFunc_succ {i k K m : ℕ} (h : k ≤ K) (f : PVSeqFuncStage i k m) :
    pvSeqLiftFunc (Nat.le_succ_of_le h) f = PVSeqFuncStep.lift (pvSeqLiftFunc h f) := by
  have hne : k ≠ K + 1 := by omega
  simp only [pvSeqLiftFunc, hne, ↓reduceDIte]
  rfl

/-- Stage inclusion `PVSeqLangStage i k →ᴸ PVSeqLangStage i K` for `k ≤ K`. -/
@[expose]
def pvSeqStageLeHom (i : ℕ) {k K : ℕ} (h : k ≤ K) :
    PVSeqLangStage i k →ᴸ PVSeqLangStage i K where
  onFunction _ f := pvSeqLiftFunc h f
  onRelation _ r := r

/-- Inclusion of stage `k` into the colimit language `PVSeqLang i`. -/
@[expose]
def pvSeqStageToFull (i k : ℕ) : PVSeqLangStage i k →ᴸ PVSeqLang i where
  onFunction _ f := .mk k f
  onRelation _ r := r

/-- Canonical inclusion `PVLang i →ᴸ PVSeqLang i`. -/
@[expose]
def pvToSeqHom (i : ℕ) : PVLang i →ᴸ PVSeqLang i where
  onFunction _ f := .mk 0 (.pv f)
  onRelation _ r := r

/-- Canonical inclusion `PVLang 0 →ᴸ PVSeqLang i`. -/
@[expose]
def pv0ToSeqHom (i : ℕ) : PVLang 0 →ᴸ PVSeqLang i :=
  (pvToSeqHom i).comp (pvLangHom (Nat.zero_le i))

/-- Canonical inclusion `PVLang 0 →ᴸ PVSeqLangStage i k`. -/
@[expose]
def pv0ToStageHom (i k : ℕ) : PVLang 0 →ᴸ PVSeqLangStage i k :=
  (pvSeqStageLeHom i (Nat.zero_le k)).comp
    ⟨fun _ f => PVSeqFuncBase.pv (pvFuncLift (Nat.zero_le i) f), fun _ r => r⟩

/-- Binary oracle symbol `α` in `PVSeqLang i`. -/
@[expose]
def pvSeqAlpha (i : ℕ) : PVSeqFunc i 2 := .mk 0 .alpha

theorem pv0ToSeqHom_onFunction (i : ℕ) {m : ℕ} (f : PVFunc 0 m) :
    (pv0ToSeqHom i).onFunction f = PVSeqFunc.mk 0 (.pv (pvFuncLift (Nat.zero_le i) f)) := by
  change (pvToSeqHom i).onFunction ((pvLangHom (Nat.zero_le i)).onFunction f) = _
  rw [pvLangHom_onFunction]; rfl

theorem pv0ToSeqHom_onRelation (i : ℕ) {m : ℕ} (r : PVRel m) :
    (pv0ToSeqHom i).onRelation r = r := by
  change (pvToSeqHom i).onRelation ((pvLangHom (Nat.zero_le i)).onRelation r) = r
  rw [pvLangHom_onRelation]; rfl

theorem pv0ToStageHom_onRelation (i k : ℕ) {m : ℕ} (r : PVRel m) :
    (pv0ToStageHom i k).onRelation r = r := rfl

/-! ### Stage extraction for `PVSeqLang i` terms and quantifier-free formulas -/

/-- Maximum stage index occurring in a `PVSeqLang i`-term. -/
def seqTermStage {i : ℕ} {α : Type} : (PVSeqLang i).Term α → ℕ
  | .var _ => 0
  | .func (.mk k _) ts => max k (Finset.univ.sup fun j => seqTermStage (ts j))

/-- Pull a `PVSeqLang i`-term back into `PVSeqLangStage i K` for any `K ≥ seqTermStage t`. -/
def seqTermToStage {i : ℕ} {α : Type} :
    (t : (PVSeqLang i).Term α) → (K : ℕ) → seqTermStage t ≤ K → (PVSeqLangStage i K).Term α
  | .var a, _, _ => .var a
  | .func (.mk _ f) ts, K, hK =>
    .func (pvSeqLiftFunc (le_trans (le_max_left _ _) hK) f) fun j =>
      seqTermToStage (ts j) K
        (le_trans (Finset.le_sup (f := fun j => seqTermStage (ts j)) (Finset.mem_univ j))
          (le_trans (le_max_right _ _) hK))

/-- Maximum stage index occurring in a `PVSeqLang i`-bounded formula. -/
def seqBFStage {i : ℕ} {α : Type} : ∀ {n : ℕ}, (PVSeqLang i).BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => max (seqTermStage t₁) (seqTermStage t₂)
  | _, .rel _ ts => Finset.univ.sup fun j => seqTermStage (ts j)
  | _, .imp φ₁ φ₂ => max (seqBFStage φ₁) (seqBFStage φ₂)
  | _, .all φ => seqBFStage φ

/-- Pull a `PVSeqLang i`-bounded formula back into `PVSeqLangStage i K` for `K ≥ seqBFStage φ`. -/
def seqBFToStage {i : ℕ} {α : Type} :
    ∀ {n : ℕ} (φ : (PVSeqLang i).BoundedFormula α n) (K : ℕ), seqBFStage φ ≤ K →
      (PVSeqLangStage i K).BoundedFormula α n
  | _, .falsum, _, _ => .falsum
  | _, .equal t₁ t₂, K, hK =>
    .equal (seqTermToStage t₁ K (le_trans (le_max_left _ _) hK))
      (seqTermToStage t₂ K (le_trans (le_max_right _ _) hK))
  | _, .rel R ts, K, hK =>
    .rel R fun j => seqTermToStage (ts j) K
      (le_trans (Finset.le_sup (f := fun j => seqTermStage (ts j)) (Finset.mem_univ j)) hK)
  | _, .imp φ₁ φ₂, K, hK =>
    .imp (seqBFToStage φ₁ K (le_trans (le_max_left _ _) hK))
      (seqBFToStage φ₂ K (le_trans (le_max_right _ _) hK))
  | _, .all φ, K, hK => .all (seqBFToStage φ K hK)

theorem isQF_seqBFToStage {i : ℕ} {α : Type} {n : ℕ} {φ : (PVSeqLang i).BoundedFormula α n}
    (hφ : φ.IsQF) (K : ℕ) (hK : seqBFStage φ ≤ K) : (seqBFToStage φ K hK).IsQF := by
  induction hφ with
  | falsum => exact .falsum
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih1 ih2 =>
    exact (ih1 (le_trans (le_max_left _ _) hK)).imp (ih2 (le_trans (le_max_right _ _) hK))

/-! ### Universal axioms of `PVSeqTheory i b tBound` -/

/-- Universal lift axiom identifying stage-`(k + 1)` `.lift f` with stage-`k` `f`. -/
@[expose]
def pvSeqLiftAxiom (i k : ℕ) {m : ℕ} (f : PVSeqFuncStage i k m) : (PVSeqLang i).Sentence :=
  let vs : Fin m → (PVSeqLang i).Term (Fin m ⊕ Fin 0) := fun j => Term.var (Sum.inl j)
  closeAllFin (Term.func (.mk (k + 1) (.lift f)) vs =' Term.func (.mk k f) vs)

/-- All universal stage-lift axioms. -/
@[expose]
def pvSeqLiftAxioms (i : ℕ) : (PVSeqLang i).Theory :=
  {σ | ∃ (k m : ℕ) (f : PVSeqFuncStage i k m), σ = pvSeqLiftAxiom i k f}

/-- Parameter vector constructor `(a : Fin m, x, w₀, n) : Fin (m + 3) → α`. -/
@[expose]
def iterArgVec {α : Type*} {m : ℕ} (a : Fin m → α) (x w₀ n : α) : Fin (m + 3) → α :=
  Fin.snoc (Fin.snoc (Fin.snoc a x) w₀) n

theorem iterArgVec_cast {α : Type*} {m : ℕ} (a : Fin m → α) (x w₀ n : α) (j : Fin m) :
    iterArgVec a x w₀ n j.castSucc.castSucc.castSucc = a j := by
  simp [iterArgVec]

theorem iterArgVec_x {α : Type*} {m : ℕ} (a : Fin m → α) (x w₀ n : α) :
    iterArgVec a x w₀ n (Fin.last m).castSucc.castSucc = x := by
  simp [iterArgVec]

theorem iterArgVec_w0 {α : Type*} {m : ℕ} (a : Fin m → α) (x w₀ n : α) :
    iterArgVec a x w₀ n (Fin.last (m + 1)).castSucc = w₀ := by
  simp [iterArgVec]

theorem iterArgVec_n {α : Type*} {m : ℕ} (a : Fin m → α) (x w₀ n : α) :
    iterArgVec a x w₀ n (Fin.last (m + 2)) = n := by
  simp [iterArgVec]

/-- Universal `iter` axiom 1 (base case): `∀ a x w₀, iter(a, x, w₀, 0) = w₀`. -/
@[expose]
def pvSeqIterAxiom1 (i : ℕ) (k m : ℕ)
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)) : (PVSeqLang i).Sentence :=
  let e := pv0ToSeqHom i
  let aV : Fin m → (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) :=
    fun j => Term.var (Sum.inl j.castSucc.castSucc)
  let xV : (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last m).castSucc)
  let w0V : (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) := Term.var (Sum.inl (Fin.last (m + 1)))
  let lhs : (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) :=
    Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V (pvZeroT e))
  closeAllFin (lhs =' w0V)

/-- Universal `iter` axiom 2 (step case, `n < b(|x|)`):
`iter(a, x, w₀, n + 1) = min(stepT(a, n, iter(a, x, w₀, n)), bndT(a, n + 1))`. -/
@[expose]
def pvSeqIterAxiom2 (i : ℕ) (b : PVFunc 0 1) (k m : ℕ)
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)) : (PVSeqLang i).Sentence :=
  let e := pv0ToSeqHom i
  let aV : Fin m → (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    fun j => Term.var (Sum.inl j.castSucc.castSucc.castSucc)
  let xV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last m).castSucc.castSucc)
  let w0V : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (m + 1)).castSucc)
  let nV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (m + 2)))
  let curT : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V nV)
  let nextT : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V (pvSuccT e nV))
  let stepEval : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    ((pvSeqStageToFull i k).onTerm stepT).subst (Sum.elim aV ![nV, curT])
  let bndEval : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    ((pvSeqStageToFull i k).onTerm bndT).subst (Sum.elim aV ![pvSuccT e nV])
  let bxT := pvFuncT e b ![pvBitLenT e xV]
  let guard : (PVSeqLang i).Formula (Fin (m + 3)) := pvLt e nV bxT
  let body : (PVSeqLang i).Formula (Fin (m + 3)) :=
    (pvLe e stepEval bndEval ⟹ (nextT =' stepEval)) ⊓
    ((∼(pvLe e stepEval bndEval)) ⟹ (nextT =' bndEval))
  closeAllFin (guard ⟹ body)

/-- Universal `iter` axiom 3 (out-of-range): `∀ a x w₀ n, b(|x|) < n → iter(a, x, w₀, n) = 0`. -/
@[expose]
def pvSeqIterAxiom3 (i : ℕ) (b : PVFunc 0 1) (k m : ℕ)
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)) : (PVSeqLang i).Sentence :=
  let e := pv0ToSeqHom i
  let aV : Fin m → (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    fun j => Term.var (Sum.inl j.castSucc.castSucc.castSucc)
  let xV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last m).castSucc.castSucc)
  let w0V : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (m + 1)).castSucc)
  let nV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.last (m + 2)))
  let curT : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
    Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V nV)
  let bxT := pvFuncT e b ![pvBitLenT e xV]
  closeAllFin (pvLt e bxT nV ⟹ (curT =' pvZeroT e))

/-- All universal `iter` axioms. -/
@[expose]
def pvSeqIterAxioms (i : ℕ) (b : PVFunc 0 1) : (PVSeqLang i).Theory :=
  {σ | ∃ (k m : ℕ) (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)),
    σ = pvSeqIterAxiom1 i k m stepT bndT ∨
    σ = pvSeqIterAxiom2 i b k m stepT bndT ∨
    σ = pvSeqIterAxiom3 i b k m stepT bndT}

/-- Universal `search` axiom for open `LIND(_, b)` (`witnessing.tex:154`):
`∀ a x, (ψ(a, 0) ∧ ¬ψ(a, b(|x|))) → (S(a, x) < b(|x|) ∧ ψ(a, S(a, x)) ∧ ¬ψ(a, S(a, x) + 1))`. -/
@[expose]
def pvSeqSearchAxiom (i : ℕ) (b : PVFunc 0 1) (k m : ℕ)
    (ψ : (PVSeqLangStage i k).BoundedFormula (Fin m) 1) (hψ : ψ.IsQF) : (PVSeqLang i).Sentence :=
  let e := pv0ToSeqHom i
  let ψFull : (PVSeqLang i).BoundedFormula (Fin m) 1 :=
    (pvSeqStageToFull i k).onBoundedFormula ψ
  let aV : Fin m → (PVSeqLang i).Term (Fin (m + 1)) := fun j => Term.var j.castSucc
  let xV : (PVSeqLang i).Term (Fin (m + 1)) := Term.var (Fin.last m)
  let sT : (PVSeqLang i).Term (Fin (m + 1)) :=
    Term.func (.mk (k + 1) (.search ψ hψ)) (Fin.snoc aV xV)
  let bxT : (PVSeqLang i).Term (Fin (m + 1)) := pvFuncT e b ![pvBitLenT e xV]
  let atT (t : (PVSeqLang i).Term (Fin (m + 1))) : (PVSeqLang i).Formula (Fin (m + 1)) :=
    ψFull.toFormula.subst (Sum.elim aV ![t])
  let sT0 : (PVSeqLang i).Term (Fin (m + 1) ⊕ Fin 0) := sT.relabel Sum.inl
  let bxT0 : (PVSeqLang i).Term (Fin (m + 1) ⊕ Fin 0) := bxT.relabel Sum.inl
  let prem : (PVSeqLang i).Formula (Fin (m + 1)) :=
    atT (pvZeroT e) ⊓ ∼(atT bxT)
  let concl : (PVSeqLang i).Formula (Fin (m + 1)) :=
    pvLt e sT0 bxT0 ⊓ atT sT ⊓ ∼(atT (pvSuccT e sT))
  closeAllFin (prem ⟹ concl)

/-- All universal `search` axioms. -/
@[expose]
def pvSeqSearchAxioms (i : ℕ) (b : PVFunc 0 1) : (PVSeqLang i).Theory :=
  {σ | ∃ (k m : ℕ) (ψ : (PVSeqLangStage i k).BoundedFormula (Fin m) 1) (hψ : ψ.IsQF),
    σ = pvSeqSearchAxiom i b k m ψ hψ}

/-- Universal oracle growth-bound axiom `∀ x y, α(x, y) ≤ tBound(x, y)`. -/
@[expose]
def pvSeqAlphaBoundAxiom (i : ℕ) (tBound : PVFunc i 2) : (PVSeqLang i).Sentence :=
  let xT : (PVSeqLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let yT : (PVSeqLang i).Term (Fin 2 ⊕ Fin 0) := Term.var (Sum.inl 1)
  closeAllFin (pvLe (pv0ToSeqHom i) (Term.func (pvSeqAlpha i) ![xT, yT])
    (Term.func (.mk 0 (.pv tBound)) ![xT, yT]))

/-- **Definition (`witnessing.tex:141-161`)**: The universal sequential-oracle theory
`PV_{i+1}(→, α, b)` with oracle output bound `α(x, y) ≤ tBound(x, y)`. -/
@[expose]
def PVSeqTheory (i : ℕ) (b : PVFunc 0 1) (tBound : PVFunc i 2) : (PVSeqLang i).Theory :=
  (pvToSeqHom i).onTheory (TPV i) ∪ pvSeqLiftAxioms i ∪ pvSeqIterAxioms i b ∪
    pvSeqSearchAxioms i b ∪ {pvSeqAlphaBoundAxiom i tBound}

instance isUniversal_PVSeqTheory (i : ℕ) (b : PVFunc 0 1) (tBound : PVFunc i 2) :
    (PVSeqTheory i b tBound).IsUniversal := by
  refine ⟨fun σ hσ => ?_⟩
  rcases hσ with (((hTPV | hLift) | hIter) | hSearch) | hAlpha
  · exact (isUniversal_onTheory (pvToSeqHom i) (T := TPV i)).isUniversal_of_mem hTPV
  · rcases hLift with ⟨k, m, f, rfl⟩
    exact isUniversal_closeAllFin (BoundedFormula.IsAtomic.equal _ _).isQF
  · rcases hIter with ⟨k, m, stepT, bndT, rfl | rfl | rfl⟩
    · exact isUniversal_closeAllFin (BoundedFormula.IsAtomic.equal _ _).isQF
    · exact isUniversal_closeAllFin
        (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
            (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
          (((BoundedFormula.IsAtomic.rel _ _).isQF.imp
              (BoundedFormula.IsAtomic.equal _ _).isQF).inf
            ((BoundedFormula.IsAtomic.rel _ _).isQF.not.imp
              (BoundedFormula.IsAtomic.equal _ _).isQF)))
    · exact isUniversal_closeAllFin
        (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
            (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
          (BoundedFormula.IsAtomic.equal _ _).isQF)
  · rcases hSearch with ⟨k, m, ψ, hψ, rfl⟩
    have hFull : ((pvSeqStageToFull i k).onBoundedFormula ψ).IsQF :=
      isQF_onBoundedFormula (pvSeqStageToFull i k) hψ
    have hAt : ∀ t, (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula.subst
        (Sum.elim (fun j : Fin m => Term.var j.castSucc) ![t])).IsQF := fun t =>
      isQF_subst (isQF_toFormula hFull) _
    exact isUniversal_closeAllFin
      (((hAt _).inf (hAt _).not).imp
        ((((BoundedFormula.IsAtomic.rel _ _).isQF.inf
            (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf (hAt _)).inf (hAt _).not))
  · rw [Set.mem_singleton_iff] at hAlpha
    subst hAlpha
    exact isUniversal_closeAllFin (BoundedFormula.IsAtomic.rel _ _).isQF

theorem pv0ToSeqHom_onTheory_TPV0_subset (i : ℕ) (b : PVFunc 0 1) (tBound : PVFunc i 2) :
    (pv0ToSeqHom i).onTheory (TPV 0) ⊆ PVSeqTheory i b tBound := by
  intro σ hσ
  rcases hσ with ⟨τ, hτ, rfl⟩
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨(pvLangHom (Nat.zero_le i)).onSentence τ,
    pvLangHom_onTheory_TPV_subset (Nat.zero_le i) ⟨τ, hτ, rfl⟩,
    by
      rw [pv0ToSeqHom, LHom.onSentence, LHom.onSentence, LHom.onSentence,
        LHom.onFormula, LHom.onFormula, LHom.onFormula]
      exact (congrFun (LHom.comp_onBoundedFormula (pvToSeqHom i)
        (pvLangHom (Nat.zero_le i))) τ).symm⟩)))

theorem closedUnderDefByCases_PVSeqTheory (i : ℕ) (b : PVFunc 0 1) (tBound : PVFunc i 2)
    {U : (PVSeqLang i).Theory} :
    ClosedUnderDefByCases (PVSeqTheory i b tBound ∪ U) :=
  lemmapvifthenelse (pv0ToSeqHom i) (fun _ R => ⟨R, pv0ToSeqHom_onRelation i R⟩)
    (PVSeqTheory i b tBound ∪ U)
    ((pv0ToSeqHom_onTheory_TPV0_subset i b tBound).trans Set.subset_union_left)

/-! ### Semantic realization helpers for `PVSeqTheory` -/

theorem seq_models_TPV {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound] :
    let _ : (PVLang i).Structure M := (pvToSeqHom i).reduct M
    M ⊨ TPV i := by
  let _ : (PVLang i).Structure M := (pvToSeqHom i).reduct M
  exact (LHom.onTheory_model (pvToSeqHom i) (TPV i)).mp
    (Theory.Model.mono hM (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))))

theorem seq_models_TPV0 {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound] :
    let _ : (PVLang 0).Structure M := (pv0ToSeqHom i).reduct M
    M ⊨ TPV 0 := by
  let _ : (PVLang 0).Structure M := (pv0ToSeqHom i).reduct M
  exact (LHom.onTheory_model (pv0ToSeqHom i) (TPV 0)).mp
    (Theory.Model.mono hM (pv0ToSeqHom_onTheory_TPV0_subset i b tBound))

theorem realize_pvSeqLiftAxiom {i k m : ℕ} (f : PVSeqFuncStage i k m)
    {M : Type*} [(PVSeqLang i).Structure M] :
    M ⊨ pvSeqLiftAxiom i k f ↔
      ∀ v : Fin m → M,
        Structure.funMap (L := PVSeqLang i) (.mk (k + 1) (.lift f)) v =
          Structure.funMap (L := PVSeqLang i) (.mk k f) v := by
  rw [pvSeqLiftAxiom, realize_closeAllFin]
  refine forall_congr' fun v => ?_
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize, Sum.elim_inl]

theorem realize_pvSeqIterAxiom1 {i k m : ℕ}
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1))
    {M : Type*} [(PVSeqLang i).Structure M] :
    M ⊨ pvSeqIterAxiom1 i k m stepT bndT ↔
      ∀ v : Fin (m + 2) → M,
        let e := pv0ToSeqHom i
        let aV : Fin m → (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) :=
          fun j => Term.var (Sum.inl j.castSucc.castSucc)
        let xV : (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last m).castSucc)
        let w0V : (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last (m + 1)))
        let lhs : (PVSeqLang i).Term (Fin (m + 2) ⊕ Fin 0) :=
          Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V (pvZeroT e))
        Formula.Realize (lhs =' w0V) v := by
  rw [pvSeqIterAxiom1, realize_closeAllFin]

theorem realize_pvSeqIterAxiom2 {i : ℕ} {b : PVFunc 0 1} {k m : ℕ}
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1))
    {M : Type*} [(PVSeqLang i).Structure M] :
    M ⊨ pvSeqIterAxiom2 i b k m stepT bndT ↔
      ∀ v : Fin (m + 3) → M,
        let e := pv0ToSeqHom i
        let aV : Fin m → (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          fun j => Term.var (Sum.inl j.castSucc.castSucc.castSucc)
        let xV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last m).castSucc.castSucc)
        let w0V : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last (m + 1)).castSucc)
        let nV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last (m + 2)))
        let curT : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V nV)
        let nextT : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V (pvSuccT e nV))
        let stepEval : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          ((pvSeqStageToFull i k).onTerm stepT).subst (Sum.elim aV ![nV, curT])
        let bndEval : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          ((pvSeqStageToFull i k).onTerm bndT).subst (Sum.elim aV ![pvSuccT e nV])
        let bxT := pvFuncT e b ![pvBitLenT e xV]
        let guard : (PVSeqLang i).Formula (Fin (m + 3)) := pvLt e nV bxT
        let body : (PVSeqLang i).Formula (Fin (m + 3)) :=
          (pvLe e stepEval bndEval ⟹ (nextT =' stepEval)) ⊓
          ((∼(pvLe e stepEval bndEval)) ⟹ (nextT =' bndEval))
        Formula.Realize (guard ⟹ body) v := by
  rw [pvSeqIterAxiom2, realize_closeAllFin]

theorem realize_pvSeqIterAxiom3 {i : ℕ} {b : PVFunc 0 1} {k m : ℕ}
    (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1))
    {M : Type*} [(PVSeqLang i).Structure M] :
    M ⊨ pvSeqIterAxiom3 i b k m stepT bndT ↔
      ∀ v : Fin (m + 3) → M,
        let e := pv0ToSeqHom i
        let aV : Fin m → (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          fun j => Term.var (Sum.inl j.castSucc.castSucc.castSucc)
        let xV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last m).castSucc.castSucc)
        let w0V : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last (m + 1)).castSucc)
        let nV : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.var (Sum.inl (Fin.last (m + 2)))
        let curT : (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0) :=
          Term.func (.mk (k + 1) (.iter stepT bndT)) (iterArgVec aV xV w0V nV)
        let bxT := pvFuncT e b ![pvBitLenT e xV]
        Formula.Realize (pvLt e bxT nV ⟹ (curT =' pvZeroT e)) v := by
  rw [pvSeqIterAxiom3, realize_closeAllFin]

theorem realize_pvSeqSearchAxiom {i : ℕ} {b : PVFunc 0 1} {k m : ℕ}
    (ψ : (PVSeqLangStage i k).BoundedFormula (Fin m) 1) (hψ : ψ.IsQF)
    {M : Type*} [(PVSeqLang i).Structure M] :
    M ⊨ pvSeqSearchAxiom i b k m ψ hψ ↔
      ∀ v : Fin (m + 1) → M,
        let e := pv0ToSeqHom i
        let ψFull : (PVSeqLang i).BoundedFormula (Fin m) 1 :=
          (pvSeqStageToFull i k).onBoundedFormula ψ
        let aV : Fin m → (PVSeqLang i).Term (Fin (m + 1)) := fun j => Term.var j.castSucc
        let xV : (PVSeqLang i).Term (Fin (m + 1)) := Term.var (Fin.last m)
        let sT : (PVSeqLang i).Term (Fin (m + 1)) :=
          Term.func (.mk (k + 1) (.search ψ hψ)) (Fin.snoc aV xV)
        let bxT : (PVSeqLang i).Term (Fin (m + 1)) := pvFuncT e b ![pvBitLenT e xV]
        let atT (t : (PVSeqLang i).Term (Fin (m + 1))) : (PVSeqLang i).Formula (Fin (m + 1)) :=
          ψFull.toFormula.subst (Sum.elim aV ![t])
        let sT0 : (PVSeqLang i).Term (Fin (m + 1) ⊕ Fin 0) := sT.relabel Sum.inl
        let bxT0 : (PVSeqLang i).Term (Fin (m + 1) ⊕ Fin 0) := bxT.relabel Sum.inl
        let prem : (PVSeqLang i).Formula (Fin (m + 1)) := atT (pvZeroT e) ⊓ ∼(atT bxT)
        let concl : (PVSeqLang i).Formula (Fin (m + 1)) :=
          pvLt e sT0 bxT0 ⊓ atT sT ⊓ ∼(atT (pvSuccT e sT))
        Formula.Realize (prem ⟹ concl) v := by
  rw [pvSeqSearchAxiom, realize_closeAllFin]

theorem realize_pvSeqAlphaBoundAxiom {i : ℕ} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] :
    M ⊨ pvSeqAlphaBoundAxiom i tBound ↔
      ∀ x y : M, Structure.RelMap (L := PVSeqLang i) PVRel.le
        ![Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) ![x, y],
          Structure.funMap (L := PVSeqLang i) (.mk 0 (.pv tBound)) ![x, y] ] := by
  rw [pvSeqAlphaBoundAxiom, realize_closeAllFin]
  have hv2 : ∀ v : Fin 2 → M, (fun k : Fin 2 =>
      (![(Term.var (Sum.inl 0) : (PVSeqLang i).Term (Fin 2 ⊕ Fin 0)),
        Term.var (Sum.inl 1)] k).realize (Sum.elim v (default : Fin 0 → M))) = ![v 0, v 1] :=
    fun v => by ext k; fin_cases k <;> rfl
  refine ⟨fun h x y => by
    simpa only [Formula.Realize, realize_pvLe, pv0ToSeqHom_onRelation, Term.realize, hv2,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h ![x, y],
    fun h v => by
    simpa only [Formula.Realize, realize_pvLe, pv0ToSeqHom_onRelation, Term.realize, hv2] using
      h (v 0) (v 1)⟩

private theorem seq_lift_spec {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {k K m : ℕ} (h : k ≤ K) (f : PVSeqFuncStage i k m) (v : Fin m → M) :
    Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk K (pvSeqLiftFunc h f)) v =
      Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk k f) v := by
  induction K with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk0
    rw [pvSeqLiftFunc_refl]
  | succ K ih =>
    by_cases hEq : k = K + 1
    · subst hEq; rw [pvSeqLiftFunc_refl]
    · have hle : k ≤ K := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
      have hAx := hM.realize_of_mem _
        (Or.inl (Or.inl (Or.inl (Or.inr ⟨K, m, pvSeqLiftFunc hle f, rfl⟩))))
      rw [pvSeqLiftAxiom, realize_closeAllFin] at hAx
      have hAx' := hAx v
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize,
        Sum.elim_inl] at hAx'
      have hstep : pvSeqLiftFunc h f = PVSeqFuncStep.lift (pvSeqLiftFunc hle f) := by
        simp only [pvSeqLiftFunc, hEq, ↓reduceDIte]
        rfl
      rw [hstep]
      exact hAx'.trans (ih hle)

private theorem seq_realize_termToStage {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {α : Type} (t : (PVSeqLang i).Term α) (K : ℕ) (hK : seqTermStage t ≤ K) (v : α → M) :
    ((pvSeqStageToFull i K).onTerm (seqTermToStage t K hK)).realize v = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | mk k g =>
      simp only [seqTermToStage, LHom.onTerm, Term.realize, pvSeqStageToFull]
      rw [seq_lift_spec (hM := hM)]
      congr 1; ext j
      exact ih j _

private theorem seq_realize_bfToStage {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {α : Type} {n : ℕ} (φ : (PVSeqLang i).BoundedFormula α n) (K : ℕ) (hK : seqBFStage φ ≤ K) :
    ∀ (v : α → M) (xs : Fin n → M),
      ((pvSeqStageToFull i K).onBoundedFormula (seqBFToStage φ K hK)).Realize v xs ↔
        φ.Realize v xs := by
  induction φ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro v xs
    simp only [seqBFToStage, LHom.onBoundedFormula, BoundedFormula.Realize]
    rw [BoundedFormula.realize_bdEqual, seq_realize_termToStage (hM := hM),
      seq_realize_termToStage (hM := hM)]
  | rel R ts =>
    intro v xs
    simp only [seqBFToStage, LHom.onBoundedFormula, BoundedFormula.Realize, pvSeqStageToFull]
    refine iff_of_eq (congrArg (Structure.RelMap R) ?_)
    ext j
    exact seq_realize_termToStage (hM := hM) (ts j) K _ (Sum.elim v xs)
  | imp φ₁ φ₂ ih1 ih2 =>
    intro v xs
    simp only [seqBFToStage, LHom.onBoundedFormula, BoundedFormula.realize_imp]
    exact imp_congr (ih1 _ v xs) (ih2 _ v xs)
  | all φ ih =>
    intro v xs
    simp only [seqBFToStage, LHom.onBoundedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih hK v (Fin.snoc xs a)

private theorem seq_realize_stageLeHom_term {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {α : Type} {k K : ℕ} (h : k ≤ K) (t : (PVSeqLangStage i k).Term α) (v : α → M) :
    ((pvSeqStageToFull i K).onTerm ((pvSeqStageLeHom i h).onTerm t)).realize v =
      ((pvSeqStageToFull i k).onTerm t).realize v := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    let f' : PVSeqFuncStage i k _ := f
    change Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk K (pvSeqLiftFunc h f'))
        (fun j => ((pvSeqStageToFull i K).onTerm ((pvSeqStageLeHom i h).onTerm (ts j))).realize v) =
      Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk k f')
        (fun j => ((pvSeqStageToFull i k).onTerm (ts j)).realize v)
    rw [seq_lift_spec (hM := hM)]
    congr 1; ext j; exact ih j

private theorem seq_realize_stageLeHom_bf {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {α : Type} {n k K : ℕ} (h : k ≤ K) (φ : (PVSeqLangStage i k).BoundedFormula α n) :
    ∀ (v : α → M) (xs : Fin n → M),
      ((pvSeqStageToFull i K).onBoundedFormula ((pvSeqStageLeHom i h).onBoundedFormula φ)).Realize
          v xs ↔
        ((pvSeqStageToFull i k).onBoundedFormula φ).Realize v xs := by
  induction φ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro v xs
    change (((pvSeqStageToFull i K).onTerm ((pvSeqStageLeHom i h).onTerm t₁)).realize
          (Sum.elim v xs) =
        ((pvSeqStageToFull i K).onTerm ((pvSeqStageLeHom i h).onTerm t₂)).realize
          (Sum.elim v xs)) ↔
      (((pvSeqStageToFull i k).onTerm t₁).realize (Sum.elim v xs) =
        ((pvSeqStageToFull i k).onTerm t₂).realize (Sum.elim v xs))
    rw [seq_realize_stageLeHom_term (hM := hM), seq_realize_stageLeHom_term (hM := hM)]
  | rel R ts =>
    intro v xs
    change Structure.RelMap (L := PVSeqLang i) R
        (fun j => ((pvSeqStageToFull i K).onTerm ((pvSeqStageLeHom i h).onTerm (ts j))).realize
          (Sum.elim v xs)) ↔
      Structure.RelMap (L := PVSeqLang i) R
        (fun j => ((pvSeqStageToFull i k).onTerm (ts j)).realize (Sum.elim v xs))
    refine iff_of_eq (congrArg (Structure.RelMap (L := PVSeqLang i) R) ?_)
    ext j; exact seq_realize_stageLeHom_term (hM := hM) h (ts j) (Sum.elim v xs)
  | imp φ₁ φ₂ ih1 ih2 =>
    intro v xs
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_imp]
    exact imp_congr (ih1 v xs) (ih2 v xs)
  | all φ ih =>
    intro v xs
    simp only [LHom.onBoundedFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a => ih v (Fin.snoc xs a)

private theorem seq_iter_spec1 {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {k m : ℕ} (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)) (a : Fin m → M) (x w₀ : M) :
    Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.iter stepT bndT))
      (iterArgVec a x w₀ (Structure.funMap ((pv0ToSeqHom i).onFunction (pvZero 0)) ![])) = w₀ := by
  have hAx := hM.realize_of_mem _ (Or.inl (Or.inl (Or.inr ⟨k, m, stepT, bndT, Or.inl rfl⟩)))
  rw [pvSeqIterAxiom1, realize_closeAllFin] at hAx
  have hAx' := hAx (Fin.snoc (Fin.snoc a x) w₀)
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize] at hAx'
  have hvec : (fun r : Fin (m + 3) =>
      (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc))
        (Term.var (Sum.inl (Fin.last m).castSucc))
        (Term.var (Sum.inl (Fin.last (m + 1))))
        (pvZeroT (pv0ToSeqHom i)) r).realize
        (Sum.elim (Fin.snoc (Fin.snoc a x) w₀) (default : Fin 0 → M))) =
      iterArgVec a x w₀ (Structure.funMap ((pv0ToSeqHom i).onFunction (pvZero 0)) ![]) := by
    ext r
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r
    · simp only [iterArgVec_n, realize_pvZeroT]
    · simp only [iterArgVec_w0, Term.realize, Sum.elim_inl, Fin.snoc_last]
    · simp only [iterArgVec_x, Term.realize, Sum.elim_inl, Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [iterArgVec_cast, Term.realize, Sum.elim_inl, Fin.snoc_castSucc]
  rw [hvec] at hAx'
  simpa only [Sum.elim_inl, Fin.snoc_last] using hAx'

private theorem seq_iter_spec2 {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {k m : ℕ} (stepT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 2))
    (bndT : (PVSeqLangStage i k).Term (Fin m ⊕ Fin 1)) (a : Fin m → M) (x w₀ n : M)
    (hlt : Structure.RelMap (L := PVSeqLang i) PVRel.le
        ![n, Structure.funMap ((pv0ToSeqHom i).onFunction b)
          ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] ] ∧
      n ≠ Structure.funMap ((pv0ToSeqHom i).onFunction b)
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ]) :
    let cur := Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.iter stepT bndT))
      (iterArgVec a x w₀ n)
    let nxt := Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.iter stepT bndT))
      (iterArgVec a x w₀ (Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0)) ![n]))
    let sv := ((pvSeqStageToFull i k).onTerm stepT).realize (Sum.elim a ![n, cur])
    let bv := ((pvSeqStageToFull i k).onTerm bndT).realize
      (Sum.elim a ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0)) ![n] ])
    (Structure.RelMap (L := PVSeqLang i) PVRel.le ![sv, bv] → nxt = sv) ∧
    (¬Structure.RelMap (L := PVSeqLang i) PVRel.le ![sv, bv] → nxt = bv) := by
  have hAx := hM.realize_of_mem _
    (Or.inl (Or.inl (Or.inr ⟨k, m, stepT, bndT, Or.inr (Or.inl rfl)⟩)))
  rw [pvSeqIterAxiom2, realize_closeAllFin] at hAx
  let v : Fin (m + 3) → M := iterArgVec a x w₀ n
  have hAx' := hAx v
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_pvLt, realize_pvLe,
    pv0ToSeqHom_onRelation] at hAx'
  have hcur : (Term.func (.mk (k + 1) (.iter stepT bndT))
      (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
        (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
        (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
        (Term.var (Sum.inl (Fin.last (m + 2))))) :
      (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize (Sum.elim v (default : Fin 0 → M)) =
      Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.iter stepT bndT))
        (iterArgVec a x w₀ n) := by
    simp only [Term.realize]
    congr 1; ext r
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r
    · simp [v, iterArgVec_n]
    · simp [v, iterArgVec_w0]
    · simp [v, iterArgVec_x]
    · simp [v, iterArgVec_cast]
  have hnxt : (Term.func (.mk (k + 1) (.iter stepT bndT))
      (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
        (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
        (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
        (pvSuccT (pv0ToSeqHom i) (Term.var (Sum.inl (Fin.last (m + 2)))))) :
      (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize (Sum.elim v (default : Fin 0 → M)) =
      Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.iter stepT bndT))
        (iterArgVec a x w₀ (Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0)) ![n])) := by
    simp only [Term.realize]
    congr 1; ext r
    refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r
    · simp [v, iterArgVec_n, realize_pvSuccT]
    · simp [v, iterArgVec_w0]
    · simp [v, iterArgVec_x]
    · simp [v, iterArgVec_cast]
  have hstepR : (((pvSeqStageToFull i k).onTerm stepT).subst (Sum.elim
      (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
      ![Term.var (Sum.inl (Fin.last (m + 2))),
        Term.func (.mk (k + 1) (.iter stepT bndT))
          (iterArgVec (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))
            (Term.var (Sum.inl (Fin.last (m + 1)).castSucc))
            (Term.var (Sum.inl (Fin.last (m + 2)))))])).realize
      (Sum.elim v (default : Fin 0 → M)) =
      ((pvSeqStageToFull i k).onTerm stepT).realize
        (Sum.elim a ![n, Structure.funMap (L := PVSeqLang i)
          (PVSeqFunc.mk (k + 1) (.iter stepT bndT)) (iterArgVec a x w₀ n)]) := by
    rw [Term.realize_subst]
    congr 1; ext (j | r)
    · simp [v, iterArgVec_cast]
    · fin_cases r
      · simp [v, iterArgVec_n]
      · exact hcur
  have hbndR : (((pvSeqStageToFull i k).onTerm bndT).subst (Sum.elim
      (fun j : Fin m => Term.var (Sum.inl j.castSucc.castSucc.castSucc))
      ![pvSuccT (pv0ToSeqHom i) (Term.var (Sum.inl (Fin.last (m + 2))))])).realize
      (Sum.elim v (default : Fin 0 → M)) =
      ((pvSeqStageToFull i k).onTerm bndT).realize
        (Sum.elim a ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0)) ![n] ]) := by
    rw [Term.realize_subst]
    congr 1; ext (j | r)
    · simp [v, iterArgVec_cast]
    · fin_cases r; simp [v, iterArgVec_n, realize_pvSuccT]
  have hbx : (pvFuncT (pv0ToSeqHom i) b
      ![pvBitLenT (pv0ToSeqHom i) (Term.var (Sum.inl (Fin.last m).castSucc.castSucc))]).realize
        (Sum.elim v (default : Fin 0 → M)) =
      Structure.funMap ((pv0ToSeqHom i).onFunction b)
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] := by
    simp [realize_pvBitLenT, realize_pvFuncT1, v, iterArgVec_x]
  have hvn : (Term.var (Sum.inl (Fin.last (m + 2))) :
      (PVSeqLang i).Term (Fin (m + 3) ⊕ Fin 0)).realize (Sum.elim v (default : Fin 0 → M)) = n := by
    simp [v, iterArgVec_n]
  rw [hvn, hbx, hnxt, hstepR, hbndR] at hAx'
  exact hAx' hlt

private theorem seq_search_spec {i : ℕ} {b : PVFunc 0 1} {tBound : PVFunc i 2}
    {M : Type*} [(PVSeqLang i).Structure M] [hM : M ⊨ PVSeqTheory i b tBound]
    {k m : ℕ} (ψ : (PVSeqLangStage i k).BoundedFormula (Fin m) 1) (hψ : ψ.IsQF)
    (a : Fin m → M) (x : M)
    (h0 : ((pvSeqStageToFull i k).onBoundedFormula ψ).Realize a
      ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvZero 0)) ![] ])
    (hEnd : ¬((pvSeqStageToFull i k).onBoundedFormula ψ).Realize a
      ![Structure.funMap ((pv0ToSeqHom i).onFunction b)
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] ]) :
    let s := Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.search ψ hψ))
      (Fin.snoc a x)
    let bx := Structure.funMap ((pv0ToSeqHom i).onFunction b)
      ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ]
    (Structure.RelMap (L := PVSeqLang i) PVRel.le ![s, bx] ∧ s ≠ bx) ∧
    ((pvSeqStageToFull i k).onBoundedFormula ψ).Realize a ![s] ∧
    ¬((pvSeqStageToFull i k).onBoundedFormula ψ).Realize a
      ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0)) ![s] ] := by
  have hAx := hM.realize_of_mem _ (Or.inl (Or.inr ⟨k, m, ψ, hψ, rfl⟩))
  rw [pvSeqSearchAxiom, realize_closeAllFin] at hAx
  let v : Fin (m + 1) → M := Fin.snoc a x
  have hAx' := hAx v
  have hat : ∀ t : (PVSeqLang i).Term (Fin (m + 1)),
      Formula.Realize (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula.subst
          (Sum.elim (fun j : Fin m => Term.var j.castSucc) ![t])) v ↔
        ((pvSeqStageToFull i k).onBoundedFormula ψ).Realize a ![t.realize v] := fun t => by
    rw [Formula.Realize, BoundedFormula.realize_subst]
    change (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula).Realize _ ↔ _
    rw [BoundedFormula.realize_toFormula]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize _) ?_ ?_)
    · ext j; simp [v]
    · ext r; fin_cases r; rfl
  have hsEq : (Term.func (.mk (k + 1) (.search ψ hψ))
      (Fin.snoc (fun j : Fin m => Term.var j.castSucc) (Term.var (Fin.last m))) :
      (PVSeqLang i).Term (Fin (m + 1))).realize v =
      Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.search ψ hψ)) (Fin.snoc a x) := by
    simp only [Term.realize]
    congr 1; ext r
    refine Fin.lastCases ?_ (fun j => ?_) r <;> simp [v]
  have hbxEq : (pvFuncT (pv0ToSeqHom i) b
      ![pvBitLenT (pv0ToSeqHom i) (Term.var (Fin.last m))]).realize v =
      Structure.funMap ((pv0ToSeqHom i).onFunction b)
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] := by
    simp [realize_pvBitLenT, realize_pvFuncT1, v]
  simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_pvLt, pv0ToSeqHom_onRelation, Term.realize_relabel] at hAx'
  have hrelS : ((Term.func (.mk (k + 1) (.search ψ hψ))
      (Fin.snoc (fun j : Fin m => Term.var j.castSucc) (Term.var (Fin.last m))) :
      (PVSeqLang i).Term (Fin (m + 1))).realize (Sum.elim v (default : Fin 0 → M) ∘ Sum.inl)) =
      Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.search ψ hψ)) (Fin.snoc a x) := by
    simpa only [Sum.elim_comp_inl] using hsEq
  have hrelBx : (pvFuncT (pv0ToSeqHom i) b
      ![pvBitLenT (pv0ToSeqHom i) (Term.var (Fin.last m))]).realize
        (Sum.elim v (default : Fin 0 → M) ∘ Sum.inl) =
      Structure.funMap ((pv0ToSeqHom i).onFunction b)
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] := by
    simpa only [Sum.elim_comp_inl] using hbxEq
  have h0' : Formula.Realize (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula.subst
      (Sum.elim (fun j : Fin m => Term.var j.castSucc) ![pvZeroT (pv0ToSeqHom i)])) v := by
    rw [hat, realize_pvZeroT]; exact h0
  have hEnd' : ¬Formula.Realize (((pvSeqStageToFull i k).onBoundedFormula ψ).toFormula.subst
      (Sum.elim (fun j : Fin m => Term.var j.castSucc)
        ![pvFuncT (pv0ToSeqHom i) b
          ![pvBitLenT (pv0ToSeqHom i) (Term.var (Fin.last m))] ])) v := by
    rw [hat, hbxEq]; exact hEnd
  obtain ⟨⟨h1, h2⟩, h3⟩ := hAx' ⟨h0', hEnd'⟩
  rw [hrelS, hrelBx] at h1
  have h2' := (hat _).mp h2
  rw [hsEq] at h2'
  have h3' : ¬((pvSeqStageToFull i k).onBoundedFormula ψ).Realize a
      ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0))
        ![Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (k + 1) (.search ψ hψ))
          (Fin.snoc a x)] ] := by
    intro hc
    apply h3
    change Formula.Realize _ v
    rw [hat]
    simpa only [realize_pvSuccT, realize_pvFuncT1, hsEq] using hc
  exact ⟨h1, h2', h3'⟩

/-! ### Herbrand saturation implies `LIND(sΣ^b_{i+1}(α), b)` and `LIND(sΣ^b_{i+1}, b)` -/

/-- **Definition (`witnessing.tex:166-169`)**: Relativized strict `sΣ^b_{i+1}(α)` formulas in
`PVSeqLang i`: formulas obtained from a strict `sΣ^b_{i+1}` formula (over `PVLang 0`) by
substituting `PVSeqLang i`-terms for its free parameters. -/
def IsStrictSigmaBAlphaSeq (i : ℕ) {m k : ℕ} (φ : (PVSeqLang i).BoundedFormula (Fin m) k) :
    Prop :=
  ∃ (m₀ : ℕ) (φ₀ : (PVLang 0).BoundedFormula (Fin m₀) k)
    (subs : Fin m₀ → (PVSeqLang i).Term (Fin m)),
    IsStrictSigmaB (i + 1) φ₀ ∧
    φ = ((pv0ToSeqHom i).onBoundedFormula φ₀).subst subs

/-- Any Herbrand-saturated model `Mhat` of `PVSeqTheory i b tBound ∪ U` satisfies
`LIND(φ, b)` for every `∃`-open formula `φ = bdEx bnd θ` (`θ` QF in `PVSeqLang i`). -/
theorem herbrandSaturated_models_lind_exQF {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    {U : (PVSeqLang i).Theory}
    {Mhat : Type} [(PVSeqLang i).Structure Mhat] [Nonempty Mhat]
    [hMhat : Mhat ⊨ (PVSeqTheory i b tBound ∪ U)]
    (hsat : ∀ (m p : ℕ) (φ : (PVSeqLang i).BoundedFormula (Fin m ⊕ Fin p) 1), φ.IsQF →
      ∀ a : Fin p → Mhat, (∀ x : Fin m → Mhat, ∃ y : Mhat, φ.Realize (Sum.elim x a) ![y]) →
      ∃ (k : ℕ) (c : Fin k → Mhat) (ts : Finset ((PVSeqLang i).Term (Fin m ⊕ Fin k))),
        ts.Nonempty ∧ ∀ x : Fin m → Mhat, ∃ t ∈ ts,
          φ.Realize (Sum.elim x a) ![t.realize (Sum.elim x c)])
    {m : ℕ} (bnd : (PVSeqLang i).Term (Fin m ⊕ Fin 1))
    (θ : (PVSeqLang i).BoundedFormula (Fin m) 2) (hθ : θ.IsQF)
    (p : Fin m → Mhat) (x : Mhat)
    (hbase : (bdEx (pv0ToSeqHom i) bnd θ).Realize p
      ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvZero 0)) ![] ])
    (hstep : ∀ j : Mhat,
      (Structure.RelMap (L := PVSeqLang i) PVRel.le
          ![j, Structure.funMap ((pv0ToSeqHom i).onFunction b)
            ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] ] ∧
        j ≠ Structure.funMap ((pv0ToSeqHom i).onFunction b)
          ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ]) →
      (bdEx (pv0ToSeqHom i) bnd θ).Realize p ![j] →
      (bdEx (pv0ToSeqHom i) bnd θ).Realize p
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvSucc 0)) ![j] ]) :
    (bdEx (pv0ToSeqHom i) bnd θ).Realize p
      ![Structure.funMap ((pv0ToSeqHom i).onFunction b)
        ![Structure.funMap ((pv0ToSeqHom i).onFunction (pvBitLen 0)) ![x] ] ] := by
  let e := pv0ToSeqHom i
  have hMSeq : Mhat ⊨ PVSeqTheory i b tBound := Theory.Model.mono hMhat Set.subset_union_left
  let jV : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let wV : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 1))
  let xV : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1) :=
    Term.var (Sum.inl (Sum.inr (Fin.last m)))
  let w'V : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let pV : Fin m → (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1) :=
    fun r => Term.var (Sum.inl (Sum.inr r.castSucc))
  let bndAt (t : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1)) :
      (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1) :=
    bnd.subst (Sum.elim pV ![t])
  let θAt (t₁ t₂ : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1)) :
      (PVSeqLang i).BoundedFormula (Fin 2 ⊕ Fin (m + 1)) 1 :=
    (θ.toFormula.subst (Sum.elim (fun r => (pV r).relabel (Equiv.sumAssoc _ _ _))
      ![t₁.relabel (Equiv.sumAssoc _ _ _), t₂.relabel (Equiv.sumAssoc _ _ _)])).relabel
      (Equiv.sumAssoc _ _ _).symm
  have hθAt_qf : ∀ t₁ t₂, (θAt t₁ t₂).IsQF := fun _ _ =>
    (isQF_subst (isQF_toFormula hθ) _).relabel _
  let bxT := pvFuncT e b ![pvBitLenT e xV]
  let χ : (PVSeqLang i).BoundedFormula (Fin 2 ⊕ Fin (m + 1)) 1 :=
    (pvLt e jV bxT ⊓ pvLe e wV (bndAt jV) ⊓ θAt jV wV) ⟹
      (pvLe e w'V (bndAt (pvSuccT e jV)) ⊓ θAt (pvSuccT e jV) w'V)
  have hχ_qf : χ.IsQF :=
    (((BoundedFormula.IsAtomic.rel _ _).isQF.inf
        (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
      (BoundedFormula.IsAtomic.rel _ _).isQF |>.inf (hθAt_qf _ _)).imp
      ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (hθAt_qf _ _))
  let aParam : Fin (m + 1) → Mhat := Fin.snoc p x
  have hθAt_real : ∀ t₁ t₂ (jw : Fin 2 → Mhat) (w' : Mhat),
      (θAt t₁ t₂).Realize (Sum.elim jw aParam) ![w'] ↔
        θ.Realize p ![t₁.realize (Sum.elim (Sum.elim jw aParam) ![w']),
          t₂.realize (Sum.elim (Sum.elim jw aParam) ![w'])] := fun t₁ t₂ jw w' => by
    dsimp only [θAt]
    rw [BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
    have h0 : (![w'] ∘ Fin.natAdd 1 : Fin 0 → Mhat) = default := Subsingleton.elim _ _
    have h1 : (![w'] ∘ Fin.castAdd 0 : Fin 1 → Mhat) = ![w'] := by ext r; fin_cases r; rfl
    rw [h0, h1]
    change θ.toFormula.Realize _ ↔ _
    rw [BoundedFormula.realize_toFormula]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize θ) ?_ ?_)
    · ext r; simp [pV, aParam]
    · ext r; fin_cases r <;> simp [Term.realize_relabel, Function.comp_assoc]
  have hχ_real : ∀ (j w w' : Mhat), χ.Realize (Sum.elim ![j, w] aParam) ![w'] ↔
      (((Structure.RelMap (L := PVSeqLang i) PVRel.le
            ![j, Structure.funMap (e.onFunction b)
              ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] ∧
          j ≠ Structure.funMap (e.onFunction b)
            ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]) ∧
        Structure.RelMap (L := PVSeqLang i) PVRel.le ![w, bnd.realize (Sum.elim p ![j])] ∧
        θ.Realize p ![j, w]) →
        Structure.RelMap (L := PVSeqLang i) PVRel.le
          ![w', bnd.realize (Sum.elim p ![Structure.funMap (e.onFunction (pvSucc 0)) ![j] ])] ∧
        θ.Realize p ![Structure.funMap (e.onFunction (pvSucc 0)) ![j], w']) := fun j w w' => by
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_inf, realize_pvLt, realize_pvLe, realize_pvLe, pv0ToSeqHom_onRelation,
      hθAt_real, hθAt_real]
    have hbndR : ∀ t : (PVSeqLang i).Term ((Fin 2 ⊕ Fin (m + 1)) ⊕ Fin 1),
        (bndAt t).realize (Sum.elim (Sum.elim ![j, w] aParam) ![w']) =
          bnd.realize (Sum.elim p ![t.realize (Sum.elim (Sum.elim ![j, w] aParam) ![w'])]) :=
      fun t => by
        dsimp only [bndAt]
        rw [Term.realize_subst]
        congr 1; ext (r | l)
        · simp [pV, aParam]
        · fin_cases l; rfl
    rw [hbndR, hbndR]
    simp [bxT, realize_pvBitLenT, realize_pvSuccT, realize_pvFuncT1, jV, wV, xV, w'V, aParam,
      Term.realize,
      and_assoc]
  have hall : ∀ v : Fin 2 → Mhat, ∃ w' : Mhat, χ.Realize (Sum.elim v aParam) ![w'] := by
    intro v
    have hv : v = ![v 0, v 1] := by ext r; fin_cases r <;> rfl
    rw [hv]
    by_cases hpre : (Structure.RelMap (L := PVSeqLang i) PVRel.le
          ![v 0, Structure.funMap (e.onFunction b)
            ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] ∧
        v 0 ≠ Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]) ∧
      Structure.RelMap (L := PVSeqLang i) PVRel.le ![v 1, bnd.realize (Sum.elim p ![v 0])] ∧
      θ.Realize p ![v 0, v 1]
    · have hbd0 : (bdEx e bnd θ).Realize p ![v 0] := by
        rw [realize_bdEx]
        refine ⟨v 1, by simpa only [e, pv0ToSeqHom_onRelation] using hpre.2.1, ?_⟩
        have hsn : Fin.snoc ![v 0] (v 1) = ![v 0, v 1] := by ext r; fin_cases r <;> rfl
        rw [hsn]; exact hpre.2.2
      obtain ⟨w', hw'le, hθw'⟩ := (realize_bdEx e bnd θ p _).mp (hstep (v 0) hpre.1 hbd0)
      have hsn : Fin.snoc ![Structure.funMap (e.onFunction (pvSucc 0)) ![v 0] ] w' =
          ![Structure.funMap (e.onFunction (pvSucc 0)) ![v 0], w'] := by
        ext r; fin_cases r <;> rfl
      rw [hsn] at hθw'
      exact ⟨w', (hχ_real (v 0) (v 1) w').mpr fun _ =>
        ⟨by simpa only [e, pv0ToSeqHom_onRelation] using hw'le, hθw'⟩⟩
    · exact ⟨Classical.arbitrary Mhat, (hχ_real (v 0) (v 1) _).mpr fun h => (hpre h).elim⟩
  obtain ⟨k, cParam, ts, hne, hts⟩ := hsat 2 (m + 1) χ hχ_qf aParam hall
  -- Combine `ts` into a single `PVSeqLang i`-term `stepFull : Term (Fin N ⊕ Fin 2)`.
  let N := m + 1 + k
  let ePar : Fin (m + 1) ⊕ Fin k ≃ Fin N := finSumFinEquiv
  let eIdx : (Fin 2 ⊕ Fin (m + 1)) ⊕ Fin k ≃ Fin (N + 2) :=
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumComm (Fin 2) (Fin (m + 1) ⊕ Fin k))).trans
      ((Equiv.sumCongr ePar (Equiv.refl (Fin 2))).trans finSumFinEquiv)
  let χN : (PVSeqLang i).BoundedFormula (Fin (N + 2)) 1 :=
    χ.subst (fun r => Term.var (eIdx (Sum.inl r)))
  have hχN_qf : χN.IsQF := isQF_subst hχ_qf _
  let liftT : (PVSeqLang i).Term (Fin 2 ⊕ Fin k) → (PVSeqLang i).Term (Fin (N + 2)) :=
    Term.relabel (fun a => match a with
      | Sum.inl r => eIdx (Sum.inl (Sum.inl r))
      | Sum.inr r => eIdx (Sum.inr r))
  let qParam : Fin N → Mhat := Sum.elim aParam cParam ∘ ePar.symm
  have hcomb : ∀ l : List ((PVSeqLang i).Term (Fin 2 ⊕ Fin k)), l ≠ [] →
      ∃ qT : (PVSeqLang i).Term (Fin (N + 2)), ∀ j w : Mhat,
        (∃ t ∈ l, χ.Realize (Sum.elim ![j, w] aParam) ![t.realize (Sum.elim ![j, w] cParam)]) →
        χ.Realize (Sum.elim ![j, w] aParam)
          ![qT.realize (Sum.elim qParam ![j, w] ∘ finSumFinEquiv.symm)] := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons t₁ rest ih =>
      intro _
      cases rest with
      | nil =>
        refine ⟨liftT t₁, fun j w ⟨t, ht, hreal⟩ => ?_⟩
        rcases List.mem_singleton.mp ht with rfl
        have heq : (liftT t).realize (Sum.elim qParam ![j, w] ∘ finSumFinEquiv.symm) =
            t.realize (Sum.elim ![j, w] cParam) := by
          rw [Term.realize_relabel]
          congr 1; ext (r | r)
          · simp [eIdx, finSumFinEquiv, Function.comp_apply]
          · simp [eIdx, qParam, ePar, Function.comp_apply]
        rwa [heq]
      | cons t₂ rest' =>
        obtain ⟨qRest, hqRest⟩ := ih (List.cons_ne_nil t₂ rest')
        have hcases : ClosedUnderDefByCases (PVSeqTheory i b tBound ∪ U) :=
          closedUnderDefByCases_PVSeqTheory i b tBound
        obtain ⟨qT, hqT⟩ := hcases (N + 2) (substBound1 χN (liftT t₁))
          (isQF_substBound1 hχN_qf (liftT t₁)) (liftT t₁) qRest
        refine ⟨qT, fun j w ⟨t, ht, hreal⟩ => ?_⟩
        let vBig : Fin (N + 2) → Mhat := Sum.elim qParam ![j, w] ∘ finSumFinEquiv.symm
        have hχN_iff : ∀ u : Mhat,
            χN.Realize vBig ![u] ↔ χ.Realize (Sum.elim ![j, w] aParam) ![u] :=
          fun u => by
            dsimp only [χN]
            rw [BoundedFormula.realize_subst]
            refine iff_of_eq (congrArg₂ (BoundedFormula.Realize χ) ?_ rfl)
            ext (r | r)
            · simp [vBig, eIdx, Function.comp_apply]
            · simp [vBig, eIdx, qParam, ePar, Function.comp_apply]
        have hlt1 : (liftT t₁).realize vBig = t₁.realize (Sum.elim ![j, w] cParam) := by
          rw [Term.realize_relabel]
          congr 1; ext (r | r)
          · simp [vBig, eIdx, Function.comp_apply]
          · simp [vBig, eIdx, qParam, ePar, Function.comp_apply]
        have hM := hqT.realize_formula Mhat (v := vBig)
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
          Formula.realize_equal, realize_substBound1, hχN_iff] at hM
        rcases hM with ⟨h1, hseq⟩ | ⟨hnot1, hseq⟩
        · rwa [hseq]
        · rw [hseq]
          rcases List.mem_cons.mp ht with rfl | ht'
          · rw [hlt1] at hnot1; exact (hnot1 hreal).elim
          · exact hqRest j w ⟨t, ht', hreal⟩
  obtain ⟨qT, hqT⟩ := hcomb ts.toList (by
    intro hnil
    obtain ⟨t, ht⟩ := hne
    exact List.not_mem_nil (hnil ▸ Finset.mem_toList.mpr ht))
  -- Repackage `qT`, `bnd`, and `θ` over `Fin N` and pull to a common stage `K`.
  let stepFull : (PVSeqLang i).Term (Fin N ⊕ Fin 2) := qT.relabel finSumFinEquiv.symm
  let pToN : Fin m → Fin N := fun r => ePar (Sum.inl r.castSucc)
  let bndN : (PVSeqLang i).Term (Fin N ⊕ Fin 1) := bnd.relabel (Sum.map pToN id)
  let θN : (PVSeqLang i).BoundedFormula (Fin N) 2 := θ.relabel (fun r => Sum.inl (pToN r))
  have hθN_qf : θN.IsQF := hθ.relabel _
  let K : ℕ := max (seqTermStage stepFull) (max (seqTermStage bndN) (seqBFStage θN))
  let stepK : (PVSeqLangStage i K).Term (Fin N ⊕ Fin 2) :=
    seqTermToStage stepFull K (le_max_left _ _)
  let bndK : (PVSeqLangStage i K).Term (Fin N ⊕ Fin 1) :=
    seqTermToStage bndN K (le_trans (le_max_left _ _) (le_max_right _ _))
  let θK : (PVSeqLangStage i K).BoundedFormula (Fin N) 2 :=
    seqBFToStage θN K (le_trans (le_max_right _ _) (le_max_right _ _))
  have hθK_qf : θK.IsQF := isQF_seqBFToStage hθN_qf K _
  -- Build stage-`(K + 1)` invariant formula `invK(q, x, w₀, n)`.
  let iterSym : PVSeqFuncStage i (K + 1) (N + 3) := PVSeqFuncStep.iter stepK bndK
  let eK1 := pv0ToStageHom i (K + 1)
  let qV1 : Fin N → (PVSeqLangStage i (K + 1)).Term (Fin (N + 2) ⊕ Fin 1) :=
    fun r => Term.var (Sum.inl r.castSucc.castSucc)
  let xV1 : (PVSeqLangStage i (K + 1)).Term (Fin (N + 2) ⊕ Fin 1) :=
    Term.var (Sum.inl (Fin.last N).castSucc)
  let w0V1 : (PVSeqLangStage i (K + 1)).Term (Fin (N + 2) ⊕ Fin 1) :=
    Term.var (Sum.inl (Fin.last (N + 1)))
  let nV1 : (PVSeqLangStage i (K + 1)).Term (Fin (N + 2) ⊕ Fin 1) :=
    Term.var (Sum.inr 0)
  let iterT1 : (PVSeqLangStage i (K + 1)).Term (Fin (N + 2) ⊕ Fin 1) :=
    Term.func iterSym (iterArgVec qV1 xV1 w0V1 nV1)
  let bndT1 : (PVSeqLangStage i (K + 1)).Term (Fin (N + 2) ⊕ Fin 1) :=
    ((pvSeqStageLeHom i (Nat.le_succ K)).onTerm bndK).subst (Sum.elim qV1 ![nV1])
  let θK1 : (PVSeqLangStage i (K + 1)).BoundedFormula (Fin (N + 2)) 1 :=
    (((pvSeqStageLeHom i (Nat.le_succ K)).onBoundedFormula θK).toFormula.subst
      (Sum.elim qV1 ![nV1, iterT1])).relabel id
  let invK : (PVSeqLangStage i (K + 1)).BoundedFormula (Fin (N + 2)) 1 :=
    pvLe eK1 iterT1 bndT1 ⊓ θK1
  have hinvK_qf : invK.IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF.inf
      ((isQF_subst (isQF_toFormula (isQF_onBoundedFormula _ hθK_qf)) _).relabel _)
  -- Extract base witness `w₀` and evaluate `invK` realization.
  obtain ⟨w₀, hw₀le, hw₀θ⟩ := (realize_bdEx e bnd θ p _).mp hbase
  have hsn0 : Fin.snoc ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] w₀ =
      ![Structure.funMap (e.onFunction (pvZero 0)) ![], w₀] := by ext r; fin_cases r <;> rfl
  rw [hsn0] at hw₀θ
  let invParam : Fin (N + 2) → Mhat := Fin.snoc (Fin.snoc qParam x) w₀
  have hqParam_p : ∀ r : Fin m, qParam (pToN r) = p r := fun r => by
    simp [qParam, pToN, ePar, aParam]
  have hbndK_real : ∀ n : Mhat,
      ((pvSeqStageToFull i K).onTerm bndK).realize (Sum.elim qParam ![n]) =
        bnd.realize (Sum.elim p ![n]) := fun n => by
    rw [seq_realize_termToStage (hM := hMSeq) bndN K _ (Sum.elim qParam ![n])]
    dsimp only [bndN]
    rw [Term.realize_relabel]
    congr 1; ext (r | l)
    · exact hqParam_p r
    · fin_cases l; rfl
  have hθK_real : ∀ n w : Mhat,
      ((pvSeqStageToFull i K).onBoundedFormula θK).Realize qParam ![n, w] ↔
        θ.Realize p ![n, w] := fun n w => by
    rw [seq_realize_bfToStage (hM := hMSeq) θN K _ qParam ![n, w] ]
    dsimp only [θN]
    rw [BoundedFormula.realize_relabel]
    refine iff_of_eq (congrArg₂ (BoundedFormula.Realize θ) ?_ ?_)
    · ext r; exact hqParam_p r
    · ext r; fin_cases r <;> rfl
  have hstepK_real : ∀ j w : Mhat,
      ((pvSeqStageToFull i K).onTerm stepK).realize (Sum.elim qParam ![j, w]) =
        qT.realize (Sum.elim qParam ![j, w] ∘ finSumFinEquiv.symm) := fun j w => by
    rw [seq_realize_termToStage (hM := hMSeq) stepFull K _ (Sum.elim qParam ![j, w])]
    dsimp only [stepFull]
    rw [Term.realize_relabel]
  have hinv_real : ∀ n : Mhat,
      ((pvSeqStageToFull i (K + 1)).onBoundedFormula invK).Realize invParam ![n] ↔
        let cur := Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
          (iterArgVec qParam x w₀ n)
        Structure.RelMap (L := PVSeqLang i) PVRel.le ![cur, bnd.realize (Sum.elim p ![n])] ∧
        θ.Realize p ![n, cur] := fun n => by
    dsimp only [invK]
    let _ : (PVSeqLangStage i (K + 1)).Structure Mhat := (pvSeqStageToFull i (K + 1)).reduct Mhat
    rw [(pvSeqStageToFull i (K + 1)).realize_onBoundedFormula, BoundedFormula.realize_inf,
      ← (pvSeqStageToFull i (K + 1)).realize_onBoundedFormula,
      ← (pvSeqStageToFull i (K + 1)).realize_onBoundedFormula]
    have hiterR : iterT1.realize (M := Mhat) (Sum.elim invParam ![n]) =
        Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
          (iterArgVec qParam x w₀ n) := by
      simp only [iterT1, Term.realize]
      change Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym) _ = _
      congr 1; ext r
      refine Fin.lastCases ?_ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_)) r
      · simp [iterArgVec_n, nV1]
      · simp [iterArgVec_w0, w0V1, invParam]
      · simp [iterArgVec_x, xV1, invParam]
      · simp [iterArgVec_cast, qV1, invParam]
    have hbndR : bndT1.realize (M := Mhat) (Sum.elim invParam ![n]) =
        bnd.realize (Sum.elim p ![n]) := by
      dsimp only [bndT1]
      rw [Term.realize_subst, ← (pvSeqStageToFull i (K + 1)).realize_onTerm,
        seq_realize_stageLeHom_term (hM := hMSeq)]
      rw [← hbndK_real n]
      congr 1; ext (r | l)
      · simp [qV1, invParam]
      · fin_cases l; rfl
    have hle_iff : ((pvSeqStageToFull i (K + 1)).onBoundedFormula
        (pvLe eK1 iterT1 bndT1)).Realize invParam ![n] ↔
        Structure.RelMap (L := PVSeqLang i) PVRel.le
          ![Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
              (iterArgVec qParam x w₀ n),
            bnd.realize (Sum.elim p ![n])] := by
      rw [(pvSeqStageToFull i (K + 1)).realize_onBoundedFormula, realize_pvLe,
        pv0ToStageHom_onRelation]
      change Structure.RelMap (L := PVSeqLang i) PVRel.le _ ↔ _
      refine iff_of_eq (congrArg (Structure.RelMap (L := PVSeqLang i) PVRel.le) ?_)
      ext r; fin_cases r
      · exact hiterR
      · exact hbndR
    have hθ1_iff : ((pvSeqStageToFull i (K + 1)).onBoundedFormula θK1).Realize invParam ![n] ↔
        θ.Realize p ![n, Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
          (iterArgVec qParam x w₀ n)] := by
      rw [(pvSeqStageToFull i (K + 1)).realize_onBoundedFormula]
      dsimp only [θK1]
      rw [realize_relabel_id_subst,
        ← (pvSeqStageToFull i (K + 1)).realize_onBoundedFormula,
        seq_realize_stageLeHom_bf (hM := hMSeq) (Nat.le_succ K) θK]
      rw [← hθK_real n _]
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize _) ?_ ?_)
      · ext r; simp [qV1, invParam]
      · ext r; fin_cases r
        · rfl
        · exact hiterR
    exact and_congr hle_iff hθ1_iff
  -- Prove `invK` at `b(|x|)` by contradiction via `seq_search_spec`.
  have hinv0 : ((pvSeqStageToFull i (K + 1)).onBoundedFormula invK).Realize invParam
      ![Structure.funMap (e.onFunction (pvZero 0)) ![] ] := by
    rw [hinv_real]
    dsimp only
    rw [seq_iter_spec1 (hM := hMSeq)]
    exact ⟨by simpa only [e, pv0ToSeqHom_onRelation] using hw₀le, hw₀θ⟩
  have hinvEnd : ((pvSeqStageToFull i (K + 1)).onBoundedFormula invK).Realize invParam
      ![Structure.funMap (e.onFunction b)
        ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ] := by
    by_contra hnotEnd
    obtain ⟨hsLt, hsOk, hsBad⟩ :=
      seq_search_spec (hM := hMSeq) invK hinvK_qf invParam x hinv0 hnotEnd
    set s := Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 2) (.search invK hinvK_qf))
      (Fin.snoc invParam x)
    obtain ⟨hcurLe, hcurθ⟩ := (hinv_real s).mp hsOk
    set cur := Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
      (iterArgVec qParam x w₀ s)
    have hqStep := hqT s cur (by
      obtain ⟨t, ht, hreal⟩ := hts ![s, cur]
      exact ⟨t, Finset.mem_toList.mpr ht, hreal⟩)
    obtain ⟨hsvLe, hsvθ⟩ := (hχ_real s cur _).mp hqStep ⟨hsLt, hcurLe, hcurθ⟩
    have hstepEq := (seq_iter_spec2 (hM := hMSeq) stepK bndK qParam x w₀ s hsLt).1
      (by rwa [hstepK_real s cur, hbndK_real])
    rw [hstepK_real s cur] at hstepEq
    apply hsBad
    rw [hinv_real]
    dsimp only
    rw [hstepEq]
    exact ⟨hsvLe, hsvθ⟩
  obtain ⟨hendLe, hendθ⟩ := (hinv_real _).mp hinvEnd
  rw [realize_bdEx]
  refine ⟨_, by simpa only [e, pv0ToSeqHom_onRelation] using hendLe, ?_⟩
  have hsnEnd : Fin.snoc ![Structure.funMap (e.onFunction b)
      ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ] ]
      (Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
        (iterArgVec qParam x w₀ (Structure.funMap (e.onFunction b)
          ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]))) =
      ![Structure.funMap (e.onFunction b)
        ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ],
        Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk (K + 1) iterSym)
          (iterArgVec qParam x w₀ (Structure.funMap (e.onFunction b)
            ![Structure.funMap (e.onFunction (pvBitLen 0)) ![x] ]))] := by
    ext r; fin_cases r <;> rfl
  rwa [hsnEnd]

/-- Any Herbrand-saturated model `Mhat` of `PVSeqTheory i b tBound ∪ U` satisfies
`LIND(sΣ^b_{i+1}(α), b)` and `LIND(sΣ^b_{i+1}, b)`. -/
theorem herbrandSaturated_models_lind_schemes {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    {U : (PVSeqLang i).Theory}
    {Mhat : Type} [(PVSeqLang i).Structure Mhat] [Nonempty Mhat]
    [hMhat : Mhat ⊨ (PVSeqTheory i b tBound ∪ U)]
    (hsat : ∀ (m p : ℕ) (φ : (PVSeqLang i).BoundedFormula (Fin m ⊕ Fin p) 1), φ.IsQF →
      ∀ a : Fin p → Mhat, (∀ x : Fin m → Mhat, ∃ y : Mhat, φ.Realize (Sum.elim x a) ![y]) →
      ∃ (k : ℕ) (c : Fin k → Mhat) (ts : Finset ((PVSeqLang i).Term (Fin m ⊕ Fin k))),
        ts.Nonempty ∧ ∀ x : Fin m → Mhat, ∃ t ∈ ts,
          φ.Realize (Sum.elim x a) ![t.realize (Sum.elim x c)]) :
    Mhat ⊨ lindBScheme (pv0ToSeqHom i) b (fun {_} φ => IsStrictSigmaBAlphaSeq i φ) ∧
      Mhat ⊨ (pv0ToSeqHom i).onTheory
        (lindBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ)) := by
  let e := pv0ToSeqHom i
  have hMSeq : Mhat ⊨ PVSeqTheory i b tBound := Theory.Model.mono hMhat Set.subset_union_left
  let _ : (PVLang i).Structure Mhat := (pvToSeqHom i).reduct Mhat
  have hMi : Mhat ⊨ TPV i := seq_models_TPV (hM := hMSeq)
  let _ : (PVLang 0).Structure Mhat := e.reduct Mhat
  have hLINDAlpha : Mhat ⊨ lindBScheme e b (fun {_} φ => IsStrictSigmaBAlphaSeq i φ) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, ⟨m₀, φ₀, subs, hφ₀, rfl⟩, rfl⟩
    cases hφ₀ with
    | @bdEx _ _ s₀ χ₀ hχ₀ =>
      obtain ⟨θ, hθ_qf, hθ_eq⟩ := pv_elim_sigmaB_piB (i := i) χ₀ hχ₀.isBArith
      let sSeq : (PVSeqLang i).Term (Fin m ⊕ Fin 1) :=
        (e.onTerm s₀).subst
          (Sum.elim (fun r => (subs r).relabel Sum.inl) (fun r => Term.var (Sum.inr r)))
      let θSeq : (PVSeqLang i).BoundedFormula (Fin m) 2 :=
        ((pvToSeqHom i).onBoundedFormula θ).subst subs
      have hθSeq_qf : θSeq.IsQF := isQF_subst (isQF_onBoundedFormula (pvToSeqHom i) hθ_qf) subs
      have hEq : ∀ (p : Fin m → Mhat) (j : Mhat),
          ((e.onBoundedFormula (bdEx pvId s₀ χ₀)).subst subs).Realize p ![j] ↔
            (bdEx e sSeq θSeq).Realize p ![j] := fun p j => by
        rw [BoundedFormula.realize_subst, e.realize_onBoundedFormula, realize_bdEx, realize_bdEx]
        have hsEq : sSeq.realize (Sum.elim p ![j]) =
            s₀.realize (M := Mhat) (Sum.elim (fun r => (subs r).realize p) ![j]) := by
          dsimp only [sSeq]
          rw [Term.realize_subst, ← e.realize_onTerm]
          congr 1; ext (a | r)
          · simp [Term.realize_relabel]
          · rfl
        rw [hsEq]
        refine exists_congr fun u => and_congr_right fun _ => ?_
        have hcomp : e.onBoundedFormula χ₀ =
            (pvToSeqHom i).onBoundedFormula ((pvLangHom (Nat.zero_le i)).onBoundedFormula χ₀) :=
          congrFun (LHom.comp_onBoundedFormula (pvToSeqHom i) (pvLangHom (Nat.zero_le i))) χ₀
        rw [← e.realize_onBoundedFormula (M := Mhat) χ₀, hcomp,
          (pvToSeqHom i).realize_onBoundedFormula (M := Mhat),
          hθ_eq Mhat (fun r => (subs r).realize p) (Fin.snoc ![j] u),
          ← (pvToSeqHom i).realize_onBoundedFormula (M := Mhat) θ]
        dsimp only [θSeq]
        rw [BoundedFormula.realize_subst]
      rw [realize_lindBAxiom]
      intro p x; dsimp only; rintro ⟨hbase, hstep⟩
      refine (hEq p _).mpr (herbrandSaturated_models_lind_exQF (U := U) b tBound hsat
        sSeq θSeq hθSeq_qf p x ((hEq p _).mp hbase) fun j hj hcur => ?_)
      exact (hEq p _).mp (hstep j (by simpa only [e, pv0ToSeqHom_onRelation] using hj)
        ((hEq p _).mpr hcur))
  have hLINDStrict0 : Mhat ⊨ lindBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ) := by
    refine ⟨fun σ hσ => ?_⟩
    rcases hσ with ⟨m, φ, hφ, rfl⟩
    rw [realize_lindBAxiom]
    intro p x; dsimp only; rintro ⟨hbase, hstep⟩
    have hmem : lindBAxiom e b ((e.onBoundedFormula φ).subst Term.var) ∈
        lindBScheme e b (fun {_} ψ => IsStrictSigmaBAlphaSeq i ψ) :=
      ⟨m, (e.onBoundedFormula φ).subst Term.var, ⟨m, φ, Term.var, hφ, rfl⟩, rfl⟩
    have hlind := (realize_lindBAxiom e b _).mp (hLINDAlpha.realize_of_mem _ hmem) p x
    dsimp only at hlind
    have hsubEq : ∀ j : Mhat,
        ((e.onBoundedFormula φ).subst Term.var).Realize p ![j] ↔
          φ.Realize (M := Mhat) p ![j] :=
      fun j => by rw [BoundedFormula.realize_subst, e.realize_onBoundedFormula]; rfl
    exact (hsubEq _).mp (hlind ⟨(hsubEq _).mpr hbase, fun j hj hcur =>
      (hsubEq _).mpr (hstep j hj ((hsubEq _).mp hcur))⟩)
  exact ⟨hLINDAlpha, (LHom.onTheory_model e _).mpr hLINDStrict0⟩

/-- **Lemma (`lemmapvllind`, `witnessing.tex:171-191`)**: For any universal theory `U`,
`PVSeqTheory i b tBound ∪ U ∪ LIND(sΣ^b_{i+1}(α), b) ∪ LIND(sΣ^b_{i+1}, b)` is `∀∃`-conservative
over `PVSeqTheory i b tBound ∪ U`. -/
theorem lemma_pv_llind {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (U : (PVSeqLang i).Theory) [hU : U.IsUniversal] :
    IsConservativeOver (ForallExistsSentences (PVSeqLang i)) (LHom.id (PVSeqLang i))
      (PVSeqTheory i b tBound ∪ U)
      ((PVSeqTheory i b tBound ∪ U) ∪
        lindBScheme (pv0ToSeqHom i) b (fun {_} φ => IsStrictSigmaBAlphaSeq i φ) ∪
        (pv0ToSeqHom i).onTheory (lindBScheme pvId b (fun {_} φ => IsStrictSigmaB (i + 1) φ))) := by
  have _ : (PVSeqTheory i b tBound ∪ U).IsUniversal :=
    ⟨fun σ hσ => hσ.elim (fun h => (isUniversal_PVSeqTheory i b tBound).isUniversal_of_mem h)
      (fun h => hU.isUniversal_of_mem h)⟩
  refine isConservativeOver_forallExists_of_existsElementary (LHom.id (PVSeqLang i)) _ _
    (fun φ hφ => by
      rw [show (LHom.id (PVSeqLang i)).onSentence φ = φ by
        simp [LHom.onSentence, LHom.onFormula] ]
      exact Theory.models_sentence_iff.mpr fun N =>
        N.is_model.realize_of_mem _ (Or.inl (Or.inl hφ))) fun M => ?_
  obtain ⟨Mhat, _, _, hMhatT, f, hf, hsat⟩ :=
    exists_herbrandSaturated_extension (T := PVSeqTheory i b tBound ∪ U) M
  obtain ⟨hLINDAlpha, hLINDStrict⟩ := herbrandSaturated_models_lind_schemes (U := U) b tBound hsat
  refine ⟨Mhat, inferInstance, inferInstance,
    ⟨fun σ hσ => hσ.elim (fun h => h.elim (hMhatT.realize_of_mem _) (hLINDAlpha.realize_of_mem _))
      (hLINDStrict.realize_of_mem _)⟩, f, hf⟩

/-- **Term-extraction witnessing for `TPV i + LIND(sΣ^b_{i+1}, b)` (`witnessing.tex:194-200`)**:
If `TPV i + LIND(sΣ^b_{i+1}, b) ⊨ ∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)` (`ψ` open in
`PVLang i`), then there is a unary `PVSeqLang i`-term `s(x)` such that
`PVSeqTheory i b tBound ⊨ ∀ x, ψ(x, s(x), α(x, s(x)))`. -/
theorem thm_lind_term_witness {i : ℕ} (b : PVFunc 0 1) (tBound : PVFunc i 2)
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hS : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ s : (PVSeqLang i).Term (Fin 1),
      ∀ (M : Type) [(PVSeqLang i).Structure M] [M ⊨ PVSeqTheory i b tBound] [Nonempty M] (x : M),
        ((pvToSeqHom i).onBoundedFormula ψ).Realize ![x, s.realize ![x] ]
          ![Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) ![x, s.realize ![x] ] ] := by
  let S : (PVLang i).Theory :=
    TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
      (lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ))
  let T : (PVSeqLang i).Theory := PVSeqTheory i b tBound ∪ ∅
  let T' : (PVSeqLang i).Theory :=
    T ∪ lindBScheme (pv0ToSeqHom i) b (fun {_} χ => IsStrictSigmaBAlphaSeq i χ) ∪
      (pv0ToSeqHom i).onTheory (lindBScheme pvId b (fun {_} χ => IsStrictSigmaB (i + 1) χ))
  have hST' : (pvToSeqHom i).onTheory S ⊆ T' := by
    intro σ hσ
    rcases hσ with ⟨τ, hτ | hτ, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨τ, hτ, rfl⟩))))))
    · rcases hτ with ⟨τ₀, hτ₀, rfl⟩
      exact Or.inr ⟨τ₀, hτ₀, by
        rw [pv0ToSeqHom, LHom.onSentence, LHom.onSentence, LHom.onSentence,
          LHom.onFormula, LHom.onFormula, LHom.onFormula]
        exact congrFun (LHom.comp_onBoundedFormula (pvToSeqHom i)
          (pvLangHom (Nat.zero_le i))) τ₀⟩
  let ψ' : (PVLang i).BoundedFormula (Fin 2) 1 :=
    pvLe (pvLangHom (Nat.zero_le i)) (Term.var (Sum.inr 0))
      (Term.func tBound ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]) ⟹ ψ
  have hψ' : ψ'.IsQF := (BoundedFormula.IsAtomic.rel _ _).isQF.imp hψ
  have hS' : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ S] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M, ψ'.Realize ![x, y] ![z] := by
    intro M _ _ _ x
    obtain ⟨y, hy⟩ := hS M x
    refine ⟨y, fun z => ?_⟩
    rw [BoundedFormula.realize_imp, realize_pvLe, pvLangHom_onRelation]
    intro hz
    refine hy z ?_
    convert hz using 1
    ext k; fin_cases k
    · rfl
    · change Structure.funMap (L := PVLang i) tBound ![x, y] =
        Structure.funMap (L := PVLang i) tBound _
      congr 1; ext r; fin_cases r <;> rfl
  have _ : (∅ : (PVSeqLang i).Theory).IsUniversal := ⟨fun _ h => h.elim⟩
  have _ : T.IsUniversal :=
    ⟨fun σ hσ => hσ.elim (fun h => (isUniversal_PVSeqTheory i b tBound).isUniversal_of_mem h)
      False.elim⟩
  obtain ⟨s, hs⟩ := general_witnessing_theorem (pvToSeqHom i) (pvSeqAlpha i) T T' S
    (closedUnderDefByCases_PVSeqTheory i b tBound)
    (lemma_pv_llind b tBound ∅) hST' ψ' hψ' hS'
  refine ⟨s, fun M _ hM _ x => ?_⟩
  have hMT : M ⊨ T := ⟨fun σ hσ => hσ.elim (hM.realize_of_mem _) False.elim⟩
  have hres := hs M x
  have hbound : Structure.RelMap (L := PVSeqLang i) PVRel.le
      ![Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) ![x, s.realize ![x] ],
        Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk 0 (.pv tBound))
          ![x, s.realize ![x] ] ] := by
    have hbAx := hM.realize_of_mem _ (Or.inr (Set.mem_singleton _))
    rw [pvSeqAlphaBoundAxiom, realize_closeAllFin] at hbAx
    have hbAx' := hbAx ![x, s.realize ![x] ]
    simp only [Formula.Realize, realize_pvLe, pv0ToSeqHom_onRelation, Term.realize] at hbAx'
    convert hbAx' using 1
    ext k; fin_cases k
    · change Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) ![x, s.realize ![x] ] =
        Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) _
      congr 1; ext r; fin_cases r <;> rfl
    · change Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk 0 (.pv tBound))
          ![x, s.realize ![x] ] =
        Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk 0 (.pv tBound)) _
      congr 1; ext r; fin_cases r <;> rfl
  rw [LHom.onBoundedFormula, BoundedFormula.realize_imp] at hres
  apply hres
  have hrel : ((pvToSeqHom i).onBoundedFormula (pvLe (pvLangHom (Nat.zero_le i))
      (Term.var (Sum.inr 0)) (Term.func tBound ![Term.var (Sum.inl 0),
        Term.var (Sum.inl 1)]))).Realize
      ![x, s.realize ![x] ] ![Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i)
        ![x, s.realize ![x] ] ] ↔
      Structure.RelMap (L := PVSeqLang i) PVRel.le
        ![Structure.funMap (L := PVSeqLang i) (pvSeqAlpha i) ![x, s.realize ![x] ],
          Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk 0 (.pv tBound))
            ![x, s.realize ![x] ] ] := by
    let _ : (PVLang i).Structure M := (pvToSeqHom i).reduct M
    rw [(pvToSeqHom i).realize_onBoundedFormula, realize_pvLe, pvLangHom_onRelation]
    change Structure.RelMap (L := PVSeqLang i) PVRel.le _ ↔ _
    refine iff_of_eq (congrArg (Structure.RelMap (L := PVSeqLang i) PVRel.le) ?_)
    ext k; fin_cases k
    · rfl
    · change Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk 0 (.pv tBound)) _ =
        Structure.funMap (L := PVSeqLang i) (PVSeqFunc.mk 0 (.pv tBound)) _
      congr 1; ext r; fin_cases r <;> rfl
  exact hrel.mpr hbound

end Papers.arxiv_2602_19934
