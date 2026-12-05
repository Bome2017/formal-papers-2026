module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Logic.Relation

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mass-Action Reaction Networks, Reversibility, and Detailed Balance

Core definitions and foundational properties for finite mass-action chemical reaction networks
with `d` species, including the mass-action vector field, stoichiometric subspace, forward and
finite-interval solutions, reversibility, weak reversibility, detailed balance, the Wegscheider
solvability criterion, and logarithmic coordinate boxes.

## Main declarations

* `Papers.arxiv_2610_30808.CRN`: finite chemical reaction network on `d` species.
* `Papers.arxiv_2610_30808.rateField`: polynomial mass-action vector field.
* `Papers.arxiv_2610_30808.stoichSpan`: stoichiometric subspace spanned by reaction vectors.
* `Papers.arxiv_2610_30808.SolvesForward`, `Papers.arxiv_2610_30808.SolvesOnIcc`: global
  forward and finite-interval solution predicates.
* `Papers.arxiv_2610_30808.IsReversible`, `Papers.arxiv_2610_30808.IsWeaklyReversible`,
  `Papers.arxiv_2610_30808.IsDetailedBalanced`: network reversibility and detailed balance.
* `Papers.arxiv_2610_30808.IsReversible.isWeaklyReversible`: every reversible network is weakly
  reversible.
* `Papers.arxiv_2610_30808.wegscheider_iff_exists_detailedBalanced`: Wegscheider linear-relation
  characterization of detailed balance for reversible networks.
* `Papers.arxiv_2610_30808.hPow`, `Papers.arxiv_2610_30808.boxH`: logarithmic coordinate map
  and symmetric closed boxes `[h, h⁻¹]^d`.

## Source correspondence

* Section 2.1, Equation (2.1), Definition 2.1 (`main.tex:70-85`).
* Section 2.2, Definition 2.2, Equation (2.2), Lemma 2.3, Remark 2.4 (`main.tex:86-106`).
* Section 2.3, Equation (2.3) (`main.tex:107-113`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset

public section

/-- A finite chemical reaction network on `d` species, specified by a finite set of complexes in
`ℕ^d` and a finite set of reactions between distinct complexes. -/
@[ext]
structure CRN (d : ℕ) where
  /-- Finite set of complexes in `ℕ^d`. -/
  complexes : Finset (Fin d → ℕ)
  /-- Finite set of directed reactions `(y, y')`. -/
  reactions : Finset ((Fin d → ℕ) × (Fin d → ℕ))
  /-- Every reaction's source complex belongs to `complexes`. -/
  source_mem : ∀ e ∈ reactions, e.1 ∈ complexes
  /-- Every reaction's target complex belongs to `complexes`. -/
  target_mem : ∀ e ∈ reactions, e.2 ∈ complexes
  /-- Every reaction has distinct source and target complexes. -/
  source_ne_target : ∀ e ∈ reactions, e.1 ≠ e.2

/-- Type of reaction indices in a network `N`. -/
abbrev RxnIdx {d : ℕ} (N : CRN d) : Type := {e // e ∈ N.reactions}

/-- Source complex of a reaction index `e`. -/
@[expose] def sourceComplex {d : ℕ} {N : CRN d} (e : RxnIdx N) : Fin d → ℕ := e.1.1

/-- Target complex of a reaction index `e`. -/
@[expose] def targetComplex {d : ℕ} {N : CRN d} (e : RxnIdx N) : Fin d → ℕ := e.1.2

@[simp]
lemma sourceComplex_apply {d : ℕ} {N : CRN d} (e : RxnIdx N) : sourceComplex e = e.1.1 := rfl

@[simp]
lemma targetComplex_apply {d : ℕ} {N : CRN d} (e : RxnIdx N) : targetComplex e = e.1.2 := rfl

lemma sourceComplex_mem {d : ℕ} {N : CRN d} (e : RxnIdx N) : sourceComplex e ∈ N.complexes :=
  N.source_mem e.1 e.2

lemma targetComplex_mem {d : ℕ} {N : CRN d} (e : RxnIdx N) : targetComplex e ∈ N.complexes :=
  N.target_mem e.1 e.2

lemma sourceComplex_ne_targetComplex {d : ℕ} {N : CRN d} (e : RxnIdx N) :
    sourceComplex e ≠ targetComplex e :=
  N.source_ne_target e.1 e.2

/-- Reaction vector `y' - y` in `ℝ^d` associated to a reaction `e = (y, y')`. -/
@[expose] def reactionVec {d : ℕ} {N : CRN d} (e : RxnIdx N) : Fin d → ℝ :=
  fun i ↦ (targetComplex e i : ℝ) - (sourceComplex e i : ℝ)

@[simp]
lemma reactionVec_apply {d : ℕ} {N : CRN d} (e : RxnIdx N) (i : Fin d) :
    reactionVec e i = (e.1.2 i : ℝ) - (e.1.1 i : ℝ) := rfl

/-- Mass-action monomial `x^y = ∏ i, (x i)^(y i)` for `x ∈ ℝ^d` and `y ∈ ℕ^d`. -/
@[expose] def xPow {d : ℕ} (x : Fin d → ℝ) (y : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, x i ^ y i

lemma xPow_def {d : ℕ} (x : Fin d → ℝ) (y : Fin d → ℕ) :
    xPow x y = ∏ i : Fin d, x i ^ y i := rfl

/-- Membership in the strictly positive orthant `ℝ_{>0}^d`. -/
abbrev InOpenOrthant {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, 0 < x i

lemma xPow_pos {d : ℕ} {x : Fin d → ℝ} (hx : InOpenOrthant x) (y : Fin d → ℕ) :
    0 < xPow x y :=
  Finset.prod_pos fun i _ ↦ pow_pos (hx i) _

/-- Total rate constant `κ_tot = ∑ e, κ e`. -/
@[expose] def totalRate {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) : ℝ :=
  ∑ e : RxnIdx N, κ e

lemma totalRate_def {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) :
    totalRate N κ = ∑ e : RxnIdx N, κ e := rfl

lemma totalRate_nonneg {d : ℕ} (N : CRN d) {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e) :
    0 ≤ totalRate N κ :=
  Finset.sum_nonneg fun e _ ↦ (hκ e).le

lemma le_totalRate {d : ℕ} (N : CRN d) {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e) (e : RxnIdx N) :
    κ e ≤ totalRate N κ :=
  Finset.single_le_sum (fun e' _ ↦ (hκ e').le) (Finset.mem_univ e)

/-- Polynomial mass-action vector field `f(x) = ∑ e, κ e * x^{s(e)} • (t(e) - s(e))`. -/
@[expose] def rateField {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  ∑ e : RxnIdx N, (κ e * xPow x (sourceComplex e)) • reactionVec e

lemma rateField_def {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (x : Fin d → ℝ) :
    rateField N κ x = ∑ e : RxnIdx N, (κ e * xPow x (sourceComplex e)) • reactionVec e := rfl

@[simp]
lemma rateField_apply {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    rateField N κ x i =
      ∑ e : RxnIdx N, κ e * xPow x (sourceComplex e) * ((e.1.2 i : ℝ) - (e.1.1 i : ℝ)) := by
  simp [rateField, Finset.sum_apply, mul_assoc]

/-- Stoichiometric subspace `S = span { y' - y : y → y' ∈ ℛ }` in `ℝ^d`. -/
@[expose] def stoichSpan {d : ℕ} (N : CRN d) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range (reactionVec (N := N)))

lemma stoichSpan_def {d : ℕ} (N : CRN d) :
    stoichSpan N = Submodule.span ℝ (Set.range (reactionVec (N := N))) := rfl

lemma reactionVec_mem_stoichSpan {d : ℕ} {N : CRN d} (e : RxnIdx N) :
    reactionVec e ∈ stoichSpan N :=
  Submodule.subset_span ⟨e, rfl⟩

lemma rateField_mem_stoichSpan {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (x : Fin d → ℝ) :
    rateField N κ x ∈ stoichSpan N :=
  Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (reactionVec_mem_stoichSpan e)

/-- Positive stoichiometric compatibility class `(x₀ + S) ∩ ℝ_{>0}^d`. -/
@[expose] def posCompatClass {d : ℕ} (N : CRN d) (x₀ : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | x - x₀ ∈ stoichSpan N ∧ InOpenOrthant x}

@[simp]
lemma mem_posCompatClass {d : ℕ} {N : CRN d} {x₀ x : Fin d → ℝ} :
    x ∈ posCompatClass N x₀ ↔ x - x₀ ∈ stoichSpan N ∧ InOpenOrthant x := Iff.rfl

/-- Global forward solution starting at `x₀`: `x : ℝ → ℝ^d` satisfies `x 0 = x₀` and
`HasDerivAt x (rateField N κ (x t)) t` for every `t ≥ 0`. -/
@[expose] def SolvesForward {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (x₀ : Fin d → ℝ)
    (x : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt x (rateField N κ (x t)) t

/-- Finite-interval solution on `[0, T]` starting at `x₀`: `x 0 = x₀`, continuous on `[0, T]`,
and differentiable on `(0, T)` with derivative `rateField N κ (x t)`. -/
@[expose] def SolvesOnIcc {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (x₀ : Fin d → ℝ) (T : ℝ)
    (x : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Ioo 0 T, HasDerivAt x (rateField N κ (x t)) t

lemma SolvesForward.solvesOnIcc {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ} {x₀ : Fin d → ℝ}
    {x : ℝ → Fin d → ℝ} (hx : SolvesForward N κ x₀ x) (T : ℝ) :
    SolvesOnIcc N κ x₀ T x := by
  refine ⟨hx.1, fun t ht ↦ (hx.2 t ht.1).continuousAt.continuousWithinAt, ?_⟩
  intro t ht
  exact hx.2 t ht.1.le

/-- A network is reversible if `(y, y') ∈ ℛ` implies `(y', y) ∈ ℛ`. -/
abbrev IsReversible {d : ℕ} (N : CRN d) : Prop :=
  ∀ e ∈ N.reactions, (e.2, e.1) ∈ N.reactions

/-- Reverse reaction `ē = (y', y)` of a reaction `e = (y, y')` in a reversible network. -/
@[expose] def oppRxn {d : ℕ} {N : CRN d} (hRev : IsReversible N) (e : RxnIdx N) : RxnIdx N :=
  ⟨(e.1.2, e.1.1), hRev e.1 e.2⟩

@[simp]
lemma oppRxn_val {d : ℕ} {N : CRN d} (hRev : IsReversible N) (e : RxnIdx N) :
    (oppRxn hRev e).1 = (e.1.2, e.1.1) := rfl

@[simp]
lemma oppRxn_involutive {d : ℕ} {N : CRN d} (hRev : IsReversible N) (e : RxnIdx N) :
    oppRxn hRev (oppRxn hRev e) = e := by
  ext i <;> rfl

lemma reactionVec_oppRxn {d : ℕ} {N : CRN d} (hRev : IsReversible N) (e : RxnIdx N) :
    reactionVec (oppRxn hRev e) = -reactionVec e := by
  ext i
  simp

/-- A network is weakly reversible if for every reaction `y → y' ∈ ℛ`, there is a directed path of
length `k ≥ 1` in `ℛ` from `y'` back to `y`. -/
def IsWeaklyReversible {d : ℕ} (N : CRN d) : Prop :=
  ∀ e ∈ N.reactions, Relation.TransGen (fun u v ↦ (u, v) ∈ N.reactions) e.2 e.1

/-- Characterization of weak reversibility via explicit nonempty reaction chains
`y' = c₀ → c₁ → ⋯ → c_k = y` with `k ≥ 1`. -/
lemma isWeaklyReversible_iff_chain {d : ℕ} (N : CRN d) :
    IsWeaklyReversible N ↔ ∀ e ∈ N.reactions, ∃ (k : ℕ) (c : ℕ → Fin d → ℕ),
      1 ≤ k ∧ c 0 = e.2 ∧ c k = e.1 ∧ ∀ j < k, (c j, c (j + 1)) ∈ N.reactions := by
  constructor
  · intro hWR ⟨y, y'⟩ he
    have htr : Relation.TransGen (fun u v ↦ (u, v) ∈ N.reactions) y' y := hWR (y, y') he
    clear he
    induction htr with
    | @single b h =>
      refine ⟨1, fun j ↦ if j = 0 then y' else b, le_rfl, rfl, rfl, fun j hj ↦ ?_⟩
      interval_cases j
      exact h
    | @tail b c _ hbc ih =>
      obtain ⟨k, cs, hk, h0, hk_eq, hstep⟩ := ih
      refine ⟨k + 1, fun j ↦ if j ≤ k then cs j else c, by omega, ?_, ?_, fun j hj ↦ ?_⟩
      · simp [h0]
      · simp
      · by_cases hjk : j < k
        · have h1 : j ≤ k := hjk.le
          have h2 : j + 1 ≤ k := hjk
          simp only [h1, h2, ↓reduceIte]
          exact hstep j hjk
        · have hjk_eq : j = k := by omega
          subst hjk_eq
          simp [hk_eq, hbc]
  · intro hchain e he
    obtain ⟨k, c, hk, h0, hk_eq, hstep⟩ := hchain e he
    have hreach : ∀ m ≤ k, 1 ≤ m →
        Relation.TransGen (fun u v ↦ (u, v) ∈ N.reactions) (c 0) (c m) := by
      intro m hmk hm1
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          exact Relation.TransGen.single (hstep 0 (by omega))
        · exact Relation.TransGen.tail (ih (by omega) (by omega)) (hstep m (by omega))
    simpa [h0, hk_eq] using hreach k le_rfl hk

/-- Every reversible network is weakly reversible. -/
lemma IsReversible.isWeaklyReversible {d : ℕ} {N : CRN d} (hRev : IsReversible N) :
    IsWeaklyReversible N :=
  fun e he ↦ Relation.TransGen.single (hRev e he)

/-- Detailed balance condition at `xStar ∈ ℝ_{>0}^d`: `N` is reversible, `xStar` is strictly
positive, and `κ e * (xStar)^{s(e)} = κ (oppRxn hRev e) * (xStar)^{t(e)}` for each reaction `e`.
-/
structure IsDetailedBalanced {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ)
    (xStar : Fin d → ℝ) : Prop where
  /-- The underlying reaction network is reversible. -/
  rev : IsReversible N
  /-- The reference equilibrium `xStar` lies in the open positive orthant. -/
  pos : InOpenOrthant xStar
  /-- Detailed balance flux equality for every reaction and its reverse. -/
  eq : ∀ e : RxnIdx N,
    κ e * xPow xStar (sourceComplex e) = κ (oppRxn rev e) * xPow xStar (targetComplex e)

/-- Common equilibrium flux `K_e = κ_e (x^*)^{s(e)}` of a detailed balanced reaction `e`. -/
@[expose] def dbFlux {d : ℕ} {N : CRN d} (κ : RxnIdx N → ℝ) (xStar : Fin d → ℝ)
    (e : RxnIdx N) : ℝ :=
  κ e * xPow xStar (sourceComplex e)

lemma dbFlux_def {d : ℕ} {N : CRN d} (κ : RxnIdx N → ℝ) (xStar : Fin d → ℝ) (e : RxnIdx N) :
    dbFlux κ xStar e = κ e * xPow xStar (sourceComplex e) := rfl

lemma IsDetailedBalanced.dbFlux_oppRxn {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar) (e : RxnIdx N) :
    dbFlux κ xStar (oppRxn hDB.rev e) = dbFlux κ xStar e := by
  simpa [dbFlux, oppRxn, sourceComplex, targetComplex] using (hDB.eq e).symm

lemma IsDetailedBalanced.dbFlux_pos {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar)
    (e : RxnIdx N) :
    0 < dbFlux κ xStar e :=
  mul_pos (hκ e) (xPow_pos hDB.pos _)

/-- Wegscheider solvability criterion for detailed balance: given a reversible network `N` with
positive rates `κ` and a family of representative reactions `rep : P → RxnIdx N` covering every
reaction up to reversal, there exists `xStar ∈ ℝ_{>0}^d` satisfying `IsDetailedBalanced N κ xStar`
if and only if every real linear relation `∑ p, α p • ν_p = 0` among `ν_p = reactionVec (rep p)`
implies `∑ p, α p * log (κ (rep p) / κ (oppRxn hRev (rep p))) = 0`. -/
theorem wegscheider_iff_exists_detailedBalanced {d : ℕ} {N : CRN d}
    (hRev : IsReversible N) {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e)
    {P : Type*} [Fintype P] (rep : P → RxnIdx N)
    (hcover : ∀ e : RxnIdx N, ∃ p : P, rep p = e ∨ oppRxn hRev (rep p) = e) :
    (∃ xStar : Fin d → ℝ, IsDetailedBalanced N κ xStar) ↔
      ∀ α : P → ℝ, (∑ p : P, α p • reactionVec (rep p) = 0) →
        ∑ p : P, α p * Real.log (κ (rep p) / κ (oppRxn hRev (rep p))) = 0 := by
  let ν : P → Fin d → ℝ := fun p ↦ reactionVec (rep p)
  let ρ : P → ℝ := fun p ↦ Real.log (κ (rep p) / κ (oppRxn hRev (rep p)))
  have hlog_eq : ∀ (u : Fin d → ℝ) (e : RxnIdx N),
      dotProduct (reactionVec e) u = Real.log (κ e / κ (oppRxn hRev e)) ↔
        κ e * xPow (fun i ↦ Real.exp (u i)) (sourceComplex e) =
          κ (oppRxn hRev e) * xPow (fun i ↦ Real.exp (u i)) (targetComplex e) := by
    intro u e
    have hke : 0 < κ e := hκ e
    have hko : 0 < κ (oppRxn hRev e) := hκ (oppRxn hRev e)
    have hpow_s : xPow (fun i ↦ Real.exp (u i)) (sourceComplex e) =
        Real.exp (∑ i : Fin d, (sourceComplex e i : ℝ) * u i) := by
      simp [xPow, ← Real.exp_nat_mul, ← Real.exp_sum, mul_comm]
    have hpow_t : xPow (fun i ↦ Real.exp (u i)) (targetComplex e) =
        Real.exp (∑ i : Fin d, (targetComplex e i : ℝ) * u i) := by
      simp [xPow, ← Real.exp_nat_mul, ← Real.exp_sum, mul_comm]
    have hdot : dotProduct (reactionVec e) u =
        (∑ i : Fin d, (targetComplex e i : ℝ) * u i) -
          (∑ i : Fin d, (sourceComplex e i : ℝ) * u i) := by
      simp [dotProduct, reactionVec, sub_mul, Finset.sum_sub_distrib]
    rw [hpow_s, hpow_t, hdot, ← Real.exp_eq_exp, Real.exp_log (div_pos hke hko),
      Real.exp_sub, div_eq_mul_inv]
    constructor
    · intro h
      have h1 : Real.exp (∑ i, (targetComplex e i : ℝ) * u i) =
          (κ e / κ (oppRxn hRev e)) * Real.exp (∑ i, (sourceComplex e i : ℝ) * u i) := by
        calc Real.exp (∑ i, (targetComplex e i : ℝ) * u i)
          _ = (Real.exp (∑ i, (targetComplex e i : ℝ) * u i) *
                (Real.exp (∑ i, (sourceComplex e i : ℝ) * u i))⁻¹) *
                Real.exp (∑ i, (sourceComplex e i : ℝ) * u i) := by
            rw [mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]
          _ = (κ e / κ (oppRxn hRev e)) * Real.exp (∑ i, (sourceComplex e i : ℝ) * u i) := by
            rw [h]
      calc κ e * Real.exp (∑ i, (sourceComplex e i : ℝ) * u i)
        _ = κ (oppRxn hRev e) *
              ((κ e / κ (oppRxn hRev e)) * Real.exp (∑ i, (sourceComplex e i : ℝ) * u i)) := by
          field_simp [hko.ne']
        _ = κ (oppRxn hRev e) * Real.exp (∑ i, (targetComplex e i : ℝ) * u i) := by rw [h1]
    · intro h
      have h1 : Real.exp (∑ i, (targetComplex e i : ℝ) * u i) =
          (κ e / κ (oppRxn hRev e)) * Real.exp (∑ i, (sourceComplex e i : ℝ) * u i) := by
        field_simp [hko.ne']
        linarith
      rw [h1]
      field_simp [Real.exp_ne_zero]
  have hsys : (∃ u : Fin d → ℝ, ∀ p : P, dotProduct (ν p) u = ρ p) ↔
      ∀ α : P → ℝ, (∑ p : P, α p • ν p = 0) → ∑ p : P, α p * ρ p = 0 := by
    let L : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ P :=
      { toFun := fun u ↦ WithLp.toLp 2 (fun p ↦ dotProduct (ν p) u)
        map_add' := fun u v ↦ by
          ext p
          simp [dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          ext p
          simp [dotProduct, mul_left_comm, Finset.mul_sum] }
    let W : Submodule ℝ (EuclideanSpace ℝ P) := LinearMap.range L
    have horth : ∀ y : EuclideanSpace ℝ P, y ∈ Wᗮ ↔ ∑ p : P, y.ofLp p • ν p = 0 := by
      intro y
      rw [Submodule.mem_orthogonal]
      constructor
      · intro hy
        ext i
        have hi := hy (L (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
        simpa [Finset.sum_apply, mul_comm] using hi
      · intro hsum w hw
        obtain ⟨u, rfl⟩ := hw
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, dotProduct]
        calc ∑ p : P, y.ofLp p * ∑ i : Fin d, ν p i * u i
          _ = ∑ i : Fin d, (∑ p : P, y.ofLp p * ν p i) * u i := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          _ = 0 := by
            have hcoord : ∀ i : Fin d, ∑ p : P, y.ofLp p * ν p i = 0 := by
              intro i
              have hi := congrFun hsum i
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
            simp [hcoord]
    have hmem : WithLp.toLp 2 ρ ∈ W ↔
        ∀ α : P → ℝ, (∑ p : P, α p • ν p = 0) → ∑ p : P, α p * ρ p = 0 := by
      rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
      constructor
      · intro h α hα
        have hmem_orth : WithLp.toLp 2 α ∈ Wᗮ := (horth _).2 hα
        have h0 := h (WithLp.toLp 2 α) hmem_orth
        simpa [PiLp.inner_apply, mul_comm] using h0
      · intro h y hy
        have h0 := h y.ofLp ((horth y).1 hy)
        simpa [PiLp.inner_apply, mul_comm] using h0
    rw [← hmem]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      ext p
      exact hu p
    · rintro ⟨u, hu⟩
      refine ⟨u, fun p ↦ ?_⟩
      exact congrFun (congrArg WithLp.ofLp hu) p
  rw [← hsys]
  constructor
  · rintro ⟨xStar, hDB⟩
    refine ⟨fun i ↦ Real.log (xStar i), fun p ↦ ?_⟩
    have hexp : (fun i ↦ Real.exp (Real.log (xStar i))) = xStar := by
      ext i
      exact Real.exp_log (hDB.pos i)
    rw [hlog_eq, hexp]
    exact hDB.eq (rep p)
  · rintro ⟨u, hu⟩
    refine ⟨fun i ↦ Real.exp (u i), hRev, fun i ↦ Real.exp_pos (u i), fun e ↦ ?_⟩
    obtain ⟨p, hp | hp⟩ := hcover e
    · subst hp
      exact (hlog_eq u (rep p)).1 (hu p)
    · rw [← hp, oppRxn_involutive]
      exact ((hlog_eq u (rep p)).1 (hu p)).symm

/-- Sufficient condition for detailed balance in a reversible network: linear independence of a
chosen set of representative reaction vectors. -/
theorem exists_detailedBalanced_of_linearIndependent {d : ℕ} {N : CRN d}
    (hRev : IsReversible N) {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e)
    {P : Type*} [Finite P] (rep : P → RxnIdx N)
    (hcover : ∀ e : RxnIdx N, ∃ p : P, rep p = e ∨ oppRxn hRev (rep p) = e)
    (hli : LinearIndependent ℝ (fun p : P ↦ reactionVec (rep p))) :
    ∃ xStar : Fin d → ℝ, IsDetailedBalanced N κ xStar := by
  cases nonempty_fintype P
  rw [wegscheider_iff_exists_detailedBalanced hRev hκ rep hcover]
  intro α hα
  have hα0 : α = 0 := by
    ext p
    exact Fintype.linearIndependent_iff.1 hli α hα p
  simp [hα0]

/-- Coordinatewise exponentiation `h^p = (h^{p_1}, ..., h^{p_d})` for `h ∈ ℝ` and `p ∈ ℝ^d`. -/
@[expose] noncomputable def hPow {d : ℕ} (h : ℝ) (p : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ h ^ p i

@[simp]
lemma hPow_apply {d : ℕ} (h : ℝ) (p : Fin d → ℝ) (i : Fin d) :
    hPow h p i = h ^ p i := rfl

lemma hPow_pos {d : ℕ} {h : ℝ} (hh : 0 < h) (p : Fin d → ℝ) :
    InOpenOrthant (hPow h p) :=
  fun i ↦ Real.rpow_pos_of_pos hh (p i)

/-- Monomial identity `(h^p)^z = h^{p · (z - y)} * (h^p)^y` for `h > 0` and `y, z ∈ ℕ^d`. -/
lemma hPow_xPow_eq {d : ℕ} {h : ℝ} (hh : 0 < h) (p : Fin d → ℝ) (y z : Fin d → ℕ) :
    xPow (hPow h p) z =
      h ^ (dotProduct p (fun i ↦ (z i : ℝ) - (y i : ℝ))) * xPow (hPow h p) y := by
  have hprod_z : xPow (hPow h p) z = h ^ (∑ i : Fin d, p i * (z i : ℝ)) := by
    simp only [xPow, hPow_apply, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_sum_of_pos hh]
  have hprod_y : xPow (hPow h p) y = h ^ (∑ i : Fin d, p i * (y i : ℝ)) := by
    simp only [xPow, hPow_apply, ← Real.rpow_natCast, ← Real.rpow_mul hh.le,
      ← Real.rpow_sum_of_pos hh]
  rw [hprod_z, hprod_y, ← Real.rpow_add hh]
  congr 1
  simp [dotProduct, mul_sub, Finset.sum_sub_distrib]

/-- Symmetric closed coordinate box `B_h = [h, h⁻¹]^d`. -/
def boxH {d : ℕ} (h : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, h ≤ x i ∧ x i ≤ h⁻¹}

@[simp]
lemma mem_boxH {d : ℕ} {h : ℝ} {x : Fin d → ℝ} :
    x ∈ boxH h ↔ ∀ i : Fin d, h ≤ x i ∧ x i ≤ h⁻¹ := Iff.rfl

lemma isCompact_boxH {d : ℕ} (h : ℝ) : IsCompact (boxH (d := d) h) := by
  have heq : boxH (d := d) h = Set.pi Set.univ fun _ ↦ Set.Icc h h⁻¹ := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma boxH_subset_openOrthant {d : ℕ} {h : ℝ} (hh : 0 < h) :
    boxH (d := d) h ⊆ {x | InOpenOrthant x} :=
  fun _ hx i ↦ lt_of_lt_of_le hh (hx i).1

lemma hPow_mem_boxH {d : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {p : Fin d → ℝ}
    (hp : ‖p‖ ≤ 1) :
    hPow h p ∈ boxH h := by
  intro i
  have hpi : |p i| ≤ 1 := (norm_le_pi_norm p i).trans hp
  rw [abs_le] at hpi
  rw [hPow_apply, ← Real.rpow_neg_one h]
  nth_rw 1 [← Real.rpow_one h]
  exact ⟨Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le hpi.2,
    Real.rpow_le_rpow_of_exponent_ge hh0 hh1.le hpi.1⟩

lemma interior_boxH_eq {d : ℕ} {h : ℝ} :
    interior (boxH (d := d) h) = {x | ∀ i : Fin d, h < x i ∧ x i < h⁻¹} := by
  have heq : boxH (d := d) h = Set.pi Set.univ fun _ ↦ Set.Icc h h⁻¹ := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [heq, interior_pi_set Set.finite_univ]
  ext x
  simp [interior_Icc]

private lemma rpow_le_of_base_lt_one {h x y : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hxy : h ^ x ≤ h ^ y) : y ≤ x := by
  have hlog_neg : Real.log h < 0 := Real.log_neg hh0 hh1
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hh0 x) hxy
  rw [Real.log_rpow hh0, Real.log_rpow hh0] at hlog
  nlinarith

lemma mem_frontier_boxH_iff {d : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) {p : Fin d → ℝ} :
    hPow h p ∈ frontier (boxH h) ↔ ‖p‖ ≤ 1 ∧ ∃ i : Fin d, |p i| = 1 := by
  have hcl : closure (boxH (d := d) h) = boxH h := (isCompact_boxH h).isClosed.closure_eq
  rw [frontier, hcl, interior_boxH_eq]
  simp only [Set.mem_sdiff, mem_boxH, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt,
    hPow_apply]
  have hbox_to_norm : (∀ j : Fin d, h ≤ h ^ p j ∧ h ^ p j ≤ h⁻¹) → ‖p‖ ≤ 1 := by
    intro hbox
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 : h ^ (1 : ℝ) ≤ h ^ p j := by simpa using (hbox j).1
    have h2 : h ^ p j ≤ h ^ (-1 : ℝ) := by simpa [Real.rpow_neg_one] using (hbox j).2
    exact ⟨rpow_le_of_base_lt_one hh0 hh1 h2, rpow_le_of_base_lt_one hh0 hh1 h1⟩
  constructor
  · rintro ⟨hbox, ⟨i, hi | hi⟩⟩
    · refine ⟨hbox_to_norm hbox, i, ?_⟩
      have h1 : h ^ (1 : ℝ) ≤ h ^ p i := by simpa using (hbox i).1
      have h2 : h ^ p i ≤ h ^ (1 : ℝ) := by simpa using hi
      have hpi1 : p i = 1 := by
        linarith [rpow_le_of_base_lt_one hh0 hh1 h1, rpow_le_of_base_lt_one hh0 hh1 h2]
      simp [hpi1]
    · refine ⟨hbox_to_norm hbox, i, ?_⟩
      have h1 : h ^ (-1 : ℝ) ≤ h ^ p i := by simpa [Real.rpow_neg_one] using hi
      have h2 : h ^ p i ≤ h ^ (-1 : ℝ) := by simpa [Real.rpow_neg_one] using (hbox i).2
      have hpi1 : p i = -1 := by
        linarith [rpow_le_of_base_lt_one hh0 hh1 h1, rpow_le_of_base_lt_one hh0 hh1 h2]
      simp [hpi1]
  · rintro ⟨hp, i, hi⟩
    refine ⟨hPow_mem_boxH hh0 hh1 hp, i, ?_⟩
    rcases abs_eq zero_le_one |>.1 hi with h1 | h1
    · left
      simp [h1]
    · right
      simp [h1, Real.rpow_neg_one]

end

end Papers.arxiv_2610_30808
