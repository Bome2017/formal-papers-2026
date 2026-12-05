module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Mizuno, "New lower bounds for the
   degree/diameter problem via interaction with a browser-accessible LLM", arXiv:2606.15860
   (v1), https://arxiv.org/abs/2606.15860v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2606_15860.RouteChartLift
public import TauCeti.FieldTheory.Finite.Four

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Universal Route Charts on $\mathbb{F}_3^5$ and $\mathbb{F}_4^5$ (`arXiv:2606.15860v1`)

This module formalizes Appendix A.6 (`\S A.6.1`–`\S A.6.2`) of Ryosuke Mizuno, *New lower bounds
for the degree/diameter problem via interaction with a browser-accessible LLM*
(`arXiv:2606.15860v1`), under standard Lean axioms:

- **Enumeration of reduced words of length `5`** (`\S A.6`): explicit bijection
  `reducedWordEquiv` between `Fin 4 × (Fin 4 → Fin 3)` and reduced words of length `5` over
  `fourSymbolAlphabet`, establishing `card_reducedWords_five_fourSymbolAlphabet` (`4 * 3^4 = 324`).
- **Universal route chart on `(ZMod 3)^5`**: exact $5 \times 5$ matrices
  `gf3A` and vectors `gf3B` over `ZMod 3`, verification of the inverse-symbol laws, bundled route
  chart `routeChartGF3`, and universality `routeChartGF3_isUniversal`.
- **Universal route chart on $\mathbb{F}_4^5$**: exact `Fin 4` lookup tables
  `gf4RawA` and `gf4RawB` under the encoding `0 ↦ 0`, `1 ↦ 1`, `2 ↦ ω`, `3 ↦ ω + 1` given by
  `TauCeti.finFourEquiv`, general order-`4` field route chart `routeChartOfNatCardFour` and
  universality `routeChartOfNatCardFour_isUniversal`, specialization to the explicit polynomial
  quotient $\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$ (`AdjoinRoot gf4Poly`) via
  `routeChartAdjoinRootGF4_isUniversal`, and specialization to canonical `GaloisField 2 2` via
  `routeChartGF4` and `routeChartGF4_isUniversal`.

## Main declarations

- `Papers.arxiv_2606_15860.reducedWordOfSteps`, `Papers.arxiv_2606_15860.reducedWordEquiv`
- `Papers.arxiv_2606_15860.card_reducedWords_five_fourSymbolAlphabet`
- `Papers.arxiv_2606_15860.gf3A`, `Papers.arxiv_2606_15860.gf3B`,
  `Papers.arxiv_2606_15860.routeChartGF3`, `Papers.arxiv_2606_15860.routeChartGF3_isUniversal`
- `Papers.arxiv_2606_15860.gf4RawA`, `Papers.arxiv_2606_15860.gf4RawB`,
  `Papers.arxiv_2606_15860.routeChartOfNatCardFour`,
  `Papers.arxiv_2606_15860.routeChartOfNatCardFour_isUniversal`
- `Papers.arxiv_2606_15860.gf4Poly`, `Papers.arxiv_2606_15860.routeChartAdjoinRootGF4`,
  `Papers.arxiv_2606_15860.routeChartAdjoinRootGF4_isUniversal`
- `Papers.arxiv_2606_15860.routeChartGF4`, `Papers.arxiv_2606_15860.routeChartGF4_isUniversal`

## Source correspondence

- `paper.tex:1561-1565`: `reducedWordOfSteps`, `reducedWordEquiv`,
  `card_reducedWords_five_fourSymbolAlphabet`.
- `paper.tex:1566-1632`: `gf3A`, `gf3B`, `routeChartGF3`,
  `routeChartGF3_isUniversal`.
- `paper.tex:1634-1690`: `gf4RawA`, `gf4RawB`, `routeChartOfNatCardFour`,
  `routeChartOfNatCardFour_isUniversal`, `routeChartAdjoinRootGF4`,
  `routeChartAdjoinRootGF4_isUniversal`, `routeChartGF4`, `routeChartGF4_isUniversal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_15860

open scoped Matrix

/-! ### 1. Reduced Words of Length 5 and Fast $5 \times 5$ Cofactor Engine (`\S A.6`) -/

section ReducedWordsAndFastDet

private def fourInv : Fin 4 → Fin 4 := ![1, 0, 3, 2]

private lemma fourSymbolAlphabet_inv_eq (t : Fin 4) :
    fourSymbolAlphabet.inv t = fourInv t := by
  fin_cases t <;> simp [fourInv]

/-- Computable parameterization of reduced words of length `n + 1` over `fourSymbolAlphabet` from
an initial symbol `t₀ : Fin 4` and `n` step indices `Fin n → Fin 3`, choosing at each step one of
the `3` symbols distinct from the inverse of the preceding symbol via `Fin.succAbove`. -/
def reducedWordOfSteps : {n : ℕ} → Fin 4 → (Fin n → Fin 3) → (Fin (n + 1) → Fin 4)
  | 0, t₀, _ => ![t₀]
  | _ + 1, t₀, step =>
      Fin.cons t₀ (reducedWordOfSteps ((![1, 0, 3, 2] t₀ : Fin 4).succAbove (step 0))
        (step ∘ Fin.succ))

@[simp]
theorem reducedWordOfSteps_zero_apply {n : ℕ} (t₀ : Fin 4) (step : Fin n → Fin 3) :
    reducedWordOfSteps t₀ step 0 = t₀ := by
  cases n <;> rfl

@[simp]
theorem reducedWordOfSteps_succ_apply {n : ℕ} (t₀ : Fin 4) (step : Fin (n + 1) → Fin 3)
    (j : Fin (n + 1)) :
    reducedWordOfSteps t₀ step j.succ =
      reducedWordOfSteps ((![1, 0, 3, 2] t₀ : Fin 4).succAbove (step 0))
        (step ∘ Fin.succ) j := by
  rfl

/-- Every word generated by `reducedWordOfSteps` is reduced with respect to
`fourSymbolAlphabet`. -/
theorem isReducedWord_reducedWordOfSteps {n : ℕ} (t₀ : Fin 4) (step : Fin n → Fin 3) :
    IsReducedWord fourSymbolAlphabet (reducedWordOfSteps t₀ step) := by
  induction n generalizing t₀ with
  | zero =>
    rw [isReducedWord_iff]
    intro i hi
    omega
  | succ n ih =>
    rw [isReducedWord_iff]
    rintro ⟨_ | j, hj⟩ hi
    · have h0 : reducedWordOfSteps t₀ step ⟨0, hj⟩ = t₀ :=
        reducedWordOfSteps_zero_apply t₀ step
      have h1 : reducedWordOfSteps t₀ step ⟨1, hi⟩ =
          (![1, 0, 3, 2] t₀ : Fin 4).succAbove (step 0) := by
        have hs : (⟨1, hi⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
        rw [hs, reducedWordOfSteps_succ_apply, reducedWordOfSteps_zero_apply]
      rw [h0, h1, fourSymbolAlphabet_inv_eq]
      exact Fin.succAbove_ne (fourInv t₀) (step 0)
    · exact (isReducedWord_iff fourSymbolAlphabet _).mp
        (ih ((![1, 0, 3, 2] t₀ : Fin 4).succAbove (step 0)) (step ∘ Fin.succ))
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hi)

private lemma reducedWordOfSteps_injective (n : ℕ) :
    Function.Injective (fun p : Fin 4 × (Fin n → Fin 3) ↦ reducedWordOfSteps p.1 p.2) := by
  induction n with
  | zero =>
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ h
    have ht : t₁ = t₂ := congrFun h 0
    subst ht
    exact Prod.ext rfl (Subsingleton.elim s₁ s₂)
  | succ n ih =>
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ h
    have h' : reducedWordOfSteps t₁ s₁ = reducedWordOfSteps t₂ s₂ := h
    have ht : t₁ = t₂ := by
      have h0 := congrFun h' 0
      simpa using h0
    subst ht
    have htail : reducedWordOfSteps ((![1, 0, 3, 2] t₁ : Fin 4).succAbove (s₁ 0))
        (s₁ ∘ Fin.succ) =
      reducedWordOfSteps ((![1, 0, 3, 2] t₁ : Fin 4).succAbove (s₂ 0))
        (s₂ ∘ Fin.succ) := funext fun i ↦ by
      have hi := congrFun h' i.succ
      rwa [reducedWordOfSteps_succ_apply, reducedWordOfSteps_succ_apply] at hi
    obtain ⟨hstep0, hrest⟩ := Prod.mk.inj (ih htail)
    have hs0 : s₁ 0 = s₂ 0 := Fin.succAbove_right_injective hstep0
    have hs : s₁ = s₂ := funext fun i ↦ Fin.cases hs0 (fun j ↦ congrFun hrest j) i
    exact Prod.ext rfl hs

private lemma reducedWordOfSteps_surjective (n : ℕ) (w : Fin (n + 1) → Fin 4)
    (hw : IsReducedWord fourSymbolAlphabet w) :
    ∃ p : Fin 4 × (Fin n → Fin 3), reducedWordOfSteps p.1 p.2 = w := by
  induction n with
  | zero =>
    refine ⟨(w 0, Fin.elim0), ?_⟩
    ext i
    fin_cases i
    rfl
  | succ n ih =>
    have hw_iff := (isReducedWord_iff fourSymbolAlphabet w).mp hw
    have h01 : w 1 ≠ fourInv (w 0) := by
      rw [← fourSymbolAlphabet_inv_eq]
      exact hw_iff 0 (Nat.succ_lt_succ (Nat.succ_pos n))
    obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq h01
    have htail_red : IsReducedWord fourSymbolAlphabet (w ∘ Fin.succ) := by
      rw [isReducedWord_iff]
      intro j hj
      exact hw_iff j.succ (Nat.succ_lt_succ hj)
    obtain ⟨⟨t₁, step'⟩, hstep'⟩ := ih (w ∘ Fin.succ) htail_red
    have hstep'' : reducedWordOfSteps t₁ step' = w ∘ Fin.succ := hstep'
    have ht₁ : t₁ = w 1 := by
      have h0 := congrFun hstep'' 0
      simpa using h0
    refine ⟨(w 0, Fin.cons k₀ step'), funext fun i ↦ ?_⟩
    refine Fin.cases (reducedWordOfSteps_zero_apply _ _) (fun j ↦ ?_) i
    change reducedWordOfSteps (w 0) (Fin.cons k₀ step') j.succ = w j.succ
    rw [reducedWordOfSteps_succ_apply]
    have hcons0 : (Fin.cons k₀ step' : Fin (n + 1) → Fin 3) 0 = k₀ := rfl
    have hconss : Fin.cons k₀ step' ∘ Fin.succ = step' := by ext x; rfl
    have hinv_eq : (![1, 0, 3, 2] (w 0) : Fin 4) = fourInv (w 0) := rfl
    rw [hcons0, hconss, hinv_eq, hk₀, ← ht₁]
    exact congrFun hstep'' j

/-- Explicit equivalence between `Fin 4 × (Fin n → Fin 3)` and reduced words of length `n + 1`
over `fourSymbolAlphabet`. -/
noncomputable def reducedWordEquiv (n : ℕ) :
    Fin 4 × (Fin n → Fin 3) ≃ {w : Fin (n + 1) → Fin 4 // IsReducedWord fourSymbolAlphabet w} :=
  Equiv.ofBijective
    (fun p ↦ ⟨reducedWordOfSteps p.1 p.2, isReducedWord_reducedWordOfSteps p.1 p.2⟩)
    ⟨fun p q h ↦ reducedWordOfSteps_injective n (congrArg Subtype.val h),
     fun ⟨w, hw⟩ ↦ by
       obtain ⟨p, rfl⟩ := reducedWordOfSteps_surjective n w hw
       exact ⟨p, rfl⟩⟩

/-- There are `4 * 3^4 = 324` reduced words of length `5` over `fourSymbolAlphabet`. -/
theorem card_reducedWords_five_fourSymbolAlphabet :
    Fintype.card {w : Fin 5 → Fin 4 // IsReducedWord fourSymbolAlphabet w} = 324 := by
  rw [← Fintype.card_congr (reducedWordEquiv 4)]
  simp

private inductive Sym4
  | s0 | s1 | s2 | s3
  deriving DecidableEq

private def sym4ToFin : Sym4 → Fin 4
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3

private def finToSym4 : Fin 4 → Sym4
  | ⟨0, _⟩ => .s0
  | ⟨1, _⟩ => .s1
  | ⟨2, _⟩ => .s2
  | _ => .s3

private lemma sym4ToFin_finToSym4 (t : Fin 4) : sym4ToFin (finToSym4 t) = t := by
  fin_cases t <;> rfl

private inductive Step3
  | c0 | c1 | c2
  deriving DecidableEq

private instance instFintypeStep3 : Fintype Step3 where
  elems := {.c0, .c1, .c2}
  complete x := by cases x <;> decide

private def nextSym4 : Sym4 → Step3 → Sym4
  | .s0, .c0 => .s0
  | .s0, .c1 => .s2
  | .s0, .c2 => .s3
  | .s1, .c0 => .s1
  | .s1, .c1 => .s2
  | .s1, .c2 => .s3
  | .s2, .c0 => .s0
  | .s2, .c1 => .s1
  | .s2, .c2 => .s2
  | .s3, .c0 => .s0
  | .s3, .c1 => .s1
  | .s3, .c2 => .s3

private def fin3ToStep3 : Fin 3 → Step3
  | ⟨0, _⟩ => .c0
  | ⟨1, _⟩ => .c1
  | _ => .c2

private lemma sym4ToFin_nextSym4 (t : Fin 4) (k : Fin 3) :
    sym4ToFin (nextSym4 (finToSym4 t) (fin3ToStep3 k)) =
      (![1, 0, 3, 2] t : Fin 4).succAbove k := by
  fin_cases t <;> fin_cases k <;> rfl

@[ext]
private structure Vec5 (R : Type*) where
  v0 : R
  v1 : R
  v2 : R
  v3 : R
  v4 : R

private structure Mat5 (R : Type*) where
  r0 : Vec5 R
  r1 : Vec5 R
  r2 : Vec5 R
  r3 : Vec5 R
  r4 : Vec5 R

private def vec5OfFn {R : Type*} (f : Fin 5 → R) : Vec5 R :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

private def mat5OfMatrix {R : Type*} (M : Matrix (Fin 5) (Fin 5) R) : Mat5 R :=
  ⟨vec5OfFn (M 0), vec5OfFn (M 1), vec5OfFn (M 2), vec5OfFn (M 3), vec5OfFn (M 4)⟩

private def dotVec5 {R : Type*} [CommRing R] (r v : Vec5 R) : R :=
  r.v0 * v.v0 + r.v1 * v.v1 + r.v2 * v.v2 + r.v3 * v.v3 + r.v4 * v.v4

private def mulMatVec5 {R : Type*} [CommRing R] (M : Mat5 R) (v : Vec5 R) : Vec5 R :=
  ⟨dotVec5 M.r0 v, dotVec5 M.r1 v, dotVec5 M.r2 v, dotVec5 M.r3 v, dotVec5 M.r4 v⟩

private lemma vec5OfFn_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 5) (Fin 5) R) (v : Fin 5 → R) :
    vec5OfFn (M.mulVec v) = mulMatVec5 (mat5OfMatrix M) (vec5OfFn v) := by
  ext <;>
    simp only [vec5OfFn, mat5OfMatrix, mulMatVec5, dotVec5, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Fin.isValue]

private def det5Cols {R : Type*} [CommRing R] (c0 c1 c2 c3 c4 : Vec5 R) : R :=
  let p01 := c3.v0 * c4.v1 - c3.v1 * c4.v0
  let p02 := c3.v0 * c4.v2 - c3.v2 * c4.v0
  let p03 := c3.v0 * c4.v3 - c3.v3 * c4.v0
  let p04 := c3.v0 * c4.v4 - c3.v4 * c4.v0
  let p12 := c3.v1 * c4.v2 - c3.v2 * c4.v1
  let p13 := c3.v1 * c4.v3 - c3.v3 * c4.v1
  let p14 := c3.v1 * c4.v4 - c3.v4 * c4.v1
  let p23 := c3.v2 * c4.v3 - c3.v3 * c4.v2
  let p24 := c3.v2 * c4.v4 - c3.v4 * c4.v2
  let p34 := c3.v3 * c4.v4 - c3.v4 * c4.v3
  let q012 := c2.v0 * p12 - c2.v1 * p02 + c2.v2 * p01
  let q013 := c2.v0 * p13 - c2.v1 * p03 + c2.v3 * p01
  let q014 := c2.v0 * p14 - c2.v1 * p04 + c2.v4 * p01
  let q023 := c2.v0 * p23 - c2.v2 * p03 + c2.v3 * p02
  let q024 := c2.v0 * p24 - c2.v2 * p04 + c2.v4 * p02
  let q034 := c2.v0 * p34 - c2.v3 * p04 + c2.v4 * p03
  let q123 := c2.v1 * p23 - c2.v2 * p13 + c2.v3 * p12
  let q124 := c2.v1 * p24 - c2.v2 * p14 + c2.v4 * p12
  let q134 := c2.v1 * p34 - c2.v3 * p14 + c2.v4 * p13
  let q234 := c2.v2 * p34 - c2.v3 * p24 + c2.v4 * p23
  let m0 := c1.v1 * q234 - c1.v2 * q134 + c1.v3 * q124 - c1.v4 * q123
  let m1 := c1.v0 * q234 - c1.v2 * q034 + c1.v3 * q024 - c1.v4 * q023
  let m2 := c1.v0 * q134 - c1.v1 * q034 + c1.v3 * q014 - c1.v4 * q013
  let m3 := c1.v0 * q124 - c1.v1 * q024 + c1.v2 * q014 - c1.v4 * q012
  let m4 := c1.v0 * q123 - c1.v1 * q023 + c1.v2 * q013 - c1.v3 * q012
  c0.v0 * m0 - c0.v1 * m1 + c0.v2 * m2 - c0.v3 * m3 + c0.v4 * m4

private def fastDet2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

private def fastDet3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * fastDet2 (M.submatrix Fin.succ (Fin.succAbove 0)) -
    M 0 1 * fastDet2 (M.submatrix Fin.succ (Fin.succAbove 1)) +
    M 0 2 * fastDet2 (M.submatrix Fin.succ (Fin.succAbove 2))

private lemma det_eq_fastDet2 {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.det = fastDet2 M := by
  rw [Matrix.det_fin_two]
  rfl

private lemma det_eq_fastDet3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det = fastDet3 M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, det_eq_fastDet2, fastDet3]
  ring

private lemma det_eq_fastDet4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = fastDet3 (M.submatrix Fin.succ (Fin.succAbove 0)) * M 0 0 -
      M 0 1 * fastDet3 (M.submatrix Fin.succ (Fin.succAbove 1)) +
      M 0 2 * fastDet3 (M.submatrix Fin.succ (Fin.succAbove 2)) -
      M 0 3 * fastDet3 (M.submatrix Fin.succ (Fin.succAbove 3)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, det_eq_fastDet3]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring

private lemma det_eq_det5Cols {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R) :
    M.det = det5Cols (vec5OfFn fun r ↦ M r 0) (vec5OfFn fun r ↦ M r 1)
      (vec5OfFn fun r ↦ M r 2) (vec5OfFn fun r ↦ M r 3) (vec5OfFn fun r ↦ M r 4) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, det_eq_fastDet4]
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [h3, h4]
  dsimp only [fastDet3, fastDet2, det5Cols, vec5OfFn, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.succAbove]
  ring

private def evalRouteDet5 {R : Type*} [CommRing R]
    (A : Sym4 → Mat5 R) (b : Sym4 → Vec5 R)
    (t0 : Sym4) (steps : (Step3 × Step3) × (Step3 × Step3)) : R :=
  let t1 := nextSym4 t0 steps.1.1
  let t2 := nextSym4 t1 steps.1.2
  let t3 := nextSym4 t2 steps.2.1
  let t4 := nextSym4 t3 steps.2.2
  let A4 := A t4
  let A3 := A t3
  let A2 := A t2
  let A1 := A t1
  let c4 := b t4
  let c3 := mulMatVec5 A4 (b t3)
  let u2 := mulMatVec5 A3 (b t2)
  let c2 := mulMatVec5 A4 u2
  let v1 := mulMatVec5 A2 (b t1)
  let u1 := mulMatVec5 A3 v1
  let c1 := mulMatVec5 A4 u1
  let y0 := mulMatVec5 A1 (b t0)
  let v0 := mulMatVec5 A2 y0
  let u0 := mulMatVec5 A3 v0
  let c0 := mulMatVec5 A4 u0
  det5Cols c0 c1 c2 c3 c4

private lemma det_controllabilityMatrix_eq_evalRouteDet5 {R : Type*} [CommRing R]
    (chart : RouteChart fourSymbolAlphabet 5 R)
    (t₀ : Fin 4) (step : Fin 4 → Fin 3) :
    (controllabilityMatrix chart (reducedWordOfSteps t₀ step)).det =
      evalRouteDet5 (fun s ↦ mat5OfMatrix ((chart.A (sym4ToFin s)).1))
        (fun s ↦ vec5OfFn (chart.b (sym4ToFin s)))
        (finToSym4 t₀)
        ((fin3ToStep3 (step 0), fin3ToStep3 (step 1)),
         (fin3ToStep3 (step 2), fin3ToStep3 (step 3))) := by
  let w := reducedWordOfSteps t₀ step
  let q0 := finToSym4 t₀
  let q1 := nextSym4 q0 (fin3ToStep3 (step 0))
  let q2 := nextSym4 q1 (fin3ToStep3 (step 1))
  let q3 := nextSym4 q2 (fin3ToStep3 (step 2))
  let q4 := nextSym4 q3 (fin3ToStep3 (step 3))
  have hw0 : w 0 = sym4ToFin q0 := (sym4ToFin_finToSym4 t₀).symm
  have hs1 : sym4ToFin q1 = (![1, 0, 3, 2] t₀ : Fin 4).succAbove (step 0) :=
    sym4ToFin_nextSym4 t₀ (step 0)
  have hs2 : sym4ToFin q2 = (![1, 0, 3, 2] (sym4ToFin q1) : Fin 4).succAbove (step 1) := by
    have h := sym4ToFin_nextSym4 (sym4ToFin q1) (step 1)
    have hf : finToSym4 (sym4ToFin q1) = q1 := by cases q1 <;> rfl
    rwa [hf] at h
  have hs3 : sym4ToFin q3 = (![1, 0, 3, 2] (sym4ToFin q2) : Fin 4).succAbove (step 2) := by
    have h := sym4ToFin_nextSym4 (sym4ToFin q2) (step 2)
    have hf : finToSym4 (sym4ToFin q2) = q2 := by cases q2 <;> rfl
    rwa [hf] at h
  have hs4 : sym4ToFin q4 = (![1, 0, 3, 2] (sym4ToFin q3) : Fin 4).succAbove (step 3) := by
    have h := sym4ToFin_nextSym4 (sym4ToFin q3) (step 3)
    have hf : finToSym4 (sym4ToFin q3) = q3 := by cases q3 <;> rfl
    rwa [hf] at h
  have h1eq : (1 : Fin 5) = (0 : Fin 4).succ := rfl
  have h2eq : (2 : Fin 5) = ((0 : Fin 3).succ).succ := rfl
  have h3eq : (3 : Fin 5) = (((0 : Fin 2).succ).succ).succ := rfl
  have h4eq : (4 : Fin 5) = ((((0 : Fin 1).succ).succ).succ).succ := rfl
  have hw1 : w 1 = sym4ToFin q1 := by
    dsimp only [w]
    rw [h1eq, reducedWordOfSteps_succ_apply, reducedWordOfSteps_zero_apply, ← hs1]
  have hw2 : w 2 = sym4ToFin q2 := by
    dsimp only [w]
    rw [h2eq, reducedWordOfSteps_succ_apply, reducedWordOfSteps_succ_apply,
      reducedWordOfSteps_zero_apply]
    dsimp only [Function.comp_apply, Fin.succ_zero_eq_one]
    rw [← hs1, hs2]
  have hw3 : w 3 = sym4ToFin q3 := by
    dsimp only [w]
    rw [h3eq, reducedWordOfSteps_succ_apply, reducedWordOfSteps_succ_apply,
      reducedWordOfSteps_succ_apply, reducedWordOfSteps_zero_apply]
    dsimp only [Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [← hs1, ← hs2, hs3]
  have hw4 : w 4 = sym4ToFin q4 := by
    dsimp only [w]
    rw [h4eq, reducedWordOfSteps_succ_apply, reducedWordOfSteps_succ_apply,
      reducedWordOfSteps_succ_apply, reducedWordOfSteps_succ_apply,
      reducedWordOfSteps_zero_apply]
    have hstep3 : ((step ∘ Fin.succ) ∘ Fin.succ ∘ Fin.succ) 0 = step 3 := rfl
    dsimp only [Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    change (![1, 0, 3, 2]
        ((![1, 0, 3, 2] ((![1, 0, 3, 2] ((![1, 0, 3, 2] t₀ : Fin 4).succAbove (step 0)) : Fin 4)
          |>.succAbove (step 1)) : Fin 4).succAbove (step 2)) : Fin 4).succAbove (step 3) =
      sym4ToFin q4
    rw [← hs1, ← hs2, ← hs3, hs4]
  have hfin5 : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [det_eq_det5Cols]
  dsimp only [evalRouteDet5]
  change det5Cols _ _ _ _ _ = det5Cols _ _ _ _ _
  have hc0 : (vec5OfFn fun r ↦ controllabilityMatrix chart w r 0) =
      mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q4)).1)
        (mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q3)).1)
          (mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q2)).1)
            (mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q1)).1)
              (vec5OfFn (chart.b (sym4ToFin q0)))))) := by
    have hcol : (fun r ↦ controllabilityMatrix chart w r 0) =
        ((chart.A (w 4)).1 * ((chart.A (w 3)).1 * ((chart.A (w 2)).1 * (chart.A (w 1)).1))).mulVec
          (chart.b (w 0)) := by
      ext r
      rw [controllabilityMatrix_apply, controllabilityColumnMatrix_def, hfin5]
      change ((([4, 3, 2, 1] : List (Fin 5)).map
          fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin 5) (Fin 5) R)).prod.mulVec
          (chart.b (w 0))) r = _
      simp
    rw [hcol, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      vec5OfFn_mulVec, vec5OfFn_mulVec, vec5OfFn_mulVec, vec5OfFn_mulVec,
      hw0, hw1, hw2, hw3, hw4]
  have hc1 : (vec5OfFn fun r ↦ controllabilityMatrix chart w r 1) =
      mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q4)).1)
        (mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q3)).1)
          (mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q2)).1)
            (vec5OfFn (chart.b (sym4ToFin q1))))) := by
    have hcol : (fun r ↦ controllabilityMatrix chart w r 1) =
        ((chart.A (w 4)).1 * ((chart.A (w 3)).1 * (chart.A (w 2)).1)).mulVec (chart.b (w 1)) := by
      ext r
      rw [controllabilityMatrix_apply, controllabilityColumnMatrix_def, hfin5]
      change ((([4, 3, 2] : List (Fin 5)).map
          fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin 5) (Fin 5) R)).prod.mulVec
          (chart.b (w 1))) r = _
      simp
    rw [hcol, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      vec5OfFn_mulVec, vec5OfFn_mulVec, vec5OfFn_mulVec, hw1, hw2, hw3, hw4]
  have hc2 : (vec5OfFn fun r ↦ controllabilityMatrix chart w r 2) =
      mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q4)).1)
        (mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q3)).1)
          (vec5OfFn (chart.b (sym4ToFin q2)))) := by
    have hcol : (fun r ↦ controllabilityMatrix chart w r 2) =
        ((chart.A (w 4)).1 * (chart.A (w 3)).1).mulVec (chart.b (w 2)) := by
      ext r
      rw [controllabilityMatrix_apply, controllabilityColumnMatrix_def, hfin5]
      change ((([4, 3] : List (Fin 5)).map
          fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin 5) (Fin 5) R)).prod.mulVec
          (chart.b (w 2))) r = _
      simp
    rw [hcol, ← Matrix.mulVec_mulVec, vec5OfFn_mulVec, vec5OfFn_mulVec, hw2, hw3, hw4]
  have hc3 : (vec5OfFn fun r ↦ controllabilityMatrix chart w r 3) =
      mulMatVec5 (mat5OfMatrix (chart.A (sym4ToFin q4)).1)
        (vec5OfFn (chart.b (sym4ToFin q3))) := by
    have hcol : (fun r ↦ controllabilityMatrix chart w r 3) =
        ((chart.A (w 4)).1).mulVec (chart.b (w 3)) := by
      ext r
      rw [controllabilityMatrix_apply, controllabilityColumnMatrix_def, hfin5]
      change ((([4] : List (Fin 5)).map
          fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin 5) (Fin 5) R)).prod.mulVec
          (chart.b (w 3))) r = _
      simp
    rw [hcol, vec5OfFn_mulVec, hw3, hw4]
  have hc4 : (vec5OfFn fun r ↦ controllabilityMatrix chart w r 4) =
      vec5OfFn (chart.b (sym4ToFin q4)) := by
    have hcol : (fun r ↦ controllabilityMatrix chart w r 4) = chart.b (w 4) := by
      ext r
      rw [controllabilityMatrix_apply, controllabilityColumnMatrix_def, hfin5]
      change ((([] : List (Fin 5)).map
          fun idx ↦ ((chart.A (w idx)).1 : Matrix (Fin 5) (Fin 5) R)).prod.mulVec
          (chart.b (w 4))) r = _
      simp
    rw [hcol, hw4]
  rw [hc0, hc1, hc2, hc3, hc4]

private lemma isUniversal_of_evalRouteDet5_ne_zero {R : Type*} [CommRing R]
    (hunit : ∀ x : R, x ≠ 0 → IsUnit x)
    (chart : RouteChart fourSymbolAlphabet 5 R)
    (A : Sym4 → Mat5 R) (b : Sym4 → Vec5 R)
    (hA : ∀ s : Sym4, A s = mat5OfMatrix (chart.A (sym4ToFin s)).1)
    (hb : ∀ s : Sym4, b s = vec5OfFn (chart.b (sym4ToFin s)))
    (h0 : ∀ steps : (Step3 × Step3) × (Step3 × Step3), evalRouteDet5 A b .s0 steps ≠ 0)
    (h1 : ∀ steps : (Step3 × Step3) × (Step3 × Step3), evalRouteDet5 A b .s1 steps ≠ 0)
    (h2 : ∀ steps : (Step3 × Step3) × (Step3 × Step3), evalRouteDet5 A b .s2 steps ≠ 0)
    (h3 : ∀ steps : (Step3 × Step3) × (Step3 × Step3), evalRouteDet5 A b .s3 steps ≠ 0) :
    chart.IsUniversal := by
  rw [RouteChart.isUniversal_iff]
  intro w hw
  obtain ⟨⟨t₀, step⟩, rfl⟩ := reducedWordOfSteps_surjective 4 w hw
  apply hunit
  rw [det_controllabilityMatrix_eq_evalRouteDet5, ← funext hA, ← funext hb]
  fin_cases t₀
  · exact h0 _
  · exact h1 _
  · exact h2 _
  · exact h3 _

end ReducedWordsAndFastDet

/-! ### 2. Universal Route Chart on $\mathbb{F}_3^5$ (`\S A.6.1`) -/

section ChartGF3

/-- Transition matrices $A_0, A_1, A_2, A_3 \in M_5(\mathbb{F}_3)$ of the $\mathbb{F}_3^5$ route
chart (`ZMod 3`). -/
def gf3A : Fin 4 → Matrix (Fin 5) (Fin 5) (ZMod 3)
  | 0 => Matrix.of ![![1, 2, 0, 2, 0],
                     ![1, 2, 1, 2, 0],
                     ![1, 2, 1, 1, 0],
                     ![2, 0, 0, 0, 0],
                     ![1, 2, 2, 0, 1]]
  | 1 => Matrix.of ![![0, 0, 0, 2, 0],
                     ![2, 2, 1, 2, 0],
                     ![2, 1, 0, 0, 0],
                     ![0, 1, 2, 0, 0],
                     ![1, 0, 1, 0, 1]]
  | 2 => Matrix.of ![![2, 1, 0, 0, 0],
                     ![0, 1, 1, 0, 0],
                     ![2, 2, 0, 1, 0],
                     ![2, 0, 1, 0, 0],
                     ![2, 2, 1, 1, 1]]
  | 3 => Matrix.of ![![1, 2, 0, 1, 0],
                     ![2, 2, 0, 1, 0],
                     ![1, 2, 0, 2, 0],
                     ![0, 1, 1, 2, 0],
                     ![2, 1, 2, 1, 1]]

/-- Control vectors $b_0, b_1, b_2, b_3 \in \mathbb{F}_3^5$ of the $\mathbb{F}_3^5$ route chart
(`ZMod 3`). -/
def gf3B : Fin 4 → (Fin 5 → ZMod 3)
  | 0 => ![2, 2, 2, 0, 0]
  | 1 => ![0, 1, 0, 0, 1]
  | 2 => ![2, 1, 2, 0, 2]
  | 3 => ![1, 0, 1, 0, 2]

/-- Matrix inverse identities $A_t A_{t^{-1}} = I_5$ over `ZMod 3`. -/
theorem gf3A_mul_inv (t : Fin 4) :
    gf3A t * gf3A (fourSymbolAlphabet.inv t) = 1 := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Matrix inverse identities $A_{t^{-1}} A_t = I_5$ over `ZMod 3`. -/
theorem gf3A_inv_mul (t : Fin 4) :
    gf3A (fourSymbolAlphabet.inv t) * gf3A t = 1 := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Vector inverse-symbol identities $b_{t^{-1}} = A_{t^{-1}} b_t$ over `ZMod 3`. -/
theorem gf3B_inv_eq (t : Fin 4) :
    gf3B (fourSymbolAlphabet.inv t) = (gf3A (fourSymbolAlphabet.inv t)).mulVec (gf3B t) := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i; fin_cases i <;> decide)

/-- Invertible transition matrices $A_t \in \mathrm{GL}_5(\mathbb{F}_3)$ of the $\mathbb{F}_3^5$
route chart. -/
def gf3GL (t : Fin 4) : Matrix.GeneralLinearGroup (Fin 5) (ZMod 3) where
  val := gf3A t
  inv := gf3A (fourSymbolAlphabet.inv t)
  val_inv := gf3A_mul_inv t
  inv_val := gf3A_inv_mul t

/-- Concrete route chart on `(ZMod 3)^5` over `fourSymbolAlphabet`. -/
def routeChartGF3 : RouteChart fourSymbolAlphabet 5 (ZMod 3) where
  A := gf3GL
  b := gf3B
  map_inv_A _ := by ext i j; rfl
  map_inv_b := gf3B_inv_eq

@[simp]
theorem routeChartGF3_A_coe (t : Fin 4) :
    ((routeChartGF3.A t).1 : Matrix (Fin 5) (Fin 5) (ZMod 3)) = gf3A t := by
  rfl

@[simp]
theorem routeChartGF3_b (t : Fin 4) :
    routeChartGF3.b t = gf3B t := by
  rfl

private inductive F3
  | z0 | z1 | z2
  deriving DecidableEq

private instance instFintypeF3 : Fintype F3 where
  elems := {.z0, .z1, .z2}
  complete x := by cases x <;> decide

private def f3Add : F3 → F3 → F3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def f3Neg : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, y => y
  | x, .z1 => x
  | .z2, .z2 => .z1

private instance instZeroF3 : Zero F3 := ⟨.z0⟩
private instance instOneF3 : One F3 := ⟨.z1⟩
private instance instAddF3 : Add F3 := ⟨f3Add⟩
private instance instNegF3 : Neg F3 := ⟨f3Neg⟩
private instance instSubF3 : Sub F3 := ⟨fun x y ↦ f3Add x (f3Neg y)⟩
private instance instMulF3 : Mul F3 := ⟨f3Mul⟩

private instance instCommRingF3 : CommRing F3 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg _ _ := rfl
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

private def f3ToZMod : F3 → ZMod 3
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2

private def f3RingHom : F3 →+* ZMod 3 where
  toFun := f3ToZMod
  map_one' := rfl
  map_mul' := by decide
  map_zero' := rfl
  map_add' := by decide

private noncomputable def f3RingEquiv : F3 ≃+* ZMod 3 :=
  RingEquiv.ofBijective f3RingHom (by
    change Function.Bijective f3ToZMod
    decide)

private def f3FastA : Sym4 → Mat5 F3
  | .s0 => ⟨⟨.z1, .z2, .z0, .z2, .z0⟩,
            ⟨.z1, .z2, .z1, .z2, .z0⟩,
            ⟨.z1, .z2, .z1, .z1, .z0⟩,
            ⟨.z2, .z0, .z0, .z0, .z0⟩,
            ⟨.z1, .z2, .z2, .z0, .z1⟩⟩
  | .s1 => ⟨⟨.z0, .z0, .z0, .z2, .z0⟩,
            ⟨.z2, .z2, .z1, .z2, .z0⟩,
            ⟨.z2, .z1, .z0, .z0, .z0⟩,
            ⟨.z0, .z1, .z2, .z0, .z0⟩,
            ⟨.z1, .z0, .z1, .z0, .z1⟩⟩
  | .s2 => ⟨⟨.z2, .z1, .z0, .z0, .z0⟩,
            ⟨.z0, .z1, .z1, .z0, .z0⟩,
            ⟨.z2, .z2, .z0, .z1, .z0⟩,
            ⟨.z2, .z0, .z1, .z0, .z0⟩,
            ⟨.z2, .z2, .z1, .z1, .z1⟩⟩
  | .s3 => ⟨⟨.z1, .z2, .z0, .z1, .z0⟩,
            ⟨.z2, .z2, .z0, .z1, .z0⟩,
            ⟨.z1, .z2, .z0, .z2, .z0⟩,
            ⟨.z0, .z1, .z1, .z2, .z0⟩,
            ⟨.z2, .z1, .z2, .z1, .z1⟩⟩

private def f3FastB : Sym4 → Vec5 F3
  | .s0 => ⟨.z2, .z2, .z2, .z0, .z0⟩
  | .s1 => ⟨.z0, .z1, .z0, .z0, .z1⟩
  | .s2 => ⟨.z2, .z1, .z2, .z0, .z2⟩
  | .s3 => ⟨.z1, .z0, .z1, .z0, .z2⟩

private def zmod3ToF3 : ZMod 3 → F3
  | ⟨0, _⟩ => .z0
  | ⟨1, _⟩ => .z1
  | _ => .z2

private lemma f3ToZMod_zmod3ToF3 (x : ZMod 3) : f3ToZMod (zmod3ToF3 x) = x := by
  fin_cases x <;> rfl

private def f3A (t : Fin 4) : Matrix (Fin 5) (Fin 5) F3 :=
  (gf3A t).map zmod3ToF3

private def f3B (t : Fin 4) (i : Fin 5) : F3 :=
  zmod3ToF3 (gf3B t i)

private lemma f3A_mul_inv (t : Fin 4) :
    f3A t * f3A (fourSymbolAlphabet.inv t) = 1 := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

private lemma f3A_inv_mul (t : Fin 4) :
    f3A (fourSymbolAlphabet.inv t) * f3A t = 1 := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

private lemma f3B_inv_eq (t : Fin 4) :
    f3B (fourSymbolAlphabet.inv t) = (f3A (fourSymbolAlphabet.inv t)).mulVec (f3B t) := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i; fin_cases i <;> decide)

private def routeChartF3 : RouteChart fourSymbolAlphabet 5 F3 where
  A t := {
    val := f3A t
    inv := f3A (fourSymbolAlphabet.inv t)
    val_inv := f3A_mul_inv t
    inv_val := f3A_inv_mul t
  }
  b := f3B
  map_inv_A _ := by ext i j; rfl
  map_inv_b := f3B_inv_eq

private lemma f3FastA_eq (s : Sym4) :
    f3FastA s = mat5OfMatrix (routeChartF3.A (sym4ToFin s)).1 := by
  cases s <;> rfl

private lemma f3FastB_eq (s : Sym4) :
    f3FastB s = vec5OfFn (routeChartF3.b (sym4ToFin s)) := by
  cases s <;> rfl

private lemma isUnit_f3_of_ne_zero (x : F3) (hx : x ≠ 0) : IsUnit x := by
  cases x
  · exact absurd rfl hx
  · exact ⟨⟨.z1, .z1, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨.z2, .z2, rfl, rfl⟩, rfl⟩

private lemma routeChartF3_isUniversal : routeChartF3.IsUniversal :=
  isUniversal_of_evalRouteDet5_ne_zero isUnit_f3_of_ne_zero routeChartF3
    f3FastA f3FastB f3FastA_eq f3FastB_eq
    (by decide) (by decide) (by decide) (by decide)

/-- The route chart `routeChartGF3` on `(ZMod 3)^5` is universal: for all `324` reduced words `w`
of length `5` over `fourSymbolAlphabet`, the controllability matrix $M_w$ is nonsingular. -/
theorem routeChartGF3_isUniversal : routeChartGF3.IsUniversal := by
  have h := routeChartF3_isUniversal.mapRingEquiv f3RingEquiv
  have heq : routeChartF3.mapRingEquiv f3RingEquiv = routeChartGF3 := by
    ext t i j
    · rw [RouteChart.mapRingEquiv_A_coe, Matrix.map_apply, routeChartGF3_A_coe]
      exact f3ToZMod_zmod3ToF3 (gf3A t i j)
    · rw [RouteChart.mapRingEquiv_b, routeChartGF3_b]
      exact f3ToZMod_zmod3ToF3 (gf3B t i)
  rwa [heq] at h

end ChartGF3

/-! ### 3. Universal Route Chart on $\mathbb{F}_4^5$ (`\S A.6.2`) -/

section ChartGF4

/-- Integer lookup table (`0, 1, 2, 3 : Fin 4`) for the transition matrices $A_0, A_1, A_2, A_3$ of
the $\mathbb{F}_4^5$ route chart under the encoding `0 ↦ 0`, `1 ↦ 1`, `2 ↦ ω`, `3 ↦ ω + 1`. -/
def gf4RawA : Fin 4 → Matrix (Fin 5) (Fin 5) (Fin 4)
  | 0 => Matrix.of ![![2, 0, 1, 2, 0],
                     ![1, 2, 2, 0, 0],
                     ![3, 0, 0, 3, 0],
                     ![0, 0, 1, 3, 0],
                     ![2, 1, 2, 2, 2]]
  | 1 => Matrix.of ![![2, 0, 3, 2, 0],
                     ![0, 3, 1, 1, 0],
                     ![1, 0, 3, 0, 0],
                     ![2, 0, 1, 2, 0],
                     ![1, 2, 2, 3, 3]]
  | 2 => Matrix.of ![![3, 1, 3, 2, 0],
                     ![0, 1, 0, 0, 0],
                     ![1, 0, 2, 0, 0],
                     ![2, 1, 0, 0, 0],
                     ![3, 2, 2, 0, 2]]
  | 3 => Matrix.of ![![0, 3, 0, 3, 0],
                     ![0, 1, 0, 0, 0],
                     ![0, 2, 3, 2, 0],
                     ![3, 1, 1, 2, 0],
                     ![0, 2, 3, 3, 3]]

/-- Integer lookup table (`0, 1, 2, 3 : Fin 4`) for the control vectors $b_0, b_1, b_2, b_3$ of the
$\mathbb{F}_4^5$ route chart under the encoding `0 ↦ 0`, `1 ↦ 1`, `2 ↦ ω`, `3 ↦ ω + 1`. -/
def gf4RawB : Fin 4 → (Fin 5 → Fin 4)
  | 0 => ![2, 1, 2, 0, 2]
  | 1 => ![2, 1, 3, 1, 2]
  | 2 => ![2, 1, 0, 2, 2]
  | 3 => ![2, 1, 1, 3, 2]

/-- In any field `F` of cardinality `4` with a root `ω` of $X^2 + X + 1 = 0$, the canonical
enumeration `TauCeti.finFourEquiv hF hω` maps `0 ↦ 0`, `1 ↦ 1`, `2 ↦ ω`, and `3 ↦ ω + 1`. -/
theorem finFourEquiv_encoding {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.finFourEquiv hF hω 0 = 0 ∧
      TauCeti.finFourEquiv hF hω 1 = 1 ∧
      TauCeti.finFourEquiv hF hω 2 = ω ∧
      TauCeti.finFourEquiv hF hω 3 = ω + 1 := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  rw [TauCeti.finFourEquiv_apply]
  simp only [Fin.isValue, Matrix.cons_val]
  linear_combination hω - (ω + 1) * TauCeti.two_eq_zero_of_natCard_eq_four hF

private inductive F4
  | e0 | e1 | e2 | e3
  deriving DecidableEq

private instance instFintypeF4 : Fintype F4 where
  elems := {.e0, .e1, .e2, .e3}
  complete x := by cases x <;> decide

private def f4Add : F4 → F4 → F4
  | .e0, y => y
  | x, .e0 => x
  | .e1, .e1 => .e0
  | .e1, .e2 => .e3
  | .e1, .e3 => .e2
  | .e2, .e1 => .e3
  | .e2, .e2 => .e0
  | .e2, .e3 => .e1
  | .e3, .e1 => .e2
  | .e3, .e2 => .e1
  | .e3, .e3 => .e0

private def f4Mul : F4 → F4 → F4
  | .e0, _ => .e0
  | _, .e0 => .e0
  | .e1, y => y
  | x, .e1 => x
  | .e2, .e2 => .e3
  | .e2, .e3 => .e1
  | .e3, .e2 => .e1
  | .e3, .e3 => .e2

private instance instZeroF4 : Zero F4 := ⟨.e0⟩
private instance instOneF4 : One F4 := ⟨.e1⟩
private instance instAddF4 : Add F4 := ⟨f4Add⟩
private instance instNegF4 : Neg F4 := ⟨id⟩
private instance instSubF4 : Sub F4 := ⟨f4Add⟩
private instance instMulF4 : Mul F4 := ⟨f4Mul⟩

private instance instCommRingF4 : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg _ _ := rfl
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

private def f4ToFin : F4 → Fin 4
  | .e0 => 0
  | .e1 => 1
  | .e2 => 2
  | .e3 => 3

private def finToF4 : Fin 4 → F4
  | ⟨0, _⟩ => .e0
  | ⟨1, _⟩ => .e1
  | ⟨2, _⟩ => .e2
  | _ => .e3

private lemma f4ToFin_finToF4 (i : Fin 4) : f4ToFin (finToF4 i) = i := by
  fin_cases i <;> rfl

private lemma isUnit_f4_of_ne_zero (x : F4) (hx : x ≠ 0) : IsUnit x := by
  cases x
  · exact absurd rfl hx
  · exact ⟨⟨.e1, .e1, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨.e2, .e3, rfl, rfl⟩, rfl⟩
  · exact ⟨⟨.e3, .e2, rfl, rfl⟩, rfl⟩

private noncomputable def f4RingHom {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) : F4 →+* F where
  toFun x := TauCeti.finFourEquiv hF hω (f4ToFin x)
  map_one' := by simp [f4ToFin]
  map_zero' := by simp [f4ToFin]
  map_add' a b := by
    have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
    change TauCeti.finFourEquiv hF hω (f4ToFin (f4Add a b)) =
      TauCeti.finFourEquiv hF hω (f4ToFin a) + TauCeti.finFourEquiv hF hω (f4ToFin b)
    cases a <;> cases b <;>
      simp only [f4Add, f4ToFin, TauCeti.finFourEquiv_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first
      | linear_combination
      | linear_combination -1 * h2
      | linear_combination -ω * h2
      | linear_combination -(ω ^ 2) * h2
      | linear_combination hω - (ω + 1) * h2
      | linear_combination -hω + ω * h2
      | linear_combination -hω + h2
  map_mul' a b := by
    have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF
    have h3 : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    change TauCeti.finFourEquiv hF hω (f4ToFin (f4Mul a b)) =
      TauCeti.finFourEquiv hF hω (f4ToFin a) * TauCeti.finFourEquiv hF hω (f4ToFin b)
    cases a <;> cases b <;>
      simp only [f4Mul, f4ToFin, TauCeti.finFourEquiv_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first
      | linear_combination
      | linear_combination -h3
      | linear_combination -ω * h3

private noncomputable def f4RingEquiv {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    F4 ≃+* F :=
  RingEquiv.ofBijective (f4RingHom hF hω)
    ((Equiv.ofBijective f4ToFin ⟨by decide, fun i ↦ ⟨finToF4 i, f4ToFin_finToF4 i⟩⟩).trans
      (TauCeti.finFourEquiv hF hω)).bijective

private def f4A (t : Fin 4) : Matrix (Fin 5) (Fin 5) F4 :=
  (gf4RawA t).map finToF4

private def f4B (t : Fin 4) (i : Fin 5) : F4 :=
  finToF4 (gf4RawB t i)

private lemma f4A_mul_inv (t : Fin 4) :
    f4A t * f4A (fourSymbolAlphabet.inv t) = 1 := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

private lemma f4A_inv_mul (t : Fin 4) :
    f4A (fourSymbolAlphabet.inv t) * f4A t = 1 := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

private lemma f4B_inv_eq (t : Fin 4) :
    f4B (fourSymbolAlphabet.inv t) = (f4A (fourSymbolAlphabet.inv t)).mulVec (f4B t) := by
  rw [fourSymbolAlphabet_inv_eq]
  fin_cases t <;> (ext i; fin_cases i <;> decide)

private def routeChartF4 : RouteChart fourSymbolAlphabet 5 F4 where
  A t := {
    val := f4A t
    inv := f4A (fourSymbolAlphabet.inv t)
    val_inv := f4A_mul_inv t
    inv_val := f4A_inv_mul t
  }
  b := f4B
  map_inv_A _ := by ext i j; rfl
  map_inv_b := f4B_inv_eq

private def f4FastA : Sym4 → Mat5 F4
  | .s0 => ⟨⟨.e2, .e0, .e1, .e2, .e0⟩,
            ⟨.e1, .e2, .e2, .e0, .e0⟩,
            ⟨.e3, .e0, .e0, .e3, .e0⟩,
            ⟨.e0, .e0, .e1, .e3, .e0⟩,
            ⟨.e2, .e1, .e2, .e2, .e2⟩⟩
  | .s1 => ⟨⟨.e2, .e0, .e3, .e2, .e0⟩,
            ⟨.e0, .e3, .e1, .e1, .e0⟩,
            ⟨.e1, .e0, .e3, .e0, .e0⟩,
            ⟨.e2, .e0, .e1, .e2, .e0⟩,
            ⟨.e1, .e2, .e2, .e3, .e3⟩⟩
  | .s2 => ⟨⟨.e3, .e1, .e3, .e2, .e0⟩,
            ⟨.e0, .e1, .e0, .e0, .e0⟩,
            ⟨.e1, .e0, .e2, .e0, .e0⟩,
            ⟨.e2, .e1, .e0, .e0, .e0⟩,
            ⟨.e3, .e2, .e2, .e0, .e2⟩⟩
  | .s3 => ⟨⟨.e0, .e3, .e0, .e3, .e0⟩,
            ⟨.e0, .e1, .e0, .e0, .e0⟩,
            ⟨.e0, .e2, .e3, .e2, .e0⟩,
            ⟨.e3, .e1, .e1, .e2, .e0⟩,
            ⟨.e0, .e2, .e3, .e3, .e3⟩⟩

private def f4FastB : Sym4 → Vec5 F4
  | .s0 => ⟨.e2, .e1, .e2, .e0, .e2⟩
  | .s1 => ⟨.e2, .e1, .e3, .e1, .e2⟩
  | .s2 => ⟨.e2, .e1, .e0, .e2, .e2⟩
  | .s3 => ⟨.e2, .e1, .e1, .e3, .e2⟩

private lemma f4FastA_eq (s : Sym4) :
    f4FastA s = mat5OfMatrix (routeChartF4.A (sym4ToFin s)).1 := by
  cases s <;> rfl

private lemma f4FastB_eq (s : Sym4) :
    f4FastB s = vec5OfFn (routeChartF4.b (sym4ToFin s)) := by
  cases s <;> rfl

private lemma routeChartF4_isUniversal : routeChartF4.IsUniversal :=
  isUniversal_of_evalRouteDet5_ne_zero isUnit_f4_of_ne_zero routeChartF4
    f4FastA f4FastB f4FastA_eq f4FastB_eq
    (by decide) (by decide) (by decide) (by decide)

/-- Route chart on `Fin 5 → F` for any field `F` of cardinality `4` and root `ω : F` of
$X^2 + X + 1 = 0$, obtained by decoding the lookup tables `gf4RawA` and `gf4RawB` through
`TauCeti.finFourEquiv hF hω` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ ω`, `3 ↦ ω + 1`). -/
noncomputable def routeChartOfNatCardFour {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    RouteChart fourSymbolAlphabet 5 F :=
  routeChartF4.mapRingEquiv (f4RingEquiv hF hω)

@[simp]
theorem routeChartOfNatCardFour_A_apply {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (t : Fin 4) (i j : Fin 5) :
    ((routeChartOfNatCardFour hF hω).A t).1 i j =
      TauCeti.finFourEquiv hF hω (gf4RawA t i j) := by
  rw [routeChartOfNatCardFour, RouteChart.mapRingEquiv_A_coe, Matrix.map_apply]
  exact congrArg (TauCeti.finFourEquiv hF hω) (f4ToFin_finToF4 (gf4RawA t i j))

@[simp]
theorem routeChartOfNatCardFour_b_apply {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)
    (t : Fin 4) (i : Fin 5) :
    (routeChartOfNatCardFour hF hω).b t i =
      TauCeti.finFourEquiv hF hω (gf4RawB t i) := by
  rw [routeChartOfNatCardFour, RouteChart.mapRingEquiv_b]
  exact congrArg (TauCeti.finFourEquiv hF hω) (f4ToFin_finToF4 (gf4RawB t i))

/-- For every field `F` of cardinality `4` and root `ω : F` of $X^2 + X + 1 = 0$, the route chart
`routeChartOfNatCardFour hF hω` on `Fin 5 → F` is universal. -/
theorem routeChartOfNatCardFour_isUniversal {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    (routeChartOfNatCardFour hF hω).IsUniversal :=
  routeChartF4_isUniversal.mapRingEquiv (f4RingEquiv hF hω)

/-- Defining polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$ of $\mathbb{F}_4$. -/
noncomputable def gf4Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

/-- Explicit formula for `gf4Poly`. -/
theorem gf4Poly_def : gf4Poly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  rfl

private lemma natDegree_gf4Poly : gf4Poly.natDegree = 2 := by
  rw [gf4Poly]
  compute_degree!

private lemma monic_gf4Poly : gf4Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_gf4Poly, gf4Poly]
  simp [Polynomial.coeff_X, Polynomial.coeff_one]

/-- Irreducibility of $X^2 + X + 1$ over `ZMod 2`. -/
theorem irreducible_gf4Poly : Irreducible gf4Poly := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_gf4Poly] at hdeg
    omega
  · by_contra! hnot
    obtain ⟨hua, hub⟩ := hnot
    have hpoly_ne : gf4Poly ≠ 0 := monic_gf4Poly.ne_zero
    have ha0 : a ≠ 0 := fun h ↦ hpoly_ne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hpoly_ne (by rw [hab, h, mul_zero])
    have hda_pos : 0 < a.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit ha0 hua)
    have hdb_pos : 0 < b.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hb0 hub)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_gf4Poly]
    have hda1 : a.natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
      ((Polynomial.degree_eq_iff_natDegree_eq ha0).mpr hda1)
    have hroot : gf4Poly.eval r = 0 := by
      rw [hab, Polynomial.eval_mul, hr, zero_mul]
    rw [gf4Poly, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hroot
    fin_cases r <;> revert hroot <;> decide

/-- `Fact` instance witnessing irreducibility of $X^2 + X + 1 \in \mathbb{F}_2[X]$, equipping the
quotient $\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$ (`AdjoinRoot gf4Poly`) with its canonical
field structure. -/
instance instFactIrreducibleGF4Poly : Fact (Irreducible gf4Poly) :=
  ⟨irreducible_gf4Poly⟩

/-- Finiteness of the polynomial quotient $\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$. -/
instance instFiniteAdjoinRootGF4Poly : Finite (AdjoinRoot gf4Poly) := by
  let _ := (AdjoinRoot.powerBasis monic_gf4Poly.ne_zero).finite
  exact Module.finite_of_finite (ZMod 2)

/-- The polynomial quotient $\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1)$ (`AdjoinRoot gf4Poly`)
has cardinality `4`. -/
theorem natCard_adjoinRoot_gf4Poly : Nat.card (AdjoinRoot gf4Poly) = 4 := by
  let pb := AdjoinRoot.powerBasis monic_gf4Poly.ne_zero
  have hfin : Module.finrank (ZMod 2) (AdjoinRoot gf4Poly) = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_gf4Poly]
  let _ : Fintype (AdjoinRoot gf4Poly) := Fintype.ofFinite (AdjoinRoot gf4Poly)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfin]
  norm_num

/-- The canonical generator $\alpha = \mathrm{AdjoinRoot.root}\ (X^2 + X + 1)$ satisfies
$\alpha^2 + \alpha + 1 = 0$. -/
theorem adjoinRoot_gf4Poly_root_sq :
    (AdjoinRoot.root gf4Poly) ^ 2 + AdjoinRoot.root gf4Poly + 1 = 0 := by
  have h : Polynomial.aeval (AdjoinRoot.root gf4Poly)
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) = 0 :=
    (AdjoinRoot.aeval_eq gf4Poly).trans AdjoinRoot.mk_self
  simpa only [map_add, map_pow, Polynomial.aeval_X, map_one] using h

/-- Universal route chart on $(\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1))^5$
(`AdjoinRoot gf4Poly`), matching the polynomial-quotient presentation literally. -/
noncomputable def routeChartAdjoinRootGF4 :
    RouteChart fourSymbolAlphabet 5 (AdjoinRoot gf4Poly) :=
  routeChartOfNatCardFour natCard_adjoinRoot_gf4Poly adjoinRoot_gf4Poly_root_sq

/-- Unfolded characterization of `routeChartAdjoinRootGF4`. -/
theorem routeChartAdjoinRootGF4_def :
    routeChartAdjoinRootGF4 =
      routeChartOfNatCardFour natCard_adjoinRoot_gf4Poly adjoinRoot_gf4Poly_root_sq := by
  rfl

@[simp]
theorem routeChartAdjoinRootGF4_A_apply (t : Fin 4) (i j : Fin 5) :
    ((routeChartAdjoinRootGF4.A t).1 : Matrix (Fin 5) (Fin 5) (AdjoinRoot gf4Poly)) i j =
      TauCeti.finFourEquiv natCard_adjoinRoot_gf4Poly adjoinRoot_gf4Poly_root_sq
        (gf4RawA t i j) := by
  simp [routeChartAdjoinRootGF4_def]

@[simp]
theorem routeChartAdjoinRootGF4_b_apply (t : Fin 4) (i : Fin 5) :
    routeChartAdjoinRootGF4.b t i =
      TauCeti.finFourEquiv natCard_adjoinRoot_gf4Poly adjoinRoot_gf4Poly_root_sq
        (gf4RawB t i) := by
  simp [routeChartAdjoinRootGF4_def]

/-- Universality of `routeChartAdjoinRootGF4` on
$(\mathbb{F}_2[\alpha]/(\alpha^2 + \alpha + 1))^5$. -/
theorem routeChartAdjoinRootGF4_isUniversal : routeChartAdjoinRootGF4.IsUniversal :=
  routeChartOfNatCardFour_isUniversal natCard_adjoinRoot_gf4Poly adjoinRoot_gf4Poly_root_sq

/-- `GaloisField 2 2` has cardinality `4`. -/
theorem natCard_galoisField_two_two : Nat.card (GaloisField 2 2) = 4 := by
  rw [GaloisField.card 2 2 (by norm_num)]
  norm_num

/-- Chosen root $\omega \in \mathrm{GF}(4)$ (`GaloisField 2 2`) satisfying
$\omega^2 + \omega + 1 = 0$. -/
noncomputable def gf4Generator : GaloisField 2 2 :=
  Classical.choose
    (TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four natCard_galoisField_two_two)

/-- Defining relation $\omega^2 + \omega + 1 = 0$ for `gf4Generator` in `GaloisField 2 2`. -/
theorem gf4Generator_sq_add_self_add_one :
    gf4Generator ^ 2 + gf4Generator + 1 = 0 :=
  Classical.choose_spec
    (TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four natCard_galoisField_two_two)

/-- Universal route chart on `(GaloisField 2 2)^5` over `fourSymbolAlphabet`. -/
noncomputable def routeChartGF4 : RouteChart fourSymbolAlphabet 5 (GaloisField 2 2) :=
  routeChartOfNatCardFour natCard_galoisField_two_two gf4Generator_sq_add_self_add_one

/-- Unfolded characterization of `routeChartGF4`. -/
theorem routeChartGF4_def :
    routeChartGF4 =
      routeChartOfNatCardFour natCard_galoisField_two_two gf4Generator_sq_add_self_add_one := by
  rfl

@[simp]
theorem routeChartGF4_A_apply (t : Fin 4) (i j : Fin 5) :
    ((routeChartGF4.A t).1 : Matrix (Fin 5) (Fin 5) (GaloisField 2 2)) i j =
      TauCeti.finFourEquiv natCard_galoisField_two_two gf4Generator_sq_add_self_add_one
        (gf4RawA t i j) := by
  simp [routeChartGF4_def]

@[simp]
theorem routeChartGF4_b_apply (t : Fin 4) (i : Fin 5) :
    routeChartGF4.b t i =
      TauCeti.finFourEquiv natCard_galoisField_two_two gf4Generator_sq_add_self_add_one
        (gf4RawB t i) := by
  simp [routeChartGF4_def]

/-- The route chart `routeChartGF4` on `(GaloisField 2 2)^5` is universal: for all `324` reduced
words `w` of length `5` over `fourSymbolAlphabet`, the controllability matrix $M_w$ is
nonsingular. -/
theorem routeChartGF4_isUniversal : routeChartGF4.IsUniversal :=
  routeChartOfNatCardFour_isUniversal natCard_galoisField_two_two gf4Generator_sq_add_self_add_one

end ChartGF4

end Papers.arxiv_2606_15860
