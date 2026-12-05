module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallika Roy, "Endo-Twisted Conjugacy and
   Outer Fixed Points in Solvable Baumslag--Solitar Groups", arXiv:2602.11031,
   https://arxiv.org/abs/2602.11031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import Papers.arxiv_2602_11031.NormalForm

/-!
# Constructive Word Normal Form, Word Problem, and Endomorphism Pairs for $\mathrm{BS}(1, n)$

This module formalizes the constructive word-reduction algorithm on `FreeGroup (Fin 2)` for the
solvable Baumslag--Solitar groups `BaumslagSolitar 1 n` (`n : ℤ`), proves that the word problem
for `BaumslagSolitar 1 n` is solvable (in fact primitive recursive) for every `n : ℤ`, and
establishes the computable validity predicate `IsBSEndoPair` for endomorphisms presented by words
representing generator images, as required for the endo-twisted conjugacy decision problem in
Section 3 of `arXiv:2602.11031` (`main.tex`).

## Main declarations

- `Papers.arxiv_2602_11031.stepBS1Word`, `Papers.arxiv_2602_11031.stepBS1Word_def`,
  `Papers.arxiv_2602_11031.stepBS1Word_zero`, `Papers.arxiv_2602_11031.stepBS1Word_one`,
  `Papers.arxiv_2602_11031.stepBS1Word_exponent_nonneg`: one-letter normal-form transition step
  on `(k, p, c) : ℤ × ℕ × ℤ` and nonnegativity guard on the shifted exponent.
- `Papers.arxiv_2602_11031.evalBS1List`, `Papers.arxiv_2602_11031.evalBS1List_def`,
  `Papers.arxiv_2602_11031.evalBS1List_nil`, `Papers.arxiv_2602_11031.evalBS1List_concat`,
  `Papers.arxiv_2602_11031.evalBS1Word`, `Papers.arxiv_2602_11031.evalBS1Word_def`,
  `Papers.arxiv_2602_11031.evalBS1Word_one`, `Papers.arxiv_2602_11031.evalBS1Word_of_zero`,
  `Papers.arxiv_2602_11031.evalBS1Word_of_one`,
  `Papers.arxiv_2602_11031.evalBS1Word_inv_of_zero`,
  `Papers.arxiv_2602_11031.evalBS1Word_inv_of_one`, `Papers.arxiv_2602_11031.evalBS1Word_mk`:
  primitive-recursive word normal-form evaluator on `List (Fin 2 × Bool)` and `FreeGroup (Fin 2)`.
- `Papers.arxiv_2602_11031.primrec₂_stepBS1Word`, `Papers.arxiv_2602_11031.primrec_stepBS1Word`,
  `Papers.arxiv_2602_11031.primrec₂_evalBS1List`, `Papers.arxiv_2602_11031.primrec_evalBS1List`,
  `Papers.arxiv_2602_11031.primrec₂_evalBS1Word`, `Papers.arxiv_2602_11031.primrec_evalBS1Word`,
  `Papers.arxiv_2602_11031.computable₂_evalBS1Word`,
  `Papers.arxiv_2602_11031.computable_evalBS1Word`: primitive recursiveness and computability
  certificates.
- `Papers.arxiv_2602_11031.mk_eq_evalBS1Word`,
  `Papers.arxiv_2602_11031.exponentHom_mk_eq_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_bsNormalForm_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_mk_iff_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_one_iff_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_zero_eq_t_zpow`,
  `Papers.arxiv_2602_11031.mk_eq_mk_zero_iff_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_one_zero_iff_evalBS1Word`: soundness for all `n : ℤ`, bridge to
  `bsNormalForm`, and exact word equality/triviality criteria.
- `Papers.arxiv_2602_11031.primrecPred_mk_eq_one`,
  `Papers.arxiv_2602_11031.primrecPred_mk_eq_mk`,
  `Papers.arxiv_2602_11031.hasSolvableWordProblem_baumslagSolitar_one`: primitive recursiveness
  and solvability of the word problem for `BaumslagSolitar 1 n` (`∀ n : ℤ`).
- `Papers.arxiv_2602_11031.IsBSEndoPair`, `Papers.arxiv_2602_11031.isBSEndoPair_def`,
  `Papers.arxiv_2602_11031.isBSEndoPair_iff`,
  `Papers.arxiv_2602_11031.isBSEndoPair_iff_mk_eq_one`,
  `Papers.arxiv_2602_11031.bsEndoOfWords`, `Papers.arxiv_2602_11031.bsEndoOfWords_def`,
  `Papers.arxiv_2602_11031.bsEndoOfWords_a`, `Papers.arxiv_2602_11031.bsEndoOfWords_t`,
  `Papers.arxiv_2602_11031.bsEndoOfWords_unique`,
  `Papers.arxiv_2602_11031.bsEndoOfWords_surjective`,
  `Papers.arxiv_2602_11031.computablePred_isBSEndoPair`: computable validity predicate and
  realization for endomorphisms of `BaumslagSolitar 1 n` specified by free-group words `(wa, wt)`.

## Source correspondence

All labels below refer to `main.tex`:
- Section 2.1 (*Normal Form*), `\eqref{eq: jump right}`, `\eqref{eq: jump left}`:
  `Papers.arxiv_2602_11031.stepBS1Word`, `Papers.arxiv_2602_11031.evalBS1List`,
  `Papers.arxiv_2602_11031.evalBS1Word`, `Papers.arxiv_2602_11031.mk_eq_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_bsNormalForm_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_mk_iff_evalBS1Word`,
  `Papers.arxiv_2602_11031.mk_eq_mk_zero_iff_evalBS1Word`.
- Section 1 & Section 3 (`\label{sec: TCP}`, algorithmic input for `E-TCP(BS(1, n))`):
  `Papers.arxiv_2602_11031.hasSolvableWordProblem_baumslagSolitar_one`,
  `Papers.arxiv_2602_11031.IsBSEndoPair`, `Papers.arxiv_2602_11031.bsEndoOfWords`,
  `Papers.arxiv_2602_11031.bsEndoOfWords_surjective`,
  `Papers.arxiv_2602_11031.computablePred_isBSEndoPair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11031

open BaumslagSolitar

/-! ### Constructive Word Normal-Form Evaluator -/

section Evaluator

/-- Single-letter transition step for reducing a signed word in `FreeGroup (Fin 2)` to
normal-form triple `(k, p, c) : ℤ × ℕ × ℤ` representing `t ^ (-p) * a ^ k * t ^ (p + c)` in
`BaumslagSolitar 1 n`. -/
def stepBS1Word (n : ℤ) (acc : ℤ × ℕ × ℤ) (l : Fin 2 × Bool) : ℤ × ℕ × ℤ :=
  let (k, p, c) := acc
  if l.1 = 0 then
    let sign : ℤ := if l.2 then 1 else -1
    let m : ℕ := Int.toNat (-((p : ℤ) + c))
    (k * n ^ m + sign * n ^ Int.toNat ((p : ℤ) + (m : ℤ) + c), p + m, c)
  else
    (k, p, c + if l.2 then 1 else -1)

/-- Definitional unfolding of `Papers.arxiv_2602_11031.stepBS1Word`. -/
theorem stepBS1Word_def (n : ℤ) (acc : ℤ × ℕ × ℤ) (l : Fin 2 × Bool) :
    stepBS1Word n acc l =
      let (k, p, c) := acc
      if l.1 = 0 then
        let sign : ℤ := if l.2 then 1 else -1
        let m : ℕ := Int.toNat (-((p : ℤ) + c))
        (k * n ^ m + sign * n ^ Int.toNat ((p : ℤ) + (m : ℤ) + c), p + m, c)
      else
        (k, p, c + if l.2 then 1 else -1) := rfl

/-- Transition step on an `a`-letter `(0, b)`. -/
@[simp, grind =] theorem stepBS1Word_zero (n k : ℤ) (p : ℕ) (c : ℤ) (b : Bool) :
    stepBS1Word n (k, p, c) (0, b) =
      let sign : ℤ := if b then 1 else -1
      let m : ℕ := Int.toNat (-((p : ℤ) + c))
      (k * n ^ m + sign * n ^ Int.toNat ((p : ℤ) + (m : ℤ) + c), p + m, c) := rfl

/-- Transition step on a `t`-letter `(1, b)`. -/
@[simp, grind =] theorem stepBS1Word_one (n k : ℤ) (p : ℕ) (c : ℤ) (b : Bool) :
    stepBS1Word n (k, p, c) (1, b) = (k, p, c + if b then 1 else -1) := rfl

/-- Nonnegativity guard for the second `Int.toNat` in `stepBS1Word`: setting
`m = Int.toNat (-((p : ℤ) + c))` always yields `0 ≤ (p : ℤ) + (m : ℤ) + c`. -/
theorem stepBS1Word_exponent_nonneg (p : ℕ) (c : ℤ) :
    0 ≤ (p : ℤ) + (Int.toNat (-((p : ℤ) + c)) : ℤ) + c := by
  rcases le_or_gt 0 (-((p : ℤ) + c)) with hle | hgt
  · rw [Int.toNat_of_nonneg hle]
    omega
  · rw [Int.toNat_of_nonpos hgt.le]
    omega

/-- Fold a signed word `L : List (Fin 2 × Bool)` via `stepBS1Word n` starting from `(0, 0, 0)`. -/
def evalBS1List (n : ℤ) (L : List (Fin 2 × Bool)) : ℤ × ℕ × ℤ :=
  L.foldl (stepBS1Word n) (0, 0, 0)

/-- Definitional unfolding of `Papers.arxiv_2602_11031.evalBS1List`. -/
theorem evalBS1List_def (n : ℤ) (L : List (Fin 2 × Bool)) :
    evalBS1List n L = L.foldl (stepBS1Word n) (0, 0, 0) := rfl

/-- Evaluating the empty signed list yields `(0, 0, 0)`. -/
@[simp, grind =] theorem evalBS1List_nil (n : ℤ) : evalBS1List n [] = (0, 0, 0) := rfl

/-- Appending one signed letter to `L` applies `stepBS1Word n` to `evalBS1List n L`. -/
theorem evalBS1List_concat (n : ℤ) (L : List (Fin 2 × Bool)) (l : Fin 2 × Bool) :
    evalBS1List n (L ++ [l]) = stepBS1Word n (evalBS1List n L) l := by
  simp [evalBS1List_def]

/-- Constructive normal-form evaluator `FreeGroup (Fin 2) → ℤ × ℕ × ℤ` returning `(k, p, c)` such
that `PresentedGroup.mk {baumslagSolitarRelator 1 n} w = t ^ (-p) * a ^ k * t ^ (p + c)` in
`BaumslagSolitar 1 n`. -/
def evalBS1Word (n : ℤ) (w : FreeGroup (Fin 2)) : ℤ × ℕ × ℤ :=
  evalBS1List n w.primToWord

/-- Definitional unfolding of `Papers.arxiv_2602_11031.evalBS1Word`. -/
theorem evalBS1Word_def (n : ℤ) (w : FreeGroup (Fin 2)) :
    evalBS1Word n w = evalBS1List n w.primToWord := rfl

/-- Evaluating the identity `1 : FreeGroup (Fin 2)` yields `(0, 0, 0)`. -/
@[simp, grind =] theorem evalBS1Word_one (n : ℤ) : evalBS1Word n 1 = (0, 0, 0) := by
  rw [evalBS1Word_def, FreeGroup.primToWord_one, evalBS1List_nil]

/-- Evaluating the generator `FreeGroup.of 0` yields `(1, 0, 0)`. -/
@[simp, grind =] theorem evalBS1Word_of_zero (n : ℤ) :
    evalBS1Word n (FreeGroup.of 0) = (1, 0, 0) := by
  rw [evalBS1Word_def, FreeGroup.primToWord_of, evalBS1List_def]
  simp

/-- Evaluating the generator `FreeGroup.of 1` yields `(0, 0, 1)`. -/
@[simp, grind =] theorem evalBS1Word_of_one (n : ℤ) :
    evalBS1Word n (FreeGroup.of 1) = (0, 0, 1) := by
  rw [evalBS1Word_def, FreeGroup.primToWord_of, evalBS1List_def]
  simp

/-- Evaluating `(FreeGroup.of 0)⁻¹` yields `(-1, 0, 0)`. -/
@[simp, grind =] theorem evalBS1Word_inv_of_zero (n : ℤ) :
    evalBS1Word n (FreeGroup.of 0)⁻¹ = (-1, 0, 0) := by
  rw [evalBS1Word_def, FreeGroup.primToWord_inv, FreeGroup.primToWord_of, evalBS1List_def]
  simp [FreeGroup.invRev]

/-- Evaluating `(FreeGroup.of 1)⁻¹` yields `(0, 0, -1)`. -/
@[simp, grind =] theorem evalBS1Word_inv_of_one (n : ℤ) :
    evalBS1Word n (FreeGroup.of 1)⁻¹ = (0, 0, -1) := by
  rw [evalBS1Word_def, FreeGroup.primToWord_inv, FreeGroup.primToWord_of, evalBS1List_def]
  simp [FreeGroup.invRev]

/-- Evaluating `FreeGroup.mk L` agrees with `evalBS1List n (FreeGroup.primReduce L)`. -/
theorem evalBS1Word_mk (n : ℤ) (L : List (Fin 2 × Bool)) :
    evalBS1Word n (FreeGroup.mk L) = evalBS1List n (FreeGroup.primReduce L) := by
  rw [evalBS1Word_def, FreeGroup.primToWord_mk]

end Evaluator

/-! ### Primitive Recursiveness and Computability of `evalBS1Word` -/

section Computability

private lemma primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.sumCasesOn Computability.primrec_intEquivNatSumNat Primrec.snd.to₂
    (Primrec.const 0).to₂).of_eq fun z ↦ by cases z <;> rfl

private lemma primrec₂_int_npow : Primrec₂ ((· ^ ·) : ℤ → ℕ → ℤ) :=
  Primrec₂.of_eq
    (Primrec.nat_rec (Primrec.const (1 : ℤ))
      (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂)
    fun z m ↦ by
      dsimp only
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ, ← ih]

private lemma primrec_intCast_nat : Primrec (Nat.cast : ℕ → ℤ) :=
  Computability.primrec_int_ofNat.of_eq fun _ ↦ rfl

/-- The uncurried transition function `(n, acc, l) ↦ stepBS1Word n acc l` is primitive
recursive. -/
theorem primrec_stepBS1Word :
    Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ stepBS1Word q.1 q.2.1 q.2.2 := by
  let hn : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.1 := Primrec.fst
  let hk : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let hp : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.2.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  let hc : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.2.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  let hl1 : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  let hl2 : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsign : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦
      if q.2.2.2 then (1 : ℤ) else -1 :=
    (Primrec.cond hl2 (Primrec.const (1 : ℤ)) (Primrec.const (-1 : ℤ))).of_eq fun q ↦ by
      cases q.2.2.2 <;> rfl
  have hpInt : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ (q.2.1.2.1 : ℤ) :=
    primrec_intCast_nat.comp hp
  have hpc : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦
      (q.2.1.2.1 : ℤ) + q.2.1.2.2 :=
    Computability.primrec_int_add.comp hpInt hc
  have hm : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦
      Int.toNat (-((q.2.1.2.1 : ℤ) + q.2.1.2.2)) :=
    primrec_int_toNat.comp (Computability.primrec_int_neg.comp hpc)
  have hq : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦
      Int.toNat ((q.2.1.2.1 : ℤ) + ((Int.toNat (-((q.2.1.2.1 : ℤ) + q.2.1.2.2)) : ℕ) : ℤ) +
        q.2.1.2.2) :=
    primrec_int_toNat.comp
      (Computability.primrec_int_add.comp
        (Computability.primrec_int_add.comp hpInt (primrec_intCast_nat.comp hm)) hc)
  have hbr0 : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦
      (q.2.1.1 * q.1 ^ Int.toNat (-((q.2.1.2.1 : ℤ) + q.2.1.2.2)) +
        (if q.2.2.2 then (1 : ℤ) else -1) *
          q.1 ^ Int.toNat ((q.2.1.2.1 : ℤ) +
            ((Int.toNat (-((q.2.1.2.1 : ℤ) + q.2.1.2.2)) : ℕ) : ℤ) + q.2.1.2.2),
        q.2.1.2.1 + Int.toNat (-((q.2.1.2.1 : ℤ) + q.2.1.2.2)), q.2.1.2.2) :=
    (Computability.primrec_int_add.comp (Computability.primrec_int_mul.comp hk
      (primrec₂_int_npow.comp hn hm))
      (Computability.primrec_int_mul.comp hsign (primrec₂_int_npow.comp hn hq))).pair
      ((Primrec.nat_add.comp hp hm).pair hc)
  have hbr1 : Primrec fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦
      (q.2.1.1, q.2.1.2.1, q.2.1.2.2 + if q.2.2.2 then (1 : ℤ) else -1) :=
    hk.pair (hp.pair (Computability.primrec_int_add.comp hc hsign))
  have hcond : PrimrecPred fun q : ℤ × (ℤ × ℕ × ℤ) × (Fin 2 × Bool) ↦ q.2.2.1 = 0 :=
    Primrec.eq.comp hl1 (Primrec.const (0 : Fin 2))
  exact (Primrec.ite hcond hbr0 hbr1).of_eq fun q ↦ by
    rcases q with ⟨n, ⟨k, p, c⟩, l⟩
    rw [stepBS1Word_def]

/-- For each `n : ℤ`, `stepBS1Word n` is binary primitive recursive. -/
theorem primrec₂_stepBS1Word (n : ℤ) : Primrec₂ (stepBS1Word n) :=
  Primrec₂.mk (primrec_stepBS1Word.comp ((Primrec.const n).pair Primrec.id))

/-- `evalBS1List : ℤ → List (Fin 2 × Bool) → ℤ × ℕ × ℤ` is binary primitive recursive. -/
theorem primrec₂_evalBS1List : Primrec₂ evalBS1List := by
  refine Primrec₂.mk <| (Primrec.list_foldl Primrec.snd (Primrec.const (0, 0, 0))
    (primrec_stepBS1Word.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq
    fun p ↦ ?_
  rw [evalBS1List_def]

/-- For each `n : ℤ`, `evalBS1List n` is primitive recursive. -/
theorem primrec_evalBS1List (n : ℤ) : Primrec (evalBS1List n) :=
  primrec₂_evalBS1List.comp (Primrec.const n) Primrec.id

/-- `evalBS1Word : ℤ → FreeGroup (Fin 2) → ℤ × ℕ × ℤ` is binary primitive recursive. -/
theorem primrec₂_evalBS1Word : Primrec₂ evalBS1Word :=
  Primrec₂.mk <| (primrec₂_evalBS1List.comp Primrec.fst
    (FreeGroup.primrec_primToWord.comp Primrec.snd)).of_eq fun p ↦ (evalBS1Word_def p.1 p.2).symm

/-- For each `n : ℤ`, `evalBS1Word n` is primitive recursive. -/
theorem primrec_evalBS1Word (n : ℤ) : Primrec (evalBS1Word n) :=
  primrec₂_evalBS1Word.comp (Primrec.const n) Primrec.id

/-- `evalBS1Word` is binary computable. -/
theorem computable₂_evalBS1Word : Computable₂ evalBS1Word :=
  primrec₂_evalBS1Word.to_comp

/-- For each `n : ℤ`, `evalBS1Word n` is computable. -/
theorem computable_evalBS1Word (n : ℤ) : Computable (evalBS1Word n) :=
  (primrec_evalBS1Word n).to_comp

end Computability

/-! ### Soundness, Normal-Form Bridge, and Solvability of the Word Problem -/

section SoundnessAndWordProblem

private def bsWordOfState (n : ℤ) (acc : ℤ × ℕ × ℤ) : BaumslagSolitar 1 n :=
  (t 1 n) ^ (-(acc.2.1 : ℤ)) * (a 1 n) ^ acc.1 * (t 1 n) ^ ((acc.2.1 : ℤ) + acc.2.2)

private lemma bsWordOfState_zero (n : ℤ) : bsWordOfState n (0, 0, 0) = 1 := by
  simp [bsWordOfState]

private lemma mk_freeGroup_singleton (n : ℤ) (l : Fin 2 × Bool) :
    PresentedGroup.mk {baumslagSolitarRelator 1 n} (FreeGroup.mk [l]) =
      (if l.1 = 0 then a 1 n else t 1 n) ^ (if l.2 then (1 : ℤ) else -1) := by
  rcases l with ⟨i, b⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases b
    · have ha : (a 1 n)⁻¹ =
          PresentedGroup.mk {baumslagSolitarRelator 1 n} (FreeGroup.mk [(0, false)]) := by
        rw [a_def, PresentedGroup.of, FreeGroup.of, ← map_inv, FreeGroup.inv_mk]
        rfl
      simpa using ha.symm
    · simp [a_def, PresentedGroup.of, FreeGroup.of]
  · cases b
    · have ht : (t 1 n)⁻¹ =
          PresentedGroup.mk {baumslagSolitarRelator 1 n} (FreeGroup.mk [(1, false)]) := by
        rw [t_def, PresentedGroup.of, FreeGroup.of, ← map_inv, FreeGroup.inv_mk]
        rfl
      simpa using ht.symm
    · simp [t_def, PresentedGroup.of, FreeGroup.of]

private lemma bsWordOfState_step (n : ℤ) (acc : ℤ × ℕ × ℤ) (l : Fin 2 × Bool) :
    bsWordOfState n (stepBS1Word n acc l) =
      bsWordOfState n acc * PresentedGroup.mk {baumslagSolitarRelator 1 n} (FreeGroup.mk [l]) := by
  rcases acc with ⟨k, p, c⟩
  rcases l with ⟨i, b⟩
  rw [mk_freeGroup_singleton]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [↓reduceIte, stepBS1Word_zero]
    let sign : ℤ := if b then 1 else -1
    let m : ℕ := Int.toNat (-((p : ℤ) + c))
    let q : ℕ := Int.toNat ((p : ℤ) + (m : ℤ) + c)
    have hq_eq : (q : ℤ) = (p : ℤ) + (m : ℤ) + c :=
      Int.toNat_of_nonneg (stepBS1Word_exponent_nonneg p c)
    have hleft : (a 1 n) ^ k =
        (t 1 n) ^ (-(m : ℤ)) * (a 1 n) ^ (k * n ^ m) * (t 1 n) ^ (m : ℤ) := by
      have h := jump_left n m k
      rw [← h, mul_assoc, zpow_neg, inv_mul_cancel, mul_one]
    have hright : (t 1 n) ^ (q : ℤ) * (a 1 n) ^ sign =
        (a 1 n) ^ (sign * n ^ q) * (t 1 n) ^ (q : ℤ) :=
      jump_right n q sign
    have ht1 : (t 1 n) ^ (-(p : ℤ)) * (t 1 n) ^ (-(m : ℤ)) = (t 1 n) ^ (-((p + m : ℕ) : ℤ)) := by
      rw [← zpow_add]; congr 1; push_cast; ring
    have ht2 : (t 1 n) ^ (m : ℤ) * (t 1 n) ^ ((p : ℤ) + c) = (t 1 n) ^ (q : ℤ) := by
      rw [← zpow_add, hq_eq]; congr 1; ring
    have ha_sum : (a 1 n) ^ (k * n ^ m) * (a 1 n) ^ (sign * n ^ q) =
        (a 1 n) ^ (k * n ^ m + sign * n ^ q) := (zpow_add _ _ _).symm
    have ht_fin : (t 1 n) ^ (q : ℤ) = (t 1 n) ^ (((p + m : ℕ) : ℤ) + c) := by
      rw [hq_eq, Nat.cast_add]
    change bsWordOfState n (k * n ^ m + sign * n ^ q, p + m, c) =
      bsWordOfState n (k, p, c) * (a 1 n) ^ sign
    symm
    calc bsWordOfState n (k, p, c) * (a 1 n) ^ sign
        = (t 1 n) ^ (-(p : ℤ)) * ((t 1 n) ^ (-(m : ℤ)) * (a 1 n) ^ (k * n ^ m) *
            (t 1 n) ^ (m : ℤ)) * (t 1 n) ^ ((p : ℤ) + c) * (a 1 n) ^ sign := by
          simp only [bsWordOfState]; rw [hleft]
      _ = ((t 1 n) ^ (-(p : ℤ)) * (t 1 n) ^ (-(m : ℤ))) * (a 1 n) ^ (k * n ^ m) *
            ((t 1 n) ^ (m : ℤ) * (t 1 n) ^ ((p : ℤ) + c)) * (a 1 n) ^ sign := by group
      _ = (t 1 n) ^ (-((p + m : ℕ) : ℤ)) * (a 1 n) ^ (k * n ^ m) *
            ((t 1 n) ^ (q : ℤ) * (a 1 n) ^ sign) := by
          rw [ht1, ht2, mul_assoc]
      _ = (t 1 n) ^ (-((p + m : ℕ) : ℤ)) * ((a 1 n) ^ (k * n ^ m) * (a 1 n) ^ (sign * n ^ q)) *
            (t 1 n) ^ (q : ℤ) := by
          rw [hright]; group
      _ = bsWordOfState n (k * n ^ m + sign * n ^ q, p + m, c) := by
          rw [ha_sum, ht_fin]; rfl
  · simp only [Fin.reduceEq, ↓reduceIte, stepBS1Word_one, bsWordOfState]
    rw [← add_assoc, zpow_add]; group

private lemma bsWordOfState_foldl (n : ℤ) (acc : ℤ × ℕ × ℤ) (L : List (Fin 2 × Bool)) :
    bsWordOfState n (L.foldl (stepBS1Word n) acc) =
      bsWordOfState n acc * PresentedGroup.mk {baumslagSolitarRelator 1 n} (FreeGroup.mk L) := by
  induction L generalizing acc with
  | nil =>
    rw [List.foldl_nil, ← FreeGroup.one_eq_mk, map_one, mul_one]
  | cons l L ih =>
    rw [List.foldl_cons, ih, bsWordOfState_step, mul_assoc, ← map_mul, FreeGroup.mul_mk,
      List.singleton_append]

/-- **Soundness of `evalBS1Word`** for every `n : ℤ` (including `n = 0` and `n = ±1`): the image
of `w : FreeGroup (Fin 2)` in `BaumslagSolitar 1 n` equals `t ^ (-p) * a ^ k * t ^ (p + c)` where
`(k, p, c) = evalBS1Word n w`. -/
theorem mk_eq_evalBS1Word (n : ℤ) (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 n} w =
      (t 1 n) ^ (-((evalBS1Word n w).2.1 : ℤ)) * (a 1 n) ^ (evalBS1Word n w).1 *
        (t 1 n) ^ (((evalBS1Word n w).2.1 : ℤ) + (evalBS1Word n w).2.2) := by
  change PresentedGroup.mk {baumslagSolitarRelator 1 n} w = bsWordOfState n (evalBS1Word n w)
  rw [evalBS1Word_def, evalBS1List_def, bsWordOfState_foldl, bsWordOfState_zero, one_mul,
    FreeGroup.mk_primToWord]

/-- The $t$-exponent homomorphism `exponentHom 1 n` evaluates `PresentedGroup.mk _ w` to the third
coordinate `(evalBS1Word n w).2.2`. -/
@[simp, grind =] theorem exponentHom_mk_eq_evalBS1Word (n : ℤ) (w : FreeGroup (Fin 2)) :
    exponentHom 1 n (PresentedGroup.mk {baumslagSolitarRelator 1 n} w) =
      Multiplicative.ofAdd (evalBS1Word n w).2.2 := by
  rw [mk_eq_evalBS1Word n w, map_mul, map_mul, map_zpow, map_zpow, map_zpow, exponentHom_t,
    exponentHom_a, one_zpow, mul_one, ← zpow_add]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id, mul_one]
  ring

/-- Bridge from the constructive word evaluator `evalBS1Word n w` to the canonical
semidirect-product normal form `bsNormalForm hn0` for `n ≠ 0`. -/
theorem mk_eq_bsNormalForm_evalBS1Word {n : ℤ} (hn0 : n ≠ 0) (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 n} w =
      bsNormalForm hn0
        (algebraMap ℤ (Localization.Away n) (evalBS1Word n w).1 *
          (((localizationScaleUnit n ^ (-((evalBS1Word n w).2.1 : ℤ)) :
            (Localization.Away n)ˣ) : Localization.Away n)))
        (evalBS1Word n w).2.2 := by
  rw [mk_eq_evalBS1Word n w, zpow_add, ← mul_assoc, ← bsPowA_mul_scaleUnit_zpow_neg hn0,
    bsNormalForm_def]

/-- Exact word-equality criterion in `BaumslagSolitar 1 n` for `n ≠ 0` via `evalBS1Word`. -/
theorem mk_eq_mk_iff_evalBS1Word {n : ℤ} (hn0 : n ≠ 0) (u v : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 n} u =
        PresentedGroup.mk {baumslagSolitarRelator 1 n} v ↔
      (evalBS1Word n u).2.2 = (evalBS1Word n v).2.2 ∧
        (evalBS1Word n u).1 * n ^ (evalBS1Word n v).2.1 =
          (evalBS1Word n v).1 * n ^ (evalBS1Word n u).2.1 := by
  rw [mk_eq_bsNormalForm_evalBS1Word hn0 u, mk_eq_bsNormalForm_evalBS1Word hn0 v,
    bsNormalForm_inj hn0, and_comm]
  refine and_congr_right fun _ ↦ ?_
  rw [← (localizationToRat_injective hn0).eq_iff]
  simp only [map_mul, eq_intCast (algebraMap ℤ (Localization.Away n)), localizationToRat_intCast,
    localizationToRat_scaleUnit_zpow]
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn0
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff (pow_ne_zero _ hnq) (pow_ne_zero _ hnq)]
  exact_mod_cast Iff.rfl

/-- Exact word-triviality criterion in `BaumslagSolitar 1 n` for `n ≠ 0` via `evalBS1Word`. -/
theorem mk_eq_one_iff_evalBS1Word {n : ℤ} (hn0 : n ≠ 0) (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 n} w = 1 ↔
      (evalBS1Word n w).2.2 = 0 ∧ (evalBS1Word n w).1 = 0 := by
  have h1 : PresentedGroup.mk {baumslagSolitarRelator 1 n} (1 : FreeGroup (Fin 2)) = 1 := map_one _
  rw [← h1, mk_eq_mk_iff_evalBS1Word hn0 w 1, evalBS1Word_one]
  simp

/-- In `BaumslagSolitar 1 0`, every word evaluates to `(t 1 0) ^ (evalBS1Word 0 w).2.2`. -/
theorem mk_zero_eq_t_zpow (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 0} w = (t 1 0) ^ (evalBS1Word 0 w).2.2 := by
  rw [mk_eq_evalBS1Word 0 w, a_one_zero, one_zpow, mul_one, ← zpow_add, neg_add_cancel_left]

/-- Exact word-equality criterion in `BaumslagSolitar 1 0` via `evalBS1Word 0`. -/
theorem mk_eq_mk_zero_iff_evalBS1Word (u v : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 0} u =
        PresentedGroup.mk {baumslagSolitarRelator 1 0} v ↔
      (evalBS1Word 0 u).2.2 = (evalBS1Word 0 v).2.2 := by
  rw [mk_zero_eq_t_zpow u, mk_zero_eq_t_zpow v, (injective_t_zpow 1 0).eq_iff]

/-- Exact word-triviality criterion in `BaumslagSolitar 1 0` via `evalBS1Word 0`. -/
theorem mk_eq_one_zero_iff_evalBS1Word (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk {baumslagSolitarRelator 1 0} w = 1 ↔ (evalBS1Word 0 w).2.2 = 0 := by
  have h1 : PresentedGroup.mk {baumslagSolitarRelator 1 0} (1 : FreeGroup (Fin 2)) = 1 := map_one _
  rw [← h1, mk_eq_mk_zero_iff_evalBS1Word w 1, evalBS1Word_one]

/-- The word triviality predicate for `BaumslagSolitar 1 n` is primitive recursive for every
`n : ℤ`. -/
theorem primrecPred_mk_eq_one (n : ℤ) :
    PrimrecPred fun w : FreeGroup (Fin 2) ↦
      PresentedGroup.mk {baumslagSolitarRelator 1 n} w = 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine (PrimrecRel.comp (Primrec.eq (α := ℤ))
      (Primrec.snd.comp (Primrec.snd.comp (primrec_evalBS1Word 0)))
      (Primrec.const (0 : ℤ))).of_eq fun w ↦ ?_
    exact (mk_eq_one_zero_iff_evalBS1Word w).symm
  · refine (PrimrecRel.comp (Primrec.eq (α := ℤ × ℤ))
      ((Primrec.snd.comp (Primrec.snd.comp (primrec_evalBS1Word n))).pair
        (Primrec.fst.comp (primrec_evalBS1Word n)))
      (Primrec.const ((0 : ℤ), (0 : ℤ)))).of_eq fun w ↦ ?_
    simpa [Prod.ext_iff] using (mk_eq_one_iff_evalBS1Word hn0 w).symm

/-- Word equivalence `(u, v) ↦ mk _ u = mk _ v` for `BaumslagSolitar 1 n` is primitive recursive
for every `n : ℤ`. -/
theorem primrecPred_mk_eq_mk (n : ℤ) :
    PrimrecPred fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      PresentedGroup.mk {baumslagSolitarRelator 1 n} p.1 =
        PresentedGroup.mk {baumslagSolitarRelator 1 n} p.2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hev1 : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
        (evalBS1Word 0 p.1).2.2 :=
      Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word 0).comp Primrec.fst))
    have hev2 : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
        (evalBS1Word 0 p.2).2.2 :=
      Primrec.snd.comp (Primrec.snd.comp ((primrec_evalBS1Word 0).comp Primrec.snd))
    exact (PrimrecRel.comp (Primrec.eq (α := ℤ)) hev1 hev2).of_eq fun p ↦
      (mk_eq_mk_zero_iff_evalBS1Word p.1 p.2).symm
  · have he1 : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ evalBS1Word n p.1 :=
      (primrec_evalBS1Word n).comp Primrec.fst
    have he2 : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ evalBS1Word n p.2 :=
      (primrec_evalBS1Word n).comp Primrec.snd
    have hlhs : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
        ((evalBS1Word n p.1).2.2,
          (evalBS1Word n p.1).1 * n ^ (evalBS1Word n p.2).2.1) :=
      (Primrec.snd.comp (Primrec.snd.comp he1)).pair
        (Computability.primrec_int_mul.comp (Primrec.fst.comp he1)
          (primrec₂_int_npow.comp (Primrec.const n)
            (Primrec.fst.comp (Primrec.snd.comp he2))))
    have hrhs : Primrec fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
        ((evalBS1Word n p.2).2.2,
          (evalBS1Word n p.2).1 * n ^ (evalBS1Word n p.1).2.1) :=
      (Primrec.snd.comp (Primrec.snd.comp he2)).pair
        (Computability.primrec_int_mul.comp (Primrec.fst.comp he2)
          (primrec₂_int_npow.comp (Primrec.const n)
            (Primrec.fst.comp (Primrec.snd.comp he1))))
    exact (PrimrecRel.comp (Primrec.eq (α := ℤ × ℤ)) hlhs hrhs).of_eq fun p ↦ by
      simpa [Prod.ext_iff] using (mk_eq_mk_iff_evalBS1Word hn0 p.1 p.2).symm

/-- **Solvability of the Word Problem for $\mathrm{BS}(1, n)$**: for every `n : ℤ`,
`BaumslagSolitar 1 n` has a solvable word problem. -/
theorem hasSolvableWordProblem_baumslagSolitar_one (n : ℤ) :
    PresentedGroup.HasSolvableWordProblem {baumslagSolitarRelator 1 n} :=
  PresentedGroup.hasSolvableWordProblem_iff.mpr (primrecPred_mk_eq_one n).computablePred

end SoundnessAndWordProblem

/-! ### Effective Endomorphism Input `IsBSEndoPair` -/

section EndomorphismPairs

/-- Validity predicate for a pair of free-group words `(wa, wt)` defining an endomorphism of
`BaumslagSolitar 1 n` via `a ↦ mk wa`, `t ↦ mk wt`: the defining relation `t * a * t⁻¹ = a ^ n`
holds on the generator images in `BaumslagSolitar 1 n`. -/
def IsBSEndoPair (n : ℤ) (wa wt : FreeGroup (Fin 2)) : Prop :=
  PresentedGroup.mk {baumslagSolitarRelator 1 n} wt *
      PresentedGroup.mk {baumslagSolitarRelator 1 n} wa *
      (PresentedGroup.mk {baumslagSolitarRelator 1 n} wt)⁻¹ =
    (PresentedGroup.mk {baumslagSolitarRelator 1 n} wa) ^ n

/-- Definitional unfolding of `Papers.arxiv_2602_11031.IsBSEndoPair`. -/
theorem isBSEndoPair_def (n : ℤ) (wa wt : FreeGroup (Fin 2)) :
    IsBSEndoPair n wa wt =
      (PresentedGroup.mk {baumslagSolitarRelator 1 n} wt *
          PresentedGroup.mk {baumslagSolitarRelator 1 n} wa *
          (PresentedGroup.mk {baumslagSolitarRelator 1 n} wt)⁻¹ =
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} wa) ^ n) := rfl

/-- Characterization of `Papers.arxiv_2602_11031.IsBSEndoPair`. -/
@[simp, grind =] theorem isBSEndoPair_iff (n : ℤ) (wa wt : FreeGroup (Fin 2)) :
    IsBSEndoPair n wa wt ↔
      PresentedGroup.mk {baumslagSolitarRelator 1 n} wt *
          PresentedGroup.mk {baumslagSolitarRelator 1 n} wa *
          (PresentedGroup.mk {baumslagSolitarRelator 1 n} wt)⁻¹ =
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} wa) ^ n := Iff.rfl

/-- Word-problem reduction of `IsBSEndoPair n wa wt` to triviality of `wt * wa * wt⁻¹ * wa ^ (-n)`
in `BaumslagSolitar 1 n`. -/
theorem isBSEndoPair_iff_mk_eq_one (n : ℤ) (wa wt : FreeGroup (Fin 2)) :
    IsBSEndoPair n wa wt ↔
      PresentedGroup.mk {baumslagSolitarRelator 1 n} (wt * wa * wt⁻¹ * wa ^ (-n)) = 1 := by
  rw [isBSEndoPair_iff, map_mul, map_mul, map_mul, map_inv, map_zpow, zpow_neg, mul_inv_eq_one]

/-- Endomorphism of `BaumslagSolitar 1 n` induced by a valid generator-image word pair `(wa, wt)`.
-/
def bsEndoOfWords (n : ℤ) (wa wt : FreeGroup (Fin 2)) (h : IsBSEndoPair n wa wt) :
    BaumslagSolitar 1 n →* BaumslagSolitar 1 n :=
  lift (PresentedGroup.mk {baumslagSolitarRelator 1 n} wa)
    (PresentedGroup.mk {baumslagSolitarRelator 1 n} wt)
    (by simpa [isBSEndoPair_def, zpow_one] using h)

/-- Definitional unfolding of `Papers.arxiv_2602_11031.bsEndoOfWords`. -/
theorem bsEndoOfWords_def (n : ℤ) (wa wt : FreeGroup (Fin 2)) (h : IsBSEndoPair n wa wt) :
    bsEndoOfWords n wa wt h =
      lift (PresentedGroup.mk {baumslagSolitarRelator 1 n} wa)
        (PresentedGroup.mk {baumslagSolitarRelator 1 n} wt)
        (by simpa [isBSEndoPair_def, zpow_one] using h) := rfl

/-- Evaluation of `bsEndoOfWords n wa wt h` on the base generator `a 1 n`. -/
@[simp, grind =] theorem bsEndoOfWords_a (n : ℤ) (wa wt : FreeGroup (Fin 2))
    (h : IsBSEndoPair n wa wt) :
    bsEndoOfWords n wa wt h (a 1 n) = PresentedGroup.mk {baumslagSolitarRelator 1 n} wa := by
  rw [bsEndoOfWords_def, lift_a]

/-- Evaluation of `bsEndoOfWords n wa wt h` on the conjugating generator `t 1 n`. -/
@[simp, grind =] theorem bsEndoOfWords_t (n : ℤ) (wa wt : FreeGroup (Fin 2))
    (h : IsBSEndoPair n wa wt) :
    bsEndoOfWords n wa wt h (t 1 n) = PresentedGroup.mk {baumslagSolitarRelator 1 n} wt := by
  rw [bsEndoOfWords_def, lift_t]

/-- Uniqueness of `bsEndoOfWords n wa wt h` among endomorphisms mapping `a 1 n ↦ mk wa` and
`t 1 n ↦ mk wt`. -/
theorem bsEndoOfWords_unique {n : ℤ} (ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n)
    (wa wt : FreeGroup (Fin 2)) (h : IsBSEndoPair n wa wt)
    (ha : ψ (a 1 n) = PresentedGroup.mk {baumslagSolitarRelator 1 n} wa)
    (ht : ψ (t 1 n) = PresentedGroup.mk {baumslagSolitarRelator 1 n} wt) :
    ψ = bsEndoOfWords n wa wt h :=
  hom_ext (ha.trans (bsEndoOfWords_a n wa wt h).symm) (ht.trans (bsEndoOfWords_t n wa wt h).symm)

/-- Every endomorphism of `BaumslagSolitar 1 n` is realized by `bsEndoOfWords n wa wt h` for some
valid word pair `(wa, wt)`. -/
theorem bsEndoOfWords_surjective (n : ℤ) :
    ∀ ψ : BaumslagSolitar 1 n →* BaumslagSolitar 1 n,
      ∃ (wa wt : FreeGroup (Fin 2)) (h : IsBSEndoPair n wa wt), ψ = bsEndoOfWords n wa wt h := by
  intro ψ
  obtain ⟨wa, hwa⟩ := PresentedGroup.mk_surjective {baumslagSolitarRelator 1 n} (ψ (a 1 n))
  obtain ⟨wt, hwt⟩ := PresentedGroup.mk_surjective {baumslagSolitarRelator 1 n} (ψ (t 1 n))
  have hpair : IsBSEndoPair n wa wt := by
    rw [isBSEndoPair_iff, hwa, hwt, ← map_inv, ← map_mul, ← map_mul, ← map_zpow]
    simpa only [zpow_one] using congrArg ψ (conj_t_a_zpow 1 n)
  exact ⟨wa, wt, hpair, bsEndoOfWords_unique ψ wa wt hpair hwa.symm hwt.symm⟩

/-- For every `n : ℤ`, `IsBSEndoPair n` is a computable predicate on
`FreeGroup (Fin 2) × FreeGroup (Fin 2)`. -/
theorem computablePred_isBSEndoPair (n : ℤ) :
    ComputablePred fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦ IsBSEndoPair n p.1 p.2 := by
  have hword : Computable fun p : FreeGroup (Fin 2) × FreeGroup (Fin 2) ↦
      p.2 * p.1 * p.2⁻¹ * p.1 ^ (-n) :=
    ((Computable.snd.mul Computable.fst).mul Computable.snd.inv).mul
      (Computable.fst.zpow (Computable.const (-n)))
  have hwp : ComputablePred fun w : FreeGroup (Fin 2) ↦
      PresentedGroup.mk {baumslagSolitarRelator 1 n} w = 1 :=
    PresentedGroup.hasSolvableWordProblem_iff.mp (hasSolvableWordProblem_baumslagSolitar_one n)
  exact ComputablePred.computable_of_manyOneReducible
    ⟨_, hword, fun p ↦ isBSEndoPair_iff_mk_eq_one n p.1 p.2⟩ hwp

/-- Positive and negative sanity witnesses for `evalBS1Word`, the word problem, and
`IsBSEndoPair` at `n = 2`. -/
theorem wordNormalForm_witness :
    Nontrivial (BaumslagSolitar 1 2) ∧
      PresentedGroup.mk {baumslagSolitarRelator 1 2}
        (FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0) ^ (-2 : ℤ)) =
        1 ∧
      PresentedGroup.mk {baumslagSolitarRelator 1 2} (FreeGroup.of 0) ≠ 1 ∧
      IsBSEndoPair 2 (FreeGroup.of 0) (FreeGroup.of 1) ∧
      ¬ IsBSEndoPair 2 (FreeGroup.of 0) 1 := by
  refine ⟨⟨⟨a 1 2, 1, fun h ↦ ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · have ha1 : PresentedGroup.mk {baumslagSolitarRelator 1 2} (FreeGroup.of 0) = 1 := by
      simpa [a_def, PresentedGroup.of] using h
    rw [mk_eq_one_iff_evalBS1Word (by decide)] at ha1
    simp at ha1
  · exact PresentedGroup.one_of_mem (by
      simp [baumslagSolitarRelator_def])
  · rw [ne_eq, mk_eq_one_iff_evalBS1Word (by decide)]
    simp
  · rw [isBSEndoPair_iff]
    simpa [a_def, t_def, PresentedGroup.of, zpow_one] using conj_t_a_zpow 1 2
  · rw [isBSEndoPair_iff_mk_eq_one, mk_eq_one_iff_evalBS1Word (by decide)]
    have heq : (1 : FreeGroup (Fin 2)) * FreeGroup.of 0 * 1⁻¹ * (FreeGroup.of 0) ^ (-2 : ℤ) =
        (FreeGroup.of 0)⁻¹ := by
      rw [one_mul, inv_one, mul_one, show (-2 : ℤ) = -1 + -1 from rfl, zpow_add, zpow_neg_one,
        ← mul_assoc, mul_inv_cancel, one_mul]
    rw [heq, evalBS1Word_inv_of_zero]
    simp

end EndomorphismPairs

end Papers.arxiv_2602_11031
