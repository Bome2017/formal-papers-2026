module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Kopparty, "Recovering polynomials over finite fields from noisy character values",
arXiv:2601.07137 (v1), https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2601_07137.Pseudopolynomials

import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Section 5.4: Twisted and Guided Pseudopolynomials

Formalizes twisted pseudopolynomials, guided pseudopolynomials, and the four relation lemmas of
Section 5.4 (lines 1691–1827, plus guided pseudopolynomials in Section 5.5 lines 1901–1904) of
Swastik Kopparty, *Recovering polynomials over finite fields from noisy character values*
(`arXiv:2601.07137v1`).

## Main declarations

* **Bounded base-`Λ` linear solver**:
  - `Papers.arxiv_2601_07137.exists_fin_baseLambda_linear_vanish`
* Twisted & guided pseudopolynomials (`Section 5.4`–`5.5`):
  - `Papers.arxiv_2601_07137.IsTwistedPseudopoly`
  - `Papers.arxiv_2601_07137.IsGuidedPseudopoly`
* Relation lemmas (`Section 5.4`):
  - `Papers.arxiv_2601_07137.exists_sum_mul_eq_zero_of_disagree_card_le`
  - `Papers.arxiv_2601_07137.exists_pseudopoly_eq_mul_of_hammingDist_le`
  - `Papers.arxiv_2601_07137.exists_sum_mul_eq_zero_of_isTwistedPseudopoly`
  - `Papers.arxiv_2601_07137.exists_pseudopoly_eq_mul_of_isTwistedPseudopoly`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 5.4 (lines 1698–1827): , , ,
  .
* Section 5.5 (lines 1901–1904): `IsGuidedPseudopoly`.

## Formalization Notes

* In  and  (Section 5.4, lines 1706–1719 and 1792–1807 of
  `arXiv:2601.07137v1`), the statements assert that both `A` and `B` are nonzero without assuming
  `F ≠ 0` and `G ≠ 0`. When `F = 0` and `G ≠ 0`, `A * F = B * G` forces `B = 0`, making the
  conclusion false; both formalized lemmas require `P ≠ 0` and `Q ≠ 0`.
  See `Papers/arxiv_2601_07137/Errata.lean`.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Twisted and guided pseudopolynomials -/

section TwistedAndGuided

/-- A polynomial `P : F[X]` over a finite field `F` is an `r`-twisted `(h, M)`-pseudopolynomial
if for every `l < M`, there exists `U : F[X]` of degree at most `h` such that
`(pseudoDeriv F l P).eval α = r α * U.eval α` for all `α : F`. -/
def IsTwistedPseudopoly (F : Type*) [Field F] [Fintype F] (r : F → F) (h M : ℕ)
    (P : F[X]) : Prop :=
  ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧ ∀ α : F, (pseudoDeriv F l P).eval α = r α * U.eval α

/-- Definitional unfolding of `IsTwistedPseudopoly`. -/
theorem isTwistedPseudopoly_def (F : Type*) [Field F] [Fintype F] (r : F → F) (h M : ℕ) (P : F[X]) :
    IsTwistedPseudopoly F r h M P ↔
      ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
        ∀ α : F, (pseudoDeriv F l P).eval α = r α * U.eval α := Iff.rfl

/-- Characterization of `IsTwistedPseudopoly`. -/
@[simp]
theorem isTwistedPseudopoly_iff (F : Type*) [Field F] [Fintype F] (r : F → F) (h M : ℕ) (P : F[X]) :
    IsTwistedPseudopoly F r h M P ↔
      ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
        ∀ α : F, (pseudoDeriv F l P).eval α = r α * U.eval α := Iff.rfl

/-- Verifies `IsTwistedPseudopoly` directly from pointwise equations for `hasseDeriv`. -/
theorem isTwistedPseudopoly_of_exists_hasseDeriv {F : Type*} [Field F] [Fintype F] {r : F → F}
    {h M : ℕ} {P : F[X]}
    (H : ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
      ∀ α : F, (hasseDeriv l P).eval α = r α * U.eval α) :
    IsTwistedPseudopoly F r h M P := fun l hl ↦
  let ⟨U, hdeg, hev⟩ := H l hl; ⟨U, hdeg, fun α ↦ by rw [eval_pseudoDeriv, hev α]⟩

/-- Negation preserves `IsTwistedPseudopoly`. -/
theorem IsTwistedPseudopoly.neg {F : Type*} [Field F] [Fintype F] {r : F → F} {h M : ℕ}
    {P : F[X]} (hP : IsTwistedPseudopoly F r h M P) :
    IsTwistedPseudopoly F r h M (-P) := fun l hl ↦
  let ⟨U, hdeg, hev⟩ := hP l hl
  ⟨-U, by simpa using hdeg, fun α ↦ by rw [pseudoDeriv_neg, eval_neg, hev α, eval_neg, mul_neg]⟩

/-- Product of an `r₁`-twisted `(h₁, M)`-pseudopolynomial and an `r₂`-twisted
`(h₂, M)`-pseudopolynomial is `(r₁ * r₂)`-twisted `(h₁ + h₂, M)`-pseudopolynomial. -/
theorem IsTwistedPseudopoly.mul {F : Type*} [Field F] [Fintype F] {r₁ r₂ : F → F}
    {h₁ h₂ M : ℕ} {P Q : F[X]}
    (hP : IsTwistedPseudopoly F r₁ h₁ M P) (hQ : IsTwistedPseudopoly F r₂ h₂ M Q) :
    IsTwistedPseudopoly F (fun α ↦ r₁ α * r₂ α) (h₁ + h₂) M (P * Q) := by
  classical
  intro l hl
  have hex : ∀ {r : F → F} {h : ℕ} {R : F[X]}, IsTwistedPseudopoly F r h M R →
      ∀ i : ℕ, ∃ U : F[X], i < M →
        U.natDegree ≤ h ∧ ∀ α : F, (pseudoDeriv F i R).eval α = r α * U.eval α :=
    fun hR i ↦ if hi : i < M then
      let ⟨U, h1, h2⟩ := hR i hi; ⟨U, fun _ ↦ ⟨h1, h2⟩⟩
    else ⟨0, fun hlt ↦ absurd hlt hi⟩
  choose U hU using hex hP; choose V hV using hex hQ
  refine ⟨∑ ab ∈ Finset.antidiagonal l, U ab.1 * V ab.2, ?_, fun α ↦ ?_⟩
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun ab hab ↦ ?_⟩
    rw [Finset.mem_antidiagonal] at hab
    exact (natDegree_mul_le).trans (add_le_add (hU ab.1 (by omega)).1 (hV ab.2 (by omega)).1)
  · rw [eval_pseudoDeriv_mul, ← coe_evalRingHom, map_sum, coe_evalRingHom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rw [(hU ab.1 (by omega)).2 α, (hV ab.2 (by omega)).2 α, eval_mul]; ring

/-- The constant polynomial `1` is `(fun _ ↦ 1)`-twisted `(0, M)`-pseudopolynomial. -/
theorem isTwistedPseudopoly_one (F : Type*) [Field F] [Fintype F] (M : ℕ) :
    IsTwistedPseudopoly F (fun _ ↦ 1) 0 M (1 : F[X]) := by
  intro l _
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · exact ⟨1, by simp, fun α ↦ by rw [eval_pseudoDeriv, hasseDeriv_zero', eval_one, one_mul]⟩
  · exact ⟨0, by simp, fun α ↦ by
      rw [eval_pseudoDeriv, hasseDeriv_apply_one l hlpos, eval_zero, mul_zero]⟩

/-- Powers of an `r`-twisted `(h, M)`-pseudopolynomial are `r ^ n`-twisted
`(n * h, M)`-pseudopolynomials. -/
theorem IsTwistedPseudopoly.pow {F : Type*} [Field F] [Fintype F] {r : F → F} {h M : ℕ}
    {P : F[X]} (hP : IsTwistedPseudopoly F r h M P) :
    ∀ n : ℕ, IsTwistedPseudopoly F (fun α ↦ r α ^ n) (n * h) M (P ^ n)
  | 0 => by simpa [pow_zero] using isTwistedPseudopoly_one F M
  | n + 1 => by simpa [pow_succ, Nat.succ_mul] using (hP.pow n).mul hP

/-- Monotonicity of `IsTwistedPseudopoly` in the degree bound `h`. -/
theorem IsTwistedPseudopoly.mono_h {F : Type*} [Field F] [Fintype F] {r : F → F} {h h' M : ℕ}
    {P : F[X]} (hP : IsTwistedPseudopoly F r h M P) (hh : h ≤ h') :
    IsTwistedPseudopoly F r h' M P := fun l hl ↦
  let ⟨U, hd, he⟩ := hP l hl; ⟨U, hd.trans hh, he⟩

/-- A polynomial `P : F[X]` over a finite field `F` is an `r`-guided `(h, M)`-pseudopolynomial
if for every `l < M`, there exists `U : F[X]` of degree at most `h` such that
`(pseudoDeriv F l P).eval α = U.eval α` whenever `r α = 0`. -/
def IsGuidedPseudopoly (F : Type*) [Field F] [Fintype F] (r : F → F) (h M : ℕ)
    (P : F[X]) : Prop :=
  ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
    ∀ α : F, r α = 0 → (pseudoDeriv F l P).eval α = U.eval α

/-- Definitional unfolding of `IsGuidedPseudopoly`. -/
theorem isGuidedPseudopoly_def (F : Type*) [Field F] [Fintype F] (r : F → F) (h M : ℕ) (P : F[X]) :
    IsGuidedPseudopoly F r h M P ↔
      ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
        ∀ α : F, r α = 0 → (pseudoDeriv F l P).eval α = U.eval α := Iff.rfl

/-- Characterization of `IsGuidedPseudopoly`. -/
@[simp]
theorem isGuidedPseudopoly_iff (F : Type*) [Field F] [Fintype F] (r : F → F) (h M : ℕ) (P : F[X]) :
    IsGuidedPseudopoly F r h M P ↔
      ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
        ∀ α : F, r α = 0 → (pseudoDeriv F l P).eval α = U.eval α := Iff.rfl

/-- Monotonicity of `IsGuidedPseudopoly` in the degree bound `h`. -/
theorem IsGuidedPseudopoly.mono_h {F : Type*} [Field F] [Fintype F] {r : F → F} {h h' M : ℕ}
    {P : F[X]} (hP : IsGuidedPseudopoly F r h M P) (hh : h ≤ h') :
    IsGuidedPseudopoly F r h' M P := fun l hl ↦
  let ⟨U, hd, he⟩ := hP l hl; ⟨U, hd.trans hh, he⟩

/-- Verifies `IsGuidedPseudopoly` directly from pointwise equations for `hasseDeriv`. -/
theorem isGuidedPseudopoly_of_exists_hasseDeriv {F : Type*} [Field F] [Fintype F] {r : F → F}
    {h M : ℕ} {P : F[X]}
    (H : ∀ l < M, ∃ U : F[X], U.natDegree ≤ h ∧
      ∀ α : F, r α = 0 → (hasseDeriv l P).eval α = U.eval α) :
    IsGuidedPseudopoly F r h M P := fun l hl ↦
  let ⟨U, hdeg, hev⟩ := H l hl; ⟨U, hdeg, fun α hα ↦ by rw [eval_pseudoDeriv, hev α hα]⟩

end TwistedAndGuided

/-! ### Bounded-degree base-`Λ` linear system helper -/

section BaseLambdaSolver

private noncomputable def evalBoundedBaseLambda {F : Type*} [Field F] [Fintype F]
    (t k r : ℕ) (v : (Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)) : F[X] :=
  let Λ : F[X] := X ^ Fintype.card F - X
  (∑ j : Fin t, (∑ s : Fin (k + 1), C (v.1 j s) * X ^ (s : ℕ)) * Λ ^ (j : ℕ)) +
    (∑ s : Fin (min (k + 1) r), C (v.2 s) * X ^ (s : ℕ)) * Λ ^ t

private noncomputable def boundedBaseLambdaLinearMap (F : Type*) [Field F] [Fintype F]
    (t k r : ℕ) :
    ((Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)) →ₗ[F] F[X] where
  toFun := evalBoundedBaseLambda t k r
  map_add' u v := by
    dsimp [evalBoundedBaseLambda]
    have hsum : ∀ {n : ℕ} (a b : Fin n → F), (∑ s : Fin n, C (a s + b s) * X ^ (s : ℕ)) =
        (∑ s : Fin n, C (a s) * X ^ (s : ℕ)) + (∑ s : Fin n, C (b s) * X ^ (s : ℕ)) := fun a b ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by rw [map_add, add_mul]
    simp only [hsum, add_mul, Finset.sum_add_distrib]; ring
  map_smul' a v := by
    dsimp [evalBoundedBaseLambda]
    have hsmul : ∀ {n : ℕ} (b : Fin n → F), (∑ s : Fin n, C (a * b s) * X ^ (s : ℕ)) =
        C a * ∑ s : Fin n, C (b s) * X ^ (s : ℕ) := fun b ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by rw [map_mul, mul_assoc]
    simp_rw [hsmul]; rw [smul_eq_C_mul, mul_add]; congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring

private noncomputable def baseLambdaBlock {F : Type*} [Field F]
    (t k r : ℕ) (v : (Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)) (j : ℕ) : F[X] :=
  if hj : j < t then ∑ s : Fin (k + 1), C (v.1 ⟨j, hj⟩ s) * X ^ (s : ℕ)
  else ∑ s : Fin (min (k + 1) r), C (v.2 s) * X ^ (s : ℕ)

private lemma natDegree_fin_poly_le {F : Type*} [Semiring F] {n B : ℕ} (c : Fin n → F)
    (hB : ∀ s : Fin n, (s : ℕ) ≤ B) :
    (∑ s : Fin n, C (c s) * X ^ (s : ℕ)).natDegree ≤ B := by
  refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun s _ ↦
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (hB s)⟩

private lemma natDegree_baseLambdaBlock_le {F : Type*} [Field F]
    (t k r : ℕ) (v : (Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)) (j : ℕ) :
    (baseLambdaBlock t k r v j).natDegree ≤ k := by
  dsimp only [baseLambdaBlock]; split_ifs
  · exact natDegree_fin_poly_le _ fun s ↦ Nat.lt_succ_iff.mp s.isLt
  · exact natDegree_fin_poly_le _ fun s ↦
      Nat.lt_succ_iff.mp (lt_of_lt_of_le s.isLt (min_le_left _ _))

private lemma evalBoundedBaseLambda_eq_sum {F : Type*} [Field F] [Fintype F]
    (t k r : ℕ) (v : (Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)) :
    evalBoundedBaseLambda t k r v =
      ∑ j ∈ Finset.range (t + 1), baseLambdaBlock t k r v j * (X ^ Fintype.card F - X) ^ j := by
  dsimp only [evalBoundedBaseLambda]; rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by simp [baseLambdaBlock, j.isLt]
  · simp [baseLambdaBlock]

private lemma natDegree_evalBoundedBaseLambda_lt {F : Type*} [Field F] [Fintype F]
    {L k : ℕ} (hL : 1 ≤ L) (hkq : k < Fintype.card F)
    (v : (Fin (L / Fintype.card F) → Fin (k + 1) → F) ×
      (Fin (min (k + 1) (L % Fintype.card F)) → F)) :
    (evalBoundedBaseLambda (L / Fintype.card F) k (L % Fintype.card F) v).natDegree < L := by
  let q := Fintype.card F; let t := L / q; let r := L % q; let Λ : F[X] := X ^ q - X
  have hdiv : t * q + r = L := by dsimp [t, r, q]; rw [mul_comm]; exact Nat.div_add_mod L q
  have h1 : (∑ j : Fin t, (∑ s : Fin (k + 1), C (v.1 j s) * X ^ (s : ℕ)) * Λ ^ (j : ℕ)).natDegree
      < L := by
    refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
    refine ⟨hL, fun j _ ↦ ?_⟩; dsimp only [Function.comp_def]
    have hc := natDegree_fin_poly_le (v.1 j) fun s ↦ Nat.lt_succ_iff.mp s.isLt
    have hmul := (natDegree_mul_le (p := ∑ s : Fin (k + 1), C (v.1 j s) * X ^ (s : ℕ))
      (q := Λ ^ (j : ℕ))).trans (add_le_add hc (by rw [natDegree_pow, natDegree_X_pow_card_sub_X]))
    have hj1 : (j.1 + 1) * q ≤ t * q := Nat.mul_le_mul_right q j.isLt
    rw [Nat.add_mul, one_mul] at hj1; dsimp only [t, q] at hj1 hmul hdiv ⊢; omega
  have h2 : ((∑ s : Fin (min (k + 1) r), C (v.2 s) * X ^ (s : ℕ)) * Λ ^ t).natDegree < L := by
    by_cases hr : 0 < r
    · have hc := natDegree_fin_poly_le v.2 fun s ↦
        Nat.le_sub_one_of_lt (lt_of_lt_of_le s.isLt (min_le_right _ _))
      have hmul := (natDegree_mul_le (p := ∑ s : Fin (min (k + 1) r), C (v.2 s) * X ^ (s : ℕ))
        (q := Λ ^ t)).trans (add_le_add hc (by rw [natDegree_pow, natDegree_X_pow_card_sub_X]))
      dsimp only [t, r, q] at hmul hdiv hr ⊢; omega
    · have h0 : (∑ s : Fin (min (k + 1) r), C (v.2 s) * X ^ (s : ℕ)) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ absurd (lt_of_lt_of_le s.isLt (min_le_right _ _)) (by omega)
      rw [h0, zero_mul, natDegree_zero]; exact hL
  exact (natDegree_add_le _ _).trans_lt (max_lt h1 h2)

private lemma pdeg_evalBoundedBaseLambda_le {F : Type*} [Field F] [Fintype F]
    {t k r : ℕ} (hkq : k < Fintype.card F)
    (v : (Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)) :
    pdeg F (evalBoundedBaseLambda t k r v) ≤ k := by
  rw [evalBoundedBaseLambda_eq_sum, pdeg_sum_mul_pow_eq_sup (t + 1) (baseLambdaBlock t k r v)
    (fun j _ ↦ (natDegree_baseLambdaBlock_le t k r v j).trans_lt hkq)]
  exact Finset.sup_le fun j _ ↦ natDegree_baseLambdaBlock_le t k r v j

private lemma evalBoundedBaseLambda_injective {F : Type*} [Field F] [Fintype F]
    {t k r : ℕ} (hkq : k < Fintype.card F) :
    Function.Injective (boundedBaseLambdaLinearMap F t k r) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  change evalBoundedBaseLambda t k r v = 0 at hv; rw [evalBoundedBaseLambda_eq_sum] at hv
  have hzero := eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero (t + 1) (baseLambdaBlock t k r v)
    (fun j _ ↦ (natDegree_baseLambdaBlock_le t k r v j).trans_lt hkq) hv
  have hcoeff : ∀ {n : ℕ} (c : Fin n → F),
      (∑ s : Fin n, C (c s) * X ^ (s : ℕ)) = 0 → ∀ s, c s = 0 := fun c heq s ↦ by
    have hc := congrArg (fun p : F[X] ↦ p.coeff s.1) heq
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      coeff_zero] at hc
    rw [Finset.sum_eq_single s] at hc
    · simpa using hc
    · intro s' _ hsne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hsne
    · intro hs; exact absurd (Finset.mem_univ s) hs
  refine Prod.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun s ↦ ?_)
  · have hBj := hzero j.1 (Finset.mem_range.mpr (by omega))
    simp only [baseLambdaBlock, j.isLt, ↓reduceDIte] at hBj; exact hcoeff (v.1 j) hBj s
  · have hBt := hzero t (Finset.mem_range.mpr (Nat.lt_succ_self t))
    simp only [baseLambdaBlock, Nat.lt_irrefl t, ↓reduceDIte] at hBt; exact hcoeff v.2 hBt s

/-- Linear-algebra existence of nonzero `k`-pseudopolynomials `A i` of degree `< L` satisfying
the truncated `M`-order pseudoderivative cancellation `∑ i, ∑ a+b=l, (A i)_{⟨a⟩} * U i b = 0`. -/
theorem exists_fin_baseLambda_linear_vanish {F : Type*} [Field F] [Fintype F]
    {m L M k h : ℕ} (hL : 1 ≤ L) (hkq : k < Fintype.card F)
    (U : Fin m → ℕ → F[X]) (hUdeg : ∀ i, ∀ l < M, (U i l).natDegree ≤ h)
    (hdim : M * (h + k + 1) * Fintype.card F < m * L * (k + 1)) :
    ∃ A : Fin m → F[X], (∃ i, A i ≠ 0) ∧ (∀ i, pdeg F (A i) ≤ k) ∧
      (∀ i, (A i).natDegree < L) ∧
      (∀ l < M, ∑ i : Fin m, ∑ ab ∈ Finset.antidiagonal l,
        pseudoDeriv F ab.1 (A i) * U i ab.2 = 0) := by
  classical
  set q := Fintype.card F; set t := L / q; set r := L % q
  let V₁ := (Fin t → Fin (k + 1) → F) × (Fin (min (k + 1) r) → F)
  let V := Fin m → V₁
  let polyOf : V →ₗ[F] (Fin m → F[X]) :=
    { toFun := fun v i ↦ boundedBaseLambdaLinearMap F t k r (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add (boundedBaseLambdaLinearMap F t k r) _ _
      map_smul' := fun a v ↦ funext fun i ↦ map_smul (boundedBaseLambdaLinearMap F t k r) a (v i) }
  let coeffAt : (Fin m → F[X]) →ₗ[F] (Fin M × Fin (h + k + 1) → F) :=
    { toFun := fun A lc ↦ (∑ i : Fin m, ∑ ab ∈ Finset.antidiagonal (lc.1 : ℕ),
        pseudoDeriv F ab.1 (A i) * U i ab.2).coeff (lc.2 : ℕ)
      map_add' := fun A B ↦ funext fun lc ↦ by
        simp only [Pi.add_apply, pseudoDeriv_add, add_mul, Finset.sum_add_distrib, coeff_add]
      map_smul' := fun a A ↦ funext fun lc ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_C_mul]
        simp_rw [pseudoDeriv_C_mul, mul_assoc, ← Finset.mul_sum, coeff_C_mul] }
  have hdimV : Module.finrank F V = m * (t * (k + 1) + min (k + 1) r) := by
    dsimp [V, V₁]; rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Module.finrank_prod, Module.finrank_pi_fintype]; simp [Module.finrank_fintype_fun_eq_card]
  have hdimW : Module.finrank F (Fin M × Fin (h + k + 1) → F) = M * (h + k + 1) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hr_ineq : r * (k + 1) ≤ min (k + 1) r * q := by
    rcases le_or_gt r (k + 1) with hle | hgt
    · rw [min_eq_right hle]; exact Nat.mul_le_mul_left r (by omega)
    · rw [min_eq_left hgt.le, mul_comm (k + 1) q]
      exact Nat.mul_le_mul_right (k + 1) (Nat.mod_lt L (Fintype.card_pos (α := F))).le
  have hL_ineq : L * (k + 1) ≤ (t * (k + 1) + min (k + 1) r) * q := by
    have hdiv := Nat.div_add_mod L q
    calc L * (k + 1) = (t * q + r) * (k + 1) := by dsimp [t, r]; rw [mul_comm t q, hdiv]
      _ = t * (k + 1) * q + r * (k + 1) := by ring
      _ ≤ t * (k + 1) * q + min (k + 1) r * q := add_le_add le_rfl hr_ineq
      _ = (t * (k + 1) + min (k + 1) r) * q := by ring
  have hfinrank_lt : Module.finrank F (Fin M × Fin (h + k + 1) → F) < Module.finrank F V := by
    rw [hdimW, hdimV]
    have hmul : m * L * (k + 1) ≤ m * (t * (k + 1) + min (k + 1) r) * q := by
      calc m * L * (k + 1) = m * (L * (k + 1)) := by ring
        _ ≤ m * ((t * (k + 1) + min (k + 1) r) * q) := Nat.mul_le_mul_left m hL_ineq
        _ = m * (t * (k + 1) + min (k + 1) r) * q := by ring
    exact Nat.lt_of_mul_lt_mul_right (hdim.trans_le hmul)
  obtain ⟨v, hv0, hTv0⟩ := exists_ne_zero_ker_of_finrank_lt (coeffAt.comp polyOf) hfinrank_lt
  refine ⟨polyOf v, ?_, fun i ↦ pdeg_evalBoundedBaseLambda_le hkq (v i),
    fun i ↦ natDegree_evalBoundedBaseLambda_lt hL hkq (v i), fun l hl ↦ ?_⟩
  · by_contra hzero; push Not at hzero; apply hv0; ext i : 1
    exact evalBoundedBaseLambda_injective hkq
      ((hzero i).trans (map_zero (boundedBaseLambdaLinearMap F t k r)).symm)
  · set S := ∑ i : Fin m, ∑ ab ∈ Finset.antidiagonal l, pseudoDeriv F ab.1 (polyOf v i) * U i ab.2
    have hSdeg : S.natDegree ≤ h + k := by
      refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ ↦ (natDegree_sum_le _ _).trans ?_⟩; rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ab hab ↦ ?_⟩; rw [Finset.mem_antidiagonal] at hab
      have h1 := (natDegree_pseudoDeriv_le_pdeg F ab.1 _).trans
        (pdeg_evalBoundedBaseLambda_le hkq (v i))
      exact (natDegree_mul_le).trans ((add_le_add h1 (hUdeg i ab.2 (by omega))).trans (by omega))
    ext n; rw [coeff_zero]; by_cases hn : n < h + k + 1
    · exact congrFun hTv0 (⟨l, hl⟩, ⟨n, hn⟩)
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hSdeg (by omega))

end BaseLambdaSolver

/-! ### Twisted pseudopolynomial relation lemmas (`Section 5.4`) -/

section TwistedRelations

private lemma pseudoDeriv_sum {ι F : Type*} [Field F] [Fintype F] (l : ℕ) (s : Finset ι)
    (f : ι → F[X]) :
    pseudoDeriv F l (∑ i ∈ s, f i) = ∑ i ∈ s, pseudoDeriv F l (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, pseudoDeriv_add, ih, Finset.sum_insert has]

/-- **Impure twisted pseudopolynomial relation**: given `m` polynomials `F_poly i` of degree
`< c * q` that are `r i`-twisted `(h, M)`-pseudopolynomials with pointwise disagreement set of
size at most `γ * q`, `c < ((m - 1 - m * γ) / m) * M`, and
`M / ((m - 1 - m * γ) * M - m * c) * (h + 1) < k`, there exist `k`-pseudopolynomials `A i` of
degree `< M * q`, not all zero, such that `∑ i, A i * F_poly i = 0`. -/
theorem exists_sum_mul_eq_zero_of_disagree_card_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m c h M k : ℕ} {γ : ℝ}
    (hcM : (c : ℝ) < (((m : ℝ) - 1 - m * γ) / m) * M)
    {r : Fin m → F → F}
    (hr : ((Finset.univ.filter fun α : F ↦ ∃ i j : Fin m, r i α ≠ r j α).card : ℝ) ≤
      γ * Fintype.card F)
    {F_poly : Fin m → F[X]} (hdeg : ∀ i, (F_poly i).natDegree < c * Fintype.card F)
    (htw : ∀ i, IsTwistedPseudopoly F (r i) h M (F_poly i))
    (hk : (M : ℝ) / (((m : ℝ) - 1 - m * γ) * M - m * c) * (h + 1) < k) :
    ∃ A : Fin m → F[X], (∃ i, A i ≠ 0) ∧ (∀ i, pdeg F (A i) ≤ k) ∧
      (∀ i, (A i).natDegree < M * Fintype.card F) ∧ ∑ i, A i * F_poly i = 0 := by
  classical
  set q := Fintype.card F
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  let D_set : Finset F := Finset.univ.filter fun α : F ↦ ∃ i j : Fin m, r i α ≠ r j α
  have hγ0 : 0 ≤ γ := by nlinarith only [hr, (Nat.cast_nonneg D_set.card : (0 : ℝ) ≤ _), hqpos]
  have hm2 : 2 ≤ m := by
    by_contra hm; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m ≤ 1) with rfl | rfl
    · simp only [Nat.cast_zero, zero_sub, zero_mul, sub_zero] at hcM
      linarith [show (0 : ℝ) ≤ c from Nat.cast_nonneg c]
    · simp only [Nat.cast_one, sub_self, zero_sub, one_mul, div_one] at hcM
      have hneg : -γ * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg M)
      linarith [show (0 : ℝ) ≤ c from Nat.cast_nonneg c]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcm_lt : (m : ℝ) * c < ((m : ℝ) - 1 - m * γ) * M := by
    have h1 := mul_lt_mul_of_pos_right hcM hmpos
    have h2 : (((m : ℝ) - 1 - m * γ) / m * M) * m = ((m : ℝ) - 1 - m * γ) * M := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hmpos.ne']
    linarith
  have hnum_pos : 0 < ((m : ℝ) - 1 - m * γ) * M := by
    linarith [mul_nonneg hmpos.le (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hMpos : 0 < M := by by_contra hM0; simp [show M = 0 by omega] at hnum_pos
  have hdenom_pos : 0 < ((m : ℝ) - 1 - m * γ) * M - m * c := by linarith
  have hk_mul : (M : ℝ) * (h + 1) < (((m : ℝ) - 1 - m * γ) * M - m * c) * k := by
    have h1 := mul_lt_mul_of_pos_left hk hdenom_pos
    have h2 : (((m : ℝ) - 1 - m * γ) * M - m * c) *
        ((M : ℝ) / (((m : ℝ) - 1 - m * γ) * M - m * c) * (h + 1)) = (M : ℝ) * (h + 1) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hdenom_pos.ne']
    linarith
  have hcM_lt : c < M := by
    have h2 : ((m : ℝ) - 1 - m * γ) * M ≤ (m : ℝ) * M := by
      calc ((m : ℝ) - 1 - m * γ) * M = m * M - (1 + m * γ) * M := by ring
        _ ≤ m * M := sub_le_self _ (mul_nonneg (by nlinarith only [hmpos, hγ0]) (Nat.cast_nonneg M))
    exact_mod_cast lt_of_mul_lt_mul_left (hcm_lt.trans_le h2) hmpos.le
  by_cases hqk : q ≤ k
  · let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    by_cases hF0 : F_poly i0 = 0
    · refine ⟨Pi.single i0 1, ⟨i0, by simp⟩, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · by_cases hi : i = i0
        · subst hi; rw [Pi.single_eq_same, ← C_1, pdeg_C]; exact Nat.zero_le k
        · simp [hi]
      · have hMq : 0 < M * q := Nat.mul_pos hMpos Fintype.card_pos
        by_cases hi : i = i0 <;> simp [hi, hMq]
      · rw [Finset.sum_eq_single i0]
        · simp [hF0]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i0) h
    · let A : Fin m → F[X] :=
        fun i ↦ if i = i1 then -F_poly i0 else if i = i0 then F_poly i1 else 0
      refine ⟨A, ⟨i1, by simp [A, hF0]⟩,
        fun i ↦ (pdeg_lt_card F (A i)).le.trans hqk, fun i ↦ ?_, ?_⟩
      · dsimp only [A]; split_ifs
        · rw [natDegree_neg]
          exact (hdeg i0).trans (Nat.mul_lt_mul_of_pos_right hcM_lt Fintype.card_pos)
        · exact (hdeg i1).trans (Nat.mul_lt_mul_of_pos_right hcM_lt Fintype.card_pos)
        · simpa using Nat.mul_pos hMpos Fintype.card_pos
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase i0).erase i1, A x * F_poly x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            rw [Finset.mem_erase] at hx; simp [A, hx.1, (Finset.mem_erase.mp hx.2).1]
        rw [hrest, add_zero]; simp [A, hi01]; ring
  · have hkq : k < q := Nat.lt_of_not_ge hqk
    let G_set : Finset F := Finset.univ.filter fun α : F ↦ ∀ i j : Fin m, r i α = r j α
    have hsplit_card : G_set.card + D_set.card = q := by
      have hdisj : Disjoint G_set D_set := by
        rw [Finset.disjoint_filter]; intro α _ hG ⟨i, j, hne⟩; exact hne (hG i j)
      have hunion : G_set ∪ D_set = Finset.univ := by
        ext α; simp only [G_set, D_set, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases hα : ∀ i j : Fin m, r i α = r j α; · exact Or.inl hα
        · push Not at hα; exact Or.inr hα
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hG_real : (1 - γ) * q ≤ G_set.card := by
      have hcard_cast : (G_set.card : ℝ) + D_set.card = q := by exact_mod_cast hsplit_card
      linarith
    have hG_lower : ((1 - γ) * M - c) * q ≤ (G_set.card * M : ℝ) - c * q := by
      have := mul_le_mul_of_nonneg_right hG_real (Nat.cast_nonneg M : (0 : ℝ) ≤ M); linarith
    have h_m_lower : (M : ℝ) + (((m : ℝ) - 1 - m * γ) * M - m * c) =
        m * ((1 - γ) * M - c) := by ring
    have hc_le_GM : c * q < G_set.card * M := by
      have h1 : (0 : ℝ) < ((1 - γ) * M - c) * q := by
        have : 0 < m * ((1 - γ) * M - c) := by linarith
        nlinarith only [this, hmpos, hqpos]
      exact_mod_cast (by linarith : (c * q : ℝ) < G_set.card * M)
    set L : ℕ := G_set.card * M - c * q
    have hL1 : 1 ≤ L := by omega
    have hL_real : ((1 - γ) * M - c) * q ≤ L := by
      have hLc : (L : ℝ) = G_set.card * M - c * q := by
        rw [Nat.cast_sub hc_le_GM.le, Nat.cast_mul, Nat.cast_mul]
      linarith
    have hdim : M * (h + k + 1) * q < m * L * (k + 1) := by
      have hk1 : (1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_pos k
      have hreal : (M * (h + k + 1) * q : ℝ) < m * L * (k + 1) := by
        calc (M * (h + k + 1) * q : ℝ) = (M * (k + 1) + M * (h + 1) - M) * q := by ring
          _ < (M * (k + 1) + (((m : ℝ) - 1 - m * γ) * M - m * c) * k) * q := by
            nlinarith only [hk_mul, hqpos, show (0 : ℝ) < M by exact_mod_cast hMpos]
          _ ≤ (M * (k + 1) + (((m : ℝ) - 1 - m * γ) * M - m * c) * (k + 1)) * q := by
            nlinarith only [hdenom_pos, hqpos]
          _ = m * ((1 - γ) * M - c) * q * (k + 1) := by rw [← h_m_lower]; ring
          _ ≤ m * L * (k + 1) := by
            have : m * ((1 - γ) * M - c) * q ≤ m * (L : ℝ) := by nlinarith only [hL_real, hmpos]
            nlinarith only [this, hk1]
      exact_mod_cast hreal
    have hU_exists : ∀ i : Fin m, ∀ l : ℕ, ∃ U : F[X], l < M →
        U.natDegree ≤ h ∧ ∀ α : F, (pseudoDeriv F l (F_poly i)).eval α = r i α * U.eval α :=
      fun i l ↦ if hl : l < M then let ⟨U, h1, h2⟩ := htw i l hl; ⟨U, fun _ ↦ ⟨h1, h2⟩⟩
      else ⟨0, fun hlt ↦ absurd hlt hl⟩
    choose U hU_spec using hU_exists
    obtain ⟨A, hAnz, hApdeg, hAdeg, hlin⟩ :=
      exists_fin_baseLambda_linear_vanish hL1 hkq U (fun i l hl ↦ (hU_spec i l hl).1) hdim
    have hL_le_Mq : L ≤ M * q := by
      have hGq : G_set.card ≤ q := by simpa [q] using Finset.card_le_univ G_set
      have : G_set.card * M ≤ M * q := by nlinarith only [hGq]
      omega
    refine ⟨A, hAnz, hApdeg, fun i ↦ (hAdeg i).trans_le hL_le_Mq, ?_⟩
    set P := ∑ i : Fin m, A i * F_poly i
    have hPdeg : P.natDegree < G_set.card * M := by
      refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i _ ↦ ?_⟩; dsimp only [Function.comp_def]
      exact (natDegree_mul_le).trans_lt (by have := hAdeg i; have := hdeg i; omega)
    refine eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt
      (fun α hα l hl ↦ ?_) hPdeg
    rw [← eval_pseudoDeriv]
    have hα_eq : ∀ i j : Fin m, r i α = r j α := (Finset.mem_filter.mp hα).2
    let i0 : Fin m := ⟨0, by omega⟩
    have hsum_eval : (pseudoDeriv F l P).eval α =
        r i0 α * (∑ i : Fin m, ∑ ab ∈ Finset.antidiagonal l,
          pseudoDeriv F ab.1 (A i) * U i ab.2).eval α := by
      dsimp only [P]; rw [pseudoDeriv_sum, ← coe_evalRingHom, map_sum, coe_evalRingHom]
      simp_rw [eval_pseudoDeriv_mul]
      rw [← coe_evalRingHom, map_sum, coe_evalRingHom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← coe_evalRingHom, map_sum, coe_evalRingHom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
      rw [(hU_spec i ab.2 (by omega)).2 α, hα_eq i i0, eval_mul]; ring
    rw [hsum_eval, hlin l hl, eval_zero, mul_zero]

/-- **Impure two-polynomial twisted relation**: given nonzero `r₁`- and `r₂`-twisted
`(h, M)`-pseudopolynomials `P, Q` of degree `< c * q` with `hammingDist r₁ r₂ ≤ γ * q`,
`c < (1 - 2 * γ) * M / 2`, and `M / ((1 - 2 * γ) * M - 2 * c) * (h + 1) < k`, there exist
nonzero `k`-pseudopolynomials `A, B` of degree `< M * q` with `A * P = B * Q`. -/
theorem exists_pseudopoly_eq_mul_of_hammingDist_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {c h M k : ℕ} {γ : ℝ}
    (hcM : (c : ℝ) < (1 - 2 * γ) * M / 2)
    {r₁ r₂ : F → F} (hr : (hammingDist r₁ r₂ : ℝ) ≤ γ * Fintype.card F)
    {P Q : F[X]} (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPdeg : P.natDegree < c * Fintype.card F)
    (hQdeg : Q.natDegree < c * Fintype.card F)
    (hPtw : IsTwistedPseudopoly F r₁ h M P) (hQtw : IsTwistedPseudopoly F r₂ h M Q)
    (hk : (M : ℝ) / ((1 - 2 * γ) * M - 2 * c) * (h + 1) < k) :
    ∃ A B : F[X], A ≠ 0 ∧ B ≠ 0 ∧ pdeg F A ≤ k ∧ pdeg F B ≤ k ∧
      A.natDegree < M * Fintype.card F ∧ B.natDegree < M * Fintype.card F ∧ A * P = B * Q := by
  let r : Fin 2 → F → F := ![r₁, r₂]; let F_poly : Fin 2 → F[X] := ![P, -Q]
  have hdis_sub : (Finset.univ.filter fun α : F ↦ ∃ i j : Fin 2, r i α ≠ r j α) ⊆
      Finset.univ.filter fun α : F ↦ r₁ α ≠ r₂ α := by
    intro α hα; rw [Finset.mem_filter] at hα ⊢; refine ⟨Finset.mem_univ α, ?_⟩
    obtain ⟨i, j, hij⟩ := hα.2
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hij
    · exact Ne.symm hij
    · exact False.elim (hij rfl)
  have hr' : ((Finset.univ.filter fun α : F ↦ ∃ i j : Fin 2, r i α ≠ r j α).card : ℝ) ≤
      γ * Fintype.card F := by
    rw [hammingDist_eq_card_filter_ne] at hr
    exact (Nat.cast_le.mpr (Finset.card_le_card hdis_sub)).trans hr
  have hcM' : (c : ℝ) < (((2 : ℕ) : ℝ) - 1 - (2 : ℕ) * γ) / (2 : ℕ) * M := by
    rw [show (((2 : ℕ) : ℝ) - 1 - (2 : ℕ) * γ) / (2 : ℕ) * M = (1 - 2 * γ) * M / 2 by
      norm_num; ring]
    exact hcM
  have hk' : (M : ℝ) / ((((2 : ℕ) : ℝ) - 1 - (2 : ℕ) * γ) * M - (2 : ℕ) * c) * (h + 1) < k := by
    rw [show (((2 : ℕ) : ℝ) - 1 - (2 : ℕ) * γ) * M - (2 : ℕ) * c =
      (1 - 2 * γ) * M - 2 * c by norm_num]
    exact hk
  obtain ⟨A, ⟨i0, hi0⟩, hpdeg, hAdeg, hsum⟩ := exists_sum_mul_eq_zero_of_disagree_card_le
    (r := r) (F_poly := F_poly) hcM' hr'
    (fun i ↦ by
      fin_cases i
      · exact hPdeg
      · simpa [F_poly] using hQdeg)
    (fun i ↦ by
      fin_cases i
      · exact hPtw
      · simpa [r, F_poly] using hQtw.neg) hk'
  have hrel : A 0 * P = A 1 * Q := by
    rw [Fin.sum_univ_two] at hsum; change A 0 * P + A 1 * (-Q) = 0 at hsum; linear_combination hsum
  have hnz : A 0 ≠ 0 ∧ A 1 ≠ 0 := by
    rcases (match i0, hi0 with
      | ⟨0, _⟩, h => Or.inl h
      | ⟨1, _⟩, h => Or.inr h : A 0 ≠ 0 ∨ A 1 ≠ 0) with h0 | h1
    · exact ⟨h0, fun h1 ↦ (mul_ne_zero h0 hP0) (by rw [h1, zero_mul] at hrel; exact hrel)⟩
    · exact ⟨fun h0 ↦ (mul_ne_zero h1 hQ0) (by rw [h0, zero_mul] at hrel; exact hrel.symm), h1⟩
  exact ⟨A 0, A 1, hnz.1, hnz.2, hpdeg 0, hpdeg 1, hAdeg 0, hAdeg 1, hrel⟩

/-- **Pure multi-polynomial twisted relation**: given `m` `r`-twisted `(h, M)`-pseudopolynomials
`F_poly i` of degree `< c * q` with `c < ((m - 1) / m) * M` and
`M / ((m - 1) * M - m * c) * (h + 1) < k`, there exist `k`-pseudopolynomials `A i` of degree
`< M * q`, not all zero, such that `∑ i, A i * F_poly i = 0`. -/
theorem exists_sum_mul_eq_zero_of_isTwistedPseudopoly {F : Type*} [Field F] [Fintype F]
    {m c h M k : ℕ} (hcM : (c : ℝ) < ((m - 1 : ℝ) / m) * M)
    {r : F → F} {F_poly : Fin m → F[X]}
    (hdeg : ∀ i, (F_poly i).natDegree < c * Fintype.card F)
    (htw : ∀ i, IsTwistedPseudopoly F r h M (F_poly i))
    (hk : (M : ℝ) / (((m : ℝ) - 1) * M - m * c) * (h + 1) < k) :
    ∃ A : Fin m → F[X], (∃ i, A i ≠ 0) ∧ (∀ i, pdeg F (A i) ≤ k) ∧
      (∀ i, (A i).natDegree < M * Fintype.card F) ∧ ∑ i, A i * F_poly i = 0 := by
  classical
  exact exists_sum_mul_eq_zero_of_disagree_card_le (γ := 0) (by simpa using hcM)
    (by simp) hdeg htw (by simpa using hk)

/-- **Pure two-polynomial twisted relation**: given nonzero `r`-twisted `(h, M)`-pseudopolynomials
`P, Q` of degree `< c * q` with `c < M / 2` and `M / (M - 2 * c) * (h + 1) < k`, there exist
nonzero `k`-pseudopolynomials `A, B` of degree `< M * q` with `A * P = B * Q`. -/
theorem exists_pseudopoly_eq_mul_of_isTwistedPseudopoly {F : Type*} [Field F] [Fintype F]
    {c h M k : ℕ} (hcM : (c : ℝ) < (M : ℝ) / 2)
    {r : F → F} {P Q : F[X]} (hP0 : P ≠ 0) (hQ0 : Q ≠ 0)
    (hPdeg : P.natDegree < c * Fintype.card F)
    (hQdeg : Q.natDegree < c * Fintype.card F)
    (hPtw : IsTwistedPseudopoly F r h M P) (hQtw : IsTwistedPseudopoly F r h M Q)
    (hk : (M : ℝ) / ((M : ℝ) - 2 * c) * (h + 1) < k) :
    ∃ A B : F[X], A ≠ 0 ∧ B ≠ 0 ∧ pdeg F A ≤ k ∧ pdeg F B ≤ k ∧
      A.natDegree < M * Fintype.card F ∧ B.natDegree < M * Fintype.card F ∧ A * P = B * Q := by
  classical
  exact exists_pseudopoly_eq_mul_of_hammingDist_le (γ := 0) (by simpa using hcM)
    (by simp) hP0 hQ0 hPdeg hQdeg hPtw hQtw (by simpa using hk)

end TwistedRelations

end Papers.arxiv_2601_07137
