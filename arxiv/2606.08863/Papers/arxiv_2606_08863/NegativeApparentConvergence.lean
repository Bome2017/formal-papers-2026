module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Monotone convergence
   theorems equivalent to Markov's principle", arXiv:2606.08863,
   https://arxiv.org/abs/2606.08863. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08863.ProvisionalConvergence

import Mathlib.Data.Nat.Find

/-!
# Negative and Apparent Convergence to Zero, Markov's Principle, and Anti-Specker

This module formalizes lines 274–428 of Douglas S. Bridges, *"Monotone convergence theorems
equivalent to Markov's principle"* (`arXiv:2606.08863`), on `BishopReal` under standard Lean
axioms (strictly constructively, without `Classical.choice`).

## Main declarations

- `IsNegativelyConvergentZero`, `exists_strictMono_abs_gt_iff_forall_exists_ge`,
  `isNegativelyConvergentZero_iff_not_forall_exists_ge`, `isNegativelyConvergentZero_equiv_congr`,
  `isNegativelyConvergentZero_shift_iff`: negative convergence to `0`, constructive cofinal
  equivalence, congruence, and shift invariance.
- `IsNegativelyConvergentZero.isProvisionallyConvergentZero`: negative implies provisional
  convergence to `0`.
- `alternatingSignSeq`, `not_isNegativelyConvergentZero_alternatingSignSeq`,
  `isProvisionallyConvergentZero_alternatingSignSeq`,
  `exists_provisionally_not_negatively_convergent`: alternating-sign separation witness.
- `ConvergesTo.isNegativelyConvergentZero`, `convergesTo_zero_iff_isConvergent_and_negative`:
  characterization of convergence to `0` via convergence and negative convergence.
- `not_exists_strictMono_le_one_sub_pow_succ`, `isNegativelyConvergentZero_one_sub_pow_succ`,
  `MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_negative`,
  `markovPrinciple_of_negative_monotone_convergence`,
  `markovPrinciple_iff_negative_monotone_convergence`: equivalence of `MP` with negative monotone
  convergence to `0`.
- `IsApparentlyConvergentZero`, `isApparentlyConvergentZero_equiv_congr`,
  `not_isApparentlyConvergentZero_const_neg_one`,
  `isNegativelyConvergentZero_of_apparently_of_antiSpecker`,
  `IsApparentlyConvergentZero.isNegativelyConvergentZero`: apparent convergence and `AS_[0,1]`.
- `isApparentlyConvergentZero_of_isDecreasing_of_isSpeckerSeq`,
  `not_convergesTo_zero_of_isSpeckerSeq`, `not_isConvergent_of_isSpeckerSeq`,
  `ConvergesTo.isApparentlyConvergentZero`,
  `convergesTo_zero_iff_apparently_of_mp_and_antiSpecker`: Specker separation and `MP + AS_[0,1]`.
- `dyadicGeometricSeq`: concrete strictly decreasing positive sequence witness.

## Source correspondence

- `MP_and_provisional_convergence_080626.tex`:
  - Lines 274–278: `IsNegativelyConvergentZero`.
  - Proposition 3 (`\label{3005a3}`, lines 280–294):
    `IsNegativelyConvergentZero.isProvisionallyConvergentZero`.
  - Lines 302–312: `alternatingSignSeq`, `abs_alternatingSignSeq_equiv_one`,
    `not_isNegativelyConvergentZero_alternatingSignSeq`,
    `isProvisionallyConvergentZero_alternatingSignSeq`,
    `exists_provisionally_not_negatively_convergent`.
  - Proposition 4 (`\label{3005a1}`, lines 314–324): `ConvergesTo.isNegativelyConvergentZero`,
    `convergesTo_zero_iff_isConvergent_and_negative`.
  - Proposition 5 (`\label{3005a2}`, lines 326–349): `not_exists_strictMono_le_one_sub_pow_succ`,
    `isNegativelyConvergentZero_one_sub_pow_succ`,
    `MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_negative`,
    `markovPrinciple_of_negative_monotone_convergence`,
    `markovPrinciple_iff_negative_monotone_convergence`.
  - Lines 368–371: `IsApparentlyConvergentZero`, `not_isApparentlyConvergentZero_const_neg_one`.
  - Proposition 6 (`\label{1207a1}`, lines 373–399):
    `isNegativelyConvergentZero_of_apparently_of_antiSpecker`,
    `IsApparentlyConvergentZero.isNegativelyConvergentZero`.
  - Lines 407–410: `isApparentlyConvergentZero_of_isDecreasing_of_isSpeckerSeq`,
    `not_convergesTo_zero_of_isSpeckerSeq`, `not_isConvergent_of_isSpeckerSeq`.
  - Corollary 1 (`\label{1207a1a}`, lines 415–427): `ConvergesTo.isApparentlyConvergentZero`,
    `convergesTo_zero_iff_apparently_of_mp_and_antiSpecker`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08863

open PaperLib
open BishopReal
open scoped BishopReal BishopRat

/-! ### Private constructive arithmetic and pairing helpers -/

private theorem add_sub_cancel_equiv (a b : BishopReal) : b + (a - b) ≈ a := by
  rw [BishopReal.add_comm b (a - b), BishopReal.sub_eq_add_neg]
  exact equiv_trans (add_assoc_equiv a (-b) b)
    (equiv_trans (add_equiv_congr_right (neg_add_cancel_equiv b)) (add_zero_equiv a))

private theorem sub_add_cancel_equiv (a b : BishopReal) : (a - b) + b ≈ a := by
  rw [BishopReal.add_comm (a - b) b]; exact add_sub_cancel_equiv a b

private theorem one_sub_one_sub_equiv (u : BishopReal) : 1 - (1 - u) ≈ u := by
  have h : (1 : BishopReal) - (1 - u) ≈ (1 - 1) + u := by
    rw [BishopReal.sub_eq_add_neg 1 (1 - u), BishopReal.sub_eq_add_neg 1 u, BishopReal.neg_add,
      BishopReal.neg_neg, BishopReal.sub_eq_add_neg]
    exact equiv_symm (add_assoc_equiv 1 (-1) u)
  exact equiv_trans h (equiv_trans (add_equiv_congr_left (sub_self_equiv 1)) (zero_add_equiv u))

private theorem abs_le_add_abs_sub (u t : BishopReal) : u.abs ≤ (u - t).abs + t.abs :=
  (le_equiv_congr (abs_equiv_congr (sub_add_cancel_equiv u t)) (equiv_refl _)).mp
    (abs_add_le (u - t) t)

private theorem strictMono_id_le {idx : Nat → Nat} (hmono : StrictMono idx) (k : Nat) :
    k ≤ idx k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (hmono (Nat.lt_succ_self j)))

private def triSum : Nat → Nat | 0 => 0 | n + 1 => triSum n + (n + 1)

private def unpairTri : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 => match unpairTri k with | (0, b) => (b + 1, 0) | (a + 1, b) => (a, b + 1)

private theorem unpairTri_triSum_add (s b : Nat) (hb : b ≤ s) :
    unpairTri (triSum s + b) = (s - b, b) := by
  induction s generalizing b with
  | zero => obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb; rfl
  | succ s ih =>
    induction b with
    | zero =>
      change unpairTri ((triSum s + s) + 1) = (s + 1, 0)
      rw [unpairTri, ih s (Nat.le_refl s), Nat.sub_self]
    | succ b ihb =>
      have hbs : b ≤ s := Nat.le_of_succ_le_succ hb
      rw [Nat.succ_sub_succ]
      change unpairTri ((triSum (s + 1) + b) + 1) = (s - b, b + 1)
      rw [unpairTri, ihb (Nat.le_succ_of_le hbs), Nat.succ_sub hbs]

private def pairTri (n m : Nat) : Nat := triSum (n + m) + m

private theorem unpairTri_pairTri (n m : Nat) : unpairTri (pairTri n m) = (n, m) := by
  dsimp only [pairTri]
  rw [unpairTri_triSum_add (n + m) m (Nat.le_add_left m n), Nat.add_sub_cancel]

private theorem strictMono_of_lt_succ {f : Nat → Nat} (hf : ∀ k, f k < f (k + 1)) :
    StrictMono f := by
  intro a b hab
  induction b with
  | zero => exact absurd hab (Nat.not_lt_zero a)
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with h | rfl
    · exact Nat.lt_trans (ih h) (hf b)
    · exact hf a

/-! ### Negative convergence to `0` and constructive cofinal equivalence -/

/-- A sequence `x : Nat → BishopReal` is negatively convergent to `0` if for every `ε > 0`
there is no strictly increasing subsequence along which `ε < (x (idx k)).abs`. -/
def IsNegativelyConvergentZero (x : Nat → BishopReal) : Prop :=
  ∀ ε : BishopReal, 0 < ε → ¬ (∃ idx : Nat → Nat, StrictMono idx ∧ ∀ k : Nat, ε < (x (idx k)).abs)

/-- Definitional expansion of `IsNegativelyConvergentZero`. -/
theorem isNegativelyConvergentZero_def (x : Nat → BishopReal) :
    IsNegativelyConvergentZero x = (∀ ε : BishopReal, 0 < ε →
      ¬ (∃ idx : Nat → Nat, StrictMono idx ∧ ∀ k : Nat, ε < (x (idx k)).abs)) := by rfl

/-- Logical characterization of `IsNegativelyConvergentZero`. -/
@[simp, grind =] theorem isNegativelyConvergentZero_iff {x : Nat → BishopReal} :
    IsNegativelyConvergentZero x ↔ ∀ ε : BishopReal, 0 < ε →
      ¬ (∃ idx : Nat → Nat, StrictMono idx ∧ ∀ k : Nat, ε < (x (idx k)).abs) := by rfl

private def nextGeAbsGt {x : Nat → BishopReal} {ε : BishopReal}
    (h : ∀ N : Nat, ∃ n ≥ N, ε < (x n).abs) (N : Nat) :
    { n : Nat // N ≤ n ∧ ε < (x n).abs } :=
  let P : Nat → Prop := fun p ↦
    N ≤ (unpairTri p).1 ∧ BishopRat.twoMulHalfPow (unpairTri p).2 <
      (x (unpairTri p).1).abs.seq (unpairTri p).2 - ε.seq (unpairTri p).2
  let instP : DecidablePred P := fun _ ↦
    @instDecidableAnd _ _ (Nat.decLe _ _) (BishopRat.decidableLT _ _)
  have hex : ∃ p : Nat, P p := by
    obtain ⟨n, hn, m, hm⟩ := h N; refine ⟨pairTri n m, ?_⟩
    dsimp only [P]; rw [unpairTri_pairTri]; exact ⟨hn, hm⟩
  let p := @Nat.find P instP hex; have hp : P p := @Nat.find_spec P instP hex
  ⟨(unpairTri p).1, hp.1, (unpairTri p).2, hp.2⟩

private def strictMonoIdxOfCofinal {x : Nat → BishopReal} {ε : BishopReal}
    (h : ∀ N : Nat, ∃ n ≥ N, ε < (x n).abs) : Nat → Nat
  | 0 => (nextGeAbsGt h 0).1
  | k + 1 => (nextGeAbsGt h (strictMonoIdxOfCofinal h k + 1)).1

private theorem strictMonoIdxOfCofinal_strictMono {x : Nat → BishopReal} {ε : BishopReal}
    (h : ∀ N : Nat, ∃ n ≥ N, ε < (x n).abs) : StrictMono (strictMonoIdxOfCofinal h) := by
  refine strictMono_of_lt_succ fun k ↦ ?_
  change strictMonoIdxOfCofinal h k < (nextGeAbsGt h (strictMonoIdxOfCofinal h k + 1)).1
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (nextGeAbsGt h (strictMonoIdxOfCofinal h k + 1)).2.1

private theorem strictMonoIdxOfCofinal_gt {x : Nat → BishopReal} {ε : BishopReal}
    (h : ∀ N : Nat, ∃ n ≥ N, ε < (x n).abs) (k : Nat) :
    ε < (x (strictMonoIdxOfCofinal h k)).abs := by
  cases k with
  | zero => exact (nextGeAbsGt h 0).2.2
  | succ j => exact (nextGeAbsGt h (strictMonoIdxOfCofinal h j + 1)).2.2

/-- Constructive equivalence between existence of a strictly increasing subsequence satisfying
`ε < (x (idx k)).abs` and cofinality `∀ N, ∃ n ≥ N, ε < (x n).abs`, extracted via bounded
decidable search without non-constructive choice. -/
theorem exists_strictMono_abs_gt_iff_forall_exists_ge {x : Nat → BishopReal} {ε : BishopReal} :
    (∃ idx : Nat → Nat, StrictMono idx ∧ ∀ k : Nat, ε < (x (idx k)).abs) ↔
      (∀ N : Nat, ∃ n ≥ N, ε < (x n).abs) :=
  ⟨fun ⟨idx, hmono, hgt⟩ N ↦ ⟨idx N, strictMono_id_le hmono N, hgt N⟩,
   fun h ↦ ⟨strictMonoIdxOfCofinal h, strictMonoIdxOfCofinal_strictMono h,
     strictMonoIdxOfCofinal_gt h⟩⟩

/-- Cofinal characterization of `IsNegativelyConvergentZero`: `x` is negatively convergent to `0`
iff for every `ε > 0` it is impossible that `ε < (x n).abs` holds cofinally. -/
theorem isNegativelyConvergentZero_iff_not_forall_exists_ge {x : Nat → BishopReal} :
    IsNegativelyConvergentZero x ↔
      ∀ ε : BishopReal, 0 < ε → ¬ (∀ N : Nat, ∃ n ≥ N, ε < (x n).abs) := by
  rw [isNegativelyConvergentZero_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦
    not_congr exists_strictMono_abs_gt_iff_forall_exists_ge

private theorem isNegativelyConvergentZero_of_equiv {x y : Nat → BishopReal}
    (hxy : ∀ n, x n ≈ y n) (hx : IsNegativelyConvergentZero x) :
    IsNegativelyConvergentZero y := by
  rw [isNegativelyConvergentZero_iff] at hx ⊢
  rintro ε hε ⟨idx, hmono, hgt⟩
  exact hx ε hε ⟨idx, hmono, fun k ↦
    (lt_equiv_congr (equiv_refl ε) (abs_equiv_congr (equiv_symm (hxy (idx k))))).mp (hgt k)⟩

/-- Pointwise sequence equivalence preserves `IsNegativelyConvergentZero`. -/
theorem isNegativelyConvergentZero_equiv_congr {x y : Nat → BishopReal} (hxy : ∀ n, x n ≈ y n) :
    IsNegativelyConvergentZero x ↔ IsNegativelyConvergentZero y :=
  ⟨isNegativelyConvergentZero_of_equiv hxy,
    isNegativelyConvergentZero_of_equiv fun n ↦ equiv_symm (hxy n)⟩

/-- Shifting a sequence by `k` preserves `IsNegativelyConvergentZero`. -/
theorem isNegativelyConvergentZero_shift_iff (x : Nat → BishopReal) (k : Nat) :
    IsNegativelyConvergentZero (fun n ↦ x (n + k)) ↔ IsNegativelyConvergentZero x := by
  rw [isNegativelyConvergentZero_iff_not_forall_exists_ge,
    isNegativelyConvergentZero_iff_not_forall_exists_ge]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ not_congr ⟨fun h N ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨m, hmN, hm_gt⟩ := h N; exact ⟨m + k, Nat.le_trans hmN (Nat.le_add_right m k), hm_gt⟩
  · obtain ⟨n, hn, hn_gt⟩ := h (M + k); refine ⟨n - k, Nat.le_sub_of_add_le hn, ?_⟩
    rwa [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left k M) hn)]

/-! ### Negative convergence implies provisional convergence -/

/-- Every sequence negatively convergent to `0` is provisionally convergent to `0`. -/
theorem IsNegativelyConvergentZero.isProvisionallyConvergentZero {x : Nat → BishopReal}
    (hx : IsNegativelyConvergentZero x) : IsProvisionallyConvergentZero x := by
  rw [isProvisionallyConvergentZero_iff]
  intro t ε _ _ ⟨N, hN⟩ hlt
  refine isNegativelyConvergentZero_iff.mp hx (t.abs - ε) (sub_pos_iff_lt.mpr hlt)
    ⟨fun k ↦ N + k, fun _ _ h ↦ Nat.add_lt_add_left h N, fun k ↦ ?_⟩
  have h1 : (t - x (N + k)).abs < ε := by
    rw [BishopReal.abs_sub_comm]; exact hN (N + k) (Nat.le_add_right N k)
  have htri : t.abs < ε + (x (N + k)).abs :=
    lt_of_le_of_lt (abs_le_add_abs_sub t (x (N + k))) (BishopReal.add_lt_add_right h1 _)
  have hsub : (t.abs - ε) + ε < (x (N + k)).abs + ε := by
    rw [BishopReal.add_comm (x (N + k)).abs ε]
    exact (lt_equiv_congr (equiv_symm (sub_add_cancel_equiv t.abs ε)) (equiv_refl _)).mp htri
  exact (add_lt_add_iff_right (t.abs - ε) (x (N + k)).abs ε).mp hsub

/-! ### Alternating-sign counterexample separating provisional and negative convergence -/

/-- Alternating unit-magnitude sequence `1, -1, 1, -1, …` in `BishopReal`. -/
def alternatingSignSeq (n : Nat) : BishopReal := if n % 2 = 0 then 1 else -1

/-- Definitional expansion of `alternatingSignSeq`. -/
theorem alternatingSignSeq_def :
    alternatingSignSeq = fun n ↦ if n % 2 = 0 then 1 else -1 := by rfl

/-- Evaluation simp lemma for `alternatingSignSeq`. -/
@[simp] theorem alternatingSignSeq_apply (n : Nat) :
    alternatingSignSeq n = if n % 2 = 0 then 1 else -1 := by rfl

/-- Every term of `alternatingSignSeq` has absolute value equivalent to `1`. -/
theorem abs_alternatingSignSeq_equiv_one (n : Nat) : (alternatingSignSeq n).abs ≈ 1 := by
  rw [alternatingSignSeq_apply]; split_ifs
  · rw [BishopReal.abs_one]; exact equiv_refl 1
  · rw [BishopReal.abs_neg, BishopReal.abs_one]; exact equiv_refl 1

/-- The alternating sequence `alternatingSignSeq` is not negatively convergent to `0`. -/
theorem not_isNegativelyConvergentZero_alternatingSignSeq :
    ¬ IsNegativelyConvergentZero alternatingSignSeq := by
  intro hneg
  refine isNegativelyConvergentZero_iff.mp hneg half half_pos ⟨id, strictMono_id, fun k ↦ ?_⟩
  exact (lt_equiv_congr (equiv_refl half)
    (equiv_symm (abs_alternatingSignSeq_equiv_one k))).mp half_lt_one

/-- The alternating sequence `alternatingSignSeq` is provisionally convergent to `0`. -/
theorem isProvisionallyConvergentZero_alternatingSignSeq :
    IsProvisionallyConvergentZero alternatingSignSeq := by
  rw [isProvisionallyConvergentZero_iff]
  intro t ε _ _ ⟨N, hN⟩
  have h1 : (t - 1).abs < ε := by
    have h := hN (2 * N) (Nat.le_mul_of_pos_left N (by decide))
    rw [alternatingSignSeq_apply] at h; split_ifs at h with hmod
    · rw [BishopReal.abs_sub_comm]; exact h
    · exact absurd (Nat.mul_mod_right 2 N) hmod
  have h2 : (1 + t).abs < ε := by
    have h := hN (2 * N + 1) (Nat.le_succ_of_le (Nat.le_mul_of_pos_left N (by decide)))
    rw [alternatingSignSeq_apply] at h; split_ifs at h with hmod
    · have hmod1 : (2 * N + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
      rw [hmod1] at hmod; exact absurd hmod (by decide)
    · have heq : (-1 - t : BishopReal) = -(1 + t) := by
        rw [BishopReal.sub_eq_add_neg (-1) t, BishopReal.neg_add]
      rwa [heq, BishopReal.abs_neg] at h
  have h2t_eq : (t - 1) + (1 + t) ≈ t + t := by
    rw [BishopReal.sub_eq_add_neg]
    refine equiv_trans (add_assoc_equiv t (-1) (1 + t)) (add_equiv_congr_right ?_)
    exact equiv_trans (equiv_symm (add_assoc_equiv (-1) 1 t))
      (equiv_trans (add_equiv_congr_left (neg_add_cancel_equiv 1)) (zero_add_equiv t))
  have h2t : (t + t).abs < ε + ε :=
    lt_of_le_of_lt ((le_equiv_congr (abs_equiv_congr (equiv_symm h2t_eq)) (equiv_refl _)).mpr
      (abs_add_le (t - 1) (1 + t))) (BishopReal.add_lt_add h1 h2)
  have hlhs : (t + t).abs * half ≈ t.abs := equiv_trans
    (mul_equiv_congr_right (equiv_symm (abs_of_nonneg half_nonneg)))
    (equiv_trans (equiv_symm (abs_mul_equiv (t + t) half))
      (abs_equiv_congr (equiv_trans (add_mul_equiv t t half) (mul_half_add_mul_half_equiv t))))
  have hrhs : (ε + ε) * half ≈ ε :=
    equiv_trans (add_mul_equiv ε ε half) (mul_half_add_mul_half_equiv ε)
  exact le_of_lt ((lt_equiv_congr hlhs hrhs).mp (mul_lt_mul_of_pos_right h2t half_pos))

/-- There exists a sequence in `BishopReal` that is provisionally convergent to `0` yet not
negatively convergent to `0`. -/
theorem exists_provisionally_not_negatively_convergent :
    ∃ x : Nat → BishopReal, IsProvisionallyConvergentZero x ∧ ¬ IsNegativelyConvergentZero x :=
  ⟨alternatingSignSeq, isProvisionallyConvergentZero_alternatingSignSeq,
    not_isNegativelyConvergentZero_alternatingSignSeq⟩

/-! ### Characterization of convergence to `0` via negative convergence -/

/-- Every sequence converging to `0` is negatively convergent to `0`. -/
theorem ConvergesTo.isNegativelyConvergentZero {x : Nat → BishopReal} (hx : ConvergesTo x 0) :
    IsNegativelyConvergentZero x := by
  rw [isNegativelyConvergentZero_iff]
  rintro ε hε ⟨idx, hmono, hgt⟩
  obtain ⟨N, hN⟩ := convergesTo_iff.mp hx ε hε
  have heq : (x (idx N) - 0).abs ≈ (x (idx N)).abs := abs_equiv_congr (sub_zero_equiv (x (idx N)))
  exact lt_irrefl ε (lt_trans (hgt N)
    ((lt_equiv_congr heq (equiv_refl ε)).mp (hN (idx N) (strictMono_id_le hmono N))))

/-- A sequence in `BishopReal` converges to `0` iff it converges to a limit and is negatively
convergent to `0`. -/
theorem convergesTo_zero_iff_isConvergent_and_negative {x : Nat → BishopReal} :
    ConvergesTo x 0 ↔ IsConvergent x ∧ IsNegativelyConvergentZero x :=
  ⟨fun hx ↦ ⟨hx.isConvergent, ConvergesTo.isNegativelyConvergentZero hx⟩, fun ⟨c, n⟩ ↦
    convergesTo_zero_iff_isConvergent_and_provisional.mpr ⟨c, n.isProvisionallyConvergentZero⟩⟩

/-! ### Equivalence of Markov's principle with negative monotone convergence -/

/-- For `a ∈ [0, 1]` with `¬ (a ≈ 0)` and `ε > 0`, no strictly increasing subsequence of
`n ↦ (1 - a) ^ (n + 1)` remains everywhere bounded below by `ε`. -/
theorem not_exists_strictMono_le_one_sub_pow_succ {a : BishopReal}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne0 : ¬ (a ≈ 0)) {ε : BishopReal} (hε : 0 < ε) :
    ¬ (∃ idx : Nat → Nat, StrictMono idx ∧ ∀ k : Nat, ε ≤ (1 - a) ^ (idx k + 1)) := by
  rintro ⟨idx, hmono, hle⟩
  refine hne0 (equiv_of_not_apart fun hap ↦ ?_)
  have hr_nonneg : 0 ≤ 1 - a := sub_nonneg_iff_le.mpr ha1
  have hr_lt1 : 1 - a < 1 := sub_pos_iff_lt.mp
    ((lt_equiv_congr (equiv_refl 0) (equiv_symm (one_sub_one_sub_equiv a))).mp
      (hap.resolve_left ha0))
  obtain ⟨N, hN⟩ := convergesTo_iff.mp (convergesTo_pow_succ_zero hr_nonneg hr_lt1) ε hε
  have habs_eq : ((1 - a) ^ (idx N + 1) - 0).abs ≈ (1 - a) ^ (idx N + 1) :=
    equiv_trans (abs_equiv_congr (sub_zero_equiv _))
      (abs_of_nonneg (pow_nonneg hr_nonneg (idx N + 1)))
  exact hle N ((lt_equiv_congr habs_eq (equiv_refl ε)).mp (hN (idx N) (strictMono_id_le hmono N)))

/-- For `a ∈ [0, 1]` with `¬ (a ≈ 0)`, the geometric sequence `n ↦ (1 - a) ^ (n + 1)` is
negatively convergent to `0`. -/
theorem isNegativelyConvergentZero_one_sub_pow_succ {a : BishopReal}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne0 : ¬ (a ≈ 0)) :
    IsNegativelyConvergentZero (fun n ↦ (1 - a) ^ (n + 1)) := by
  rw [isNegativelyConvergentZero_iff]
  rintro ε hε ⟨idx, hmono, hgt⟩
  exact not_exists_strictMono_le_one_sub_pow_succ ha0 ha1 hne0 hε ⟨idx, hmono, fun k ↦ le_of_lt
    ((lt_equiv_congr (equiv_refl ε) (abs_of_nonneg (pow_nonneg (sub_nonneg_iff_le.mpr ha1)
      (idx k + 1)))).mp (hgt k))⟩

/-- Under `MarkovPrinciple`, every decreasing nonnegative sequence negatively convergent to `0`
converges to `0`. -/
theorem MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_negative (hMP : MarkovPrinciple)
    {x : Nat → BishopReal} (hx_dec : IsDecreasing x) (hx_nonneg : ∀ n : Nat, 0 ≤ x n)
    (hx_neg : IsNegativelyConvergentZero x) : ConvergesTo x 0 :=
  MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_provisional hMP hx_dec hx_nonneg
    hx_neg.isProvisionallyConvergentZero

private theorem pos_of_not_equiv_zero_Icc_of_negative_monotone_convergence
    (h : ∀ x : Nat → BishopReal,
      IsDecreasing x → (∀ n : Nat, 0 ≤ x n) → IsNegativelyConvergentZero x → ConvergesTo x 0)
    {a : BishopReal} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne0 : ¬ (a ≈ 0)) : 0 < a := by
  have hr0 : 0 ≤ 1 - a := sub_nonneg_iff_le.mpr ha1
  have hr1 : 1 - a ≤ 1 :=
    (le_equiv_congr (equiv_refl _) (sub_zero_equiv 1)).mp (BishopReal.sub_le_sub (le_refl 1) ha0)
  have hlt1 : 1 - a < 1 := lt_one_of_convergesTo_pow_succ_zero hr0 hr1
    (h (fun n ↦ (1 - a) ^ (n + 1)) (isDecreasing_pow_succ hr0 hr1)
      (fun n ↦ pow_nonneg hr0 (n + 1)) (isNegativelyConvergentZero_one_sub_pow_succ ha0 ha1 hne0))
  exact (add_lt_add_iff_left 0 a 1).mp
    ((lt_equiv_congr (equiv_trans (sub_add_cancel_equiv 1 a) (equiv_symm (add_zero_equiv 1)))
      (equiv_refl (1 + a))).mp (BishopReal.add_lt_add_right hlt1 a))

/-- If every decreasing nonnegative sequence negatively convergent to `0` converges to `0`, then
`MarkovPrinciple` holds. -/
theorem markovPrinciple_of_negative_monotone_convergence
    (h : ∀ x : Nat → BishopReal,
      IsDecreasing x → (∀ n : Nat, 0 ≤ x n) → IsNegativelyConvergentZero x → ConvergesTo x 0) :
    MarkovPrinciple := by
  rw [markovPrinciple_iff_apart_zero_of_not_equiv]
  intro y hy_ne0
  obtain ⟨N, hN⟩ := exists_natCast_gt y.abs
  let M : BishopReal := ((N + 1 : Nat) : BishopReal)
  have hM_pos : 0 < M :=
    (ofRat_lt_ofRat_iff 0 _).mpr ((BishopRat.natCast_lt_iff 0 (N + 1)).mpr (Nat.succ_pos N))
  have hy_le_M : y.abs ≤ M := by
    have hcast : ((N + 1 : Nat) : BishopReal) = (N : BishopReal) + 1 := by
      rw [← ofRat_natCast (N + 1), BishopRat.natCast_add N 1, ofRat_add, ofRat_natCast]; rfl
    have hNM : (N : BishopReal) < M := by
      change (N : BishopReal) < ((N + 1 : Nat) : BishopReal); rw [hcast]
      exact (lt_equiv_congr (add_zero_equiv _) (equiv_refl _)).mp
        (BishopReal.add_lt_add_left zero_lt_one (N : BishopReal))
    exact le_of_lt (lt_trans hN hNM)
  let invM := invOfPos M hM_pos; have hinvM_pos : 0 < invM := invOfPos_pos M hM_pos
  let a := y.abs * invM
  have ha0 : 0 ≤ a := mul_nonneg (abs_nonneg y) (le_of_lt hinvM_pos)
  have ha1 : a ≤ 1 := (le_equiv_congr (equiv_refl a) (mul_invOfPos_equiv M hM_pos)).mp
    (mul_le_mul_of_nonneg_right hy_le_M (le_of_lt hinvM_pos))
  have ha_ne0 : ¬ (a ≈ 0) := fun ha_eq0 ↦ by
    have hyabs_eq0 : y.abs ≈ 0 := equiv_trans (equiv_symm (mul_one_equiv y.abs))
      (equiv_trans (mul_equiv_congr_right (equiv_symm (invOfPos_mul_equiv M hM_pos)))
        (equiv_trans (equiv_symm (mul_assoc_equiv y.abs invM M))
          (equiv_trans (mul_equiv_congr_left ha_eq0) (zero_mul_equiv M))))
    exact hy_ne0 (equiv_of_not_apart fun hap ↦ lt_irrefl 0
      ((lt_equiv_congr (equiv_refl 0) hyabs_eq0).mp ((abs_pos_iff_apart_zero y).mpr hap)))
  have ha_pos := pos_of_not_equiv_zero_Icc_of_negative_monotone_convergence h ha0 ha1 ha_ne0
  have hrhs : (y.abs * invM) * M ≈ y.abs :=
    equiv_trans (mul_assoc_equiv y.abs invM M)
      (equiv_trans (mul_equiv_congr_right (invOfPos_mul_equiv M hM_pos)) (mul_one_equiv y.abs))
  exact (abs_pos_iff_apart_zero y).mp
    ((lt_equiv_congr (zero_mul_equiv M) hrhs).mp (mul_lt_mul_of_pos_right ha_pos hM_pos))

/-- Over constructive analysis (`BISH`), Markov's principle is equivalent to the statement that
every decreasing nonnegative sequence negatively convergent to `0` converges to `0`. -/
theorem markovPrinciple_iff_negative_monotone_convergence :
    MarkovPrinciple ↔
      ∀ x : Nat → BishopReal, IsDecreasing x → (∀ n : Nat, 0 ≤ x n) →
        IsNegativelyConvergentZero x → ConvergesTo x 0 :=
  ⟨fun hMP _ hx_dec hx_nonneg hx_neg ↦
      MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_negative hMP hx_dec hx_nonneg hx_neg,
   markovPrinciple_of_negative_monotone_convergence⟩

/-! ### Apparent convergence to `0` and the anti-Specker property -/

/-- A sequence `x : Nat → BishopReal` is apparently convergent to `0` if it is decreasing,
nonnegative, and eventually bounded away from every point of the half-open interval `(0, x 0]`. -/
def IsApparentlyConvergentZero (x : Nat → BishopReal) : Prop :=
  IsDecreasing x ∧ (∀ n : Nat, 0 ≤ x n) ∧
    ∀ y : BishopReal, 0 < y → y ≤ x 0 → EventuallyBoundedAway x y

/-- Definitional expansion of `IsApparentlyConvergentZero`. -/
theorem isApparentlyConvergentZero_def (x : Nat → BishopReal) :
    IsApparentlyConvergentZero x = (IsDecreasing x ∧ (∀ n : Nat, 0 ≤ x n) ∧
      ∀ y : BishopReal, 0 < y → y ≤ x 0 → EventuallyBoundedAway x y) := by rfl

/-- Logical characterization of `IsApparentlyConvergentZero`. -/
@[simp, grind =] theorem isApparentlyConvergentZero_iff {x : Nat → BishopReal} :
    IsApparentlyConvergentZero x ↔ IsDecreasing x ∧ (∀ n : Nat, 0 ≤ x n) ∧
      ∀ y : BishopReal, 0 < y → y ≤ x 0 → EventuallyBoundedAway x y := by rfl

private theorem eventuallyBoundedAway_of_equiv {x y : Nat → BishopReal} {z : BishopReal}
    (hxy : ∀ n, x n ≈ y n) (h : EventuallyBoundedAway x z) : EventuallyBoundedAway y z := by
  obtain ⟨ε, hε, N, hN⟩ := eventuallyBoundedAway_iff.mp h
  exact eventuallyBoundedAway_iff.mpr ⟨ε, hε, N, fun n hn ↦
    (lt_equiv_congr (equiv_refl ε) (abs_equiv_congr (sub_equiv_congr_left (hxy n)))).mp
      (hN n hn)⟩

private theorem isApparentlyConvergentZero_of_equiv {x y : Nat → BishopReal}
    (hxy : ∀ n, x n ≈ y n) (hx : IsApparentlyConvergentZero x) :
    IsApparentlyConvergentZero y := by
  obtain ⟨hx_dec, hx_nonneg, hx_away⟩ := isApparentlyConvergentZero_iff.mp hx
  exact isApparentlyConvergentZero_iff.mpr
    ⟨isDecreasing_iff.mpr fun _ _ hmn ↦ (le_equiv_congr (hxy _) (hxy _)).mp
      (isDecreasing_iff.mp hx_dec hmn),
     fun n ↦ (le_equiv_congr (equiv_refl 0) (hxy n)).mp (hx_nonneg n),
     fun z hz_pos hz_le ↦ eventuallyBoundedAway_of_equiv hxy
       (hx_away z hz_pos ((le_equiv_congr (equiv_refl z) (equiv_symm (hxy 0))).mp hz_le))⟩

/-- Pointwise sequence equivalence preserves `IsApparentlyConvergentZero`. -/
theorem isApparentlyConvergentZero_equiv_congr {x y : Nat → BishopReal} (hxy : ∀ n, x n ≈ y n) :
    IsApparentlyConvergentZero x ↔ IsApparentlyConvergentZero y :=
  ⟨isApparentlyConvergentZero_of_equiv hxy,
    isApparentlyConvergentZero_of_equiv fun n ↦ equiv_symm (hxy n)⟩

/-- The constant sequence `-1` is not apparently convergent to `0`. -/
theorem not_isApparentlyConvergentZero_const_neg_one :
    ¬ IsApparentlyConvergentZero (fun _ ↦ -1) := fun h ↦
  (isApparentlyConvergentZero_iff.mp h).2.1 0
    (by simpa only [BishopReal.neg_zero] using neg_lt_neg zero_lt_one)

/-- Under the anti-Specker property `AS_[0,1]`, every decreasing nonnegative sequence apparently
convergent to `0` is negatively convergent to `0`. -/
theorem isNegativelyConvergentZero_of_apparently_of_antiSpecker (hAS : AntiSpeckerProperty)
    {x : Nat → BishopReal} (hx_dec : IsDecreasing x) (hx_nonneg : ∀ n : Nat, 0 ≤ x n)
    (hx_app : IsApparentlyConvergentZero x) : IsNegativelyConvergentZero x := by
  rw [isNegativelyConvergentZero_iff]
  rintro ε hε ⟨idx, hmono, hgt⟩
  have hgt_x : ∀ k : Nat, ε < x (idx k) := fun k ↦
    (lt_equiv_congr (equiv_refl ε) (abs_of_nonneg (hx_nonneg (idx k)))).mp (hgt k)
  have hx0_pos : 0 < x 0 :=
    lt_trans hε (lt_of_lt_of_le (hgt_x 0) (isDecreasing_iff.mp hx_dec (Nat.zero_le (idx 0))))
  let z : Nat → BishopReal := fun k ↦ x (idx k)
  have hz_pt : ∀ y, 0 ≤ y → y ≤ x 0 → EventuallyBoundedAway z y := fun y _ hy_le ↦ by
    rcases BishopReal.cotrans y hε with hy_pos | hy_lt_ε
    · exact ((isApparentlyConvergentZero_iff.mp hx_app).2.2 y hy_pos hy_le).subseq hmono
    · refine eventuallyBoundedAway_iff.mpr
        ⟨(ε - y) * half, mul_half_pos (sub_pos_iff_lt.mpr hy_lt_ε), 0, fun k _ ↦ ?_⟩
      exact lt_of_lt_of_le (mul_half_lt (sub_pos_iff_lt.mpr hy_lt_ε)) (le_trans (le_of_lt
        (BishopReal.add_lt_add_right (hgt_x k) (-y))) (le_abs_self (z k - y)))
  obtain ⟨η, hη, N, hN⟩ := uniformlyEventuallyBoundedAwayIcc_iff.mp
    (hAS.uniformlyEventuallyBoundedAwayIcc_zero_of_pos hx0_pos hz_pt)
  have hη_lt : η < (z N - z N).abs :=
    hN N (Nat.le_refl N) (z N) (hx_nonneg (idx N)) (isDecreasing_iff.mp hx_dec (Nat.zero_le _))
  exact lt_irrefl 0 (lt_trans hη ((lt_equiv_congr (equiv_refl η)
    (equiv_trans (abs_equiv_congr (sub_self_equiv (z N))) abs_zero_equiv)).mp hη_lt))

/-- Dot-notation corollary: under `AS_[0,1]`, every sequence apparently convergent to `0` is
negatively convergent to `0`. -/
theorem IsApparentlyConvergentZero.isNegativelyConvergentZero (hAS : AntiSpeckerProperty)
    {x : Nat → BishopReal} (hx : IsApparentlyConvergentZero x) : IsNegativelyConvergentZero x :=
  let h := isApparentlyConvergentZero_iff.mp hx
  isNegativelyConvergentZero_of_apparently_of_antiSpecker hAS h.1 h.2.1 hx

/-! ### Decreasing Specker sequences and characterization of convergence to `0` -/

/-- Every decreasing Specker sequence in `[0, 1]` is apparently convergent to `0`. -/
theorem isApparentlyConvergentZero_of_isDecreasing_of_isSpeckerSeq {s : Nat → BishopReal}
    (hs_dec : IsDecreasing s) (hs : IsSpeckerSeq s) : IsApparentlyConvergentZero s := by
  obtain ⟨hs_mem, hs_away⟩ := isSpeckerSeq_iff.mp hs
  exact isApparentlyConvergentZero_iff.mpr ⟨hs_dec, fun n ↦ (hs_mem n).1,
    fun y hy_pos hy_le ↦ hs_away y (le_of_lt hy_pos) (le_trans hy_le (hs_mem 0).2)⟩

/-- No Specker sequence in `[0, 1]` converges to `0`. -/
theorem not_convergesTo_zero_of_isSpeckerSeq {s : Nat → BishopReal} (hs : IsSpeckerSeq s) :
    ¬ ConvergesTo s 0 := not_convergesTo_of_eventuallyBoundedAway
  ((isSpeckerSeq_iff.mp hs).2 0 (le_refl 0) (le_of_lt zero_lt_one))

/-- No Specker sequence in `[0, 1]` is convergent in `BishopReal`. -/
theorem not_isConvergent_of_isSpeckerSeq {s : Nat → BishopReal} (hs : IsSpeckerSeq s) :
    ¬ IsConvergent s := by
  intro hconv_ex
  obtain ⟨L, hconv⟩ := isConvergent_iff.mp hconv_ex
  obtain ⟨hs_mem, hs_away⟩ := isSpeckerSeq_iff.mp hs
  have h0L : 0 ≤ L := fun hL0 ↦ by
    obtain ⟨N, hN⟩ := convergesTo_iff.mp hconv (-L) (neg_pos_iff.mpr hL0)
    have hlt_sub := lt_of_le_of_lt (le_abs_self (s N - L)) (hN N (Nat.le_refl N))
    exact (hs_mem N).1 ((lt_equiv_congr (sub_add_cancel_equiv (s N) L)
      (neg_add_cancel_equiv L)).mp (BishopReal.add_lt_add_right hlt_sub L))
  have hL1 : L ≤ 1 := fun h1L ↦ by
    obtain ⟨N, hN⟩ := convergesTo_iff.mp hconv (L - 1) (sub_pos_iff_lt.mpr h1L)
    have hlt_sub := lt_of_le_of_lt (le_abs_self (L - s N))
      (by rw [BishopReal.abs_sub_comm]; exact hN N (Nat.le_refl N))
    have hlt_L := (lt_equiv_congr (sub_add_cancel_equiv L (s N)) (equiv_refl _)).mp
      (BishopReal.add_lt_add_right hlt_sub (s N))
    have hlt_1 := (lt_equiv_congr (equiv_symm (sub_add_cancel_equiv L 1)) (equiv_refl _)).mp hlt_L
    exact (hs_mem N).2 ((add_lt_add_iff_left 1 (s N) (L - 1)).mp hlt_1)
  exact not_convergesTo_of_eventuallyBoundedAway (hs_away L h0L hL1) hconv

/-- Constructively, every decreasing nonnegative sequence converging to `0` is apparently
convergent to `0`. -/
theorem ConvergesTo.isApparentlyConvergentZero {x : Nat → BishopReal}
    (hx_dec : IsDecreasing x) (hx_nonneg : ∀ n : Nat, 0 ≤ x n) (hx : ConvergesTo x 0) :
    IsApparentlyConvergentZero x := by
  refine isApparentlyConvergentZero_iff.mpr ⟨hx_dec, hx_nonneg, fun y hy _ ↦ ?_⟩
  let δ := y * half; have hδ : 0 < δ := mul_half_pos hy
  obtain ⟨N, hN⟩ := convergesTo_iff.mp hx δ hδ
  refine eventuallyBoundedAway_iff.mpr ⟨δ, hδ, N, fun n hn ↦ ?_⟩
  have hx_lt : x n < δ := lt_of_le_of_lt (le_abs_self (x n))
    ((lt_equiv_congr (abs_equiv_congr (sub_zero_equiv (x n))) (equiv_refl δ)).mp (hN n hn))
  have hsum : δ + x n < y := (lt_equiv_congr (equiv_refl _)
    (mul_half_add_mul_half_equiv y)).mp (BishopReal.add_lt_add_left hx_lt δ)
  have hlhs : (δ + x n) + -x n ≈ δ := equiv_trans (add_assoc_equiv δ (x n) (-x n))
    (equiv_trans (add_equiv_congr_right (add_neg_cancel_equiv (x n))) (add_zero_equiv δ))
  have hsub : δ < y - x n :=
    (lt_equiv_congr hlhs (equiv_refl (y - x n))).mp (BishopReal.add_lt_add_right hsum (-x n))
  exact lt_of_lt_of_le hsub (by rw [BishopReal.abs_sub_comm]; exact le_abs_self (y - x n))

/-- Assuming both Markov's principle and the anti-Specker property `AS_[0,1]`, a decreasing
nonnegative sequence converges to `0` iff it is apparently convergent to `0`. -/
theorem convergesTo_zero_iff_apparently_of_mp_and_antiSpecker
    (hMP : MarkovPrinciple) (hAS : AntiSpeckerProperty) {x : Nat → BishopReal}
    (hx_dec : IsDecreasing x) (hx_nonneg : ∀ n : Nat, 0 ≤ x n) :
    ConvergesTo x 0 ↔ IsApparentlyConvergentZero x :=
  ⟨ConvergesTo.isApparentlyConvergentZero hx_dec hx_nonneg,
   fun hx_app ↦ MarkovPrinciple.convergesTo_zero_of_isDecreasing_of_negative hMP hx_dec hx_nonneg
     (isNegativelyConvergentZero_of_apparently_of_antiSpecker hAS hx_dec hx_nonneg hx_app)⟩

/-! ### Concrete non-degenerate constructive sequence witness -/

/-- The constructive dyadic geometric sequence `n ↦ (1 / 2) ^ (n + 1)` in `BishopReal`. -/
def dyadicGeometricSeq (n : Nat) : BishopReal := half ^ (n + 1)

/-- Definitional expansion of `dyadicGeometricSeq`. -/
theorem dyadicGeometricSeq_def : dyadicGeometricSeq = fun n ↦ half ^ (n + 1) := by rfl

/-- Evaluation simp lemma for `dyadicGeometricSeq`. -/
@[simp] theorem dyadicGeometricSeq_apply (n : Nat) :
    dyadicGeometricSeq n = half ^ (n + 1) := by rfl

/-- Every term of `dyadicGeometricSeq` is strictly positive. -/
theorem dyadicGeometricSeq_pos (n : Nat) : 0 < dyadicGeometricSeq n := by
  rw [dyadicGeometricSeq_apply]; exact pow_pos half_pos (n + 1)

/-- The sequence `dyadicGeometricSeq` is strictly decreasing at consecutive indices. -/
theorem dyadicGeometricSeq_strictAnti (n : Nat) :
    dyadicGeometricSeq (n + 1) < dyadicGeometricSeq n := by
  change half ^ (n + 1) * half < half ^ (n + 1); exact mul_half_lt (dyadicGeometricSeq_pos n)

/-- The sequence `dyadicGeometricSeq` is decreasing. -/
theorem isDecreasing_dyadicGeometricSeq : IsDecreasing dyadicGeometricSeq :=
  isDecreasing_pow_succ half_nonneg (le_of_lt half_lt_one)

/-- The sequence `dyadicGeometricSeq` converges constructively to `0`. -/
theorem convergesTo_dyadicGeometricSeq_zero : ConvergesTo dyadicGeometricSeq 0 :=
  convergesTo_pow_succ_zero half_nonneg half_lt_one

/-- The sequence `dyadicGeometricSeq` is provisionally convergent to `0`. -/
theorem isProvisionallyConvergentZero_dyadicGeometricSeq :
    IsProvisionallyConvergentZero dyadicGeometricSeq :=
  ConvergesTo.isProvisionallyConvergentZero convergesTo_dyadicGeometricSeq_zero

/-- The sequence `dyadicGeometricSeq` is negatively convergent to `0`. -/
theorem isNegativelyConvergentZero_dyadicGeometricSeq :
    IsNegativelyConvergentZero dyadicGeometricSeq :=
  ConvergesTo.isNegativelyConvergentZero convergesTo_dyadicGeometricSeq_zero

/-- The sequence `dyadicGeometricSeq` is apparently convergent to `0`. -/
theorem isApparentlyConvergentZero_dyadicGeometricSeq :
    IsApparentlyConvergentZero dyadicGeometricSeq :=
  ConvergesTo.isApparentlyConvergentZero isDecreasing_dyadicGeometricSeq
    (fun n ↦ le_of_lt (dyadicGeometricSeq_pos n)) convergesTo_dyadicGeometricSeq_zero

end Papers.arxiv_2606_08863

end
