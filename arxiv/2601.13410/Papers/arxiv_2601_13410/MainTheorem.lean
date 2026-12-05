module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.SVMCorrectness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Result (Theorem 1.1: Polynomial-Time Hilbert SVM)

Establishes exact semantic correctness of the polynomial-time binary-search SVM algorithm
`hilbertSVMAlg` from `Papers.arxiv_2601_13410.SVMAlgorithm`, culminating in an unconditional
proof of **Theorem 1.1 (`thm_main_result`, `thm:main-result`)**: there exists a deterministic
multi-tape Turing machine running in time and space `O(poly(n, m, d, B, log(1/ε)))` that, given
any valid linearly separable `B`-bit rational Hilbert SVM instance `(Ω, P⁺, P⁻)` and accuracy
`ε > 0`, outputs a rational separating hyperplane `K` achieving Hilbert margin at least
`optMargin Ω pPos pNeg - ε`.

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2601_13410.hilbertSVMAlg_correct`: `(optMargin - ε)`-optimality of
  `hilbertSVMAlg`.
* `Papers.arxiv_2601_13410.thm_main_result`: **Theorem 1.1 (`thm:main-result`)**.
-/

public section

namespace Papers.arxiv_2601_13410

open Cslib Cslib.Complexity Cslib.LinearAlgebra Finset Matrix Set Turing.MultiTapeTM
open scoped RealInnerProductSpace

variable {d m nPos nNeg : ℕ}

/-! ### Part 3: Dyadic Grid & Binary Search Convergence -/

theorem gridRho_zero (K t : ℕ) : gridRho K t 0 = 1 := by
  rw [gridRho_eq_div]; simp

theorem gridRho_gt_one {K t idx : ℕ} (hidx0 : 0 < idx) (hidx : idx ≤ K * 2 ^ t) :
    (1 : ℚ) < gridRho K t idx := by
  rw [gridRho_eq_div]
  set P := 2 ^ t
  have hP_pos : 0 < P := Nat.two_pow_pos t
  have hPQ : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
  have hq_le : idx / P ≤ K := Nat.div_le_of_le_mul (by linarith)
  rw [min_eq_right hq_le, one_lt_div hPQ]
  by_cases hq0 : idx / P = 0
  · have hrem : 0 < idx % P := by
      have := Nat.div_add_mod idx P
      rw [hq0, mul_zero, zero_add] at this; omega
    rw [hq0, pow_zero, Nat.cast_one, mul_one]
    exact_mod_cast (show P < P + idx % P by omega)
  · have h2q : 2 ≤ 2 ^ (idx / P) := Nat.le_self_pow hq0 2
    have hmul : P < (P + idx % P) * 2 ^ (idx / P) := by
      have h1 : P * 2 ≤ (P + idx % P) * 2 ^ (idx / P) :=
        Nat.mul_le_mul (Nat.le_add_right P _) h2q
      omega
    exact_mod_cast hmul

theorem gridRho_top (K t : ℕ) : gridRho K t (K * 2 ^ t) = ((2 ^ K : ℕ) : ℚ) := by
  rw [gridRho_eq_div]
  have hP_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hPQ : ((2 ^ t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  rw [Nat.mul_div_cancel K hP_pos, min_self, Nat.mul_mod_left, add_zero, mul_comm,
    mul_div_cancel_right₀ _ hPQ]

theorem gridRho_step_ratio {K t idx : ℕ} (hidx : idx < K * 2 ^ t) :
    (gridRho K t (idx + 1) : ℝ) / (gridRho K t idx : ℝ) ≤ 1 + ((2 : ℝ) ^ t)⁻¹ := by
  set P := 2 ^ t
  have hP_pos : 0 < P := Nat.two_pow_pos t
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hq1_le : (idx + 1) / P ≤ K := Nat.div_le_of_le_mul (by linarith)
  have hq0_le : idx / P ≤ K := (Nat.div_le_div_right (Nat.le_succ idx)).trans hq1_le
  have hval (n : ℕ) (hn : n / P ≤ K) :
      (gridRho K t n : ℝ) = ((P + n % P : ℕ) : ℝ) * (2 : ℝ) ^ (n / P) / (P : ℝ) := by
    rw [gridRho_eq_div, show (2 ^ t : ℕ) = P from rfl, min_eq_right hn]
    simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
    push_cast; rfl
  rw [hval (idx + 1) hq1_le, hval idx hq0_le]
  set q := idx / P
  set rem := idx % P
  have hrem_lt : rem < P := Nat.mod_lt idx hP_pos
  have hidx_eq : idx = P * q + rem := (Nat.div_add_mod idx P).symm
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  by_cases hwrap : rem + 1 < P
  · have hq1 : (idx + 1) / P = q := by
      rw [hidx_eq, add_assoc, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hwrap, add_zero]
    have hrem1 : (idx + 1) % P = rem + 1 := by
      rw [hidx_eq, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
    rw [hq1, hrem1]
    have hratio : ((P + (rem + 1) : ℕ) : ℝ) * (2 : ℝ) ^ q / (P : ℝ) /
        (((P + rem : ℕ) : ℝ) * (2 : ℝ) ^ q / (P : ℝ)) =
        1 + ((P + rem : ℕ) : ℝ)⁻¹ := by
      have hden : ((P + rem : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hPR.ne', h2q_pos.ne', hden]; ring
    rw [hratio]
    have hinv : ((P + rem : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ t)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      simp [P]
    linarith
  · have hrem_eq : rem + 1 = P := by omega
    have hidx1 : idx + 1 = P * (q + 1) := by linarith
    have hq1 : (idx + 1) / P = q + 1 := by rw [hidx1, Nat.mul_div_right _ hP_pos]
    have hrem1 : (idx + 1) % P = 0 := by rw [hidx1, Nat.mul_mod_right]
    rw [hq1, hrem1, add_zero, pow_succ]
    have hratio : (P : ℝ) * ((2 : ℝ) ^ q * 2) / (P : ℝ) /
        (((P + rem : ℕ) : ℝ) * (2 : ℝ) ^ q / (P : ℝ)) =
        1 + ((P + rem : ℕ) : ℝ)⁻¹ := by
      have hden : ((P + rem : ℕ) : ℝ) ≠ 0 := by positivity
      have h2P : (2 : ℝ) * (P : ℝ) = ((P + rem : ℕ) : ℝ) + 1 := by
        have : 2 * P = P + rem + 1 := by omega
        exact_mod_cast this
      field_simp [hPR.ne', h2q_pos.ne', hden]
      linarith
    rw [hratio]
    have hinv : ((P + rem : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ t)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      simp [P]
    linarith

theorem bsearch_converges (oracle : ℕ → Bool) {hi0 steps : ℕ}
    (hhi0 : 1 ≤ hi0) (horacle_top : oracle hi0 = false) (hsteps : hi0 < 2 ^ steps) :
    let step := fun st : ℕ × ℕ =>
      if decide (st.2 ≤ st.1 + 1) then st
      else let mid := (st.1 + st.2) / 2
           if oracle mid then (mid, st.2) else (st.1, mid)
    let res := step^[steps] (0, hi0)
    res.2 = res.1 + 1 ∧ res.1 < hi0 ∧ (res.1 = 0 ∨ oracle res.1 = true) ∧
      oracle res.2 = false := by
  intro step
  have hinv : ∀ i : ℕ,
      let st := step^[i] (0, hi0)
      st.1 < st.2 ∧ st.2 ≤ hi0 ∧ (st.1 = 0 ∨ oracle st.1 = true) ∧
      oracle st.2 = false ∧ st.2 - st.1 - 1 ≤ (hi0 - 1) / 2 ^ i := by
    intro i
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply]
      exact ⟨by omega, le_rfl, Or.inl rfl, horacle_top, by simp⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      set st := step^[i] (0, hi0)
      dsimp only [step]
      by_cases hdone : st.2 ≤ st.1 + 1
      · simp only [decide_eq_true hdone, ↓reduceIte]
        exact ⟨h1, h2, h3, h4, by rw [show st.2 - st.1 - 1 = 0 by omega]; exact Nat.zero_le _⟩
      · simp only [decide_eq_false hdone, Bool.false_eq_true, ↓reduceIte]
        set mid := (st.1 + st.2) / 2
        have hmid_lo : st.1 < mid := by omega
        have hmid_hi : mid < st.2 := by omega
        have hdiv_step : ((hi0 - 1) / 2 ^ i) / 2 = (hi0 - 1) / 2 ^ (i + 1) := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        by_cases hm : oracle mid = true
        · rw [ite_eq_left_iff.mpr fun h => (h hm).elim]
          have hgap : st.2 - mid - 1 ≤ (st.2 - st.1 - 1) / 2 := by omega
          exact ⟨hmid_hi, h2, Or.inr hm, h4,
            hgap.trans ((Nat.div_le_div_right h5).trans_eq hdiv_step)⟩
        · have hmF : oracle mid = false := Bool.eq_false_iff.mpr hm
          rw [ite_eq_right_iff.mpr fun h => (hm h).elim]
          have hgap : mid - st.1 - 1 ≤ (st.2 - st.1 - 1) / 2 := by omega
          exact ⟨hmid_lo, hmid_hi.le.trans h2, h3, hmF,
            hgap.trans ((Nat.div_le_div_right h5).trans_eq hdiv_step)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hinv steps
  have hzero : (hi0 - 1) / 2 ^ steps = 0 := Nat.div_eq_of_lt (by omega)
  rw [hzero] at h5
  exact ⟨by omega, by omega, h3, h4⟩

/-! ### Part 4: Correctness of `hilbertSVMAlg` and **Theorem 1.1 (`thm_main_result`)** -/

/-- Helper: any rational `q` with `ratBits q ≤ B` satisfies `IsBBitRat B (q : ℝ)`. -/
theorem isBBitRat_of_ratBits_le {B : ℕ} {q : ℚ} (hq : ratBits q ≤ B) :
    IsBBitRat B (q : ℝ) := by
  have hnum : |q.num| ≤ ((2 ^ B : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    have h1 : q.num.natAbs < 2 ^ q.num.natAbs.size := Nat.lt_size_self _
    have h2 : 2 ^ q.num.natAbs.size ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hq)
    exact_mod_cast (h1.trans_le h2).le
  have hden1 : (1 : ℤ) ≤ |(q.den : ℤ)| := by
    rw [Int.abs_natCast]; exact_mod_cast q.den_pos
  have hden2 : |(q.den : ℤ)| ≤ ((2 ^ B : ℕ) : ℤ) := by
    rw [Int.abs_natCast]
    have h1 : q.den < 2 ^ q.den.size := Nat.lt_size_self _
    have h2 : 2 ^ q.den.size ≤ 2 ^ B :=
      Nat.pow_le_pow_right (by norm_num) ((le_max_right _ _).trans hq)
    exact_mod_cast (h1.trans_le h2).le
  exact ⟨q.num, (q.den : ℤ), hnum, hden1, hden2, by rw [Rat.cast_def, Int.cast_natCast]⟩

private theorem ratBits_le_ratListMaxBits {l : List ℚ} {q : ℚ} (hq : q ∈ l) :
    ratBits q ≤ ratListMaxBits l := by
  have hfold : ∀ (xs : List ℚ) (init : ℕ),
      init ≤ xs.foldl (fun acc r => max acc (ratBits r)) init ∧
      ∀ r ∈ xs, ratBits r ≤ xs.foldl (fun acc w => max acc (ratBits w)) init := by
    intro xs; induction xs with
    | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      intro init; obtain ⟨h1, h2⟩ := ih (max init (ratBits a))
      refine ⟨(le_max_left _ _).trans h1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (le_max_right _ _).trans h1
      · exact h2 r hr
  exact (hfold l 0).2 q hq

theorem inputMaxBits_bounds (I : HilbertSVMInput) :
    (∀ pl ∈ I.hyperplanes, (∀ q ∈ pl.1, ratBits q ≤ inputMaxBits I) ∧
      ratBits pl.2 ≤ inputMaxBits I) ∧
    (∀ p ∈ I.posPoints, ∀ q ∈ p, ratBits q ≤ inputMaxBits I) ∧
    (∀ p ∈ I.negPoints, ∀ q ∈ p, ratBits q ≤ inputMaxBits I) := by
  have hfold_max {α : Type} (f : α → ℕ) (xs : List α) (init : ℕ) :
      init ≤ xs.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ xs, f a ≤ xs.foldl (fun acc b => max acc (f b)) init := by
    induction xs generalizing init with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons a t ih =>
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨(le_max_left _ _).trans h1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact (le_max_right _ _).trans h1
      · exact h2 r hr
  refine ⟨fun pl hpl => ?_, fun p hp q hq => ?_, fun p hp q hq => ?_⟩
  · have h1 := (hfold_max (fun x : List ℚ × ℚ => max (ratListMaxBits x.1) (ratBits x.2))
      I.hyperplanes 1).2 pl hpl
    exact ⟨fun q hq => (ratBits_le_ratListMaxBits hq).trans ((le_max_left _ _).trans
        (h1.trans (le_max_left _ _))),
      (le_max_right _ _).trans (h1.trans (le_max_left _ _))⟩
  · have h1 := (hfold_max ratListMaxBits I.posPoints 1).2 p hp
    exact (ratBits_le_ratListMaxBits hq).trans
      (h1.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have h1 := (hfold_max ratListMaxBits I.negPoints 1).2 p hp
    exact (ratBits_le_ratListMaxBits hq).trans
      (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- **Correctness of `hilbertSVMAlg`**: for every valid linearly separable interior rational
instance `I` representing `(Ω, pPos, pNeg)` with `I.eps > 0`, `hilbertSVMAlg I` returns
`some (wQ, cQ)` defining a separating hyperplane `K` achieving Hilbert margin at least
`optMargin Ω pPos pNeg - I.eps`. -/
theorem hilbertSVMAlg_correct {I : HilbertSVMInput} {Ω : PolytopeDomain d m} (hm : 2 ≤ m)
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    (hrep : RepresentsSVMInstance I Ω pPos pNeg)
    (hnPos : 0 < nPos) (hnNeg : 0 < nNeg) (heps : 0 < I.eps)
    (hPos : ∀ i, pPos i ∈ interior Ω.carrier) (hNeg : ∀ j, pNeg j ∈ interior Ω.carrier)
    (hsep : IsLinearlySeparable pPos pNeg) :
    ∃ (wQ : List ℚ) (cQ : ℚ) (K : Hyperplane d),
      hilbertSVMAlg I = some (wQ, cQ) ∧
      wQ.length = d ∧
      (∀ t : Fin d, (wQ.getD t.val 0 : ℝ) = K.normal t) ∧
      (cQ : ℝ) = K.offset ∧
      AchievesMargin Ω pPos pNeg K (optMargin Ω pPos pNeg - (I.eps : ℝ)) := by
  set B := inputMaxBits I
  set Kgrid := gridK I
  set t := gridPrec I
  set steps := gridSteps I
  set hi0 := Kgrid * 2 ^ t
  have hK1 : 1 ≤ Kgrid := by rw [show Kgrid = gridK I from rfl, gridK_eq_formula]; omega
  have hhi0 : 1 ≤ hi0 := Nat.mul_pos hK1 (Nat.two_pow_pos t)
  have hsteps_gt : hi0 < 2 ^ steps := by
    have hK_lt : Kgrid < 2 ^ Kgrid.size := Nat.lt_size_self _
    calc hi0 = Kgrid * 2 ^ t := rfl
      _ < 2 ^ Kgrid.size * 2 ^ t := Nat.mul_lt_mul_of_pos_right hK_lt (Nat.two_pow_pos t)
      _ = 2 ^ (Kgrid.size + t) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ steps :=
          Nat.pow_le_pow_right (by norm_num)
            (by dsimp only [steps, Kgrid, t]; rw [gridSteps_eq_add]; omega)
  -- Every coordinate of `(Ω, pPos, pNeg)` is a `B`-bit rational.
  have hzero_rat : IsBBitRat B (0 : ℝ) :=
    ⟨0, 1, by simp, by norm_num, by exact_mod_cast Nat.one_le_two_pow, by simp⟩
  obtain ⟨hBH, hBP, hBN⟩ := inputMaxBits_bounds I
  have hrat_getD {l : List ℚ} (hl : ∀ q ∈ l, ratBits q ≤ B) (k : ℕ) :
      IsBBitRat B (l.getD k 0 : ℝ) := by
    by_cases hk : k < l.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact isBBitRat_of_ratBits_le (hl _ (List.getElem_mem hk))
    · rw [List.getD_eq_default _ _ (not_lt.mp hk), Rat.cast_zero]; exact hzero_rat
  have hPlanes_w (j : Fin m) (coord : Fin d) : IsBBitRat B ((Ω.planes j).normal coord) := by
    rw [← hrep.2.2.2.2.1 j coord]
    have hj : j.val < I.hyperplanes.length := hrep.2.1.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact hrat_getD (hBH _ (List.getElem_mem hj)).1 coord.val
  have hPlanes_c (j : Fin m) : IsBBitRat B (Ω.planes j).offset := by
    rw [← hrep.2.2.2.2.2.1 j]
    have hj : j.val < I.hyperplanes.length := hrep.2.1.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact isBBitRat_of_ratBits_le (hBH _ (List.getElem_mem hj)).2
  have hPos_rat (i : Fin nPos) (coord : Fin d) : IsBBitRat B (pPos i coord) := by
    rw [← hrep.2.2.2.2.2.2.1 i coord]
    have hi : i.val < I.posPoints.length := hrep.2.2.1.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ hi]
    exact hrat_getD (hBP _ (List.getElem_mem hi)) coord.val
  have hNeg_rat (j : Fin nNeg) (coord : Fin d) : IsBBitRat B (pNeg j coord) := by
    rw [← hrep.2.2.2.2.2.2.2 j coord]
    have hj : j.val < I.negPoints.length := hrep.2.2.2.1.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact hrat_getD (hBN _ (List.getElem_mem hj)) coord.val
  -- Show the top grid point `hi0` is infeasible (strictly above `max_margin_repaired_bound`).
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hneg := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    rw [Real.exp_neg] at hneg
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    have hinv : (1 / 2 : ℝ) < (Real.exp (1 / 2))⁻¹ := by linarith only [hneg]
    have hmul := mul_lt_mul_of_pos_right hinv hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith only [hmul]
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have htop_infeas : lpFeasible (buildHilbertLP I (gridRho Kgrid t hi0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    have hmem := (lpFeasible_eq_true_iff _).mp htrue
    have hρ_gt1 : (1 : ℚ) < gridRho Kgrid t hi0 := gridRho_gt_one (by omega) le_rfl
    obtain ⟨K0, hK0⟩ :=
      (buildHilbertLP_feasible_iff hm hrep hnPos hnNeg hPos hNeg hρ_gt1).mp hmem
    have hbd := max_margin_repaired_bound Ω (by omega) hnPos hnNeg hPos hNeg
      hPlanes_w hPlanes_c hPos_rat hNeg_rat hK0
    have htop_val : (1 / 2) * Real.log (gridRho Kgrid t hi0 : ℝ) =
        (Kgrid : ℝ) / 2 * Real.log 2 := by
      rw [show gridRho Kgrid t hi0 = ((2 ^ Kgrid : ℕ) : ℚ) from gridRho_top Kgrid t,
        Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      ring
    rw [htop_val] at hbd
    have hlogd : Real.log (d + 1 : ℝ) ≤ (d : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
      linarith
    have hK_def : (Kgrid : ℝ) = 4 * ((d : ℝ) + (2 * (d : ℝ) + 3) * (B : ℝ)) + 4 := by
      rw [show Kgrid = gridK I from rfl, gridK_eq_formula, hrep.1]; push_cast; ring
    nlinarith only [hbd, hlogd, hlog2_gt, hlog2_lt1, hK_def,
      show (0 : ℝ) ≤ (d : ℝ) by positivity, show (0 : ℝ) ≤ (B : ℝ) by positivity]
  -- Helper: Hilbert distance to any strictly separating hyperplane is nonnegative.
  have hdist_nonneg {K0 : Hyperplane d} (hK0 : IsStrictlySeparating pPos pNeg K0)
      {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior Ω.carrier) :
      0 ≤ Ω.hilbertDistToHyperplane K0 p := by
    obtain ⟨t0, _, _, hz0⟩ := exists_crossing_on_segment Ω (hPos ⟨0, hnPos⟩) (hNeg ⟨0, hnNeg⟩)
      (hK0.1 ⟨0, hnPos⟩) (hK0.2 ⟨0, hnNeg⟩)
    exact Ω.le_hilbertDistToHyperplane ⟨_, hz0⟩ fun x hx => Ω.hilbertDist_nonneg (by omega) hx.2 hp
  -- Apply `bsearch_converges`.
  have hconv := bsearch_converges (fun idx => lpFeasible (buildHilbertLP I (gridRho Kgrid t idx)))
    hhi0 htop_infeas hsteps_gt
  set finalInt := (hilbertBSearchStep I Kgrid t)^[steps] (0, hi0)
  obtain ⟨hhi_eq, hlo_lt, hlo_feas, hhi_infeas⟩ := hconv
  change finalInt.2 = finalInt.1 + 1 at hhi_eq
  change finalInt.1 < hi0 at hlo_lt
  change finalInt.1 = 0 ∨
    lpFeasible (buildHilbertLP I (gridRho Kgrid t finalInt.1)) = true at hlo_feas
  change lpFeasible (buildHilbertLP I (gridRho Kgrid t finalInt.2)) = false at hhi_infeas
  -- Upper bound `optMargin ≤ r(hi)`.
  have hρ_hi_gt1 : (1 : ℚ) < gridRho Kgrid t finalInt.2 :=
    gridRho_gt_one (by omega) (by omega)
  have hopt_le_hi : optMargin Ω pPos pNeg ≤
    (1 / 2) * Real.log (gridRho Kgrid t finalInt.2 : ℝ) := by
    have hS_ne : {r : ℝ | ∃ K : Hyperplane d, AchievesMargin Ω pPos pNeg K r}.Nonempty := by
      obtain ⟨K0, hK0⟩ := hsep
      exact ⟨0, K0, hK0, fun i => hdist_nonneg hK0 (hPos i),
        fun j => hdist_nonneg hK0 (hNeg j)⟩
    refine csSup_le hS_ne ?_
    rintro r' ⟨K', hK'⟩
    by_contra hgt
    push Not at hgt
    have hK'_hi : AchievesMargin Ω pPos pNeg K'
        ((1 / 2) * Real.log (gridRho Kgrid t finalInt.2 : ℝ)) :=
      ⟨hK'.1, fun i => hgt.le.trans (hK'.2.1 i), fun j => hgt.le.trans (hK'.2.2 j)⟩
    have hmem := (buildHilbertLP_feasible_iff hm hrep hnPos hnNeg hPos hNeg hρ_hi_gt1).mpr ⟨K',
      hK'_hi⟩
    have htrue := (lpFeasible_eq_true_iff _).mpr hmem
    rw [hhi_infeas] at htrue; exact Bool.false_ne_true htrue
  -- Grid step bound: `r(lo + 1) - r(lo) ≤ I.eps`.
  have hstep_le_eps : (1 / 2) * Real.log (gridRho Kgrid t finalInt.2 : ℝ) -
      (1 / 2) * Real.log (gridRho Kgrid t finalInt.1 : ℝ) ≤ (I.eps : ℝ) := by
    rw [hhi_eq]
    have hlo_pos : (0 : ℝ) < (gridRho Kgrid t finalInt.1 : ℝ) := by
      by_cases h0 : finalInt.1 = 0
      · rw [h0, gridRho_zero]; norm_num
      · have h1 : (1 : ℝ) < (gridRho Kgrid t finalInt.1 : ℝ) := by
          exact_mod_cast gridRho_gt_one (by omega) (by omega)
        linarith
    have hhi_pos : (0 : ℝ) < (gridRho Kgrid t (finalInt.1 + 1) : ℝ) := by
      have h1 : (1 : ℝ) < (gridRho Kgrid t (finalInt.1 + 1) : ℝ) := by
        exact_mod_cast gridRho_gt_one (by omega) (by omega)
      linarith
    have hratio := gridRho_step_ratio hlo_lt
    have hlog_step : Real.log ((gridRho Kgrid t (finalInt.1 + 1) : ℝ) /
        (gridRho Kgrid t finalInt.1 : ℝ)) ≤ ((2 : ℝ) ^ t)⁻¹ := by
      calc Real.log ((gridRho Kgrid t (finalInt.1 + 1) : ℝ) / (gridRho Kgrid t finalInt.1 : ℝ))
          ≤ Real.log (1 + ((2 : ℝ) ^ t)⁻¹) := Real.log_le_log (div_pos hhi_pos hlo_pos) hratio
        _ ≤ (1 + ((2 : ℝ) ^ t)⁻¹) - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = ((2 : ℝ) ^ t)⁻¹ := by ring
    rw [Real.log_div hhi_pos.ne' hlo_pos.ne'] at hlog_step
    have h2t_le_eps : ((2 : ℝ) ^ t)⁻¹ ≤ (I.eps : ℝ) := by
      have hden_lt : I.eps.den < 2 ^ I.eps.den.size := Nat.lt_size_self _
      have hden_le : (I.eps.den : ℝ) ≤ (2 : ℝ) ^ t := by
        have h1 : I.eps.den ≤ 2 ^ t := hden_lt.le.trans
          (Nat.pow_le_pow_right (by norm_num)
            (by rw [show t = gridPrec I from rfl, gridPrec_eq_add]; omega))
        exact_mod_cast h1
      have hnum1 : (1 : ℝ) ≤ (I.eps.num : ℝ) := by
        have hpos : 0 < I.eps.num := Rat.num_pos.mpr heps
        exact_mod_cast Int.add_one_le_iff.mpr hpos
      have heps_ge : ((I.eps.den : ℝ))⁻¹ ≤ (I.eps : ℝ) := by
        rw [Rat.cast_def I.eps, inv_eq_one_div]
        exact div_le_div_of_nonneg_right hnum1 (Nat.cast_nonneg _)
      exact (inv_anti₀ (Nat.cast_pos.mpr I.eps.den_pos) hden_le).trans heps_ge
    linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ t)⁻¹ by positivity]
  -- Extract the hyperplane from `lpSolve` in both cases (`lo = 0` vs `lo > 0`).
  by_cases hlo0 : finalInt.1 = 0
  · have hstrict_mem : buildStrictSepLP I ∈ LPFeasibility :=
      (buildStrictSepLP_spec hrep hnPos hnNeg).1.mpr hsep
    obtain ⟨sol, hsol_eq, _, hsol_sat⟩ := lpSolve_eq_some_of_mem hstrict_mem
    obtain ⟨K, hKw, hKc, hKsep⟩ := (buildStrictSepLP_spec hrep hnPos hnNeg).2 sol hsol_sat
    have hK_alg : hilbertSVMAlg I = some (extractHyperplane I.dim sol) := by
      rw [hilbertSVMAlg_eq_map]
      change (lpSolve (if decide (finalInt.1 = 0) then buildStrictSepLP I
        else buildHilbertLP I (gridRho Kgrid t finalInt.1))).map (extractHyperplane I.dim) = _
      rw [ite_eq_left_iff.mpr fun h => (h (decide_eq_true hlo0)).elim, hsol_eq, Option.map_some]
    refine ⟨(extractHyperplane I.dim sol).1, (extractHyperplane I.dim sol).2, K, hK_alg,
      by rw [extractHyperplane_fst_length, hrep.1], hKw, hKc, hKsep, fun i => ?_, fun j => ?_⟩
    · have h0 : (1 / 2) * Real.log (gridRho Kgrid t finalInt.1 : ℝ) = 0 := by
        rw [hlo0, gridRho_zero, Rat.cast_one, Real.log_one, mul_zero]
      have hnn := hdist_nonneg hKsep (hPos i)
      linarith
    · have h0 : (1 / 2) * Real.log (gridRho Kgrid t finalInt.1 : ℝ) = 0 := by
        rw [hlo0, gridRho_zero, Rat.cast_one, Real.log_one, mul_zero]
      have hnn := hdist_nonneg hKsep (hNeg j)
      linarith
  · have hlo_pos : 0 < finalInt.1 := Nat.pos_of_ne_zero hlo0
    have hlo_true : lpFeasible (buildHilbertLP I (gridRho Kgrid t finalInt.1)) = true :=
      hlo_feas.resolve_left hlo0
    have hmem := (lpFeasible_eq_true_iff _).mp hlo_true
    obtain ⟨sol, hsol_eq, _, hsol_sat⟩ := lpSolve_eq_some_of_mem hmem
    have hρ_lo_gt1 : (1 : ℚ) < gridRho Kgrid t finalInt.1 :=
      gridRho_gt_one hlo_pos hlo_lt.le
    obtain ⟨K, hKw, hKc, hKmargin⟩ :=
      buildHilbertLP_sol_achievesMargin hm hrep hnPos hnNeg hPos hNeg hρ_lo_gt1 hsol_sat
    have hK_alg : hilbertSVMAlg I = some (extractHyperplane I.dim sol) := by
      rw [hilbertSVMAlg_eq_map]
      change (lpSolve (if decide (finalInt.1 = 0) then buildStrictSepLP I
        else buildHilbertLP I (gridRho Kgrid t finalInt.1))).map (extractHyperplane I.dim) = _
      rw [ite_eq_right_iff.mpr fun h => (hlo0 (of_decide_eq_true h)).elim, hsol_eq,
        Option.map_some]
    refine ⟨(extractHyperplane I.dim sol).1, (extractHyperplane I.dim sol).2, K, hK_alg,
      by rw [extractHyperplane_fst_length, hrep.1], hKw, hKc, hKmargin.1,
      fun i => (by linarith : optMargin Ω pPos pNeg - (I.eps : ℝ) ≤
        (1 / 2) * Real.log (gridRho Kgrid t finalInt.1 : ℝ)).trans (hKmargin.2.1 i),
      fun j => (by linarith : optMargin Ω pPos pNeg - (I.eps : ℝ) ≤
        (1 / 2) * Real.log (gridRho Kgrid t finalInt.1 : ℝ)).trans (hKmargin.2.2 j)⟩

/-- Helper: build a canonical `HilbertSVMInput` with polynomial encoded length from any `B`-bit
rational geometric instance `(Ω, pPos, pNeg)` and real accuracy `ε > 0`. -/
theorem exists_encoded_svmInput {Ω : PolytopeDomain d m}
    {pPos : Fin nPos → EuclideanSpace ℝ (Fin d)} {pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d)}
    {B : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hPlanes_w : ∀ l : Fin m, ∀ t : Fin d, IsBBitRat B ((Ω.planes l).normal t))
    (hPlanes_c : ∀ l : Fin m, IsBBitRat B (Ω.planes l).offset)
    (hPos_rat : ∀ i : Fin nPos, ∀ t : Fin d, IsBBitRat B (pPos i t))
    (hNeg_rat : ∀ j : Fin nNeg, ∀ t : Fin d, IsBBitRat B (pNeg j t)) :
    ∃ I : HilbertSVMInput,
      RepresentsSVMInstance I Ω pPos pNeg ∧
      0 < I.eps ∧ (I.eps : ℝ) ≤ ε ∧
      (encSVMInput I).length ≤
        2000 * (nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1) ^ 3 := by
  have pickRat {x : ℝ} (hx : IsBBitRat B x) :
      ∃ q : ℚ, (q : ℝ) = x ∧ (encRat q).length ≤ 3 * B + 10 := by
    obtain ⟨a, b, ha, hb1, hb2, rfl⟩ := hx
    refine ⟨Rat.divInt a b, by rw [Rat.cast_divInt], ?_⟩
    have hlen := length_encRat_divInt_le a b
    have ha_len : (encIntBin a).length ≤ B + 2 := by
      rw [length_encIntBin]
      have h1 : a.natAbs ≤ 2 ^ B := by rw [Int.abs_eq_natAbs] at ha; exact_mod_cast ha
      have h2 : a.natAbs.size ≤ B + 1 :=
        Nat.size_le.mpr (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B)))
      omega
    have hb_len : (encIntBin b).length ≤ B + 2 := by
      rw [length_encIntBin]
      have h1 : b.natAbs ≤ 2 ^ B := by rw [Int.abs_eq_natAbs] at hb2; exact_mod_cast hb2
      have h2 : b.natAbs.size ≤ B + 1 :=
        Nat.size_le.mpr (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B)))
      omega
    omega
  choose wQ hwQ_eq hwQ_len using fun j t => pickRat (hPlanes_w j t)
  choose cQ hcQ_eq hcQ_len using fun j => pickRat (hPlanes_c j)
  choose pQ hpQ_eq hpQ_len using fun i t => pickRat (hPos_rat i t)
  choose qQ hqQ_eq hqQ_len using fun j t => pickRat (hNeg_rat j t)
  set s : ℕ := Nat.clog 2 (Nat.ceil (1 / ε)) + 1
  set epsQ : ℚ := ((2 ^ s : ℕ) : ℚ)⁻¹
  have hepsQ_pos : 0 < epsQ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos s))
  have hepsQ_le : (epsQ : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (1 / ε) ≤ 2 ^ s :=
      (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    have h3 : 1 / ε ≤ (2 : ℝ) ^ s := h1.trans (by exact_mod_cast h2)
    have h4 : (epsQ : ℝ) = ((2 : ℝ) ^ s)⁻¹ := by simp [epsQ]
    rw [h4, inv_le_comm₀ (by positivity) hε]
    simpa only [one_div] using h3
  let I : HilbertSVMInput :=
    { dim := d
      hyperplanes := List.ofFn fun j : Fin m => (List.ofFn fun t : Fin d => wQ j t, cQ j)
      posPoints := List.ofFn fun i : Fin nPos => List.ofFn fun t : Fin d => pQ i t
      negPoints := List.ofFn fun j : Fin nNeg => List.ofFn fun t : Fin d => qQ j t
      eps := epsQ }
  have hrep : RepresentsSVMInstance I Ω pPos pNeg := by
    refine ⟨rfl, by simp [I], by simp [I], by simp [I], fun j t => ?_, fun j => ?_,
      fun i t => ?_, fun j t => ?_⟩
    · simp only [I]
      have h1 : (List.ofFn fun j : Fin m => (List.ofFn fun t : Fin d => wQ j t, cQ j)).getD j.val
          ([], 0) = (List.ofFn fun t : Fin d => wQ j t, cQ j) := by
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
      rw [h1, List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_ofFn]
      exact hwQ_eq j t
    · simp only [I]
      rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
      exact hcQ_eq j
    · simp only [I]
      have h1 : (List.ofFn fun i : Fin nPos => List.ofFn fun t : Fin d => pQ i t).getD i.val [] =
          List.ofFn fun t : Fin d => pQ i t := by
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
      rw [h1, List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_ofFn]
      exact hpQ_eq i t
    · simp only [I]
      have h1 : (List.ofFn fun j : Fin nNeg => List.ofFn fun t : Fin d => qQ j t).getD j.val [] =
          List.ofFn fun t : Fin d => qQ j t := by
        rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
      rw [h1, List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_ofFn]
      exact hqQ_eq j t
  set S : ℕ := nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1
  have hS1 : 1 ≤ S := by omega
  have hq_bd : 3 * B + 10 ≤ 10 * S := by omega
  have hvec_len (v : Fin d → ℚ) (hv : ∀ t, (encRat (v t)).length ≤ 3 * B + 10) :
      (encList encRat (List.ofFn v)).length ≤ 21 * S ^ 2 := by
    refine (length_encList_le encRat (List.ofFn v) (b := 3 * B + 10) fun q hq => ?_).trans ?_
    · obtain ⟨t, rfl⟩ := (List.mem_ofFn' _ _).mp hq
      exact hv t
    · rw [List.length_ofFn]
      have hd_le : d ≤ S := by omega
      have h1 : 2 * (3 * B + 10) + 1 ≤ 21 * S := by omega
      nlinarith [Nat.mul_le_mul hd_le h1]
  have hH_len : (encList (encPair (encList encRat) encRat) I.hyperplanes).length ≤ 107 * S ^ 3 := by
    refine (length_encList_le _ I.hyperplanes (b := 53 * S ^ 2) fun pl hpl => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hpl
      dsimp only
      rw [length_encPair]
      have h1 := hvec_len (wQ j) (hwQ_len j)
      have h2 := (hcQ_len j).trans hq_bd
      have hS_sq : S ≤ S ^ 2 := by nlinarith
      linarith
    · simp only [I, List.length_ofFn]
      have hm_le : m ≤ S := by omega
      have hS_sq : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
      nlinarith [Nat.mul_le_mul hm_le (show 2 * (53 * S ^ 2) + 1 ≤ 107 * S ^ 2 by omega)]
  have hP_len : (encList (encList encRat) I.posPoints).length ≤ 43 * S ^ 3 := by
    refine (length_encList_le _ I.posPoints (b := 21 * S ^ 2) fun p hp => ?_).trans ?_
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hvec_len (pQ i) (hpQ_len i)
    · simp only [I, List.length_ofFn]
      have hnP_le : nPos ≤ S := by omega
      have hS_sq : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
      nlinarith [Nat.mul_le_mul hnP_le (show 2 * (21 * S ^ 2) + 1 ≤ 43 * S ^ 2 by omega)]
  have hN_len : (encList (encList encRat) I.negPoints).length ≤ 43 * S ^ 3 := by
    refine (length_encList_le _ I.negPoints (b := 21 * S ^ 2) fun p hp => ?_).trans ?_
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      exact hvec_len (qQ j) (hqQ_len j)
    · simp only [I, List.length_ofFn]
      have hnN_le : nNeg ≤ S := by omega
      have hS_sq : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
      nlinarith [Nat.mul_le_mul hnN_le (show 2 * (21 * S ^ 2) + 1 ≤ 43 * S ^ 2 by omega)]
  have heps_len : (encRat epsQ).length ≤ 10 * S := by
    have hnum : epsQ.num.natAbs ≤ 1 := by
      have : epsQ = Rat.divInt 1 (2 ^ s : ℕ) := by
        simp only [epsQ, Rat.divInt_eq_div, Int.cast_one, Int.cast_natCast, one_div]
      rw [this]
      exact (Rat.natAbs_num_divInt_le 1 (2 ^ s : ℕ) (by positivity)).trans (by simp)
    have hden : epsQ.den ≤ 2 ^ s := by
      have : epsQ = Rat.divInt 1 (2 ^ s : ℕ) := by
        simp only [epsQ, Rat.divInt_eq_div, Int.cast_one, Int.cast_natCast, one_div]
      rw [this]
      simpa using Rat.den_divInt_le 1 (2 ^ s : ℕ)
    have h1 := length_encRat_le epsQ hnum hden
    have hsz1 : (1 : ℕ).size = 1 := by decide
    have hsz2 : (2 ^ s).size ≤ s + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self s))
    omega
  refine ⟨I, hrep, hepsQ_pos, hepsQ_le, ?_⟩
  simp only [encSVMInput_apply, length_encPair, encUnary_apply, List.length_replicate]
  have hS_le_3 : S ≤ S ^ 3 := by nlinarith [Nat.one_le_pow 2 S (by omega)]
  have h1_le_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  have hdim_le : I.dim ≤ S := by dsimp [I]; omega
  have heps_le : (encRat I.eps).length ≤ 10 * S := heps_len
  linarith [hH_len, hP_len, hN_len, heps_le, hdim_le, hS_le_3, h1_le_3]

/-- **Theorem 1.1 (`thm:main-result` of `arXiv:2601.13410`)**:
there exists a deterministic multi-tape Turing machine running in time and space
`O(poly(n, m, d, B, log(1 / ε)))` that, given any convex polytope `Ω ⊆ ℝ^d` bounded by `m ≥ 2`
hyperplanes, two linearly separable nonempty interior point sets `P⁺, P⁻ ⊆ int(Ω)` of total size
`n = nPos + nNeg` with `B`-bit rational coordinates, and any accuracy `ε > 0`, outputs a rational
separating hyperplane `K` achieving Hilbert margin at least `optMargin Ω pPos pNeg - ε`. -/
theorem thm_main_result :
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM k Bool State) (C deg : ℕ),
    ∀ {d m nPos nNeg B : ℕ} (Ω : PolytopeDomain d m)
      (pPos : Fin nPos → EuclideanSpace ℝ (Fin d))
      (pNeg : Fin nNeg → EuclideanSpace ℝ (Fin d))
      (ε : ℝ),
      2 ≤ m → 0 < nPos → 0 < nNeg → 0 < ε →
      (∀ i, pPos i ∈ interior Ω.carrier) →
      (∀ j, pNeg j ∈ interior Ω.carrier) →
      IsLinearlySeparable pPos pNeg →
      (∀ l : Fin m, ∀ t : Fin d, IsBBitRat B ((Ω.planes l).normal t)) →
      (∀ l : Fin m, IsBBitRat B (Ω.planes l).offset) →
      (∀ i : Fin nPos, ∀ t : Fin d, IsBBitRat B (pPos i t)) →
      (∀ j : Fin nNeg, ∀ t : Fin d, IsBBitRat B (pNeg j t)) →
      ∃ (I : HilbertSVMInput) (wQ : List ℚ) (cQ : ℚ) (K : Hyperplane d),
        RepresentsSVMInstance I Ω pPos pNeg ∧
        0 < I.eps ∧ (I.eps : ℝ) ≤ ε ∧
        hilbertSVMAlg I = some (wQ, cQ) ∧
        tm.ComputesInTimeAndSpace (encSVMInput I) (encOption encHyperplane (some (wQ, cQ)))
          (C * (nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1) ^ deg)
          (C * (nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1) ^ deg) ∧
        wQ.length = d ∧
        (∀ t : Fin d, (wQ.getD t.val 0 : ℝ) = K.normal t) ∧
        (cQ : ℝ) = K.offset ∧
        AchievesMargin Ω pPos pNeg K (optMargin Ω pPos pNeg - ε) := by
  obtain ⟨tFun, sFun, htPoly, hsPoly, k, State, hFin, tm, htm⟩ := computableInPolyTime_hilbertSVMAlg
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp htPoly
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hsPoly
  set deg := 3 * max dt ds
  set C := (max ct cs) * 2001 ^ (max dt ds)
  refine ⟨k, State, hFin, tm, C, deg, ?_⟩
  intro d m nPos nNeg B Ω pPos pNeg ε hm hnPos hnNeg hε hPos hNeg hsep hPw hPc hPr hNr
  obtain ⟨I, hrep, hepsQ_pos, hepsQ_le, hlenI⟩ :=
    exists_encoded_svmInput hε hPw hPc hPr hNr
  obtain ⟨wQ, cQ, K, halg, hwlen, hKw, hKc, hmargin⟩ :=
    hilbertSVMAlg_correct hm hrep hnPos hnNeg hepsQ_pos hPos hNeg hsep
  set S : ℕ := nPos + nNeg + m + d + B + Nat.clog 2 (Nat.ceil (1 / ε)) + 1
  have hS1 : 1 ≤ S := by omega
  have hlen1 : (encSVMInput I).length + 1 ≤ 2001 * S ^ 3 := by
    have h1 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
    omega
  have hpow_bd (a : ℕ) (ha : a ≤ max dt ds) :
      ((encSVMInput I).length + 1) ^ a ≤ 2001 ^ (max dt ds) * S ^ deg := by
    calc ((encSVMInput I).length + 1) ^ a
        ≤ (2001 * S ^ 3) ^ a := Nat.pow_le_pow_left hlen1 a
      _ ≤ (2001 * S ^ 3) ^ (max dt ds) :=
          Nat.pow_le_pow_right (by nlinarith [Nat.one_le_pow 3 S hS1]) ha
      _ = 2001 ^ (max dt ds) * (S ^ 3) ^ (max dt ds) := Nat.mul_pow _ _ _
      _ = 2001 ^ (max dt ds) * S ^ deg := by rw [← pow_mul]
  have ht_le : tFun (encSVMInput I).length ≤ C * S ^ deg := by
    calc tFun (encSVMInput I).length ≤ ct * ((encSVMInput I).length + 1) ^ dt := hct _
      _ ≤ max ct cs * (2001 ^ (max dt ds) * S ^ deg) :=
          Nat.mul_le_mul (le_max_left _ _) (hpow_bd dt (le_max_left _ _))
      _ = C * S ^ deg := by simp only [C, mul_assoc]
  have hs_le : sFun (encSVMInput I).length ≤ C * S ^ deg := by
    calc sFun (encSVMInput I).length ≤ cs * ((encSVMInput I).length + 1) ^ ds := hcs _
      _ ≤ max ct cs * (2001 ^ (max dt ds) * S ^ deg) :=
          Nat.mul_le_mul (le_max_right _ _) (hpow_bd ds (le_max_right _ _))
      _ = C * S ^ deg := by simp only [C, mul_assoc]
  have hcomp := htm I
  rw [halg] at hcomp
  refine ⟨I, wQ, cQ, K, hrep, hepsQ_pos, hepsQ_le, halg,
    ⟨hcomp.1, hcomp.2.1.mono ht_le, hcomp.2.2.mono hs_le⟩,
    hwlen, hKw, hKc, hmargin.1,
    fun i => (by linarith : optMargin Ω pPos pNeg - ε ≤ optMargin Ω pPos pNeg - (I.eps : ℝ)).trans
      (hmargin.2.1 i),
    fun j => (by linarith : optMargin Ω pPos pNeg - ε ≤ optMargin Ω pPos pNeg - (I.eps : ℝ)).trans
      (hmargin.2.2 j)⟩


end Papers.arxiv_2601_13410
