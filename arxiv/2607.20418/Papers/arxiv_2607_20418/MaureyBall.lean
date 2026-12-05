module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Pure-DP Statistical Query
   Release at the Conjectured Square-Root Rate", arXiv:2607.20418,
   https://arxiv.org/abs/2607.20418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_20418.AnalyticTools
public import Papers.arxiv_2607_20418.Envelope
public import Papers.arxiv_2607_20418.PMWTranscript
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Likelihood-level Maurey domination and Hamming-ball bounds for `arXiv:2607.20418`

This module formalizes Sections 5 (`sec:maurey`) and 6 (`sec:maximal`) of Jack Fitzsimons,
*Pure-DP Statistical Query Release at the Conjectured Square-Root Rate* (`arXiv:2607.20418`):

* Elementary row moves `RowMove D = Option (D × D)`, the Maurey target family `maureyTarget`
  and `maureyFamily` of cardinality at most `(T² + 1)^m` (equations (5.1) and (5.2)), and the
  reusable empirical-sampling mean and MGF estimates `maurey_sample_mean` and
  `maurey_sample_mgf_le`.
* Lemma 5.1 (`lem:likelihood-maurey`): `pmw_likelihood_maurey_le`, pointwise likelihood
  domination over a Hamming ball of radius `R`.
* Lemma 6.1 (`lem:integer-likelihood-moment`): `pmw_integer_likelihood_moment_le`, integer
  likelihood-ratio moments `∑ ω, p_x(ω) (p_v(ω) / p_x(ω))^r ≤ exp(A_R r²)`.
* Reusable near-ball (moment + Hölder) and far-ball (mixture) optimizer `ball_weighted_sum_le`,
  specializing to the uniform PMW one-ball bounds `pmw_ball_mass_le` and `pmw_ball_loss_le`
  (equations (6.4)–(6.11)).
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2607_20418

section MaureySampling

/-! ### Elementary row moves and empirical Maurey sampling (Section 5) -/

/-- Elementary row-move label `{0} ⊔ (D × D)` encoded as `Option (D × D)`. -/
abbrev RowMove (D : Type*) := Option (D × D)

/-- Cardinality `|RowMove D| = |D|² + 1`. -/
theorem card_rowMove (D : Type*) [Fintype D] :
    Fintype.card (RowMove D) = Fintype.card D ^ 2 + 1 := by
  simp [RowMove, sq]

/-- Scalar row-move increment `h(d') - h(d)` for `some (d, d')`, or `0` for `none`. -/
def rowMoveDelta {D : Type*} (h : D → ℝ) : RowMove D → ℝ
  | none => 0
  | some (d, d') => h d' - h d

/-- Every row-move increment of a `[-1, 1]`-valued function lies in `[-2, 2]`. -/
theorem rowMoveDelta_mem_Icc {D : Type*} {h : D → ℝ}
    (hh : ∀ d, h d ∈ Set.Icc (-1 : ℝ) 1) (c : RowMove D) :
    rowMoveDelta h c ∈ Set.Icc (-2 : ℝ) 2 := by
  cases c with
  | none =>
    simp [rowMoveDelta]
  | some p =>
    rcases p with ⟨d, d'⟩
    have h1 := hh d
    have h2 := hh d'
    simp only [rowMoveDelta, Set.mem_Icc]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Deterministic list of `R` row moves padding the `d_H(x, y)` differing coordinates between
`x` and `y` with `R - d_H(x, y)` zero moves. -/
noncomputable def hammingMoveList {D : Type*} [DecidableEq D] {n : ℕ}
    (x y : Fin n → D) (R : ℕ) (j : Fin R) : RowMove D :=
  let diff := Finset.univ.filter fun r : Fin n ↦ x r ≠ y r
  if hj : j.val < diff.card then
    let r := (diff.equivFin.symm ⟨j.val, hj⟩).val
    some (x r, y r)
  else
    none

/-- Summing `rowMoveDelta h` over `hammingMoveList x y R` recovers `∑ r, (h (y r) - h (x r))`
whenever `d_H(x, y) ≤ R`. -/
theorem sum_rowMoveDelta_hammingMoveList {D : Type*} [DecidableEq D] {n : ℕ}
    (x y : Fin n → D) {R : ℕ} (hR : hammingDist x y ≤ R) (h : D → ℝ) :
    ∑ j : Fin R, rowMoveDelta h (hammingMoveList x y R j) =
      ∑ r : Fin n, (h (y r) - h (x r)) := by
  set diff : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ x r ≠ y r
  have hcard : diff.card ≤ R := hR
  have hsplit : ∑ j : Fin R, rowMoveDelta h (hammingMoveList x y R j) =
      ∑ j : Fin diff.card,
        (h (y (diff.equivFin.symm j).val) - h (x (diff.equivFin.symm j).val)) := by
    have hfilter : ∑ j : Fin R, rowMoveDelta h (hammingMoveList x y R j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ j.val < diff.card),
          rowMoveDelta h (hammingMoveList x y R j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · dsimp only [hammingMoveList]
        rw [dite_eq_right hj]
        rfl
    rw [hfilter]
    refine Finset.sum_bij (fun (j : Fin R) (hj : j ∈ Finset.univ.filter fun j : Fin R ↦
        j.val < diff.card) ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin diff.card → ℕ) heq)
    · intro k _
      refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hcard⟩, ?_, ?_⟩
      · simp [k.isLt]
      · rfl
    · intro j hj
      have hlt : j.val < diff.card := (Finset.mem_filter.mp hj).2
      simp only [hammingMoveList, diff, dite_eq_left hlt, rowMoveDelta]
  rw [hsplit]
  have hequiv : ∑ j : Fin diff.card,
        (h (y (diff.equivFin.symm j).val) - h (x (diff.equivFin.symm j).val)) =
      ∑ r : diff, (h (y r.val) - h (x r.val)) :=
    Fintype.sum_equiv diff.equivFin.symm _ _ fun _ ↦ rfl
  rw [hequiv, Finset.sum_coe_sort diff (fun r ↦ h (y r) - h (x r))]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin n ↦ x r ≠ y r)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬x r ≠ y r), (h (y r) - h (x r)) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have heq : x r = y r := not_not.mp (Finset.mem_filter.mp hr).2
    simp [heq]
  rw [hzero, add_zero]

/-- Coordinatewise expectation of the Maurey empirical sample `V(idx)` equals `F_h(y)`. -/
theorem maurey_sample_mean {D : Type*} [DecidableEq D] {n R m : ℕ}
    (hn : 0 < n) (hR : 0 < R) (hm : 0 < m)
    (x y : Fin n → D) (hd : hammingDist x y ≤ R) (h : D → ℝ) :
    (∑ idx : Fin m → Fin R,
        ((∑ r : Fin n, h (x r)) / n +
          (R : ℝ) / ((m : ℝ) * n) *
            ∑ i : Fin m, rowMoveDelta h (hammingMoveList x y R (idx i)))) / (R : ℝ) ^ m =
      (∑ r : Fin n, h (y r)) / n := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hRm_ne : (R : ℝ) ^ m ≠ 0 := pow_ne_zero m hR_pos.ne'
  have hcoord_sum : ∀ i : Fin m,
      ∑ idx : Fin m → Fin R, rowMoveDelta h (hammingMoveList x y R (idx i)) =
        (R : ℝ) ^ (m - 1) * ∑ j : Fin R, rowMoveDelta h (hammingMoveList x y R j) := by
    intro i
    let e : (Fin m → Fin R) ≃ Fin R × ({k : Fin m // k ≠ i} → Fin R) :=
      { toFun := fun idx ↦ (idx i, fun k ↦ idx k.val)
        invFun := fun p k ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩
        left_inv := fun idx ↦ by
          funext k
          dsimp only
          split_ifs with hk
          · subst hk; rfl
          · rfl
        right_inv := fun ⟨v, rest⟩ ↦ by
          ext
          · simp
          · rename_i k
            simp [k.property] }
    rw [Fintype.sum_equiv e (fun idx ↦ rowMoveDelta h (hammingMoveList x y R (idx i)))
      (fun p ↦ rowMoveDelta h (hammingMoveList x y R p.1)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    have hcard_ne : Fintype.card {k : Fin m // k ≠ i} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {k : Fin m // k = i} = 1 := by simp
      omega
    rw [Fintype.card_fun, hcard_ne, Fintype.card_fin, Nat.cast_pow]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcoord_sum, sum_rowMoveDelta_hammingMoveList x y hd h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (R : ℝ) * (R : ℝ) ^ (m - 1) = (R : ℝ) ^ m := by
    cases m with
    | zero => omega
    | succ m' =>
      simp only [Nat.add_sub_cancel, pow_succ']
  have hdiff : ∑ r : Fin n, (h (y r) - h (x r)) =
      (∑ r : Fin n, h (y r)) - ∑ r : Fin n, h (x r) := Finset.sum_sub_distrib _ _
  rw [hdiff]
  calc ((R : ℝ) ^ m * ((∑ r : Fin n, h (x r)) / n) +
          (R : ℝ) / ((m : ℝ) * n) *
            ((m : ℝ) * ((R : ℝ) ^ (m - 1) *
              ((∑ r : Fin n, h (y r)) - ∑ r : Fin n, h (x r))))) / (R : ℝ) ^ m
      = (∑ r : Fin n, h (x r)) / n +
          ((R : ℝ) * (R : ℝ) ^ (m - 1) / (R : ℝ) ^ m) *
            (((∑ r : Fin n, h (y r)) - ∑ r : Fin n, h (x r)) / n) := by
        field_simp
    _ = (∑ r : Fin n, h (y r)) / n := by
        rw [hpow, div_self hRm_ne, one_mul]
        ring

/-- Exponential MGF bound for the Maurey empirical sample `V(idx)` (Hoeffding's lemma across `m`
i.i.d. uniform draws from `Fin R`, equation (5.6)). -/
theorem maurey_sample_mgf_le {D : Type*} [DecidableEq D] {n R m : ℕ}
    (hn : 0 < n) (hR : 0 < R) (hm : 0 < m)
    (x y : Fin n → D) (hd : hammingDist x y ≤ R) {h : D → ℝ}
    (hh : ∀ d, h d ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
    (∑ idx : Fin m → Fin R,
        Real.exp (t * (((∑ r : Fin n, h (x r)) / n +
          (R : ℝ) / ((m : ℝ) * n) *
            ∑ i : Fin m, rowMoveDelta h (hammingMoveList x y R (idx i))) -
          (∑ r : Fin n, h (y r)) / n))) / (R : ℝ) ^ m ≤
      Real.exp (2 * t ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2)) := by
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set μ_move : ℝ := (∑ j : Fin R, rowMoveDelta h (hammingMoveList x y R j)) / R
  have hshift : ∀ idx : Fin m → Fin R,
      ((∑ r : Fin n, h (x r)) / n +
          (R : ℝ) / ((m : ℝ) * n) *
            ∑ i : Fin m, rowMoveDelta h (hammingMoveList x y R (idx i))) -
          (∑ r : Fin n, h (y r)) / n =
        ∑ i : Fin m, (R : ℝ) / ((m : ℝ) * n) *
          (rowMoveDelta h (hammingMoveList x y R (idx i)) - μ_move) := by
    intro idx
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hμ : (R : ℝ) / ((m : ℝ) * n) * ((m : ℝ) * μ_move) =
        ((∑ r : Fin n, h (y r)) - ∑ r : Fin n, h (x r)) / n := by
      dsimp only [μ_move]
      rw [sum_rowMoveDelta_hammingMoveList x y hd h, Finset.sum_sub_distrib]
      field_simp
    have hsub : (∑ r : Fin n, h (x r)) / n - (∑ r : Fin n, h (y r)) / n =
        -(((∑ r : Fin n, h (y r)) - ∑ r : Fin n, h (x r)) / n) := by ring
    linarith [mul_sub ((R : ℝ) / ((m : ℝ) * n))
      (∑ i : Fin m, rowMoveDelta h (hammingMoveList x y R (idx i))) ((m : ℝ) * μ_move)]
  set scale : ℝ := t * ((R : ℝ) / ((m : ℝ) * n))
  have hprod : ∑ idx : Fin m → Fin R,
      Real.exp (t * (((∑ r : Fin n, h (x r)) / n +
        (R : ℝ) / ((m : ℝ) * n) *
          ∑ i : Fin m, rowMoveDelta h (hammingMoveList x y R (idx i))) -
        (∑ r : Fin n, h (y r)) / n)) =
      (∑ j : Fin R,
        Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R j) - μ_move))) ^ m := by
    have hterm : ∀ idx : Fin m → Fin R,
        Real.exp (t * (((∑ r : Fin n, h (x r)) / n +
          (R : ℝ) / ((m : ℝ) * n) *
            ∑ i : Fin m, rowMoveDelta h (hammingMoveList x y R (idx i))) -
          (∑ r : Fin n, h (y r)) / n)) =
        ∏ i : Fin m,
          Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R (idx i)) - μ_move)) := by
      intro idx
      rw [hshift idx, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [scale]
      congr 1
      ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (j : Fin R) ↦
      Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R j) - μ_move)))]
    simp
  rw [hprod, ← div_pow]
  have hsingle : (∑ j : Fin R,
      Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R j) - μ_move))) / R ≤
      Real.exp (scale ^ 2 * (2 - (-2 : ℝ)) ^ 2 / 8) := by
    have hhoeff := hoeffding_finset_le (fun _ : Fin R ↦ (1 : ℝ) / R)
      (fun _ ↦ by positivity)
      (by simp [hR_pos.ne'])
      (fun j ↦ rowMoveDelta h (hammingMoveList x y R j))
      (fun j ↦ rowMoveDelta_mem_Icc hh _) scale
    have hmean_eq : (∑ b : Fin R, (1 : ℝ) / R * rowMoveDelta h (hammingMoveList x y R b)) =
        μ_move := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rw [hmean_eq] at hhoeff
    have hlhs : ∑ a : Fin R, (1 : ℝ) / R *
        Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R a) - μ_move)) =
        (∑ j : Fin R,
          Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R j) - μ_move))) / R := by
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    linarith
  calc ((∑ j : Fin R,
          Real.exp (scale * (rowMoveDelta h (hammingMoveList x y R j) - μ_move))) / R) ^ m
      ≤ (Real.exp (scale ^ 2 * (2 - (-2 : ℝ)) ^ 2 / 8)) ^ m :=
        pow_le_pow_left₀
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hR_pos.le) hsingle m
    _ = Real.exp ((m : ℝ) * (scale ^ 2 * (2 - (-2 : ℝ)) ^ 2 / 8)) :=
        (Real.exp_nat_mul _ m).symm
    _ = Real.exp (2 * t ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2)) := by
        congr 1
        dsimp only [scale]
        field_simp
        ring

end MaureySampling

section PMWMaureyAndMoments

variable {D Q : Type*}

/-- Surrogate target vector `v(code) ∈ 𝒱_{x, R, m}` indexed by `code : Fin m → RowMove D`
(equation (5.1)). -/
noncomputable def maureyTarget {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (R m : ℕ)
    (code : Fin m → RowMove D) (s : SignedQuery Q) : ℝ :=
  datasetTarget q x s +
    (R : ℝ) / ((m : ℝ) * n) * ∑ i : Fin m, rowMoveDelta (evalSigned q s) (code i)

/-- Every Maurey surrogate target is admissible. -/
theorem isAdmissibleTarget_maureyTarget {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D)
    (R m : ℕ) (code : Fin m → RowMove D) :
    IsAdmissibleTarget (maureyTarget q x R m code) := by
  intro s
  have hdelta : ∀ c : RowMove D,
      rowMoveDelta (evalSigned q (negSigned s)) c = -rowMoveDelta (evalSigned q s) c := by
    intro c
    cases c with
    | none => simp [rowMoveDelta]
    | some p =>
      rcases p with ⟨d, d'⟩
      simp [rowMoveDelta]
      ring
  simp only [maureyTarget, isAdmissibleTarget_datasetTarget q x s, hdelta,
    Finset.sum_neg_distrib, mul_neg, neg_add]

/-- Every Maurey surrogate target lies within target distance `R` of `a(x)`. -/
theorem targetDist_maureyTarget_le [Fintype Q] [Nonempty Q] {n R m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (x : Fin n → D) (code : Fin m → RowMove D) :
    targetDist n (maureyTarget q x R m code) (datasetTarget q x) ≤ R := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine targetDist_le_of_forall_abs_sub_le (fun s ↦ ?_) hn
  rw [maureyTarget, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
  calc (R : ℝ) / ((m : ℝ) * n) * |∑ i : Fin m, rowMoveDelta (evalSigned q s) (code i)|
      ≤ (R : ℝ) / ((m : ℝ) * n) * ∑ i : Fin m, |rowMoveDelta (evalSigned q s) (code i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (R : ℝ) / ((m : ℝ) * n) * ∑ _i : Fin m, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            abs_le.mpr (rowMoveDelta_mem_Icc (evalSigned_mem_Icc hq s) (code i)))
          (by positivity)
    _ = 2 * (R : ℝ) / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The finite Maurey surrogate family `𝒱_{x, R, m}` (equation (5.1)). -/
noncomputable def maureyFamily [Fintype D] {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (R m : ℕ) :
    Finset (SignedQuery Q → ℝ) := by
  classical
  exact Finset.univ.image (maureyTarget q x R m)

/-- Cardinality bound `|𝒱_{x, R, m}| ≤ (T² + 1)^m` (equation (5.2)). -/
theorem card_maureyFamily_le [Fintype D] {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (R m : ℕ) :
    (maureyFamily q x R m).card ≤ (Fintype.card D ^ 2 + 1) ^ m := by
  classical
  calc (maureyFamily q x R m).card
      ≤ (Finset.univ : Finset (Fin m → RowMove D)).card := Finset.card_image_le
    _ = (Fintype.card D ^ 2 + 1) ^ m := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_rowMove]

variable [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]

omit [Nonempty D] in
/-- **Lemma 5.1 (`lem:likelihood-maurey`)**: pointwise likelihood domination over a Hamming ball
of radius `R` (equation (5.3)). -/
theorem pmw_likelihood_maurey_le [DecidableEq D] {n J R m : ℕ} (hn : 0 < n) (hR : 1 ≤ R)
    (hm : 1 ≤ m) {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (γ η : ℝ) (x y : Fin n → D) (hd : hammingDist x y ≤ R)
    (ω : Fin J → SignedQuery Q) :
    pmwTranscriptMass q γ η (datasetTarget q y) ω ≤
      Real.exp (pmwKappa J η n * (R : ℝ) ^ 2 / m) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun code : Fin m → RowMove D ↦
            pmwTranscriptMass q γ η (maureyTarget q x R m code) ω) := by
  have hR_pos : 0 < R := hR
  have hm_pos : 0 < m := hm
  have hR_rpos : (0 : ℝ) < R := by exact_mod_cast hR_pos
  have hRm_pos : (0 : ℝ) < (R : ℝ) ^ m := pow_pos hR_rpos m
  let codeOf : (Fin m → Fin R) → (Fin m → RowMove D) :=
    fun idx i ↦ hammingMoveList x y R (idx i)
  let V : (Fin m → Fin R) → SignedQuery Q → ℝ :=
    fun idx ↦ maureyTarget q x R m (codeOf idx)
  have hV_mean : ∀ s : SignedQuery Q,
      (∑ idx : Fin m → Fin R, (V idx s - datasetTarget q y s)) / (R : ℝ) ^ m = 0 := by
    intro s
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sub_div,
      mul_div_cancel_left₀ _ hRm_pos.ne']
    have hm_eq := maurey_sample_mean hn hR_pos hm_pos x y hd (evalSigned q s)
    rw [← distEval_empiricalDist x, ← distEval_empiricalDist y,
      distEval_empiricalDist_evalSigned, distEval_empiricalDist_evalSigned] at hm_eq
    have hveq : (∑ idx : Fin m → Fin R, V idx s) / (R : ℝ) ^ m = datasetTarget q y s := by
      simpa only [V, codeOf, maureyTarget] using hm_eq
    linarith
  have hround : ∀ t : Fin J,
      (∑ idx : Fin m → Fin R,
          (-Real.log (pmwStepProb q η (V idx) (pmwIterate q γ ω t) (ω t)) -
            (-Real.log (pmwStepProb q η (datasetTarget q y) (pmwIterate q γ ω t) (ω t))))) /
          (R : ℝ) ^ m ≤
        2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2) := by
    intro t
    set μ := pmwIterate q γ ω t
    have hstep_eq : ∀ idx : Fin m → Fin R,
        -Real.log (pmwStepProb q η (V idx) μ (ω t)) -
            (-Real.log (pmwStepProb q η (datasetTarget q y) μ (ω t))) =
          Real.log (∑ u : SignedQuery Q,
            pmwStepProb q η (datasetTarget q y) μ u *
              Real.exp (η * (V idx u - datasetTarget q y u))) -
            η * (V idx (ω t) - datasetTarget q y (ω t)) := fun idx ↦
      neg_log_pmwStepProb_sub_eq q η (V idx) (datasetTarget q y) μ (ω t)
    simp_rw [hstep_eq]
    rw [Finset.sum_sub_distrib, sub_div, ← Finset.mul_sum, mul_div_assoc, hV_mean (ω t),
      mul_zero, sub_zero]
    have hjensen :
        (∑ idx : Fin m → Fin R, Real.log (∑ u : SignedQuery Q,
          pmwStepProb q η (datasetTarget q y) μ u *
            Real.exp (η * (V idx u - datasetTarget q y u)))) / (R : ℝ) ^ m ≤
        Real.log ((∑ idx : Fin m → Fin R, ∑ u : SignedQuery Q,
          pmwStepProb q η (datasetTarget q y) μ u *
            Real.exp (η * (V idx u - datasetTarget q y u))) / (R : ℝ) ^ m) := by
      have h := sum_mul_log_le_log_sum_mul (α := Fin m → Fin R)
        (g := fun idx ↦ ∑ u : SignedQuery Q,
          pmwStepProb q η (datasetTarget q y) μ u *
            Real.exp (η * (V idx u - datasetTarget q y u)))
        (fun _ ↦ 1 / (R : ℝ) ^ m) (fun _ ↦ by positivity)
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, one_div, mul_inv_cancel₀ hRm_pos.ne'])
        (fun idx ↦ Finset.sum_pos
          (fun u _ ↦ mul_pos (pmwStepProb_pos q η (datasetTarget q y) μ u) (Real.exp_pos _))
          Finset.univ_nonempty)
      simpa only [← Finset.mul_sum, one_div, inv_mul_eq_div, ← Finset.sum_div] using h
    have hinner_le :
        (∑ idx : Fin m → Fin R, ∑ u : SignedQuery Q,
          pmwStepProb q η (datasetTarget q y) μ u *
            Real.exp (η * (V idx u - datasetTarget q y u))) / (R : ℝ) ^ m ≤
        Real.exp (2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2)) := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ u : SignedQuery Q,
            (∑ idx : Fin m → Fin R,
              pmwStepProb q η (datasetTarget q y) μ u *
                Real.exp (η * (V idx u - datasetTarget q y u))) / (R : ℝ) ^ m
          = ∑ u : SignedQuery Q, pmwStepProb q η (datasetTarget q y) μ u *
              ((∑ idx : Fin m → Fin R,
                Real.exp (η * (V idx u - datasetTarget q y u))) / (R : ℝ) ^ m) := by
            refine Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ u : SignedQuery Q, pmwStepProb q η (datasetTarget q y) μ u *
              Real.exp (2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left ?_ (pmwStepProb_pos _ _ _ _ _).le
            have hmgf := maurey_sample_mgf_le hn hR_pos hm_pos x y hd (evalSigned_mem_Icc hq u) η
            rw [← distEval_empiricalDist x, ← distEval_empiricalDist y,
              distEval_empiricalDist_evalSigned, distEval_empiricalDist_evalSigned] at hmgf
            simpa only [V, codeOf, maureyTarget] using hmgf
        _ = Real.exp (2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2)) := by
            rw [← Finset.sum_mul, sum_pmwStepProb_eq_one, one_mul]
    have hinner_pos : 0 < (∑ idx : Fin m → Fin R, ∑ u : SignedQuery Q,
        pmwStepProb q η (datasetTarget q y) μ u *
          Real.exp (η * (V idx u - datasetTarget q y u))) / (R : ℝ) ^ m := by
      have : Nonempty (Fin m → Fin R) := ⟨fun _ ↦ ⟨0, hR_pos⟩⟩
      exact div_pos (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos
        (fun u _ ↦ mul_pos (pmwStepProb_pos _ _ _ _ _) (Real.exp_pos _)) Finset.univ_nonempty)
        Finset.univ_nonempty) hRm_pos
    calc (∑ idx : Fin m → Fin R, Real.log (∑ u : SignedQuery Q,
            pmwStepProb q η (datasetTarget q y) μ u *
              Real.exp (η * (V idx u - datasetTarget q y u)))) / (R : ℝ) ^ m
        ≤ Real.log ((∑ idx : Fin m → Fin R, ∑ u : SignedQuery Q,
            pmwStepProb q η (datasetTarget q y) μ u *
              Real.exp (η * (V idx u - datasetTarget q y u))) / (R : ℝ) ^ m) :=
          hjensen
      _ ≤ Real.log (Real.exp (2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2))) :=
          Real.log_le_log hinner_pos hinner_le
      _ = 2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2) := Real.log_exp _
  have hlog_total :
      Real.log (pmwTranscriptMass q γ η (datasetTarget q y) ω) ≤
        (∑ idx : Fin m → Fin R, Real.log (pmwTranscriptMass q γ η (V idx) ω)) / (R : ℝ) ^ m +
          pmwKappa J η n * (R : ℝ) ^ 2 / m := by
    have hsum_rounds := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
      (fun t _ ↦ hround t)
    have hrhs : ∑ _t : Fin J, 2 * η ^ 2 * (R : ℝ) ^ 2 / ((m : ℝ) * (n : ℝ) ^ 2) =
        pmwKappa J η n * (R : ℝ) ^ 2 / m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_two_mul_sq_div_eq_pmwKappa]
    have hlhs : ∑ t : Fin J,
        (∑ idx : Fin m → Fin R,
          (-Real.log (pmwStepProb q η (V idx) (pmwIterate q γ ω t) (ω t)) -
            (-Real.log (pmwStepProb q η (datasetTarget q y) (pmwIterate q γ ω t) (ω t))))) /
          (R : ℝ) ^ m =
        Real.log (pmwTranscriptMass q γ η (datasetTarget q y) ω) -
          (∑ idx : Fin m → Fin R, Real.log (pmwTranscriptMass q γ η (V idx) ω)) / (R : ℝ) ^ m := by
      rw [← Finset.sum_div, Finset.sum_comm]
      have hidx : ∀ idx : Fin m → Fin R,
          ∑ t : Fin J,
            (-Real.log (pmwStepProb q η (V idx) (pmwIterate q γ ω t) (ω t)) -
              (-Real.log (pmwStepProb q η (datasetTarget q y) (pmwIterate q γ ω t) (ω t)))) =
          Real.log (pmwTranscriptMass q γ η (datasetTarget q y) ω) -
            Real.log (pmwTranscriptMass q γ η (V idx) ω) := by
        intro idx
        rw [log_pmwTranscriptMass q γ η (datasetTarget q y) ω,
          log_pmwTranscriptMass q γ η (V idx) ω, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      simp_rw [hidx]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sub_div,
        mul_div_cancel_left₀ _ hRm_pos.ne']
    linarith
  set Mmax := Finset.univ.sup' Finset.univ_nonempty
    (fun code : Fin m → RowMove D ↦ pmwTranscriptMass q γ η (maureyTarget q x R m code) ω)
  have hMmax_pos : 0 < Mmax := by
    let c₀ : Fin m → RowMove D := fun _ ↦ none
    exact lt_of_lt_of_le (pmwTranscriptMass_pos q γ η (maureyTarget q x R m c₀) ω)
      (Finset.le_sup' (f := fun code : Fin m → RowMove D ↦
        pmwTranscriptMass q γ η (maureyTarget q x R m code) ω) (Finset.mem_univ c₀))
  have havg_le_log :
      (∑ idx : Fin m → Fin R, Real.log (pmwTranscriptMass q γ η (V idx) ω)) / (R : ℝ) ^ m ≤
        Real.log Mmax := by
    rw [div_le_iff₀ hRm_pos]
    calc ∑ idx : Fin m → Fin R, Real.log (pmwTranscriptMass q γ η (V idx) ω)
        ≤ ∑ _idx : Fin m → Fin R, Real.log Mmax :=
          Finset.sum_le_sum fun idx _ ↦ Real.log_le_log (pmwTranscriptMass_pos _ _ _ _ _)
            (Finset.le_sup' (f := fun code : Fin m → RowMove D ↦
              pmwTranscriptMass q γ η (maureyTarget q x R m code) ω) (Finset.mem_univ (codeOf idx)))
      _ = Real.log Mmax * (R : ℝ) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  have hlog_final : Real.log (pmwTranscriptMass q γ η (datasetTarget q y) ω) ≤
      Real.log (Real.exp (pmwKappa J η n * (R : ℝ) ^ 2 / m) * Mmax) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hMmax_pos.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (pmwTranscriptMass_pos _ _ _ _ _)
    (mul_pos (Real.exp_pos _) hMmax_pos)).mp hlog_final

omit [Nonempty D] in
/-- **Lemma 6.1 (`lem:integer-likelihood-moment`)**: for any target `v` with
`d_*(v, a(x)) ≤ R` and every natural number `r`,
`∑ ω, p_x(ω) (p_v(ω) / p_x(ω))^r ≤ exp(κ R² r²)`. -/
theorem pmw_integer_likelihood_moment_le {n J : ℕ} (hn : 0 < n)
    (q : Q → D → ℝ) (γ η : ℝ) (x : Fin n → D) (v : SignedQuery Q → ℝ) {R : ℝ}
    (hv : targetDist n v (datasetTarget q x) ≤ R) (r : ℕ) :
    ∑ ω : Fin J → SignedQuery Q,
        pmwTranscriptMass q γ η (datasetTarget q x) ω *
          (pmwTranscriptMass q γ η v ω /
            pmwTranscriptMass q γ η (datasetTarget q x) ω) ^ r ≤
      Real.exp (pmwKappa J η n * R ^ 2 * (r : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : ∀ s : SignedQuery Q,
      v s - datasetTarget q x s ∈ Set.Icc (-(2 * R / n)) (2 * R / n) := by
    intro s
    rw [Set.mem_Icc, ← abs_le]
    exact (abs_sub_le_two_mul_targetDist_div hn v (datasetTarget q x) s).trans
      (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
  induction J with
  | zero =>
    simp [pmwTranscriptMass_zero, pmwKappa_zero]
  | succ k ih =>
    rw [← Fintype.sum_equiv (finSnocEquiv (SignedQuery Q) k)
      (fun p ↦ pmwTranscriptMass q γ η (datasetTarget q x) (finSnocEquiv (SignedQuery Q) k p) *
        (pmwTranscriptMass q γ η v (finSnocEquiv (SignedQuery Q) k p) /
          pmwTranscriptMass q γ η (datasetTarget q x) (finSnocEquiv (SignedQuery Q) k p)) ^ r)
      (fun ω ↦ pmwTranscriptMass q γ η (datasetTarget q x) ω *
        (pmwTranscriptMass q γ η v ω / pmwTranscriptMass q γ η (datasetTarget q x) ω) ^ r)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    have hfactor : ∀ (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q),
        pmwTranscriptMass q γ η (datasetTarget q x) (Fin.snoc ω₀ s) *
            (pmwTranscriptMass q γ η v (Fin.snoc ω₀ s) /
              pmwTranscriptMass q γ η (datasetTarget q x) (Fin.snoc ω₀ s)) ^ r =
          (pmwTranscriptMass q γ η (datasetTarget q x) ω₀ *
            (pmwTranscriptMass q γ η v ω₀ /
              pmwTranscriptMass q γ η (datasetTarget q x) ω₀) ^ r) *
          (pmwStepProb q η (datasetTarget q x)
              (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s *
            (pmwStepProb q η v (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s /
              pmwStepProb q η (datasetTarget q x)
                (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s) ^ r) := by
      intro ω₀ s
      rw [pmwTranscriptMass_snoc, pmwTranscriptMass_snoc, mul_div_mul_comm, mul_pow]
      ring
    have hstep : ∀ μ : D → ℝ,
        ∑ s : SignedQuery Q,
          pmwStepProb q η (datasetTarget q x) μ s *
            (pmwStepProb q η v μ s / pmwStepProb q η (datasetTarget q x) μ s) ^ r ≤
          Real.exp (2 * η ^ 2 * R ^ 2 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
      intro μ
      refine (pmwStepProb_ratio_moment_le q η v (datasetTarget q x) μ hB r).trans_eq ?_
      congr 1
      field_simp
    simp only [finSnocEquiv_apply]
    calc ∑ ω₀ : Fin k → SignedQuery Q, ∑ s : SignedQuery Q,
            pmwTranscriptMass q γ η (datasetTarget q x) (Fin.snoc ω₀ s) *
              (pmwTranscriptMass q γ η v (Fin.snoc ω₀ s) /
                pmwTranscriptMass q γ η (datasetTarget q x) (Fin.snoc ω₀ s)) ^ r
        = ∑ ω₀ : Fin k → SignedQuery Q,
            (pmwTranscriptMass q γ η (datasetTarget q x) ω₀ *
              (pmwTranscriptMass q γ η v ω₀ /
                pmwTranscriptMass q γ η (datasetTarget q x) ω₀) ^ r) *
            ∑ s : SignedQuery Q,
              pmwStepProb q η (datasetTarget q x)
                  (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s *
                (pmwStepProb q η v (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s /
                  pmwStepProb q η (datasetTarget q x)
                    (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s) ^ r := by
          refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ hfactor ω₀ s
      _ ≤ ∑ ω₀ : Fin k → SignedQuery Q,
            (pmwTranscriptMass q γ η (datasetTarget q x) ω₀ *
              (pmwTranscriptMass q γ η v ω₀ /
                pmwTranscriptMass q γ η (datasetTarget q x) ω₀) ^ r) *
            Real.exp (2 * η ^ 2 * R ^ 2 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun ω₀ _ ↦ mul_le_mul_of_nonneg_left (hstep _) ?_
          exact mul_nonneg (pmwTranscriptMass_pos _ _ _ _ _).le
            (pow_nonneg (div_nonneg (pmwTranscriptMass_pos _ _ _ _ _).le
              (pmwTranscriptMass_pos _ _ _ _ _).le) r)
      _ = (∑ ω₀ : Fin k → SignedQuery Q,
            pmwTranscriptMass q γ η (datasetTarget q x) ω₀ *
              (pmwTranscriptMass q γ η v ω₀ /
                pmwTranscriptMass q γ η (datasetTarget q x) ω₀) ^ r) *
            Real.exp (2 * η ^ 2 * R ^ 2 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp (pmwKappa k η n * R ^ 2 * (r : ℝ) ^ 2) *
            Real.exp (2 * η ^ 2 * R ^ 2 * (r : ℝ) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (pmwKappa (k + 1) η n * R ^ 2 * (r : ℝ) ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          rw [pmwKappa_succ]
          ring

end PMWMaureyAndMoments

section NearFarOptimizer

/-! ### Reusable near-ball (moment + Hölder) and far-ball (mixture) optimizer (Section 6) -/

/-- Near-regime integer exponent arithmetic (equation (6.4)):
for `0 < A ≤ L`, with `r = ⌈√(L / A)⌉ + 1`, we have `2 ≤ r` and
`A + L / r + A * r ≤ 5 * √(A * L)`. -/
theorem near_exponent_bound {A L : ℝ} (hA : 0 < A) (hAL : A ≤ L) :
    let r : ℕ := Nat.ceil (Real.sqrt (L / A)) + 1
    2 ≤ r ∧ A + L / (r : ℝ) + A * (r : ℝ) ≤ 5 * Real.sqrt (A * L) := by
  have hL : 0 < L := lt_of_lt_of_le hA hAL
  have h1 : 1 ≤ L / A := (one_le_div hA).mpr hAL
  have hsqrt_ge1 : 1 ≤ Real.sqrt (L / A) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (L / A) := Real.sqrt_le_sqrt h1
  set r : ℕ := Nat.ceil (Real.sqrt (L / A)) + 1
  have hr2 : 2 ≤ r := by
    have hceil1 : 1 ≤ Nat.ceil (Real.sqrt (L / A)) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : Real.sqrt (L / A) ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    omega
  refine ⟨hr2, ?_⟩
  have hsqrt_le_r : Real.sqrt (L / A) ≤ (r : ℝ) := by
    have hceil := Nat.le_ceil (Real.sqrt (L / A))
    push_cast [r]
    linarith
  have hr_lt : (r : ℝ) < Real.sqrt (L / A) + 2 := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (L / A))
    push_cast [r]
    linarith
  have hA_le_geom : A ≤ Real.sqrt (A * L) := by
    calc A = Real.sqrt (A * A) := (Real.sqrt_mul_self hA.le).symm
      _ ≤ Real.sqrt (A * L) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAL hA.le)
  have hprod_sqrt : A * Real.sqrt (L / A) = Real.sqrt (A * L) := by
    rw [Real.sqrt_div hL.le]
    have hAs : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    rw [Real.sqrt_mul hA.le]
    have hAs_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    field_simp
    nlinarith
  have hL_div_r : L / (r : ℝ) ≤ Real.sqrt (A * L) := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hr2
    have hsqrt_pos : 0 < Real.sqrt (L / A) := lt_of_lt_of_le zero_lt_one hsqrt_ge1
    calc L / (r : ℝ) ≤ L / Real.sqrt (L / A) :=
          div_le_div_of_nonneg_left hL.le hsqrt_pos hsqrt_le_r
      _ = Real.sqrt (A * L) := by
          rw [Real.sqrt_div hL.le, Real.sqrt_mul hA.le]
          have hLs : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
          have hLs_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
          field_simp
          nlinarith
  have hAr : A * (r : ℝ) ≤ 3 * Real.sqrt (A * L) := by
    have h1 : A * (r : ℝ) ≤ A * (Real.sqrt (L / A) + 2) :=
      mul_le_mul_of_nonneg_left hr_lt.le hA.le
    linarith
  linarith

/-- Far-regime code-length arithmetic (equation (6.10)):
for `0 < L < A`, with `m = max 1 ⌈√(A / L)⌉`, we have `1 ≤ m` and
`A / m + m * L ≤ 3 * √(A * L)`. -/
theorem far_exponent_bound {A L : ℝ} (hL : 0 < L) (hLA : L < A) :
    let m : ℕ := max 1 (Nat.ceil (Real.sqrt (A / L)))
    1 ≤ m ∧ A / (m : ℝ) + (m : ℝ) * L ≤ 3 * Real.sqrt (A * L) := by
  have hA : 0 < A := lt_trans hL hLA
  have hgt1 : 1 < A / L := (one_lt_div hL).mpr hLA
  have hsqrt_gt1 : 1 < Real.sqrt (A / L) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (A / L) := Real.sqrt_lt_sqrt zero_le_one hgt1
  set m : ℕ := max 1 (Nat.ceil (Real.sqrt (A / L)))
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hm_eq : m = Nat.ceil (Real.sqrt (A / L)) := by
    have hceil1 : 1 ≤ Nat.ceil (Real.sqrt (A / L)) := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : Real.sqrt (A / L) ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    exact max_eq_right hceil1
  refine ⟨hm1, ?_⟩
  have hsqrt_le_m : Real.sqrt (A / L) ≤ (m : ℝ) := by
    rw [hm_eq]
    exact Nat.le_ceil _
  have hm_lt : (m : ℝ) < Real.sqrt (A / L) + 1 := by
    rw [hm_eq]
    exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hL_le_geom : L ≤ Real.sqrt (A * L) := by
    calc L = Real.sqrt (L * L) := (Real.sqrt_mul_self hL.le).symm
      _ ≤ Real.sqrt (A * L) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hLA.le hL.le)
  have hA_div_m : A / (m : ℝ) ≤ Real.sqrt (A * L) := by
    have hsqrt_pos : 0 < Real.sqrt (A / L) := by linarith
    calc A / (m : ℝ) ≤ A / Real.sqrt (A / L) :=
          div_le_div_of_nonneg_left hA.le hsqrt_pos hsqrt_le_m
      _ = Real.sqrt (A * L) := by
          rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
          have hAs : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
          have hAs_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
          field_simp
          nlinarith
  have hmL : (m : ℝ) * L ≤ 2 * Real.sqrt (A * L) := by
    have hprod_sqrt : Real.sqrt (A / L) * L = Real.sqrt (A * L) := by
      rw [Real.sqrt_div hA.le, Real.sqrt_mul hA.le]
      have hLs : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
      have hLs_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      field_simp
      nlinarith
    have h1 : (m : ℝ) * L ≤ (Real.sqrt (A / L) + 1) * L :=
      mul_le_mul_of_nonneg_right hm_lt.le hL.le
    linarith
  linarith

/-- Unified near/far Hamming-ball bound (equations (6.5)–(6.11) and (9.8)–(9.9)):
given a ball maximum `H : Ω → ℝ`, center distribution `P₀ : PMF Ω`, codebook mass families
`codeMass m : (Fin m → Code) → Ω → ℝ` with `|Code| = K_code ≥ 2`, `L = log K_code`,
and scale `A > 0`, if Maurey domination holds for all `m ≥ 1`, integer moments hold at `m = 1`,
and `L_2` (near) / `L_1` (far) bounds hold for `φ ≥ 0`, then
`∑ ω, H ω * φ ω ≤ exp(5 √(A L)) * B_far`. -/
theorem ball_weighted_sum_le {Ω Code : Type*} [Fintype Ω] [Fintype Code] [Nonempty Code]
    (hK2 : 2 ≤ Fintype.card Code)
    (P₀ : PMF Ω) (hP₀_pos : ∀ ω, 0 < (P₀ ω).toReal)
    (H : Ω → ℝ) (codeMass : (m : ℕ) → (Fin m → Code) → Ω → ℝ)
    (hcode_nn : ∀ m c ω, 0 ≤ codeMass m c ω)
    {A Bnear Bfar : ℝ} (hA : 0 < A) (hBnear_nn : 0 ≤ Bnear) (hB_le : Bnear ≤ Bfar)
    (hmaurey : ∀ m : ℕ, 1 ≤ m → ∀ ω : Ω,
      H ω ≤ Real.exp (A / m) *
        Finset.univ.sup' Finset.univ_nonempty (fun c : Fin m → Code ↦ codeMass m c ω))
    (hmoment : ∀ (c : Fin 1 → Code) (r : ℕ),
      ∑ ω : Ω, (P₀ ω).toReal * (codeMass 1 c ω / (P₀ ω).toReal) ^ r ≤
        Real.exp (A * (r : ℝ) ^ 2))
    {φ : Ω → ℝ} (hφ : ∀ ω, 0 ≤ φ ω)
    (hnear_l2 : finiteL2Norm P₀ φ ≤ Bnear)
    (hfar_l1 : ∀ (m : ℕ), 1 ≤ m → ∀ c : Fin m → Code,
      ∑ ω : Ω, codeMass m c ω * φ ω ≤ Bfar) :
    ∑ ω : Ω, H ω * φ ω ≤ Real.exp (5 * Real.sqrt (A * Real.log (Fintype.card Code))) * Bfar := by
  set L : ℝ := Real.log (Fintype.card Code)
  have hK_pos : (0 : ℝ) < Fintype.card Code := by exact_mod_cast Fintype.card_pos (α := Code)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hK2)
  have hBfar_nn : 0 ≤ Bfar := le_trans hBnear_nn hB_le
  by_cases hAL : A ≤ L
  · -- Near regime: m = 1, integer likelihood-ratio moment + Hölder's inequality
    obtain ⟨hr2, hexp_near⟩ := near_exponent_bound hA hAL
    set r : ℕ := Nat.ceil (Real.sqrt (L / A)) + 1
    have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    set b : ℝ := (r : ℝ) / ((r : ℝ) - 1)
    have hb1 : 1 ≤ b := by
      dsimp only [b]
      rw [one_le_div (by linarith)]
      linarith
    have hb2 : b ≤ 2 := by
      dsimp only [b]
      rw [div_le_iff₀ (by linarith)]
      have hr2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      linarith
    have hrb : (r : ℝ).HolderConjugate b := Real.holderConjugate_iff.mpr ⟨hr_gt1, by
      dsimp only [b]
      field_simp
      ring⟩
    let Λmax : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun c : Fin 1 → Code ↦ codeMass 1 c ω / (P₀ ω).toReal)
    have hΛ_nn : ∀ ω, 0 ≤ Λmax ω := fun ω ↦ by
      obtain ⟨c₀⟩ := ‹Nonempty Code›
      exact le_trans (div_nonneg (hcode_nn 1 (fun _ ↦ c₀) ω) (hP₀_pos ω).le)
        (Finset.le_sup' (f := fun c : Fin 1 → Code ↦ codeMass 1 c ω / (P₀ ω).toReal)
          (Finset.mem_univ (fun _ ↦ c₀)))
    have hH_le : ∀ ω, H ω ≤ Real.exp A * ((P₀ ω).toReal * Λmax ω) := by
      intro ω
      have hm1 := hmaurey 1 le_rfl ω
      simp only [Nat.cast_one, div_one] at hm1
      refine hm1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      refine Finset.sup'_le _ _ fun c _ ↦ ?_
      have hle : codeMass 1 c ω / (P₀ ω).toReal ≤ Λmax ω :=
        Finset.le_sup' (f := fun c' : Fin 1 → Code ↦ codeMass 1 c' ω / (P₀ ω).toReal)
          (Finset.mem_univ c)
      exact ((div_le_iff₀ (hP₀_pos ω)).mp hle).trans_eq (mul_comm _ _)
    have hΛ_pow : ∀ ω, Λmax ω ^ (r : ℝ) ≤
        ∑ c : Fin 1 → Code, (codeMass 1 c ω / (P₀ ω).toReal) ^ r := by
      intro ω
      obtain ⟨cStar, _, hcStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun c : Fin 1 → Code ↦ codeMass 1 c ω / (P₀ ω).toReal)
      rw [show Λmax ω = codeMass 1 cStar ω / (P₀ ω).toReal from hcStar, Real.rpow_natCast]
      exact Finset.single_le_sum
        (f := fun c : Fin 1 → Code ↦ (codeMass 1 c ω / (P₀ ω).toReal) ^ r)
        (fun c _ ↦ pow_nonneg (div_nonneg (hcode_nn 1 c ω) (hP₀_pos ω).le) r)
        (Finset.mem_univ cStar)
    have hΛ_moment : ∑ ω : Ω, (P₀ ω).toReal * Λmax ω ^ (r : ℝ) ≤
        (Fintype.card Code : ℝ) * Real.exp (A * (r : ℝ) ^ 2) := by
      calc ∑ ω : Ω, (P₀ ω).toReal * Λmax ω ^ (r : ℝ)
          ≤ ∑ ω : Ω, (P₀ ω).toReal *
              ∑ c : Fin 1 → Code, (codeMass 1 c ω / (P₀ ω).toReal) ^ r :=
            Finset.sum_le_sum fun ω _ ↦
              mul_le_mul_of_nonneg_left (hΛ_pow ω) (hP₀_pos ω).le
        _ = ∑ c : Fin 1 → Code, ∑ ω : Ω, (P₀ ω).toReal *
              (codeMass 1 c ω / (P₀ ω).toReal) ^ r := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ _c : Fin 1 → Code, Real.exp (A * (r : ℝ) ^ 2) :=
            Finset.sum_le_sum fun c _ ↦ hmoment c r
        _ = (Fintype.card Code : ℝ) * Real.exp (A * (r : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_one,
              nsmul_eq_mul]
    have hΛ_norm : (∑ ω : Ω, (P₀ ω).toReal * Λmax ω ^ (r : ℝ)) ^ (1 / (r : ℝ)) ≤
        Real.exp (L / (r : ℝ) + A * (r : ℝ)) := by
      calc (∑ ω : Ω, (P₀ ω).toReal * Λmax ω ^ (r : ℝ)) ^ (1 / (r : ℝ))
          ≤ ((Fintype.card Code : ℝ) * Real.exp (A * (r : ℝ) ^ 2)) ^ (1 / (r : ℝ)) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun ω _ ↦
                mul_nonneg (hP₀_pos ω).le (Real.rpow_nonneg (hΛ_nn ω) _))
              hΛ_moment (by positivity)
        _ = Real.exp (L / (r : ℝ) + A * (r : ℝ)) := by
            rw [Real.mul_rpow hK_pos.le (Real.exp_pos _).le, ← Real.exp_mul,
              Real.rpow_def_of_pos hK_pos, ← Real.exp_add]
            congr 1
            dsimp only [L]
            field_simp
    have hholder := weighted_holder_le hrb (fun ω ↦ (hP₀_pos ω).le) hΛ_nn hφ
    have hφ_lb : (∑ ω : Ω, (P₀ ω).toReal * φ ω ^ b) ^ (1 / b) ≤ Bnear := by
      rw [← finiteLpNorm_of_nonneg P₀ b hφ]
      exact (finiteLpNorm_le_finiteL2Norm P₀ hb1 hb2 φ).trans hnear_l2
    calc ∑ ω : Ω, H ω * φ ω
        ≤ ∑ ω : Ω, (Real.exp A * ((P₀ ω).toReal * Λmax ω)) * φ ω :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_right (hH_le ω) (hφ ω)
      _ = Real.exp A * ∑ ω : Ω, (P₀ ω).toReal * (Λmax ω * φ ω) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ by ring
      _ ≤ Real.exp A * ((∑ ω : Ω, (P₀ ω).toReal * Λmax ω ^ (r : ℝ)) ^ (1 / (r : ℝ)) *
            (∑ ω : Ω, (P₀ ω).toReal * φ ω ^ b) ^ (1 / b)) :=
          mul_le_mul_of_nonneg_left hholder (Real.exp_pos _).le
      _ ≤ Real.exp A * (Real.exp (L / (r : ℝ) + A * (r : ℝ)) * Bnear) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hΛ_norm hφ_lb
              (Real.rpow_nonneg (Finset.sum_nonneg fun ω _ ↦
                mul_nonneg (hP₀_pos ω).le (Real.rpow_nonneg (hφ ω) _)) _)
              (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (A + L / (r : ℝ) + A * (r : ℝ)) * Bnear := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (5 * Real.sqrt (A * L)) * Bfar :=
          mul_le_mul (Real.exp_le_exp.mpr hexp_near) hB_le hBnear_nn (Real.exp_pos _).le
  · -- Far regime: m = max 1 ⌈√(A / L)⌉, mixture bound max ≤ ∑
    have hLA : L < A := lt_of_not_ge hAL
    obtain ⟨hm1, hexp_far⟩ := far_exponent_bound hL_pos hLA
    set m : ℕ := max 1 (Nat.ceil (Real.sqrt (A / L)))
    have hsup_le_sum : ∀ ω : Ω,
        Finset.univ.sup' Finset.univ_nonempty (fun c : Fin m → Code ↦ codeMass m c ω) ≤
          ∑ c : Fin m → Code, codeMass m c ω := fun ω ↦
      Finset.sup'_le _ _ fun c _ ↦
        Finset.single_le_sum (f := fun c' : Fin m → Code ↦ codeMass m c' ω)
          (fun c' _ ↦ hcode_nn m c' ω) (Finset.mem_univ c)
    have hcard_eq : ((Fintype.card Code : ℝ) ^ m) = Real.exp ((m : ℝ) * L) := by
      rw [Real.exp_nat_mul, Real.exp_log hK_pos]
    calc ∑ ω : Ω, H ω * φ ω
        ≤ ∑ ω : Ω, (Real.exp (A / m) * ∑ c : Fin m → Code, codeMass m c ω) * φ ω :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_right
              ((hmaurey m hm1 ω).trans (mul_le_mul_of_nonneg_left (hsup_le_sum ω)
                (Real.exp_pos _).le)) (hφ ω)
      _ = Real.exp (A / m) * ∑ c : Fin m → Code, ∑ ω : Ω, codeMass m c ω * φ ω := by
          simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
          congr 1
          exact Finset.sum_comm
      _ ≤ Real.exp (A / m) * ∑ _c : Fin m → Code, Bfar :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hfar_l1 m hm1 c)
            (Real.exp_pos _).le
      _ = Real.exp (A / m + (m : ℝ) * L) * Bfar := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, hcard_eq, ← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp (5 * Real.sqrt (A * L)) * Bfar := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hBfar_nn
          have hsq_nn : 0 ≤ Real.sqrt (A * L) := Real.sqrt_nonneg _
          linarith

end NearFarOptimizer

section PMWBallBounds

variable {D Q : Type*} [Fintype D] [Nonempty D] [DecidableEq D] [Fintype Q] [Nonempty Q]

/-- Uniform PMW one-ball total-mass bound `∑ ω, H_R(ω) ≤ exp(5 R √(κ L))`
(equation (6.11), top). -/
theorem pmw_ball_mass_le {n J R : ℕ} (hn : 0 < n) (hJ : 0 < J) (hR : 1 ≤ R)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (γ : ℝ) {η : ℝ} (hη : 0 < η) (x : Fin n → D) :
    ∑ ω : Fin J → SignedQuery Q,
        ballMax (fun y ↦ pmwTranscriptMass q γ η (datasetTarget q y)) x R ω ≤
      Real.exp (5 * (R : ℝ) *
        Real.sqrt (pmwKappa J η n * Real.log (Fintype.card D ^ 2 + 1))) := by
  have hK2 : 2 ≤ Fintype.card (RowMove D) := by
    rw [card_rowMove]
    have hD1 : 1 ≤ Fintype.card D := Fintype.card_pos
    nlinarith
  have hA_pos : 0 < pmwKappa J η n * (R : ℝ) ^ 2 := by
    have hκ_pos : 0 < pmwKappa J η n := pmwKappa_pos hJ hn hη
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    positivity
  have h := ball_weighted_sum_le (Code := RowMove D) hK2
    (pmwTranscriptPMF q γ η (datasetTarget q x) J)
    (fun ω ↦ by rw [pmwTranscriptPMF_apply_toReal]; exact pmwTranscriptMass_pos _ _ _ _ _)
    (ballMax (fun y ↦ pmwTranscriptMass q γ η (datasetTarget q y)) x R)
    (fun m c ↦ pmwTranscriptMass q γ η (maureyTarget q x R m c))
    (fun m c ω ↦ (pmwTranscriptMass_pos _ _ _ _ _).le)
    hA_pos (Bnear := 1) (Bfar := 1) zero_le_one le_rfl
    (fun m hm ω ↦ (ballMax_le_iff _ _ _ _).mpr fun y hy ↦
      pmw_likelihood_maurey_le hn hR hm hq γ η x y hy ω)
    (fun c r ↦ by
      simp_rw [pmwTranscriptPMF_apply_toReal]
      exact pmw_integer_likelihood_moment_le hn q γ η x _
        (targetDist_maureyTarget_le hn Nat.zero_lt_one hq x c) r)
    (φ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (by
      rw [finiteL2Norm_le_iff _ _ zero_le_one]
      simp [Cslib.Probability.PMF.sum_toReal])
    (fun m _ c ↦ by
      simp [sum_pmwTranscriptMass_eq_one])
  simp only [mul_one] at h
  refine h.trans_eq ?_
  congr 1
  rw [card_rowMove]
  push_cast
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hsq : Real.sqrt (pmwKappa J η n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) =
      (R : ℝ) * Real.sqrt (pmwKappa J η n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) := by
    rw [show pmwKappa J η n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1) =
        (R : ℝ) ^ 2 * (pmwKappa J η n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_nn]
  rw [hsq]
  ring

/-- Uniform PMW one-ball error-weighted bound
`∑ ω, H_R(ω) ℓ_x(ω) ≤ exp(5 R √(κ L)) (α_0 + 4 R / n)` (equation (6.11), bottom). -/
theorem pmw_ball_loss_le {n J R : ℕ} (hn : 0 < n) (hJ : 0 < J) (hR : 1 ≤ R)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x : Fin n → D) :
    ∑ ω : Fin J → SignedQuery Q,
        ballMax (fun y ↦ pmwTranscriptMass q γ η (datasetTarget q y)) x R ω *
          pmwError q γ x ω ≤
      Real.exp (5 * (R : ℝ) *
          Real.sqrt (pmwKappa J η n * Real.log (Fintype.card D ^ 2 + 1))) *
        (pmwAlpha0 (Fintype.card D) (Fintype.card Q) J γ η + 4 * (R : ℝ) / n) := by
  have hK2 : 2 ≤ Fintype.card (RowMove D) := by
    rw [card_rowMove]
    have hD1 : 1 ≤ Fintype.card D := Fintype.card_pos
    nlinarith
  have hA_pos : 0 < pmwKappa J η n * (R : ℝ) ^ 2 := by
    have hκ_pos : 0 < pmwKappa J η n := pmwKappa_pos hJ hn hη
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    positivity
  have hα₀_nn : 0 ≤ pmwAlpha0 (Fintype.card D) (Fintype.card Q) J γ η :=
    pmwAlpha0_nonneg Fintype.card_pos Fintype.card_pos hγ hη
  have h := ball_weighted_sum_le (Code := RowMove D) hK2
    (pmwTranscriptPMF q γ η (datasetTarget q x) J)
    (fun ω ↦ by rw [pmwTranscriptPMF_apply_toReal]; exact pmwTranscriptMass_pos _ _ _ _ _)
    (ballMax (fun y ↦ pmwTranscriptMass q γ η (datasetTarget q y)) x R)
    (fun m c ↦ pmwTranscriptMass q γ η (maureyTarget q x R m c))
    (fun m c ω ↦ (pmwTranscriptMass_pos _ _ _ _ _).le)
    hA_pos
    (Bnear := pmwAlpha0 (Fintype.card D) (Fintype.card Q) J γ η)
    (Bfar := pmwAlpha0 (Fintype.card D) (Fintype.card Q) J γ η + 4 * (R : ℝ) / n)
    hα₀_nn (le_add_of_nonneg_right (by positivity))
    (fun m hm ω ↦ (ballMax_le_iff _ _ _ _).mpr fun y hy ↦
      pmw_likelihood_maurey_le hn hR hm hq γ η x y hy ω)
    (fun c r ↦ by
      simp_rw [pmwTranscriptPMF_apply_toReal]
      exact pmw_integer_likelihood_moment_le hn q γ η x _
        (targetDist_maureyTarget_le hn Nat.zero_lt_one hq x c) r)
    (φ := pmwError q γ x) (pmwError_nonneg q γ x)
    (pmw_center_l2_le hn hJ hq hγ hη x)
    (fun m hm c ↦ by
      have hexp := pmw_surrogate_expect_le hn hJ hq hγ hη x
        (isAdmissibleTarget_maureyTarget q x R m c)
      rw [finiteExpect_pmwTranscriptPMF] at hexp
      have hdist := targetDist_maureyTarget_le (R := R) hn hm hq x c
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hlin : 4 * targetDist n (maureyTarget q x R m c) (datasetTarget q x) / n ≤
          4 * (R : ℝ) / n := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      linarith)
  refine h.trans_eq ?_
  congr 2
  rw [card_rowMove]
  push_cast
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hsq : Real.sqrt (pmwKappa J η n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) =
      (R : ℝ) * Real.sqrt (pmwKappa J η n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) := by
    rw [show pmwKappa J η n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1) =
        (R : ℝ) ^ 2 * (pmwKappa J η n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_nn]
  rw [hsq]
  ring

end PMWBallBounds

end Papers.arxiv_2607_20418

end
