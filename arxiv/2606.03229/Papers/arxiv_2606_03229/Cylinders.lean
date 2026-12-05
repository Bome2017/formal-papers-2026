module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Pratsiovytyi, O. P. Makarchuk, S. P.
   Ratushniak, "An analogue of the Gauss-Kuzmin problem for continued A2-fractions",
   arXiv:2606.03229 (v1), https://arxiv.org/abs/2606.03229. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03229.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinite $A_2$-Continued Fractions, Greedy Shift Expansion, and Cylinders

Convergence of infinite continued fractions over $A_2 = \{1/2, 1\}$, characterization of
endpoints and $A_2$-binary points, greedy expansion via the left shift operator
$T(x) = 1/x - a_1(x)$, and exact Lebesgue measure of rank-$n$ cylinders
$\Delta^{A_2}_{c_1 \dots c_n}$.

## Main declarations

- `a2Trunc`: length-$n$ prefix list of an infinite Boolean sequence.
- `infA2Value`, `tendsto_finContFract_a2Trunc`, `infA2Value_succ`, `infA2Value_mem_a2UnitInterval`:
  value $[0; \alpha_1, \alpha_2, \dots] \in [1/2, 1]$ of an infinite $A_2$-continued fraction.
- `a2PeriodicMin`, `a2PeriodicMax`, `infA2Value_a2PeriodicMin`, `infA2Value_a2PeriodicMax`,
  `infA2Value_a2Binary_eq`: periodic endpoints $1/2$ and $1$ and double representation of
  $A_2$-binary numbers.
- `a2GreedyDigit`, `a2Shift`, `a2GreedySeq`, `infA2Value_a2GreedySeq`: greedy $A_2$-shift
  operator and surjectivity of `infA2Value` onto $I = [1/2, 1]$.
- `a2Cylinder`, `a2Cylinder_eq_symmIcc`, `volume_real_a2Cylinder`: rank-$n$ cylinders and their
  exact Lebesgue measure $((q_{n-1} + q_n)(q_{n-1} + 2 q_n))^{-1}$.

## Source correspondence

- `PMR_2026.tex`, Introduction (lines 172–188), Eq. (2), and
  Section 3 cylinder formulas (lines 523–524).

## Formalization Notes

- None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_03229

/-! ### Infinite $A_2$-Fractions and Convergence -/

/-- Prefix truncation `[a₂(α₀), ..., a₂(α_{n-1})]` of an infinite Boolean sequence `α`. -/
noncomputable def a2Trunc (α : ℕ → Bool) (n : ℕ) : List ℝ :=
  List.ofFn fun i : Fin n ↦ a2Digit (α i)

@[simp] theorem a2Trunc_length (α : ℕ → Bool) (n : ℕ) : (a2Trunc α n).length = n := by
  simp [a2Trunc]

theorem isA2Digit_mem_a2Trunc (α : ℕ → Bool) (n : ℕ) {a : ℝ} (ha : a ∈ a2Trunc α n) :
    IsA2Digit a := by
  rw [a2Trunc, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact isA2Digit_a2Digit (α i)

theorem pos_mem_a2Trunc (α : ℕ → Bool) (n : ℕ) {a : ℝ} (ha : a ∈ a2Trunc α n) : 0 < a :=
  (isA2Digit_mem_a2Trunc α n ha).pos

theorem a2Trunc_zero (α : ℕ → Bool) : a2Trunc α 0 = [] := by
  simp [a2Trunc]

theorem a2Trunc_succ_cons (α : ℕ → Bool) (n : ℕ) :
    a2Trunc α (n + 1) = a2Digit (α 0) :: a2Trunc (fun k ↦ α (k + 1)) n := by
  simp [a2Trunc, List.ofFn_succ]

theorem a2Trunc_succ_append (α : ℕ → Bool) (n : ℕ) :
    a2Trunc α (n + 1) = a2Trunc α n ++ [a2Digit (α n)] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [a2Trunc, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.getElem_singleton]
    split_ifs with h
    · rfl
    · have hi : i = n := by
        simp only [a2Trunc_length] at h1
        omega
      subst hi
      rfl

/-- Exponential growth `(1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (n / 2) ≤ a2Den (a2Trunc α n)`. -/
theorem half_five_fourths_pow_le_a2Den_a2Trunc (α : ℕ → Bool) (n : ℕ) :
    (1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (n / 2) ≤ a2Den (a2Trunc α n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · norm_num [a2Trunc_zero]
    · have h0 : (1 : ℕ) / 2 = 0 := rfl
      rw [h0, pow_zero, mul_one, a2Trunc_succ_append, a2Trunc_zero, List.nil_append,
        a2Den_singleton]
      exact one_half_le_a2Digit (α 0)
    · rw [a2Trunc_succ_append, a2Trunc_succ_append, a2Den_append_singleton,
        a2PrevDen_append_singleton, a2Den_append_singleton]
      have hk := ih k (by omega)
      have hw_k : ∀ a ∈ a2Trunc α k, 0 < a := fun a ha ↦ pos_mem_a2Trunc α k ha
      have hpos1 : 0 < a2Den (a2Trunc α k) := a2Den_pos hw_k
      have hpos2 : 0 ≤ a2PrevDen (a2Trunc α k) := a2PrevDen_nonneg hw_k
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      have hstep1 : a2Den (a2Trunc α k) * (1 / 2) ≤
          a2Den (a2Trunc α k) * a2Digit (α k) + a2PrevDen (a2Trunc α k) := by
        nlinarith [one_half_le_a2Digit (α k)]
      have hstep2 : a2Den (a2Trunc α k) * (1 / 4) ≤
          (a2Den (a2Trunc α k) * a2Digit (α k) + a2PrevDen (a2Trunc α k)) *
            a2Digit (α (k + 1)) := by
        calc a2Den (a2Trunc α k) * (1 / 4)
            = (a2Den (a2Trunc α k) * (1 / 2)) * (1 / 2) := by ring
          _ ≤ (a2Den (a2Trunc α k) * a2Digit (α k) + a2PrevDen (a2Trunc α k)) *
                a2Digit (α (k + 1)) :=
              mul_le_mul hstep1 (one_half_le_a2Digit (α (k + 1))) (by norm_num)
                (by have := a2Digit_pos (α k); positivity)
      calc (1 / 2 : ℝ) * ((5 / 4 : ℝ) ^ (k / 2) * (5 / 4))
          = ((1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (k / 2)) * (5 / 4) := by ring
        _ ≤ a2Den (a2Trunc α k) * (5 / 4) :=
            mul_le_mul_of_nonneg_right hk (by norm_num)
        _ ≤ (a2Den (a2Trunc α k) * a2Digit (α k) + a2PrevDen (a2Trunc α k)) *
              a2Digit (α (k + 1)) + a2Den (a2Trunc α k) := by
            linarith

/-- One-step difference bound for finite $A_2$-convergents:
`|finContFract (a2Trunc α (n + 1)) - finContFract (a2Trunc α n)| ≤ 4 * (4 / 5 : ℝ) ^ (n / 2)`. -/
theorem abs_finContFract_a2Trunc_succ_sub_le (α : ℕ → Bool) (n : ℕ) :
    |finContFract (a2Trunc α (n + 1)) - finContFract (a2Trunc α n)| ≤
      4 * (4 / 5 : ℝ) ^ (n / 2) := by
  have hw : ∀ a ∈ a2Trunc α n, 0 < a := fun a ha ↦ pos_mem_a2Trunc α n ha
  have hwt : ∀ a ∈ a2Trunc α (n + 1), 0 < a := fun a ha ↦ pos_mem_a2Trunc α (n + 1) ha
  rw [finContFract_eq_a2Num_div_a2Den hwt, finContFract_eq_a2Num_div_a2Den hw,
    a2Trunc_succ_append, a2Num_append_singleton, a2Den_append_singleton]
  set p := a2Num (a2Trunc α n)
  set pp := a2PrevNum (a2Trunc α n)
  set q := a2Den (a2Trunc α n)
  set qp := a2PrevDen (a2Trunc α n)
  set c := a2Digit (α n)
  have hq : 0 < q := a2Den_pos hw
  have hqp : 0 ≤ qp := a2PrevDen_nonneg hw
  have hc : 0 < c := a2Digit_pos (α n)
  have hqc : 0 < q * c + qp := by positivity
  rw [div_sub_div _ _ hqc.ne' hq.ne']
  have hnum : (p * c + pp) * q - (q * c + qp) * p = -(p * qp - q * pp) := by ring
  rw [hnum, a2Num_mul_a2PrevDen_sub, a2Trunc_length, abs_div, abs_neg, abs_pow, abs_neg,
    abs_one, one_pow, abs_of_pos (mul_pos hqc hq)]
  have hq_half : 1 / 2 ≤ q := by
    have hpow1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (n / 2) := one_le_pow₀ (by norm_num)
    linarith [half_five_fourths_pow_le_a2Den_a2Trunc α n]
  have hqc_half : 1 / 2 ≤ q * c + qp := by
    have hc1 : 1 / 2 ≤ c := one_half_le_a2Digit (α n)
    rcases n with _ | k
    · simp only [q, qp, a2Trunc_zero, a2Den_nil, a2PrevDen_nil, one_mul, add_zero]
      exact hc1
    · have hqp_half : 1 / 2 ≤ qp := by
        have : qp = a2Den (a2Trunc α k) := by simp [qp, a2Trunc_succ_append]
        rw [this]
        have hpow1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (k / 2) := one_le_pow₀ (by norm_num)
        linarith [half_five_fourths_pow_le_a2Den_a2Trunc α k]
      nlinarith
  have hpow : (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (n / 2) ≤ (q * c + qp) * q := by
    calc (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)
        = (1 / 2) * ((1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)) := by ring
      _ ≤ (q * c + qp) * q :=
          mul_le_mul hqc_half (half_five_fourths_pow_le_a2Den_a2Trunc α n)
            (by positivity) (by positivity)
  have hinv : 1 / ((q * c + qp) * q) ≤ 1 / ((1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)) :=
    one_div_le_one_div_of_le (by positivity) hpow
  have h45 : 1 / ((1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)) = 4 * (4 / 5 : ℝ) ^ (n / 2) := by
    rw [one_div_mul_eq_div, one_div_div, mul_comm, div_eq_mul_inv, ← inv_pow]
    norm_num
    ring
  linarith

private lemma summable_four_four_fifths_div_two :
    Summable (fun n : ℕ ↦ 4 * (4 / 5 : ℝ) ^ (n / 2)) := by
  have hgeom : Summable (fun k : ℕ ↦ (9 / 10 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hshift : Summable (fun n : ℕ ↦ 4 * (9 / 10 : ℝ) ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using hgeom.mul_left 4
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hshift
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc (4 / 5 : ℝ) ^ (n / 2)
      ≤ ((9 / 10 : ℝ) ^ 2) ^ (n / 2) := by gcongr; norm_num
    _ = (9 / 10 : ℝ) ^ (2 * (n / 2)) := (pow_mul _ _ _).symm
    _ ≤ (9 / 10 : ℝ) ^ (n - 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)

/-- The convergent sequence `finContFract (a2Trunc α n)` is Cauchy for every `α : ℕ → Bool`. -/
theorem cauchySeq_finContFract_a2Trunc (α : ℕ → Bool) :
    CauchySeq (fun n ↦ finContFract (a2Trunc α n)) := by
  refine cauchySeq_of_summable_dist ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    summable_four_four_fifths_div_two
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_finContFract_a2Trunc_succ_sub_le α n

/-- Value $[0; \alpha_1, \alpha_2, \dots]$ of an infinite $A_2$-continued fraction. -/
noncomputable def infA2Value (α : ℕ → Bool) : ℝ :=
  limUnder Filter.atTop (fun n ↦ finContFract (a2Trunc α n))

/-- The finite convergents of `α` converge to `infA2Value α`. -/
theorem tendsto_finContFract_a2Trunc (α : ℕ → Bool) :
    Tendsto (fun n ↦ finContFract (a2Trunc α n)) Filter.atTop (nhds (infA2Value α)) :=
  (cauchySeq_finContFract_a2Trunc α).tendsto_limUnder

/-- First-step continued fraction expansion
`infA2Value α = 1 / (a2Digit (α 0) + infA2Value (fun k ↦ α (k + 1)))`. -/
theorem infA2Value_succ (α : ℕ → Bool) :
    infA2Value α = 1 / (a2Digit (α 0) + infA2Value (fun k ↦ α (k + 1))) := by
  set β : ℕ → Bool := fun k ↦ α (k + 1)
  have h1 : Tendsto (fun n ↦ finContFract (a2Trunc α (n + 1))) atTop (nhds (infA2Value α)) :=
    (tendsto_finContFract_a2Trunc α).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ 1 / (a2Digit (α 0) + finContFract (a2Trunc β n))) atTop
      (nhds (1 / (a2Digit (α 0) + infA2Value β))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_finContFract_a2Trunc β)) ?_
    have hnn : 0 ≤ infA2Value β :=
      ge_of_tendsto' (tendsto_finContFract_a2Trunc β) fun n ↦
        finContFract_nonneg fun a ha ↦ pos_mem_a2Trunc β n ha
    linarith [a2Digit_pos (α 0)]
  have heq : (fun n ↦ finContFract (a2Trunc α (n + 1))) =
      (fun n ↦ 1 / (a2Digit (α 0) + finContFract (a2Trunc β n))) := by
    ext n
    rw [a2Trunc_succ_cons, finContFract_cons]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Prepending a finite Boolean word `u : Fin n → Bool` to an infinite tail `β : ℕ → Bool`. -/
def a2Prepend {n : ℕ} (u : Fin n → Bool) (β : ℕ → Bool) (k : ℕ) : Bool :=
  if h : k < n then u ⟨k, h⟩ else β (k - n)

/-- Definitional unfolding of `a2Prepend`. -/
theorem a2Prepend_def {n : ℕ} (u : Fin n → Bool) (β : ℕ → Bool) (k : ℕ) :
    a2Prepend u β k = if h : k < n then u ⟨k, h⟩ else β (k - n) := rfl

/-- Prefix evaluation of `a2Prepend` at `i : Fin n`. -/
@[simp] theorem a2Prepend_castAdd {n : ℕ} (u : Fin n → Bool) (β : ℕ → Bool) (i : Fin n) :
    a2Prepend u β i = u i := by simp [a2Prepend]

/-- Right-tail evaluation for `infA2Value`:
`infA2Value (a2Prepend u β) = finContFract (a2Word u ++ [(infA2Value β)⁻¹])`. -/
theorem infA2Value_a2Prepend {n : ℕ} (u : Fin n → Bool) (β : ℕ → Bool) :
    infA2Value (a2Prepend u β) = finContFract (a2Word u ++ [(infA2Value β)⁻¹]) := by
  induction n with
  | zero =>
    have hseq : a2Prepend u β = β := by
      ext k
      simp [a2Prepend]
    rw [hseq, a2Word_zero, List.nil_append, finContFract_cons, finContFract_nil, add_zero,
      one_div, inv_inv]
  | succ m ih =>
    rw [infA2Value_succ, a2Word_succ_cons, List.cons_append, finContFract_cons]
    have h0 : a2Prepend u β 0 = u 0 := by simp [a2Prepend]
    have htail : (fun k ↦ a2Prepend u β (k + 1)) = a2Prepend (Fin.tail u) β := by
      ext k
      simp only [a2Prepend, Fin.tail]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · congr 1
        omega
    rw [h0, htail, ih (Fin.tail u)]

/-- For every `α : ℕ → Bool`, `infA2Value α` belongs to $I = [1/2, 1]$. -/
theorem infA2Value_mem_a2UnitInterval (α : ℕ → Bool) : infA2Value α ∈ a2UnitInterval := by
  have hstep : ∀ (n : ℕ) (γ : ℕ → Bool),
      finContFract (a2Trunc γ n ++ [1]) ∈ a2UnitInterval := by
    intro n
    induction n with
    | zero =>
      intro γ
      simp only [a2Trunc_zero, List.nil_append, finContFract_cons, finContFract_nil, add_zero,
        div_one, a2UnitInterval_iff]
      norm_num
    | succ k ih =>
      intro γ
      rw [a2Trunc_succ_cons, List.cons_append, finContFract_cons]
      obtain ⟨hlo, hhi⟩ := ih (fun m ↦ γ (m + 1))
      rw [a2UnitInterval_iff]
      cases γ 0
      · simp only [a2Digit_false, one_div]
        constructor
        · rw [le_inv_comm₀ (by norm_num) (by linarith)]
          linarith
        · rw [inv_le_one_iff₀]
          right; linarith
      · simp only [a2Digit_true, one_div]
        constructor
        · rw [le_inv_comm₀ (by norm_num) (by linarith)]
          linarith
        · rw [inv_le_one_iff₀]
          right; linarith
  have hdiff : Tendsto (fun n ↦ finContFract (a2Trunc α n ++ [1]) -
      finContFract (a2Trunc α n)) atTop (nhds 0) := by
    have hbound : ∀ n : ℕ,
        |finContFract (a2Trunc α n ++ [1]) - finContFract (a2Trunc α n)| ≤
          4 * (4 / 5 : ℝ) ^ (n / 2) := by
      intro n
      set α' : ℕ → Bool := Function.update α n true
      have htr : a2Trunc α' n = a2Trunc α n := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [a2Trunc, List.getElem_ofFn, α', Function.update]
          have hne : i ≠ n := by
            simp only [a2Trunc_length] at h1
            omega
          simp [hne]
      have hsucc : a2Trunc α' (n + 1) = a2Trunc α n ++ [1] := by
        rw [a2Trunc_succ_append, htr]
        simp [α']
      rw [← hsucc, ← htr]
      exact abs_finContFract_a2Trunc_succ_sub_le α' n
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      summable_four_four_fifths_div_two.tendsto_atTop_zero
  have hlim2 : Tendsto (fun n ↦ finContFract (a2Trunc α n ++ [1])) atTop
      (nhds (infA2Value α)) := by
    have hsum := hdiff.add (tendsto_finContFract_a2Trunc α)
    simpa using hsum
  exact isClosed_Icc.mem_of_tendsto hlim2 (Eventually.of_forall fun n ↦ hstep n α)

/-- Lower bound `1/2 ≤ infA2Value α`. -/
theorem one_half_le_infA2Value (α : ℕ → Bool) : 1 / 2 ≤ infA2Value α :=
  (infA2Value_mem_a2UnitInterval α).1

/-- Upper bound `infA2Value α ≤ 1`. -/
theorem infA2Value_le_one (α : ℕ → Bool) : infA2Value α ≤ 1 :=
  (infA2Value_mem_a2UnitInterval α).2

/-- Positivity `0 < infA2Value α`. -/
theorem infA2Value_pos (α : ℕ → Bool) : 0 < infA2Value α := by
  linarith [one_half_le_infA2Value α]

/-- The periodic sequence `(1, 1/2, 1, 1/2, ...)` representing the left endpoint `1/2`. -/
def a2PeriodicMin (n : ℕ) : Bool := decide (Even n)

/-- The periodic sequence `(1/2, 1, 1/2, 1, ...)` representing the right endpoint `1`. -/
def a2PeriodicMax (n : ℕ) : Bool := decide (Odd n)

/-- Value of the periodic expansion $[0; (1, 1/2)] = 1/2$. -/
theorem infA2Value_a2PeriodicMin : infA2Value a2PeriodicMin = 1 / 2 := by
  have h1 : infA2Value a2PeriodicMin =
      1 / (1 + 1 / (1 / 2 + infA2Value a2PeriodicMin)) := by
    conv_lhs => rw [infA2Value_succ a2PeriodicMin]
    have h0 : a2PeriodicMin 0 = true := rfl
    have htail : (fun k ↦ a2PeriodicMin (k + 1)) = a2PeriodicMax := by
      ext k
      simp [a2PeriodicMin, a2PeriodicMax, Nat.even_add_one]
    rw [h0, a2Digit_true, htail, infA2Value_succ a2PeriodicMax]
    have h0' : a2PeriodicMax 0 = false := rfl
    have htail' : (fun k ↦ a2PeriodicMax (k + 1)) = a2PeriodicMin := by
      ext k
      simp [a2PeriodicMin, a2PeriodicMax, Nat.odd_add_one]
    rw [h0', a2Digit_false, htail']
  set x := infA2Value a2PeriodicMin
  change x = 1 / (1 + 1 / (1 / 2 + x)) at h1
  have hx_lo : 1 / 2 ≤ x := one_half_le_infA2Value a2PeriodicMin
  have hd1 : 1 / 2 + x ≠ 0 := by linarith
  have hd2 : 1 + 1 / (1 / 2 + x) ≠ 0 := by positivity
  have hquad : (x - 1 / 2) * (x + 1) = 0 := by
    have hmul : x * (1 + 1 / (1 / 2 + x)) = 1 := by
      nth_rw 1 [h1]
      exact one_div_mul_cancel hd2
    field_simp [hd1] at hmul
    linarith
  rcases mul_eq_zero.mp hquad with h | h
  · linarith
  · linarith

/-- Value of the periodic expansion $[0; (1/2, 1)] = 1$. -/
theorem infA2Value_a2PeriodicMax : infA2Value a2PeriodicMax = 1 := by
  rw [infA2Value_succ a2PeriodicMax]
  have h0 : a2PeriodicMax 0 = false := rfl
  have htail : (fun k ↦ a2PeriodicMax (k + 1)) = a2PeriodicMin := by
    ext k
    simp [a2PeriodicMin, a2PeriodicMax, Nat.odd_add_one]
  rw [h0, a2Digit_false, htail, infA2Value_a2PeriodicMin]
  norm_num

/-- Double representation of $A_2$-binary numbers (line 177 of `PMR_2026.tex`):
$[0; b_1, \dots, b_n, \frac{1}{2}, (\frac{1}{2}, 1)] =
[0; b_1, \dots, b_n, 1, (1, \frac{1}{2})]$. -/
theorem infA2Value_a2Binary_eq {n : ℕ} (u : Fin n → Bool) :
    infA2Value (a2Prepend u (fun k ↦ match k with | 0 => false | m + 1 => a2PeriodicMax m)) =
      infA2Value (a2Prepend u (fun k ↦ match k with | 0 => true | m + 1 => a2PeriodicMin m)) := by
  set β₁ : ℕ → Bool := fun k ↦ match k with | 0 => false | m + 1 => a2PeriodicMax m
  set β₂ : ℕ → Bool := fun k ↦ match k with | 0 => true | m + 1 => a2PeriodicMin m
  have hv1 : infA2Value β₁ = 2 / 3 := by
    rw [infA2Value_succ β₁]
    change 1 / (a2Digit false + infA2Value a2PeriodicMax) = 2 / 3
    rw [a2Digit_false, infA2Value_a2PeriodicMax]
    norm_num
  have hv2 : infA2Value β₂ = 2 / 3 := by
    rw [infA2Value_succ β₂]
    change 1 / (a2Digit true + infA2Value a2PeriodicMin) = 2 / 3
    rw [a2Digit_true, infA2Value_a2PeriodicMin]
    norm_num
  rw [infA2Value_a2Prepend u β₁, infA2Value_a2Prepend u β₂, hv1, hv2]

/-! ### Greedy $A_2$-Expansion and Rank-$n$ Cylinders -/

/-- Greedy $A_2$-digit selector on $I = [1/2, 1]$: returns `true` (`1`) on $[1/2, 2/3]$ and
`false` (`1/2`) on $(2/3, 1]$. -/
noncomputable def a2GreedyDigit (x : ℝ) : Bool := decide (x ≤ 2 / 3)

/-- Definitional unfolding of `a2GreedyDigit`. -/
theorem a2GreedyDigit_def (x : ℝ) : a2GreedyDigit x = decide (x ≤ 2 / 3) := rfl

/-- Left shift operator $T(x) = \frac{1}{x} - a_1(x)$ on $I = [1/2, 1]$. -/
noncomputable def a2Shift (x : ℝ) : ℝ := 1 / x - a2Digit (a2GreedyDigit x)

/-- Definitional unfolding of `a2Shift`. -/
theorem a2Shift_def (x : ℝ) : a2Shift x = 1 / x - a2Digit (a2GreedyDigit x) := rfl

/-- `a2Shift` maps $I = [1/2, 1]$ into itself. -/
theorem a2Shift_mem_a2UnitInterval {x : ℝ} (hx : x ∈ a2UnitInterval) :
    a2Shift x ∈ a2UnitInterval := by
  obtain ⟨hx1, hx2⟩ := hx
  have hmul : x * x⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr (by linarith)
  rw [a2Shift, a2GreedyDigit]
  by_cases h : x ≤ 2 / 3
  · simp only [decide_eq_true_eq.mpr h, a2Digit_true, a2UnitInterval_iff, one_div]
    constructor <;> nlinarith
  · push Not at h
    simp only [decide_eq_false_iff_not.mpr (not_le.mpr h), a2Digit_false, a2UnitInterval_iff,
      one_div]
    constructor <;> nlinarith

/-- Iterates of `a2Shift` preserve $I = [1/2, 1]$. -/
theorem iterate_a2Shift_mem_a2UnitInterval (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    a2Shift^[n] x ∈ a2UnitInterval := by
  induction n with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact a2Shift_mem_a2UnitInterval ih

/-- Fundamental inversion identity `x = 1 / (a2Digit (a2GreedyDigit x) + a2Shift x)` for
`x ∈ I`. -/
theorem eq_one_div_a2Digit_add_a2Shift {x : ℝ} (hx : x ∈ a2UnitInterval) :
    x = 1 / (a2Digit (a2GreedyDigit x) + a2Shift x) := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  rw [a2Shift, add_sub_cancel, one_div_one_div]

/-- Greedy $A_2$-digit sequence of `x ∈ I`. -/
noncomputable def a2GreedySeq (x : ℝ) (n : ℕ) : Bool :=
  a2GreedyDigit (a2Shift^[n] x)

/-- Finite greedy representation
`x = finContFract (a2Trunc (a2GreedySeq x) n ++ [(a2Shift^[n] x)⁻¹])` for `x ∈ I`. -/
theorem eq_finContFract_a2GreedySeq (n : ℕ) {x : ℝ} (hx : x ∈ a2UnitInterval) :
    x = finContFract (a2Trunc (a2GreedySeq x) n ++ [(a2Shift^[n] x)⁻¹]) := by
  induction n generalizing x with
  | zero =>
    simp [a2Trunc_zero]
  | succ k ih =>
    rw [a2Trunc_succ_cons, List.cons_append, finContFract_cons, Function.iterate_succ_apply]
    have htail : (fun m ↦ a2GreedySeq x (m + 1)) = a2GreedySeq (a2Shift x) := by
      ext m
      simp [a2GreedySeq, Function.iterate_succ_apply]
    have h0 : a2GreedySeq x 0 = a2GreedyDigit x := rfl
    rw [h0, htail, ← ih (a2Shift_mem_a2UnitInterval hx)]
    exact eq_one_div_a2Digit_add_a2Shift hx

/-- Every `x ∈ I` equals `infA2Value (a2GreedySeq x)` (surjectivity of `infA2Value` onto $I$). -/
theorem infA2Value_a2GreedySeq {x : ℝ} (hx : x ∈ a2UnitInterval) :
    infA2Value (a2GreedySeq x) = x := by
  have hdiff : Tendsto (fun n ↦
      finContFract (a2Trunc (a2GreedySeq x) n ++ [(a2Shift^[n] x)⁻¹]) -
        finContFract (a2Trunc (a2GreedySeq x) n)) atTop (nhds 0) := by
    have hbound : ∀ n : ℕ,
        |finContFract (a2Trunc (a2GreedySeq x) n ++ [(a2Shift^[n] x)⁻¹]) -
          finContFract (a2Trunc (a2GreedySeq x) n)| ≤ 4 * (4 / 5 : ℝ) ^ (n / 2) := by
      intro n
      have hxn : a2Shift^[n] x ∈ a2UnitInterval := iterate_a2Shift_mem_a2UnitInterval n hx
      have hxn_pos : 0 < a2Shift^[n] x := by linarith [hxn.1]
      have hw : ∀ a ∈ a2Trunc (a2GreedySeq x) n, 0 < a :=
        fun a ha ↦ pos_mem_a2Trunc (a2GreedySeq x) n ha
      rw [finContFract_append_inv hw hxn_pos, finContFract_eq_a2Num_div_a2Den hw]
      set p := a2Num (a2Trunc (a2GreedySeq x) n)
      set pp := a2PrevNum (a2Trunc (a2GreedySeq x) n)
      set q := a2Den (a2Trunc (a2GreedySeq x) n)
      set qp := a2PrevDen (a2Trunc (a2GreedySeq x) n)
      set y := a2Shift^[n] x
      have hq : 0 < q := a2Den_pos hw
      have hqp : 0 ≤ qp := a2PrevDen_nonneg hw
      have hqy : 0 < q + y * qp := by positivity
      rw [div_sub_div _ _ hqy.ne' hq.ne']
      have hnum : (p + y * pp) * q - (q + y * qp) * p = -y * (p * qp - q * pp) := by ring
      rw [hnum, a2Num_mul_a2PrevDen_sub, a2Trunc_length, abs_div, abs_mul, abs_neg,
        abs_of_pos hxn_pos, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (mul_pos hqy hq)]
      have h1 : 1 / 2 ≤ q + y * qp := by
        have hpow1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (n / 2) := one_le_pow₀ (by norm_num)
        have hq_half : 1 / 2 ≤ q := by
          linarith [half_five_fourths_pow_le_a2Den_a2Trunc (a2GreedySeq x) n]
        have hy_qp : 0 ≤ y * qp := mul_nonneg hxn_pos.le hqp
        linarith
      have hy1 : y ≤ 1 := hxn.2
      calc y / ((q + y * qp) * q)
          ≤ 1 / ((q + y * qp) * q) := div_le_div_of_nonneg_right hy1 (by positivity)
        _ ≤ 1 / ((1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)) := by
            refine one_div_le_one_div_of_le (by positivity) ?_
            calc (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)
                = (1 / 2) * ((1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (n / 2)) := by ring
              _ ≤ (q + y * qp) * q :=
                  mul_le_mul h1 (half_five_fourths_pow_le_a2Den_a2Trunc (a2GreedySeq x) n)
                    (by positivity) (by positivity)
        _ = 4 * (4 / 5 : ℝ) ^ (n / 2) := by
            rw [one_div_mul_eq_div, one_div_div, mul_comm, div_eq_mul_inv, ← inv_pow]
            norm_num
            ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      summable_four_four_fifths_div_two.tendsto_atTop_zero
  have hdiff' : Tendsto (fun n ↦ x - finContFract (a2Trunc (a2GreedySeq x) n)) atTop (nhds 0) := by
    have hconst : ∀ n : ℕ, finContFract (a2Trunc (a2GreedySeq x) n ++ [(a2Shift^[n] x)⁻¹]) = x :=
      fun n ↦ (eq_finContFract_a2GreedySeq n hx).symm
    simpa only [hconst] using hdiff
  have hlim : Tendsto (fun _ : ℕ ↦ x) atTop (nhds (infA2Value (a2GreedySeq x))) := by
    simpa using hdiff'.add (tendsto_finContFract_a2Trunc (a2GreedySeq x))
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Rank-$n$ cylinder $\Delta^{A_2}_{c_1 \dots c_n}$ indexed by `u : Fin n → Bool`. -/
def a2Cylinder {n : ℕ} (u : Fin n → Bool) : Set ℝ :=
  {x : ℝ | ∃ α : ℕ → Bool, (∀ i : Fin n, α i = u i) ∧ infA2Value α = x}

/-- Definitional unfolding of `a2Cylinder`. -/
theorem a2Cylinder_def {n : ℕ} (u : Fin n → Bool) :
    a2Cylinder u = {x : ℝ | ∃ α : ℕ → Bool, (∀ i : Fin n, α i = u i) ∧ infA2Value α = x} := rfl

/-- Membership characterization for `a2Cylinder`. -/
theorem a2Cylinder_iff {n : ℕ} (u : Fin n → Bool) {x : ℝ} :
    x ∈ a2Cylinder u ↔ ∃ α : ℕ → Bool, (∀ i : Fin n, α i = u i) ∧ infA2Value α = x := Iff.rfl

/-- Characterization of the rank-$n$ cylinder $\Delta^{A_2}_{c_1 \dots c_n}$ as the closed
segment $[[0; c_1, \dots, c_n, 1], [0; c_1, \dots, c_n, 2]]^*$ (Eq. (12), line 523). -/
theorem a2Cylinder_eq_symmIcc {n : ℕ} (u : Fin n → Bool) :
    a2Cylinder u =
      symmIcc (finContFract (a2Word u ++ [1])) (finContFract (a2Word u ++ [2])) := by
  have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
  have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
  have hlist1 : a2Word u ++ [1] = a2Word u ++ [(1 : ℝ)⁻¹] := by norm_num
  have hlist2 : a2Word u ++ [2] = a2Word u ++ [(1 / 2 : ℝ)⁻¹] := by norm_num
  ext x
  simp only [a2Cylinder, mem_ofPred_eq, symmIcc_iff]
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hsplit : α = a2Prepend u (fun k ↦ α (n + k)) := by
      ext k
      simp only [a2Prepend]
      split_ifs with hk
      · exact hα ⟨k, hk⟩
      · congr 1
        omega
    set β : ℕ → Bool := fun k ↦ α (n + k)
    have hy_lo : 1 / 2 ≤ infA2Value β := one_half_le_infA2Value β
    have hy_hi : infA2Value β ≤ 1 := infA2Value_le_one β
    rw [hsplit, infA2Value_a2Prepend u β]
    have hd_y : 0 < a2Den (a2Word u) + infA2Value β * a2PrevDen (a2Word u) := by positivity
    have hd_1 : 0 < a2Den (a2Word u) + 1 * a2PrevDen (a2Word u) := by positivity
    have hd_half : 0 < a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u) := by positivity
    rcases Nat.even_or_odd n with he | ho
    · have hpow : (-1 : ℝ) ^ ((a2Word u).length + 1) = -1 := by
        rw [a2Word_length, pow_succ, he.neg_one_pow]
        ring
      have hsub1 : finContFract (a2Word u ++ [(infA2Value β)⁻¹]) ≤
          finContFract (a2Word u ++ [1]) := by
        rw [← sub_nonneg, hlist1, finContFract_append_inv_sub hw zero_lt_one (by linarith), hpow]
        have : 0 ≤ 1 - infA2Value β := by linarith
        have hnum : -1 * (infA2Value β - 1) = 1 - infA2Value β := by ring
        rw [hnum]
        exact div_nonneg this (mul_pos hd_1 hd_y).le
      have hsub2 : finContFract (a2Word u ++ [2]) ≤
          finContFract (a2Word u ++ [(infA2Value β)⁻¹]) := by
        rw [← sub_nonneg, hlist2, finContFract_append_inv_sub hw (by linarith) (by norm_num), hpow]
        have : 0 ≤ infA2Value β - 1 / 2 := by linarith
        have hnum : -1 * (1 / 2 - infA2Value β) = infA2Value β - 1 / 2 := by ring
        rw [hnum]
        exact div_nonneg this (mul_pos hd_y hd_half).le
      exact ⟨(min_le_right _ _).trans hsub2, hsub1.trans (le_max_left _ _)⟩
    · have hpow : (-1 : ℝ) ^ ((a2Word u).length + 1) = 1 := by
        rw [a2Word_length, pow_succ, ho.neg_one_pow]
        ring
      have hsub1 : finContFract (a2Word u ++ [1]) ≤
          finContFract (a2Word u ++ [(infA2Value β)⁻¹]) := by
        rw [← sub_nonneg, hlist1, finContFract_append_inv_sub hw (by linarith) zero_lt_one, hpow]
        have : 0 ≤ 1 - infA2Value β := by linarith
        positivity
      have hsub2 : finContFract (a2Word u ++ [(infA2Value β)⁻¹]) ≤
          finContFract (a2Word u ++ [2]) := by
        rw [← sub_nonneg, hlist2, finContFract_append_inv_sub hw (by norm_num) (by linarith), hpow]
        have : 0 ≤ infA2Value β - 1 / 2 := by linarith
        positivity
      exact ⟨(min_le_left _ _).trans hsub1, hsub2.trans (le_max_right _ _)⟩
  · rintro ⟨hx_lo, hx_hi⟩
    set φ : ℝ → ℝ := fun y ↦ (a2Num (a2Word u) + y * a2PrevNum (a2Word u)) /
      (a2Den (a2Word u) + y * a2PrevDen (a2Word u))
    have hφ_eq : ∀ {y : ℝ}, 0 < y → finContFract (a2Word u ++ [y⁻¹]) = φ y :=
      fun hy ↦ finContFract_append_inv hw hy
    have hcont : ContinuousOn φ (Icc (1 / 2 : ℝ) 1) := by
      refine (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.div
        (continuous_const.add (continuous_id.mul continuous_const)).continuousOn ?_
      intro y hy
      have hy_pos : 0 < y := by linarith [hy.1]
      exact (by positivity : 0 < a2Den (a2Word u) + y * a2PrevDen (a2Word u)).ne'
    have hφ1 : φ 1 = finContFract (a2Word u ++ [1]) := by
      rw [← hφ_eq zero_lt_one, hlist1]
    have hφhalf : φ (1 / 2) = finContFract (a2Word u ++ [2]) := by
      rw [← hφ_eq (by norm_num : (0 : ℝ) < 1 / 2), hlist2]
    have hex : ∃ y ∈ Icc (1 / 2 : ℝ) 1, φ y = x := by
      rcases le_total (φ (1 / 2)) (φ 1) with hle | hge
      · have hx' : x ∈ Icc (φ (1 / 2)) (φ 1) := by
          rw [← hφ1, ← hφhalf] at hx_lo hx_hi
          rw [min_eq_right hle] at hx_lo
          rw [max_eq_left hle] at hx_hi
          exact ⟨hx_lo, hx_hi⟩
        exact intermediate_value_Icc (by norm_num) hcont hx'
      · have hx' : x ∈ Icc (φ 1) (φ (1 / 2)) := by
          rw [← hφ1, ← hφhalf] at hx_lo hx_hi
          rw [min_eq_left hge] at hx_lo
          rw [max_eq_right hge] at hx_hi
          exact ⟨hx_lo, hx_hi⟩
        exact intermediate_value_Icc' (by norm_num) hcont hx'
    obtain ⟨y, hy, rfl⟩ := hex
    refine ⟨a2Prepend u (a2GreedySeq y), fun i ↦ ?_, ?_⟩
    · simp [a2Prepend]
    · have hy_pos : 0 < y := by linarith [hy.1]
      rw [infA2Value_a2Prepend u (a2GreedySeq y), infA2Value_a2GreedySeq hy, hφ_eq hy_pos]

/-- Exact Lebesgue measure of a rank-$n$ cylinder $\Delta^{A_2}_{c_1 \dots c_n}$ (Eq. (2),
line 187 of `PMR_2026.tex`):
$\lambda(\Delta^{A_2}_{c_1 \dots c_n}) = \frac{1}{(q_{n-1} + q_n)(q_{n-1} + 2 q_n)}$. -/
theorem volume_real_a2Cylinder {n : ℕ} (u : Fin n → Bool) :
    volume.real (a2Cylinder u) =
      1 / ((a2PrevDen (a2Word u) + a2Den (a2Word u)) *
        (a2PrevDen (a2Word u) + 2 * a2Den (a2Word u))) := by
  have hw : ∀ a ∈ a2Word u, 0 < a := fun a ha ↦ pos_mem_a2Word u ha
  have hq : 0 < a2Den (a2Word u) := a2Den_pos hw
  have hqp : 0 ≤ a2PrevDen (a2Word u) := a2PrevDen_nonneg hw
  have hlist1 : a2Word u ++ [1] = a2Word u ++ [(1 : ℝ)⁻¹] := by norm_num
  have hlist2 : a2Word u ++ [2] = a2Word u ++ [(1 / 2 : ℝ)⁻¹] := by norm_num
  rw [a2Cylinder_eq_symmIcc, volume_real_symmIcc, hlist1, hlist2,
    finContFract_append_inv_sub hw (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one]
  have hden1 : 0 < a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u) := by positivity
  have hden2 : 0 < a2Den (a2Word u) + 1 * a2PrevDen (a2Word u) := by positivity
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2), abs_of_pos (mul_pos hden1 hden2)]
  have hd_eq :
      2 * ((a2Den (a2Word u) + (1 / 2 : ℝ) * a2PrevDen (a2Word u)) *
        (a2Den (a2Word u) + 1 * a2PrevDen (a2Word u))) =
      (a2PrevDen (a2Word u) + a2Den (a2Word u)) *
        (a2PrevDen (a2Word u) + 2 * a2Den (a2Word u)) := by ring
  have hne : (a2PrevDen (a2Word u) + a2Den (a2Word u)) *
      (a2PrevDen (a2Word u) + 2 * a2Den (a2Word u)) ≠ 0 := by positivity
  rw [← hd_eq]
  field_simp [hne]
  ring

end Papers.arxiv_2606_03229
