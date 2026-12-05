module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "An infinite walk in
   $\mathbb{N}^{16}$, using only unit steps, with no three collinear points", arXiv:2609.05780,
   https://arxiv.org/abs/2609.05780. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2609_05780.Construction

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian Walk $2$-Adic Valuation and State-Balance Lemmas

This module formalizes Section 3 of Jeffrey Shallit's preprint
*"An infinite walk in $\mathbb{N}^{16}$, using only unit steps, with no three collinear points"*
(`arXiv:2609.05780`), inside `namespace Papers.arxiv_2609_05780`:

1. **$2$-adic valuation helpers (`eq:valuation-rules`)**:
   - Multiplicativity and divisibility identities for `padicValRat 2`, `padicValInt 2`, and
     `multiplicity 2`.
2. **Gaussian unit walk (`eq:gaussian-walk`--`eq:gaussian-recursion`)**:
   - `gaussUnit` ($i = \langle 0, 1 \rangle \in \mathbb{Z}[i]$), `gaussStep`
     ($u_n = i^{t_n} = i^{s_2(n)}$), and `gaussWalk` ($Z_n = \sum_{j < n} u_j$).
   - Doubling recurrences `gaussStep_two_mul`, `gaussStep_two_mul_add_one`, `gaussWalk_two_mul`,
     and `gaussWalk_two_mul_add_one`.
3. **Key $2$-adic valuation lemma (`lem:valuation`)**:
   - `lemma_valuation`: whenever $0 \le m < n$ and $t_m = t_n$, we have $Z_n - Z_m \ne 0$ and
     $\nu_2(|Z_n - Z_m|^2) = \nu_2(n - m)$.
4. **Telescoping Parikh identity and state-balance lemma (`eq:telescoping`, `lem:balance`)**:
   - `sum_count_smul_eq_sum_Ico` and `telescoping_parikh`: summing $C_x(r, s) (e_r - e_s)$ over a
     block $x = a_\alpha \cdots a_{\beta - 1}$ telescopes to $e_{t_\alpha} - e_{t_\beta}$.
   - `lemma_balance`: consecutive weakly abelian equivalent blocks $a_\alpha \cdots a_{\beta - 1}$
     and $a_\beta \cdots a_{\gamma - 1}$ satisfy $t_\alpha = t_\beta = t_\gamma$.

## Source correspondence

- `three2.tex` (`arXiv:2609.05780`):
  - Section 3, `\eqref{eq:valuation-rules}`: `padicValRat_two_mul`, `padicValRat_two_div`,
    `padicValRat_two_int_div`, `multiplicity_two_two_mul`, `multiplicity_two_of_odd`.
  - Section 3, `\eqref{eq:gaussian-walk}`--`\eqref{eq:gaussian-recursion}`: `gaussUnit`,
    `gaussStep`, `gaussStep_eq_pow_binDigitSum`, `gaussWalk`, `gaussStep_two_mul`,
    `gaussStep_two_mul_add_one`, `gaussWalk_two_mul`, `gaussWalk_two_mul_add_one`.
  - Section 3, `\eqref{eq:key-valuation}`--`\eqref{eq:halving}`:
    `lemma_valuation`.
  - Section 3, `\eqref{eq:telescoping}`, `\label{lem:balance}`: `basisVec4`,
    `sum_count_smul_eq_sum_Ico`, `telescoping_parikh`, `lemma_balance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_05780

/-! ### 1. $2$-Adic Valuation Rules (`eq:valuation-rules`) -/

private lemma prime_two_fact : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- Product rule `ν_2(x * y) = ν_2(x) + ν_2(y)` for nonzero rationals `x, y : ℚ`. -/
theorem padicValRat_two_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValRat 2 (x * y) = padicValRat 2 x + padicValRat 2 y := by
  have : Fact (Nat.Prime 2) := prime_two_fact
  exact padicValRat.mul hx hy

/-- Quotient rule `ν_2(x / y) = ν_2(x) - ν_2(y)` for nonzero rationals `x, y : ℚ`. -/
theorem padicValRat_two_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValRat 2 (x / y) = padicValRat 2 x - padicValRat 2 y := by
  have : Fact (Nat.Prime 2) := prime_two_fact
  exact padicValRat.div hx hy

/-- Rational quotient of integers valuation formula `ν_2(a / b) = ν_2(a) - ν_2(b)`. -/
theorem padicValRat_two_int_div {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValRat 2 ((a : ℚ) / b) = (padicValInt 2 a : ℤ) - padicValInt 2 b := by
  rw [padicValRat_two_div (Int.cast_ne_zero.2 ha) (Int.cast_ne_zero.2 hb),
    padicValRat.of_int, padicValRat.of_int]

/-- Doubling increases the `2`-adic multiplicity of a nonzero natural number by `1`. -/
theorem multiplicity_two_two_mul {k : ℕ} (hk : k ≠ 0) :
    multiplicity 2 (2 * k) = multiplicity 2 k + 1 := by
  have : Fact (Nat.Prime 2) := prime_two_fact
  rw [Nat.multiplicity_mul (by decide) hk, Nat.Prime.multiplicity_self, add_comm]

/-- Odd natural numbers have `2`-adic multiplicity `0`. -/
theorem multiplicity_two_of_odd {k : ℕ} (hk : k % 2 = 1) :
    multiplicity 2 k = 0 :=
  multiplicity_eq_zero_of_not_dvd (by omega)

/-! ### 2. Gaussian Integer Walk (`eq:gaussian-walk`--`eq:gaussian-recursion`) -/

/-- The imaginary unit `i = ⟨0, 1⟩` in the Gaussian integers `ℤ[i]`. -/
def gaussUnit : GaussianInt :=
  ⟨0, 1⟩

/-- Definitional unfolding of `gaussUnit`. -/
theorem gaussUnit_def : gaussUnit = ⟨0, 1⟩ :=
  rfl

/-- `gaussUnit ^ 2 = -1` in `GaussianInt`. -/
@[simp, grind =]
theorem gaussUnit_sq : gaussUnit ^ 2 = -1 := by
  decide

/-- `gaussUnit ^ 4 = 1` in `GaussianInt`. -/
@[simp, grind =]
theorem gaussUnit_pow_four : gaussUnit ^ 4 = 1 := by
  decide

/-- Norm of `1 + gaussUnit` equals `2`. -/
@[simp, grind =]
theorem norm_one_add_gaussUnit : (1 + gaussUnit).norm = 2 := by
  decide

/-- `1 + gaussUnit ≠ 0` in `GaussianInt`. -/
theorem one_add_gaussUnit_ne_zero : (1 + gaussUnit : GaussianInt) ≠ 0 := by
  decide

/-- The Gaussian step sequence `u_n = i^{t_n}` in `GaussianInt`. -/
def gaussStep (n : ℕ) : GaussianInt :=
  gaussUnit ^ (stateSeq n : ℕ)

/-- Definitional unfolding of `gaussStep`. -/
theorem gaussStep_def (n : ℕ) :
    gaussStep n = gaussUnit ^ (stateSeq n : ℕ) :=
  rfl

/-- Agreement of the two power formulas `u_n = i^{t_n} = i^{s_2(n)}` (`eq:gaussian-walk`). -/
theorem gaussStep_eq_pow_binDigitSum (n : ℕ) :
    gaussStep n = gaussUnit ^ binDigitSum n := by
  rw [gaussStep_def, stateSeq_def]
  conv_rhs => rw [← Nat.div_add_mod (binDigitSum n) 4]
  rw [pow_add, pow_mul, gaussUnit_pow_four, one_pow, one_mul]

/-- Even step recurrence `u_{2n} = u_n`. -/
@[simp, grind =]
theorem gaussStep_two_mul (n : ℕ) : gaussStep (2 * n) = gaussStep n := by
  simp [gaussStep_def]

/-- Odd step recurrence `u_{2n + 1} = i * u_n`. -/
@[simp, grind =]
theorem gaussStep_two_mul_add_one (n : ℕ) : gaussStep (2 * n + 1) = gaussUnit * gaussStep n := by
  rw [gaussStep_eq_pow_binDigitSum, gaussStep_eq_pow_binDigitSum, binDigitSum_two_mul_add_one,
    pow_succ']

/-- The partial-sum Gaussian integer walk `Z_n = ∑ j < n, u_j`. -/
def gaussWalk (n : ℕ) : GaussianInt :=
  ∑ j ∈ Finset.range n, gaussStep j

/-- Definitional unfolding of `gaussWalk`. -/
theorem gaussWalk_def (n : ℕ) :
    gaussWalk n = ∑ j ∈ Finset.range n, gaussStep j :=
  rfl

/-- Initial value `Z_0 = 0`. -/
@[simp, grind =]
theorem gaussWalk_zero : gaussWalk 0 = 0 := by
  simp [gaussWalk_def]

/-- Step relation `Z_{n + 1} = Z_n + u_n`. -/
@[simp, grind =]
theorem gaussWalk_succ (n : ℕ) : gaussWalk (n + 1) = gaussWalk n + gaussStep n := by
  simp [gaussWalk_def, Finset.sum_range_succ]

/-- Range-difference identity `Z_n - Z_m = ∑ j ∈ Finset.Ico m n, u_j` for `m ≤ n`. -/
theorem gaussWalk_sub_eq_sum_Ico {m n : ℕ} (hmn : m ≤ n) :
    gaussWalk n - gaussWalk m = ∑ j ∈ Finset.Ico m n, gaussStep j := by
  rw [gaussWalk_def, gaussWalk_def, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive gaussStep (Nat.zero_le m) hmn, add_sub_cancel_left]

/-- Even walk doubling law `Z_{2n} = (1 + i) * Z_n` (`eq:gaussian-recursion`). -/
@[simp, grind =]
theorem gaussWalk_two_mul (n : ℕ) : gaussWalk (2 * n) = (1 + gaussUnit) * gaussWalk n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, gaussWalk_succ, gaussWalk_succ, ih, gaussStep_two_mul, gaussStep_two_mul_add_one,
      gaussWalk_succ]
    ring

/-- Odd walk doubling law `Z_{2n + 1} = (1 + i) * Z_n + u_n` (`eq:gaussian-recursion`). -/
@[grind =]
theorem gaussWalk_two_mul_add_one (n : ℕ) :
    gaussWalk (2 * n + 1) = (1 + gaussUnit) * gaussWalk n + gaussStep n := by
  rw [gaussWalk_succ, gaussWalk_two_mul, gaussStep_two_mul]

/-! ### 3. Key $2$-Adic Valuation Lemma (`lem:valuation`) -/

private def gaussParitySum : GaussianInt →+ ZMod 2 where
  toFun z := ((z.re + z.im : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by
    change (((x.re + y.re + (x.im + y.im) : ℤ) : ZMod 2)) =
      ((x.re + x.im : ℤ) : ZMod 2) + ((y.re + y.im : ℤ) : ZMod 2)
    push_cast
    ring

private lemma gaussParitySum_gaussStep (j : ℕ) : gaussParitySum (gaussStep j) = 1 := by
  rw [gaussStep_def]
  generalize h : stateSeq j = s
  fin_cases s <;> decide

private lemma norm_zmod2_eq_gaussParitySum (z : GaussianInt) :
    ((z.norm : ℤ) : ZMod 2) = gaussParitySum z := by
  have hsq : ∀ u v : ZMod 2, u * u + v * v = u + v := by decide
  change ((z.re * z.re - (-1) * z.im * z.im : ℤ) : ZMod 2) = ((z.re + z.im : ℤ) : ZMod 2)
  have hnorm : (z.re * z.re - (-1) * z.im * z.im : ℤ) = z.re * z.re + z.im * z.im := by ring
  rw [hnorm]
  push_cast
  exact hsq _ _

/-- **Key $2$-adic valuation lemma (`lem:valuation`)**: if `0 ≤ m < n` and `t_m = t_n`, then
`Z_n - Z_m ≠ 0` and `ν_2(|Z_n - Z_m|^2) = ν_2(n - m)`. -/
theorem lemma_valuation {m n : ℕ} (hmn : m < n) (ht : stateSeq m = stateSeq n) :
    gaussWalk n - gaussWalk m ≠ 0 ∧
      padicValInt 2 (gaussWalk n - gaussWalk m).norm = multiplicity 2 (n - m) := by
  have : Fact (Nat.Prime 2) := prime_two_fact
  have hval2 : padicValInt 2 2 = 1 := padicValInt.self (by decide)
  suffices h : ∀ d : ℕ, 0 < d → ∀ m n : ℕ, n - m = d → m < n → stateSeq m = stateSeq n →
      gaussWalk n - gaussWalk m ≠ 0 ∧
        padicValInt 2 (gaussWalk n - gaussWalk m).norm = multiplicity 2 (n - m) from
    h (n - m) (by omega) m n rfl hmn ht
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd m n hdiff hmn ht
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (n - m)
    · have hkpos : 0 < k := by omega
      have hkd : k < d := by omega
      obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' m
      · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b := ⟨a + k, by omega⟩
        have hab : a < b := by omega
        have hba_diff : b - a = k := by omega
        have htab : stateSeq a = stateSeq b := by
          simpa [stateSeq_two_mul] using ht
        obtain ⟨hne, hval⟩ := ih k hkd hkpos a b hba_diff hab htab
        have hsub : gaussWalk (2 * b) - gaussWalk (2 * a) =
            (1 + gaussUnit) * (gaussWalk b - gaussWalk a) := by
          rw [gaussWalk_two_mul, gaussWalk_two_mul, mul_sub]
        have hne' : gaussWalk (2 * b) - gaussWalk (2 * a) ≠ 0 := by
          rw [hsub]
          exact mul_ne_zero one_add_gaussUnit_ne_zero hne
        refine ⟨hne', ?_⟩
        rw [hsub, Zsqrtd.norm_mul, norm_one_add_gaussUnit,
          padicValInt.mul (by decide) (GaussianInt.norm_eq_zero.not.2 hne),
          hval2, hval, show 2 * b - 2 * a = 2 * (b - a) by omega,
          multiplicity_two_two_mul (by omega), add_comm]
      · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 1 := ⟨a + k, by omega⟩
        have hab : a < b := by omega
        have hba_diff : b - a = k := by omega
        have htab : stateSeq a = stateSeq b := by
          simp only [stateSeq_two_mul_add_one] at ht
          exact add_right_cancel ht
        obtain ⟨hne, hval⟩ := ih k hkd hkpos a b hba_diff hab htab
        have hstep : gaussStep a = gaussStep b := by
          simp [gaussStep_def, htab]
        have hsub : gaussWalk (2 * b + 1) - gaussWalk (2 * a + 1) =
            (1 + gaussUnit) * (gaussWalk b - gaussWalk a) := by
          rw [gaussWalk_two_mul_add_one, gaussWalk_two_mul_add_one, hstep]
          ring
        have hne' : gaussWalk (2 * b + 1) - gaussWalk (2 * a + 1) ≠ 0 := by
          rw [hsub]
          exact mul_ne_zero one_add_gaussUnit_ne_zero hne
        refine ⟨hne', ?_⟩
        rw [hsub, Zsqrtd.norm_mul, norm_one_add_gaussUnit,
          padicValInt.mul (by decide) (GaussianInt.norm_eq_zero.not.2 hne),
          hval2, hval, show (2 * b + 1) - (2 * a + 1) = 2 * (b - a) by omega,
          multiplicity_two_two_mul (by omega), add_comm]
    · set Z : GaussianInt := gaussWalk n - gaussWalk m
      have hZ : Z = ∑ j ∈ Finset.Ico m n, gaussStep j := gaussWalk_sub_eq_sum_Ico hmn.le
      have hpar : gaussParitySum Z = 1 := by
        rw [hZ, map_sum]
        simp only [gaussParitySum_gaussStep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          mul_one, hk]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul, zero_add]
      have hnorm_mod : ((Z.norm : ℤ) : ZMod 2) = 1 := by
        rw [norm_zmod2_eq_gaussParitySum, hpar]
      have hnorm_ne : Z.norm ≠ 0 := by
        intro hzero
        rw [hzero, Int.cast_zero] at hnorm_mod
        exact absurd hnorm_mod (by decide)
      have hZ_ne : Z ≠ 0 := GaussianInt.norm_eq_zero.not.1 hnorm_ne
      have hnotdvd : ¬ (2 : ℤ) ∣ Z.norm := by
        rintro ⟨q, hq⟩
        rw [hq, Int.cast_mul] at hnorm_mod
        have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
        rw [h2, zero_mul] at hnorm_mod
        exact absurd hnorm_mod (by decide)
      refine ⟨hZ_ne, ?_⟩
      rw [padicValInt.eq_zero_of_not_dvd hnotdvd, multiplicity_two_of_odd (by omega)]

/-! ### 4. Telescoping Parikh Identity and State-Balance Lemma (`eq:telescoping`, `lem:balance`) -/

/-- The `r`-th standard basis vector `e_r` of `ℤ^4` (`Fin 4 → ℤ`). -/
def basisVec4 (r : Fin 4) : Fin 4 → ℤ :=
  Pi.single r 1

/-- Definitional unfolding of `basisVec4`. -/
theorem basisVec4_def (r : Fin 4) :
    basisVec4 r = Pi.single r 1 :=
  rfl

/-- Coordinate evaluation `e_r i = if i = r then 1 else 0` of `basisVec4`. -/
@[simp, grind =]
theorem basisVec4_apply (r i : Fin 4) :
    basisVec4 r i = if i = r then 1 else 0 := by
  simp [basisVec4_def, Pi.single_apply]

private lemma sum_count_smul_list {α M : Type*} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (l : List α) (f : α → M) :
    ∑ a : α, (l.count a : ℤ) • f a = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, Nat.cast_add, add_smul, Finset.sum_add_distrib, ih,
      List.map_cons, List.sum_cons]
    rw [add_comm]
    congr 1
    have h1 : (∑ a : α, ((if x == a then 1 else 0 : ℕ) : ℤ) • f a) =
        ∑ a : α, if a = x then f a else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hxa : a = x
      · subst hxa
        simp
      · have hne : (x == a) = false := beq_false_of_ne (Ne.symm hxa)
        simp [hxa, hne]
    rw [h1, Finset.sum_ite_eq']
    simp

private lemma sum_map_infSlice {α M : Type*} [AddCommGroup M] (w : ℕ → α) (f : α → M)
    {i j : ℕ} (hij : i ≤ j) :
    ((List.infSlice w i (j - i)).map f).sum = ∑ idx ∈ Finset.Ico i j, f (w idx) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hsub : (j + 1) - i = (j - i) + 1 := by omega
    have hidx : i + (j - i) = j := by omega
    rw [hsub, List.infSlice_succ, List.map_append, List.sum_append, ih, hidx, List.map_singleton,
      List.sum_singleton, Finset.sum_Ico_succ_top hij]

private lemma sum_Ico_telescope {M : Type*} [AddCommGroup M] (g : ℕ → M) {i j : ℕ} (hij : i ≤ j) :
    ∑ idx ∈ Finset.Ico i j, (g idx - g (idx + 1)) = g i - g j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [Finset.sum_Ico_succ_top hij, ih]
    abel

/-- Weighted letter-count identity `∑ a, C_x(a) • f(a) = ∑ idx ∈ [i, j), f(w idx)` on any finite
slice `x = w[i..j)`. -/
theorem sum_count_smul_eq_sum_Ico {α M : Type*} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (w : ℕ → α) (f : α → M) {i j : ℕ} (hij : i ≤ j) :
    ∑ a : α, ((List.infSlice w i (j - i)).count a : ℤ) • f a =
      ∑ idx ∈ Finset.Ico i j, f (w idx) :=
  (sum_count_smul_list (List.infSlice w i (j - i)) f).trans (sum_map_infSlice w f hij)

/-- **Telescoping Parikh identity (`eq:telescoping`)**: for `i ≤ j`, summing
`C_x(r, s) • (e_r - e_s)` over the block `x = a_i ... a_{j - 1}` yields `e_{t_i} - e_{t_j}`. -/
theorem telescoping_parikh {i j : ℕ} (hij : i ≤ j) :
    ∑ p : Fin 4 × Fin 4,
        ((List.infSlice pairWord i (j - i)).count p : ℤ) • (basisVec4 p.1 - basisVec4 p.2) =
      basisVec4 (stateSeq i) - basisVec4 (stateSeq j) := by
  rw [sum_count_smul_eq_sum_Ico pairWord (fun p : Fin 4 × Fin 4 ↦ basisVec4 p.1 - basisVec4 p.2)
    hij]
  simpa [pairWord_def] using sum_Ico_telescope (fun k ↦ basisVec4 (stateSeq k)) hij

/-- **State-balance lemma (`lem:balance`)**: if consecutive nonempty blocks `a_i ... a_{j - 1}`
and `a_j ... a_{l - 1}` (`i < j < l`) of `pairWord` are weakly abelian equivalent, then
`t_i = t_j` and `t_j = t_l`. -/
theorem lemma_balance {i j l : ℕ} (hij : i < j) (hjl : j < l)
    (hweq : List.WeakAbelianEquiv
      (List.infSlice pairWord i (j - i)) (List.infSlice pairWord j (l - j))) :
    stateSeq i = stateSeq j ∧ stateSeq j = stateSeq l := by
  rw [List.weakAbelianEquiv_iff_mul] at hweq
  obtain ⟨_, _, hcounts⟩ := hweq
  simp only [List.length_infSlice] at hcounts
  set p : ℤ := ((j - i : ℕ) : ℤ)
  set q : ℤ := ((l - j : ℕ) : ℤ)
  have hp : 0 < p := Int.natCast_pos.2 (by omega)
  have hq : 0 < q := Int.natCast_pos.2 (by omega)
  have hscaled : ∀ a : Fin 4 × Fin 4,
      q * ((List.infSlice pairWord i (j - i)).count a : ℤ) =
        p * ((List.infSlice pairWord j (l - j)).count a : ℤ) := by
    intro a
    dsimp only [p, q]
    exact_mod_cast hcounts a
  have hsum :
      q • (basisVec4 (stateSeq i) - basisVec4 (stateSeq j)) =
        p • (basisVec4 (stateSeq j) - basisVec4 (stateSeq l)) := by
    rw [← telescoping_parikh hij.le, ← telescoping_parikh hjl.le, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_smul, smul_smul, hscaled a]
  have hbal :
      q • basisVec4 (stateSeq i) + p • basisVec4 (stateSeq l) =
        (p + q) • basisVec4 (stateSeq j) := by
    ext c
    have hc := congrArg (fun v : Fin 4 → ℤ ↦ v c) hsum
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hcoord := congrArg (fun v : Fin 4 → ℤ ↦ v (stateSeq j)) hbal
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, ↓reduceIte,
    mul_one] at hcoord
  by_cases h1 : stateSeq j = stateSeq i <;> by_cases h2 : stateSeq j = stateSeq l
  · exact ⟨h1.symm, h2⟩
  · simp [h1] at hcoord
    omega
  · simp [h2] at hcoord
    omega
  · simp [h1, h2] at hcoord
    omega

end Papers.arxiv_2609_05780
