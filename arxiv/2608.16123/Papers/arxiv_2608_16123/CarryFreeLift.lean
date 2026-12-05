module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carry-Free Lift

Formalization of Section 3 (`sec:carry_free`, Lemma `lem:carry_free_support`) of Trevor Vaughn,
"A Simple Las Vegas Algorithm for Sparse Nonnegative Convolution" (`arXiv:2608.16123`).

## Main definitions

- `liftBeta`, `liftDim`: the base $\beta = \max\{2, \lceil T / \lceil \log_2(T+2) \rceil \rceil\}$
  and dimension $d = \max\{1, \lceil \log_\beta n \rceil\}$ of the carry-free lift.
- `toDigits`, `digitVal`: base-$\beta$ digit representation and evaluation
  $\mathrm{val}(\mathbf{u}) = \sum_{j=0}^{d-1} u_j \beta^j$.
- `DigitBox`, `LiftedBox`, `liftedVec`, `liftedConv`: lifted inputs $\widehat{A}, \widehat{B}$ on
  $\{0, \dots, \beta - 1\}^d$ and their $d$-dimensional convolution
  $D = \widehat{A} \star \widehat{B}$ on $\{0, \dots, 2\beta - 2\}^d$.

## Main results

- `card_digitVal_fiber_le`: at most $2^{d-1} \le 2^d$ lifted indices in $\{0, \dots, 2\beta-2\}^d$
  map to any fixed scalar value $z$.
- `conv_eq_sum_liftedConv`: $C_z = \sum_{\mathbf{u} : \mathrm{val}(\mathbf{u}) = z} D_{\mathbf{u}}$.
- `card_liftedSupp_liftedConv_le`: $|\mathrm{supp}(D)| \le 2^d t$.
- `liftDim_le_of_le_pow`: when $n \le T^c$ and $T \ge 2$, $d \le \max\{1, 8c\}$.
- `carry_free_lifting` (`lem:carry_free_support`): combined statement of the carry-free lifting
  lemma.
-/

public section

namespace Papers.arxiv_2608_16123

/-! ### Lift parameters `β` and `d` -/

/-- Base parameter $\beta = \max\{2, \lceil T / \lceil \log_2(T+2) \rceil \rceil\}$ of the
carry-free lift (`main.tex:194-195`). -/
def liftBeta (T : ℕ) : ℕ :=
  let k := Nat.clog 2 (T + 2)
  max 2 ((T + k - 1) / k)

/-- Dimension parameter $d = \max\{1, \lceil \log_\beta n \rceil\}$ of the carry-free lift
(`main.tex:197`). -/
def liftDim (n T : ℕ) : ℕ :=
  max 1 (Nat.clog (liftBeta T) n)

/-- For all `T`, `1 ≤ Nat.clog 2 (T + 2)`. -/
theorem one_le_clog_two_add_two (T : ℕ) : 1 ≤ Nat.clog 2 (T + 2) := by
  have h : 1 < T + 2 := by omega
  exact Nat.clog_pos (by norm_num) h

/-- For `T ≥ 2`, `2 ≤ Nat.clog 2 (T + 2)`. -/
theorem two_le_clog_two_add_two {T : ℕ} (hT : 2 ≤ T) : 2 ≤ Nat.clog 2 (T + 2) := by
  have hlt : 2 ^ 1 < T + 2 := by omega
  have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hlt
  omega

/-- `liftBeta T` is always at least `2`. -/
theorem two_le_liftBeta (T : ℕ) : 2 ≤ liftBeta T :=
  le_max_left _ _

/-- `liftDim n T` is always at least `1`. -/
theorem one_le_liftDim (n T : ℕ) : 1 ≤ liftDim n T :=
  le_max_left _ _

/-- `liftBeta T ≤ T` whenever `T ≥ 2`. -/
theorem liftBeta_le {T : ℕ} (hT : 2 ≤ T) : liftBeta T ≤ T := by
  unfold liftBeta
  dsimp only
  apply max_le hT
  set k := Nat.clog 2 (T + 2)
  have hk : 2 ≤ k := two_le_clog_two_add_two hT
  have hsub : T + k - 1 + 1 = T + k := by omega
  have h2 : (T + k - 1) / k ≤ T := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hmul : k ≤ k * T := Nat.le_mul_of_pos_right k (by omega)
    have h2T : 2 * T ≤ k * T := Nat.mul_le_mul_right T hk
    omega
  exact h2

/-- `T ≤ liftBeta T * Nat.clog 2 (T + 2)`. -/
theorem le_liftBeta_mul_clog (T : ℕ) : T ≤ liftBeta T * Nat.clog 2 (T + 2) := by
  set k := Nat.clog 2 (T + 2)
  have hk : 0 < k := one_le_clog_two_add_two T
  have hq : (T + k - 1) / k ≤ liftBeta T := le_max_right _ _
  have hmul : T ≤ ((T + k - 1) / k) * k := by
    have hdiv := Nat.div_add_mod (T + k - 1) k
    have hmod := Nat.mod_lt (T + k - 1) hk
    have hcomm : k * ((T + k - 1) / k) = ((T + k - 1) / k) * k := mul_comm _ _
    omega
  exact hmul.trans (Nat.mul_le_mul_right k hq)

/-- Upper bound `liftBeta T * Nat.clog 2 (T + 2) ≤ 2 * T + 2 * Nat.clog 2 (T + 2)`. -/
theorem liftBeta_mul_clog_le (T : ℕ) :
    liftBeta T * Nat.clog 2 (T + 2) ≤ T + 2 * Nat.clog 2 (T + 2) := by
  set k := Nat.clog 2 (T + 2)
  have hk : 0 < k := one_le_clog_two_add_two T
  unfold liftBeta
  dsimp only
  rcases max_cases 2 ((T + k - 1) / k) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq]; omega
  · rw [heq]
    have hdiv : ((T + k - 1) / k) * k ≤ T + k - 1 := Nat.div_mul_le_self _ _
    omega

/-- `n ≤ (liftBeta T) ^ (liftDim n T)` for all `n, T`. -/
theorem le_liftBeta_pow_liftDim (n T : ℕ) : n ≤ liftBeta T ^ liftDim n T := by
  have hβ : 1 < liftBeta T := lt_of_lt_of_le (by norm_num) (two_le_liftBeta T)
  calc n ≤ liftBeta T ^ Nat.clog (liftBeta T) n := Nat.le_pow_clog hβ n
    _ ≤ liftBeta T ^ liftDim n T := Nat.pow_le_pow_right (by omega) (le_max_right _ _)

private theorem sq_add_two_le_two_pow_pred {k : ℕ} (hk : 7 ≤ k) : k * k + 2 ≤ 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 1) = 2 * 2 ^ (m - 1) := by
      have : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [this, pow_succ']
    rw [hpow]
    nlinarith

/-- If `n ≤ T ^ c`, then `liftDim n T ≤ max 1 (8 * c)` (hence $d = O_c(1)$). -/
theorem liftDim_le_of_le_pow {n T c : ℕ} (hn : n ≤ T ^ c) :
    liftDim n T ≤ max 1 (8 * c) := by
  unfold liftDim
  apply max_le (le_max_left _ _)
  refine le_trans ?_ (le_max_right 1 (8 * c))
  have hβ : 1 < liftBeta T := lt_of_lt_of_le (by norm_num) (two_le_liftBeta T)
  rw [Nat.clog_le_iff_le_pow hβ]
  by_cases hsmall : T ≤ 256
  · calc n ≤ T ^ c := hn
      _ ≤ 256 ^ c := Nat.pow_le_pow_left hsmall c
      _ = (2 ^ 8) ^ c := by norm_num
      _ = 2 ^ (8 * c) := by rw [← pow_mul]
      _ ≤ liftBeta T ^ (8 * c) := Nat.pow_le_pow_left (two_le_liftBeta T) _
  · push Not at hsmall
    set k := Nat.clog 2 (T + 2)
    have hk7 : 7 ≤ k := by
      have hlt : 2 ^ 6 < T + 2 := by omega
      have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hlt
      omega
    have hk_lt : 2 ^ (k - 1) < T + 2 :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (show k - 1 < k by omega)
    have hksq : k * k ≤ T := by
      have h1 := sq_add_two_le_two_pow_pred hk7
      omega
    have hβ_sq : T ≤ liftBeta T ^ 2 := by
      have hmul : T ≤ liftBeta T * k := le_liftBeta_mul_clog T
      have hpos : 0 < k * k := by nlinarith
      have hsq : T * (k * k) ≤ liftBeta T ^ 2 * (k * k) := by
        calc T * (k * k) ≤ T * T := Nat.mul_le_mul_left T hksq
          _ ≤ (liftBeta T * k) * (liftBeta T * k) := Nat.mul_le_mul hmul hmul
          _ = liftBeta T ^ 2 * (k * k) := by ring
      exact Nat.le_of_mul_le_mul_right hsq hpos
    calc n ≤ T ^ c := hn
      _ ≤ (liftBeta T ^ 2) ^ c := Nat.pow_le_pow_left hβ_sq c
      _ = liftBeta T ^ (2 * c) := by rw [← pow_mul]
      _ ≤ liftBeta T ^ (8 * c) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ### Base-`β` digits and evaluation -/

/-- Base-`β` digit vector of `x` of length `d`: `j ↦ (x / β^j) % β`. -/
def toDigits (β d x : ℕ) : Fin d → ℕ :=
  fun j ↦ (x / β ^ j.val) % β

/-- Each digit of `toDigits β d x` is strictly less than `β` when `0 < β`. -/
theorem toDigits_lt {β d x : ℕ} (hβ : 0 < β) (j : Fin d) : toDigits β d x j < β :=
  Nat.mod_lt _ hβ

/-- Scalar value $\mathrm{val}(\mathbf{u}) = \sum_{j=0}^{d-1} u_j \beta^j$. -/
def digitVal (β : ℕ) {d : ℕ} (u : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, u j * β ^ j.val

/-- `digitVal` is additive in the digit vector. -/
theorem digitVal_add (β : ℕ) {d : ℕ} (u v : Fin d → ℕ) :
    digitVal β (fun j ↦ u j + v j) = digitVal β u + digitVal β v := by
  simp [digitVal, add_mul, Finset.sum_add_distrib]

/-- `digitVal` of `toDigits β d x` equals `x % β ^ d`. -/
theorem digitVal_toDigits_eq_mod (β d x : ℕ) :
    digitVal β (toDigits β d x) = x % β ^ d := by
  induction d generalizing x with
  | zero => simp [digitVal, Nat.mod_one]
  | succ d ih =>
    unfold digitVal toDigits
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hshift : (∑ i : Fin d, (x / (β * β ^ i.val)) % β * (β * β ^ i.val)) =
        β * ∑ i : Fin d, ((x / β) / β ^ i.val) % β * β ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.div_div_eq_div_mul]
      ring
    rw [hshift]
    have hih : (∑ i : Fin d, ((x / β) / β ^ i.val) % β * β ^ i.val) = (x / β) % β ^ d := ih (x / β)
    rw [hih]
    have hmod : x % (β * β ^ d) = x % β + β * ((x / β) % β ^ d) := by
      by_cases hβ : β = 0
      · subst hβ; simp
      · have h1 := Nat.div_add_mod x β
        have h2 := Nat.div_add_mod (x / β) (β ^ d)
        have hlt : x % β + β * ((x / β) % β ^ d) < β * β ^ d := by
          have hm1 : x % β < β := Nat.mod_lt x (Nat.pos_of_ne_zero hβ)
          have hm2 : (x / β) % β ^ d < β ^ d := Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero hβ) d)
          nlinarith
        have hdiv : x = (β * β ^ d) * ((x / β) / β ^ d) + (x % β + β * ((x / β) % β ^ d)) := by
          calc x = β * (x / β) + x % β := h1.symm
            _ = β * (β ^ d * ((x / β) / β ^ d) + (x / β) % β ^ d) + x % β :=
                congrArg (fun t ↦ β * t + x % β) h2.symm
            _ = (β * β ^ d) * ((x / β) / β ^ d) + (x % β + β * ((x / β) % β ^ d)) := by ring
        conv_lhs => rw [hdiv]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    exact hmod.symm

/-- For `x < β ^ d`, `digitVal β (toDigits β d x) = x`. -/
theorem digitVal_toDigits {β d x : ℕ} (hx : x < β ^ d) :
    digitVal β (toDigits β d x) = x := by
  rw [digitVal_toDigits_eq_mod, Nat.mod_eq_of_lt hx]

/-- If every digit `u j < β`, then `digitVal β u < β ^ d`. -/
theorem digitVal_lt_pow {β d : ℕ} {u : Fin d → ℕ} (hu : ∀ j, u j < β) :
    digitVal β u < β ^ d := by
  induction d with
  | zero => simp [digitVal]
  | succ d ih =>
    unfold digitVal
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have htail : ∑ i : Fin d, u i.succ * (β * β ^ i.val) =
        β * digitVal β (fun i : Fin d ↦ u i.succ) := by
      unfold digitVal
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [htail]
    have h1 := hu 0
    have h2 : digitVal β (fun i : Fin d ↦ u i.succ) < β ^ d := ih (fun i ↦ hu i.succ)
    nlinarith

/-- If every digit `u j < β`, then `toDigits β d (digitVal β u) = u`. -/
theorem toDigits_digitVal {β d : ℕ} {u : Fin d → ℕ} (hu : ∀ j, u j < β) :
    toDigits β d (digitVal β u) = u := by
  induction d with
  | zero => ext j; exact j.elim0
  | succ d ih =>
    have hβ : 0 < β := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have hval : digitVal β u = u 0 + β * digitVal β (fun i : Fin d ↦ u i.succ) := by
      unfold digitVal
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [toDigits, Fin.val_zero, pow_zero, Nat.div_one, hval]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu 0)]
    · intro i
      simp only [toDigits, Fin.val_succ, pow_succ']
      rw [← Nat.div_div_eq_div_mul, hval, Nat.add_mul_div_left _ _ hβ,
        Nat.div_eq_of_lt (hu 0), zero_add]
      have := congrFun (ih (fun k ↦ hu k.succ)) i
      simpa [toDigits] using this

/-! ### Lifted inputs and `d`-dimensional convolution -/

/-- The input digit box $\{0, \dots, \beta - 1\}^d$. -/
abbrev DigitBox (β d : ℕ) := Fin d → Fin β

/-- The output lifted index box $\{0, \dots, 2\beta - 2\}^d$. -/
abbrev LiftedBox (β d : ℕ) := Fin d → Fin (2 * β - 1)

/-- View a `DigitBox β d` element as a function `Fin d → ℕ`. -/
def digitBoxVal {β d : ℕ} (x : DigitBox β d) : Fin d → ℕ :=
  fun j ↦ (x j).val

/-- Coordinate evaluation of `digitBoxVal`. -/
theorem digitBoxVal_apply {β d : ℕ} (x : DigitBox β d) (j : Fin d) :
    digitBoxVal x j = (x j).val := by
  rfl

/-- View a `LiftedBox β d` element as a function `Fin d → ℕ`. -/
def liftedBoxVal {β d : ℕ} (u : LiftedBox β d) : Fin d → ℕ :=
  fun j ↦ (u j).val

/-- Coordinate evaluation of `liftedBoxVal`. -/
theorem liftedBoxVal_apply {β d : ℕ} (u : LiftedBox β d) (j : Fin d) :
    liftedBoxVal u j = (u j).val := by
  rfl

/-- Embed `x : ℕ` into `DigitBox β d` via its base-`β` digits (for `0 < β`). -/
def toDigitBox {β : ℕ} (hβ : 0 < β) (d x : ℕ) : DigitBox β d :=
  fun j ↦ ⟨toDigits β d x j, toDigits_lt hβ j⟩

/-- `digitBoxVal` of `toDigitBox hβ d x` recovers `toDigits β d x`. -/
theorem digitBoxVal_toDigitBox {β : ℕ} (hβ : 0 < β) (d x : ℕ) :
    digitBoxVal (toDigitBox hβ d x) = toDigits β d x := by
  rfl

/-- Coordinatewise sum of two `DigitBox β d` elements in `LiftedBox β d`. -/
def addDigitBox {β d : ℕ} (x y : DigitBox β d) : LiftedBox β d :=
  fun j ↦ ⟨(x j).val + (y j).val, by have := (x j).isLt; have := (y j).isLt; omega⟩

/-- Coordinate value of `addDigitBox x y`. -/
theorem addDigitBox_val {β d : ℕ} (x y : DigitBox β d) (j : Fin d) :
    (addDigitBox x y j).val = (x j).val + (y j).val := by
  rfl

/-- Scalar value of `addDigitBox x y` is the sum of scalar values. -/
theorem digitVal_addDigitBox {β d : ℕ} (x y : DigitBox β d) :
    digitVal β (liftedBoxVal (addDigitBox x y)) =
      digitVal β (digitBoxVal x) + digitVal β (digitBoxVal y) :=
  digitVal_add β (digitBoxVal x) (digitBoxVal y)

/-- Lifted input vector $\widehat{V}$ on `DigitBox β d`:
$\widehat{V}_{\mathbf{x}} = V_{\mathrm{val}(\mathbf{x})}$ when $\mathrm{val}(\mathbf{x}) < n$
and $0$ otherwise. -/
def liftedVec (β d : ℕ) {n : ℕ} (V : Fin n → ℕ) (x : DigitBox β d) : ℕ :=
  if h : digitVal β (digitBoxVal x) < n then V ⟨digitVal β (digitBoxVal x), h⟩ else 0

/-- At `toDigitBox hβ d x.val`, `liftedVec` agrees with `V x` whenever `n ≤ β ^ d`. -/
theorem liftedVec_toDigitBox {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d)
    (V : Fin n → ℕ) (x : Fin n) :
    liftedVec β d V (toDigitBox hβ d x.val) = V x := by
  unfold liftedVec
  have hval : digitVal β (digitBoxVal (toDigitBox hβ d x.val)) = x.val :=
    digitVal_toDigits (lt_of_lt_of_le x.isLt hn)
  simp [hval, x.isLt]

/-- The $d$-dimensional convolution $D = \widehat{A} \star \widehat{B}$ on `LiftedBox β d`
(`main.tex:206-210`). -/
def liftedConv (β d : ℕ) {n : ℕ} (A B : Fin n → ℕ) (u : LiftedBox β d) : ℕ :=
  ∑ x : DigitBox β d, ∑ y : DigitBox β d,
    if addDigitBox x y = u then liftedVec β d A x * liftedVec β d B y else 0

/-- Pointwise evaluation formula for `liftedConv`. -/
theorem liftedConv_apply {β d n : ℕ} (A B : Fin n → ℕ) (u : LiftedBox β d) :
    liftedConv β d A B u =
      ∑ x : DigitBox β d, ∑ y : DigitBox β d,
        if addDigitBox x y = u then liftedVec β d A x * liftedVec β d B y else 0 := by
  rfl

/-- Support of a nonnegative vector on `LiftedBox β d`. -/
def liftedSupp {β d : ℕ} (R : LiftedBox β d → ℕ) : Finset (LiftedBox β d) :=
  Finset.univ.filter fun u ↦ R u ≠ 0

/-- Membership in `liftedSupp R`. -/
@[simp]
theorem mem_liftedSupp_iff {β d : ℕ} {R : LiftedBox β d → ℕ} {u : LiftedBox β d} :
    u ∈ liftedSupp R ↔ R u ≠ 0 := by
  simp [liftedSupp]

/-- $\ell_1$-norm of a vector on `LiftedBox β d`. -/
def liftedL1Norm {β d : ℕ} (R : LiftedBox β d → ℕ) : ℕ :=
  ∑ u : LiftedBox β d, R u

/-- Sum characterization of `liftedL1Norm`. -/
theorem liftedL1Norm_eq_sum {β d : ℕ} (R : LiftedBox β d → ℕ) :
    liftedL1Norm R = ∑ u : LiftedBox β d, R u := by
  rfl

/-- Equivalence between `Fin n` and `{ x : DigitBox β d // digitVal β (digitBoxVal x) < n }`
when `n ≤ β ^ d`. -/
private def digitBoxEquiv {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d) :
    Fin n ≃ { x : DigitBox β d // digitVal β (digitBoxVal x) < n } where
  toFun x := ⟨toDigitBox hβ d x.val, by
    have hval : digitVal β (digitBoxVal (toDigitBox hβ d x.val)) = x.val :=
      digitVal_toDigits (lt_of_lt_of_le x.isLt hn)
    rw [hval]; exact x.isLt⟩
  invFun x := ⟨digitVal β (digitBoxVal x.1), x.2⟩
  left_inv x := Fin.ext (digitVal_toDigits (lt_of_lt_of_le x.isLt hn))
  right_inv x := Subtype.ext <| funext fun j ↦ Fin.ext <| by
    have h := congrFun (toDigits_digitVal (u := digitBoxVal x.1) (fun i ↦ (x.1 i).isLt)) j
    simpa [toDigitBox, digitBoxVal] using h

/-- Summing `f (digitVal β (digitBoxVal x)) * liftedVec β d V x` over `DigitBox β d` equals
summing `f x.val * V x` over `Fin n` when `n ≤ β ^ d`. -/
theorem sum_liftedVec_eq {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d)
    (V : Fin n → ℕ) (f : DigitBox β d → ℕ) :
    ∑ x : DigitBox β d, liftedVec β d V x * f x =
      ∑ x : Fin n, V x * f (toDigitBox hβ d x.val) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : DigitBox β d ↦ digitVal β (digitBoxVal x) < n)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : DigitBox β d ↦ ¬digitVal β (digitBoxVal x) < n),
      liftedVec β d V x * f x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hlt : ¬digitVal β (digitBoxVal x) < n := (Finset.mem_filter.mp hx).2
    simp [liftedVec, hlt]
  rw [hzero, add_zero]
  trans ∑ x : { x : DigitBox β d // digitVal β (digitBoxVal x) < n },
      liftedVec β d V x.1 * f x.1
  · exact Finset.sum_subtype (p := fun x : DigitBox β d ↦ digitVal β (digitBoxVal x) < n)
      (Finset.univ.filter fun x : DigitBox β d ↦ digitVal β (digitBoxVal x) < n)
      (fun _ ↦ by simp) (fun x ↦ liftedVec β d V x * f x)
  · symm
    refine Fintype.sum_equiv (digitBoxEquiv hβ hn) _ _ fun x ↦ ?_
    simp [digitBoxEquiv, liftedVec_toDigitBox hβ hn]

/-- Expressing `liftedConv β d A B u` as a double sum over `Fin n`. -/
theorem liftedConv_eq_sum_fin {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d)
    (A B : Fin n → ℕ) (u : LiftedBox β d) :
    liftedConv β d A B u =
      ∑ x : Fin n, ∑ y : Fin n,
        if addDigitBox (toDigitBox hβ d x.val) (toDigitBox hβ d y.val) = u
        then A x * B y else 0 := by
  unfold liftedConv
  have h1 : ∀ x : DigitBox β d,
      (∑ y : DigitBox β d,
        if addDigitBox x y = u then liftedVec β d A x * liftedVec β d B y else 0) =
      liftedVec β d A x * ∑ y : DigitBox β d,
        liftedVec β d B y * (if addDigitBox x y = u then 1 else 0) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [sum_liftedVec_eq hβ hn A]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_liftedVec_eq hβ hn B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> ring

/-- First identity of Lemma `lem:carry_free_support`:
$C_z = \sum_{\mathbf{u} : \mathrm{val}(\mathbf{u}) = z} D_{\mathbf{u}}$. -/
theorem conv_eq_sum_liftedConv {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d)
    (A B : Fin n → ℕ) (z : Fin (2 * n - 1)) :
    conv A B z =
      ∑ u ∈ Finset.univ.filter (fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z.val),
        liftedConv β d A B u := by
  symm
  simp_rw [liftedConv_eq_sum_fin hβ hn]
  rw [Finset.sum_comm]
  trans ∑ x : Fin n, ∑ y : Fin n,
      ∑ u ∈ Finset.univ.filter (fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z.val),
        if addDigitBox (toDigitBox hβ d x.val) (toDigitBox hβ d y.val) = u
        then A x * B y else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [conv_apply]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    set u₀ := addDigitBox (toDigitBox hβ d x.val) (toDigitBox hβ d y.val)
    have hval : digitVal β (liftedBoxVal u₀) = x.val + y.val := by
      rw [digitVal_addDigitBox, digitBoxVal_toDigitBox, digitBoxVal_toDigitBox,
        digitVal_toDigits (lt_of_lt_of_le x.isLt hn),
        digitVal_toDigits (lt_of_lt_of_le y.isLt hn)]
    by_cases hxy : x.val + y.val = z.val
    · simp only [hxy, ↓reduceIte]
      rw [Finset.sum_eq_single u₀]
      · simp
      · intro u _ hne; simp [hne.symm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval.trans hxy⟩)
    · simp only [hxy, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro u hu
      have huval : digitVal β (liftedBoxVal u) = z.val := (Finset.mem_filter.mp hu).2
      have hne : u₀ ≠ u := fun heq ↦ hxy (by rw [← hval, heq, huval])
      simp [hne]

/-- $\ell_1$-norm of the lifted convolution equals `‖A‖₁ * ‖B‖₁`. -/
theorem liftedL1Norm_liftedConv {β d n : ℕ} (hβ : 0 < β) (hn : n ≤ β ^ d)
    (A B : Fin n → ℕ) :
    liftedL1Norm (liftedConv β d A B) = l1Norm A * l1Norm B := by
  unfold liftedL1Norm
  simp_rw [liftedConv_eq_sum_fin hβ hn]
  rw [Finset.sum_comm]
  trans ∑ x : Fin n, ∑ y : Fin n, ∑ u : LiftedBox β d,
      if addDigitBox (toDigitBox hβ d x.val) (toDigitBox hβ d y.val) = u
      then A x * B y else 0
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [l1Norm_eq_sum, l1Norm_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (addDigitBox (toDigitBox hβ d x.val) (toDigitBox hβ d y.val))]
    · simp
    · intro u _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Carry-bit fiber bound and support bound (`lem:carry_free_support`) -/

/-- Carry sequence $\kappa_0 = 0$, $\kappa_{j+1} = \lfloor (u_j + \kappa_j) / \beta \rfloor$
for a lifted index `u : LiftedBox β d`. -/
private def carrySeq (β : ℕ) {d : ℕ} (u : LiftedBox β d) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < d then ((u ⟨j, h⟩).val + carrySeq β u j) / β else 0

private theorem carrySeq_le_one {β d : ℕ} (hβ : 2 ≤ β) (u : LiftedBox β d) (j : ℕ) :
    carrySeq β u j ≤ 1 := by
  induction j with
  | zero => simp [carrySeq]
  | succ j ih =>
    unfold carrySeq
    split_ifs with hj
    · have hu : (u ⟨j, hj⟩).val < 2 * β - 1 := (u ⟨j, hj⟩).isLt
      have hlt : (u ⟨j, hj⟩).val + carrySeq β u j < 2 * β := by omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    · omega

private theorem digitVal_eq_rem_add_carry {β d : ℕ} (u : LiftedBox β d) :
    digitVal β (liftedBoxVal u) =
      (∑ j : Fin d, ((u j).val + carrySeq β u j) % β * β ^ j.val) +
        carrySeq β u d * β ^ d := by
  have hstep : ∀ m ≤ d,
      (∑ j ∈ Finset.range m,
        (if h : j < d then (u ⟨j, h⟩).val else 0) * β ^ j) =
      (∑ j ∈ Finset.range m,
        (if h : j < d then ((u ⟨j, h⟩).val + carrySeq β u j) % β else 0) * β ^ j) +
        carrySeq β u m * β ^ m := by
    intro m
    induction m with
    | zero => intro _; simp [carrySeq]
    | succ m ih =>
      intro hm
      have hmd : m < d := hm
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      simp only [hmd, ↓reduceDIte]
      have hdiv : ((u ⟨m, hmd⟩).val + carrySeq β u m) =
          β * carrySeq β u (m + 1) + ((u ⟨m, hmd⟩).val + carrySeq β u m) % β := by
        have hc : carrySeq β u (m + 1) = ((u ⟨m, hmd⟩).val + carrySeq β u m) / β := by
          simp [carrySeq, hmd]
        rw [hc]
        exact (Nat.div_add_mod _ _).symm
      have hmul : ((u ⟨m, hmd⟩).val + carrySeq β u m) * β ^ m =
          carrySeq β u (m + 1) * β ^ (m + 1) +
            ((u ⟨m, hmd⟩).val + carrySeq β u m) % β * β ^ m := by
        calc ((u ⟨m, hmd⟩).val + carrySeq β u m) * β ^ m
            = (β * carrySeq β u (m + 1) + ((u ⟨m, hmd⟩).val + carrySeq β u m) % β) * β ^ m :=
              congrArg (· * β ^ m) hdiv
          _ = carrySeq β u (m + 1) * β ^ (m + 1) +
                ((u ⟨m, hmd⟩).val + carrySeq β u m) % β * β ^ m := by
              rw [pow_succ']; ring
      linarith
  have hfull := hstep d (le_refl d)
  have hL : digitVal β (liftedBoxVal u) =
      ∑ j ∈ Finset.range d, (if h : j < d then (u ⟨j, h⟩).val else 0) * β ^ j := by
    unfold digitVal liftedBoxVal
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (if h : j < d then (u ⟨j, h⟩).val else 0) * β ^ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  have hR : (∑ j : Fin d, ((u j).val + carrySeq β u j) % β * β ^ j.val) =
      ∑ j ∈ Finset.range d,
        (if h : j < d then ((u ⟨j, h⟩).val + carrySeq β u j) % β else 0) * β ^ j := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j ↦ (if h : j < d then ((u ⟨j, h⟩).val + carrySeq β u j) % β else 0) * β ^ j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  rw [hL, hR]
  exact hfull

/-- Fiber bound (`main.tex:229-255`): for any fixed scalar value `z`, at most `2 ^ (d - 1) ≤ 2 ^ d`
lifted indices `u ∈ LiftedBox β d` satisfy `digitVal β (liftedBoxVal u) = z`. -/
theorem card_digitVal_fiber_le {β d : ℕ} (hβ : 2 ≤ β) (z : ℕ) :
    (Finset.univ.filter fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z).card ≤
      2 ^ (d - 1) := by
  let S := Finset.univ.filter fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z
  let carryMap : LiftedBox β d → (Fin (d - 1) → Bool) :=
    fun u j ↦ decide (carrySeq β u (j.val + 1) = 1)
  have hinj : Set.InjOn carryMap S := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hz₁ : digitVal β (liftedBoxVal u₁) = z := (Finset.mem_filter.mp hu₁).2
    have hz₂ : digitVal β (liftedBoxVal u₂) = z := (Finset.mem_filter.mp hu₂).2
    have hβ_pos : 0 < β := by omega
    have hdec₁ := digitVal_eq_rem_add_carry u₁
    have hdec₂ := digitVal_eq_rem_add_carry u₂
    rw [hz₁] at hdec₁
    rw [hz₂] at hdec₂
    let r₁ : Fin d → ℕ := fun j ↦ ((u₁ j).val + carrySeq β u₁ j) % β
    let r₂ : Fin d → ℕ := fun j ↦ ((u₂ j).val + carrySeq β u₂ j) % β
    have hdec₁' : z = digitVal β r₁ + carrySeq β u₁ d * β ^ d := hdec₁
    have hdec₂' : z = digitVal β r₂ + carrySeq β u₂ d * β ^ d := hdec₂
    have hr₁_lt : digitVal β r₁ < β ^ d := digitVal_lt_pow fun j ↦ Nat.mod_lt _ hβ_pos
    have hr₂_lt : digitVal β r₂ < β ^ d := digitVal_lt_pow fun j ↦ Nat.mod_lt _ hβ_pos
    have hpow_pos : 0 < β ^ d := pow_pos hβ_pos d
    have hrem_val_eq : digitVal β r₁ = digitVal β r₂ := by
      have h1 : z % β ^ d = digitVal β r₁ := by
        rw [hdec₁', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁_lt]
      have h2 : z % β ^ d = digitVal β r₂ := by
        rw [hdec₂', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂_lt]
      exact h1.symm.trans h2
    have htop_eq : carrySeq β u₁ d = carrySeq β u₂ d := by
      have h1 : z / β ^ d = carrySeq β u₁ d := by
        rw [hdec₁', Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hr₁_lt, zero_add]
      have h2 : z / β ^ d = carrySeq β u₂ d := by
        rw [hdec₂', Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hr₂_lt, zero_add]
      exact h1.symm.trans h2
    have hr_eq : r₁ = r₂ := by
      have h1 := toDigits_digitVal (u := r₁) (fun j ↦ Nat.mod_lt _ hβ_pos)
      have h2 := toDigits_digitVal (u := r₂) (fun j ↦ Nat.mod_lt _ hβ_pos)
      rw [← h1, ← h2, hrem_val_eq]
    have hcarry_eq : ∀ j ≤ d, carrySeq β u₁ j = carrySeq β u₂ j := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; rfl
      · by_cases hjd : j = d
        · subst hjd; exact htop_eq
        · have hidx : j - 1 < d - 1 := by omega
          have hbit := congrFun hEq ⟨j - 1, hidx⟩
          have hsub : (j - 1) + 1 = j := by omega
          simp only [carryMap, hsub, decide_eq_decide] at hbit
          have hc₁ := carrySeq_le_one hβ u₁ j
          have hc₂ := carrySeq_le_one hβ u₂ j
          omega
    ext j
    have hdiv₁ : (u₁ j).val + carrySeq β u₁ j.val =
        r₁ j + β * carrySeq β u₁ (j.val + 1) := by
      have hc : carrySeq β u₁ (j.val + 1) = ((u₁ j).val + carrySeq β u₁ j.val) / β := by
        simp [carrySeq, j.isLt]
      rw [hc]
      have := Nat.div_add_mod ((u₁ j).val + carrySeq β u₁ j.val) β
      dsimp [r₁]; omega
    have hdiv₂ : (u₂ j).val + carrySeq β u₂ j.val =
        r₂ j + β * carrySeq β u₂ (j.val + 1) := by
      have hc : carrySeq β u₂ (j.val + 1) = ((u₂ j).val + carrySeq β u₂ j.val) / β := by
        simp [carrySeq, j.isLt]
      rw [hc]
      have := Nat.div_add_mod ((u₂ j).val + carrySeq β u₂ j.val) β
      dsimp [r₂]; omega
    have hcj := hcarry_eq j.val (le_of_lt j.isLt)
    have hcj1 := hcarry_eq (j.val + 1) j.isLt
    have hrj := congrFun hr_eq j
    rw [hcj, hcj1, hrj] at hdiv₁
    omega
  calc S.card = (S.image carryMap).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin (d - 1) → Bool) := Finset.card_le_univ _
    _ = 2 ^ (d - 1) := by simp

/-- Second identity of Lemma `lem:carry_free_support`:
$|\mathrm{supp}(D)| \le 2^d |\mathrm{supp}(C)|$. -/
theorem card_liftedSupp_liftedConv_le {β d n : ℕ} (hβ : 2 ≤ β) (hn : n ≤ β ^ d)
    (A B : Fin n → ℕ) :
    (liftedSupp (liftedConv β d A B)).card ≤ 2 ^ d * (supp (conv A B)).card := by
  have hβ_pos : 0 < β := by omega
  have hsub : liftedSupp (liftedConv β d A B) ⊆
      (supp (conv A B)).biUnion fun z ↦
        Finset.univ.filter fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z.val := by
    intro u hu
    rw [mem_liftedSupp_iff] at hu
    have hpos : 0 < liftedConv β d A B u := Nat.pos_of_ne_zero hu
    rw [liftedConv_eq_sum_fin hβ_pos hn] at hpos
    obtain ⟨x, -, hpos'⟩ := Finset.sum_pos_iff.mp hpos
    obtain ⟨y, -, hxy_pos⟩ := Finset.sum_pos_iff.mp hpos'
    split_ifs at hxy_pos with hadd
    · have hlt : x.val + y.val < 2 * n - 1 := by omega
      let z : Fin (2 * n - 1) := ⟨x.val + y.val, hlt⟩
      have hz_mem : z ∈ supp (conv A B) := by
        rw [mem_supp_conv_iff]
        exact ⟨x, mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_right hxy_pos),
          y, mem_supp_iff_pos.mpr (Nat.pos_of_mul_pos_left hxy_pos), rfl⟩
      have huval : digitVal β (liftedBoxVal u) = z.val := by
        rw [← hadd, digitVal_addDigitBox, digitBoxVal_toDigitBox, digitBoxVal_toDigitBox,
          digitVal_toDigits (lt_of_lt_of_le x.isLt hn),
          digitVal_toDigits (lt_of_lt_of_le y.isLt hn)]
      exact Finset.mem_biUnion.mpr ⟨z, hz_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huval⟩⟩
    · omega
  calc (liftedSupp (liftedConv β d A B)).card
      ≤ ((supp (conv A B)).biUnion fun z ↦
          Finset.univ.filter fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z.val).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ z ∈ supp (conv A B),
          (Finset.univ.filter fun u : LiftedBox β d ↦ digitVal β (liftedBoxVal u) = z.val).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ supp (conv A B), 2 ^ d := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        exact (card_digitVal_fiber_le hβ z.val).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1))
    _ = 2 ^ d * (supp (conv A B)).card := by simp [mul_comm]

/-- **Lemma `lem:carry_free_support` (Carry-free lifting, Vaughn `main.tex:213-223`)**:
For any `T` with `β = liftBeta T` and `d = liftDim n T`:
1. `C_z = ∑_{val(u) = z} D_u` for every `z`;
2. `|supp(D)| ≤ 2^d * t`;
3. If `n ≤ T^c`, then `d ≤ max 1 (8 * c)` and `|supp(D)| ≤ 2 ^ (max 1 (8 * c)) * t`. -/
theorem carry_free_lifting {n T c : ℕ} (A B : Fin n → ℕ) :
    (∀ z : Fin (2 * n - 1),
      conv A B z =
        ∑ u ∈ Finset.univ.filter (fun u : LiftedBox (liftBeta T) (liftDim n T) ↦
          digitVal (liftBeta T) (liftedBoxVal u) = z.val),
          liftedConv (liftBeta T) (liftDim n T) A B u) ∧
    (liftedSupp (liftedConv (liftBeta T) (liftDim n T) A B)).card ≤
      2 ^ liftDim n T * (supp (conv A B)).card ∧
    (n ≤ T ^ c →
      liftDim n T ≤ max 1 (8 * c) ∧
      (liftedSupp (liftedConv (liftBeta T) (liftDim n T) A B)).card ≤
        2 ^ max 1 (8 * c) * (supp (conv A B)).card) := by
  have hβ : 2 ≤ liftBeta T := two_le_liftBeta T
  have hβ_pos : 0 < liftBeta T := by omega
  have hn : n ≤ liftBeta T ^ liftDim n T := le_liftBeta_pow_liftDim n T
  refine ⟨fun z ↦ conv_eq_sum_liftedConv hβ_pos hn A B z,
    card_liftedSupp_liftedConv_le hβ hn A B, fun hnc ↦ ?_⟩
  have hd : liftDim n T ≤ max 1 (8 * c) := liftDim_le_of_le_pow hnc
  refine ⟨hd, (card_liftedSupp_liftedConv_le hβ hn A B).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hd)

end Papers.arxiv_2608_16123
