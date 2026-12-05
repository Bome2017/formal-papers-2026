module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2608_17517.Array

/-!
# Cell Migration, Exact Trace Recurrence, Locating Algorithm, and Bijection

Formalization of §1.3–§1.4 and §2 of Shisheng Li, *Asymptotics of the Tchoukaillon array and a
conjecture of Beluhov* (`tchoukaillon.tex`, lines 158–164,
235–245, and 330–487):

1. **Cell migration and finite-order bijections (§1.3 & §2)**: explicit cell-migration bijection
   `tchoukaillonStepEquiv` and order-`k` bijection `tchoukaillonOrderEquiv`, plus injectivity
   `tchoukaillon_injective` of the limiting array.
2. **Exact trace recurrence (§2)**: trace coordinates `tchoukaillonTraceX` and
   `tchoukaillonTraceY` with coupled floor recurrence, stationary extension, gap bounds, and
   concrete evaluation of the `(5, 9)` trace (`M = 100`).
3. **Locating algorithm and global bijection (§1.3–§1.4 & §2)**: the computable locating
   algorithm `tchoukaillonLocate` and iteration counter `tchoukaillonLocateSteps`, the global
   bijection `tchoukaillonEquiv : ℕ × ℕ ≃ ℕ+`, and sublevel cardinality formulas
   `ncard_tchoukaillon_le` and `ncard_tchoukaillon_le_nat`.

## Main declarations

- `tchoukaillonStepEquiv`, `tchoukaillonOrderEquiv`, `bijOn_tchoukaillonOrder`,
  `tchoukaillon_injective`: explicit cell-migration equivalences, order-`k` positive-integer
  bijections, and injectivity of `tchoukaillon`.
- `tchoukaillonTraceX`, `tchoukaillonTraceY`, `tchoukaillonTraceX_succ`,
  `tchoukaillonTraceY_succ`, `tchoukaillonOrder_tchoukaillonTrace`, `lt_tchoukaillonTraceY`,
  `tchoukaillonTraceX_stationary`, `tchoukaillonTraceY_stationary`, `tchoukaillonTrace_lt`,
  `tchoukaillonTrace_gap`: exact trace recurrence, stationary extension, and gap bounds.
- `tchoukaillonLocate`, `tchoukaillonLocateSteps`, `tchoukaillon_tchoukaillonLocate`,
  `tchoukaillonLocate_tchoukaillon`, `tchoukaillonLocateSteps_eq`,
  `tchoukaillonLocateSteps_tchoukaillon`, `tchoukaillonLocateSteps_one`: computable
  integer-locating while-loop and exact step count.
- `tchoukaillonEquiv`, `finite_tchoukaillon_le`, `ncard_tchoukaillon_le`,
  `ncard_tchoukaillon_le_nat`: global bijection `ℕ × ℕ ≃ ℕ+` and level-set counts.

## Source correspondence

- §1.3 (, lines 158–161): `tchoukaillonEquiv`, `finite_tchoukaillon_le`,
  `ncard_tchoukaillon_le`, `ncard_tchoukaillon_le_nat`.
- §1.4 & §2 (, , `\eqref{eq:XY}`, `\eqref{eq:XYbc}`,
  `\eqref{eq:gap}`, , `\eqref{eq:trace}`, `\eqref{eq:forward}`,
  , lines 235–245 and 330–487): `tchoukaillonStepEquiv`,
  `tchoukaillonOrderEquiv`, `bijOn_tchoukaillonOrder`, `tchoukaillonTraceX`,
  `tchoukaillonTraceY`, `tchoukaillon_five_nine`, `tchoukaillonTrace_five_nine`,
  `tchoukaillonLocate`, `tchoukaillonLocateSteps`, `tchoukaillonLocate_hundred`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

/-! ### §2 Cell migration, exact trace recurrence, locating algorithm, and bijection -/

private lemma mul_add_div_eq_of_lt {q m r : ℕ} (hr : r < m) : (q * m + r) / m = q := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma mul_add_mod_eq_of_lt {q m r : ℕ} (hr : r < m) : (q * m + r) % m = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private def stepBackPair (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 + p.1 % n < n then
    (p.1 / n * (n + 1) + p.1 % n, p.2)
  else
    (p.1 / n * (n + 1) + p.1 % n + 1, p.2 - 1)

private def stepFwdPair (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % (n + 1) + p.2 < n then
    (p.1 / (n + 1) * n + p.1 % (n + 1), p.2)
  else
    (p.1 / (n + 1) * n + p.1 % (n + 1) - 1, p.2 + 1)

private lemma stepBackPair_lt {n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ} (hp : p.2 < n + 1) :
    (stepBackPair n p).2 < n := by
  rcases p with ⟨i, d⟩
  dsimp only [stepBackPair] at hp ⊢
  have := Nat.mod_lt i (by omega : 0 < n)
  split_ifs <;> omega

private lemma stepFwdPair_lt {n : ℕ} {p : ℕ × ℕ} (hp : p.2 < n) :
    (stepFwdPair n p).2 < n + 1 := by
  rcases p with ⟨x, j⟩
  dsimp only [stepFwdPair] at hp ⊢
  split_ifs <;> omega

private lemma stepFwdPair_stepBackPair {n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ} (hp : p.2 < n + 1) :
    stepFwdPair n (stepBackPair n p) = p := by
  rcases p with ⟨i, d⟩
  dsimp only at hp
  set q := i / n
  set r := i % n
  have hr : r < n := Nat.mod_lt i (by omega)
  have hi : q * n + r = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i n
  change stepFwdPair n
      (if d + r < n then (q * (n + 1) + r, d) else (q * (n + 1) + r + 1, d - 1)) =
    (i, d)
  split_ifs with h1
  · dsimp only [stepFwdPair]
    have hr1 : r < n + 1 := by omega
    rw [mul_add_div_eq_of_lt hr1, mul_add_mod_eq_of_lt hr1,
      ite_eq_left_iff.mpr fun _ ↦ by omega]
    exact Prod.ext hi rfl
  · dsimp only [stepFwdPair]
    have hr1 : r + 1 < n + 1 := by omega
    have hidx : q * (n + 1) + r + 1 = q * (n + 1) + (r + 1) := by omega
    rw [hidx, mul_add_div_eq_of_lt hr1, mul_add_mod_eq_of_lt hr1,
      ite_eq_right_iff.mpr fun _ ↦ by omega]
    ext <;> dsimp only <;> omega

private lemma stepBackPair_stepFwdPair {n : ℕ} (hn : 1 ≤ n) {p : ℕ × ℕ} (hp : p.2 < n) :
    stepBackPair n (stepFwdPair n p) = p := by
  rcases p with ⟨x, j⟩
  dsimp only at hp
  set q := x / (n + 1)
  set s := x % (n + 1)
  have hs : s < n + 1 := Nat.mod_lt x (by omega)
  have hx : q * (n + 1) + s = x := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod x (n + 1)
  change stepBackPair n
      (if s + j < n then (q * n + s, j) else (q * n + s - 1, j + 1)) =
    (x, j)
  split_ifs with h1
  · dsimp only [stepBackPair]
    have hsn : s < n := by omega
    rw [mul_add_div_eq_of_lt hsn, mul_add_mod_eq_of_lt hsn,
      ite_eq_left_iff.mpr fun _ ↦ by omega]
    exact Prod.ext hx rfl
  · dsimp only [stepBackPair]
    have hsn : s - 1 < n := by omega
    have hidx : q * n + s - 1 = q * n + (s - 1) := by omega
    rw [hidx, mul_add_div_eq_of_lt hsn, mul_add_mod_eq_of_lt hsn,
      ite_eq_right_iff.mpr fun _ ↦ by omega]
    ext <;> dsimp only <;> omega

/-- Explicit cell-migration bijection between valid cells `{p : ℕ × ℕ // p.2 < n + 1}` of the
order-`(n + 1)` Tchoukaillon array and valid cells `{p : ℕ × ℕ // p.2 < n}` of the order-`n`
Tchoukaillon array (`1 ≤ n`). Its inverse implements the forward cell-migration map from order `n`
to order `n + 1`. -/
def tchoukaillonStepEquiv {n : ℕ} (hn : 1 ≤ n) :
    {p : ℕ × ℕ // p.2 < n + 1} ≃ {p : ℕ × ℕ // p.2 < n} where
  toFun p := ⟨stepBackPair n p.1, stepBackPair_lt hn p.2⟩
  invFun p := ⟨stepFwdPair n p.1, stepFwdPair_lt p.2⟩
  left_inv p := Subtype.ext (stepFwdPair_stepBackPair hn p.2)
  right_inv p := Subtype.ext (stepBackPair_stepFwdPair hn p.2)

@[simp]
theorem tchoukaillonStepEquiv_coe_apply {n : ℕ} (hn : 1 ≤ n)
    (p : {p : ℕ × ℕ // p.2 < n + 1}) :
    ((tchoukaillonStepEquiv hn p : {p : ℕ × ℕ // p.2 < n}) : ℕ × ℕ) =
      if p.1.2 + p.1.1 % n < n then
        (p.1.1 / n * (n + 1) + p.1.1 % n, p.1.2)
      else
        (p.1.1 / n * (n + 1) + p.1.1 % n + 1, p.1.2 - 1) := by
  rfl

@[simp]
theorem tchoukaillonStepEquiv_symm_coe_apply {n : ℕ} (hn : 1 ≤ n)
    (p : {p : ℕ × ℕ // p.2 < n}) :
    (((tchoukaillonStepEquiv hn).symm p : {p : ℕ × ℕ // p.2 < n + 1}) : ℕ × ℕ) =
      if p.1.1 % (n + 1) + p.1.2 < n then
        (p.1.1 / (n + 1) * n + p.1.1 % (n + 1), p.1.2)
      else
        (p.1.1 / (n + 1) * n + p.1.1 % (n + 1) - 1, p.1.2 + 1) := by
  rfl

/-- `tchoukaillonStepEquiv` preserves the array entry value from order `n + 1` to order `n`. -/
theorem tchoukaillonOrder_tchoukaillonStepEquiv {n : ℕ} (hn : 1 ≤ n)
    (p : {p : ℕ × ℕ // p.2 < n + 1}) :
    tchoukaillonOrder n (tchoukaillonStepEquiv hn p).1.1 (tchoukaillonStepEquiv hn p).1.2 =
      tchoukaillonOrder (n + 1) p.1.1 p.1.2 := by
  rw [tchoukaillonOrder_succ hn, tchoukaillonStepEquiv_coe_apply]
  split_ifs <;> rfl

/-- The forward cell-migration map `(tchoukaillonStepEquiv hn).symm` preserves the array entry
value from order `n` to order `n + 1`. -/
theorem tchoukaillonOrder_tchoukaillonStepEquiv_symm {n : ℕ} (hn : 1 ≤ n)
    (p : {p : ℕ × ℕ // p.2 < n}) :
    tchoukaillonOrder (n + 1) ((tchoukaillonStepEquiv hn).symm p).1.1
        ((tchoukaillonStepEquiv hn).symm p).1.2 =
      tchoukaillonOrder n p.1.1 p.1.2 := by
  rw [← tchoukaillonOrder_tchoukaillonStepEquiv hn, Equiv.apply_symm_apply]

private def orderEquivSucc : ∀ m : ℕ, {p : ℕ × ℕ // p.2 < m + 1} ≃ ℕ+
  | 0 =>
    { toFun := fun p ↦ ⟨p.1.1 + 1, Nat.succ_pos _⟩
      invFun := fun M ↦ ⟨(M.1 - 1, 0), Nat.zero_lt_one⟩
      left_inv := fun ⟨⟨q, j⟩, hj⟩ ↦ by
        obtain rfl : j = 0 := by omega
        rfl
      right_inv := fun M ↦ Subtype.ext (by have := M.2; dsimp; omega) }
  | m + 1 => (tchoukaillonStepEquiv (Nat.succ_pos m)).trans (orderEquivSucc m)

private lemma orderEquivSucc_val : ∀ (m : ℕ) (p : {p : ℕ × ℕ // p.2 < m + 1}),
    ((orderEquivSucc m p : ℕ+) : ℕ) = tchoukaillonOrder (m + 1) p.1.1 p.1.2
  | 0, _ => rfl
  | m + 1, p => by
    change ((orderEquivSucc m (tchoukaillonStepEquiv (Nat.succ_pos m) p) : ℕ+) : ℕ) = _
    rw [orderEquivSucc_val m, tchoukaillonOrder_tchoukaillonStepEquiv]

/-- Equivalence between the valid cells `{p : ℕ × ℕ // p.2 < k}` of the order-`k` Tchoukaillon
array (`1 ≤ k`) and `ℕ+`, given in the forward direction by `tchoukaillonOrder k`. -/
def tchoukaillonOrderEquiv {k : ℕ} (hk : 1 ≤ k) : {p : ℕ × ℕ // p.2 < k} ≃ ℕ+ :=
  (Equiv.subtypeEquivRight fun p ↦ by rw [Nat.sub_add_cancel hk]).trans (orderEquivSucc (k - 1))

@[simp]
theorem tchoukaillonOrderEquiv_apply {k : ℕ} (hk : 1 ≤ k) (p : {p : ℕ × ℕ // p.2 < k}) :
    tchoukaillonOrderEquiv hk p = ⟨tchoukaillonOrder k p.1.1 p.1.2, tchoukaillonOrder_pos hk⟩ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  apply Subtype.ext
  exact orderEquivSucc_val k' _

@[simp]
theorem tchoukaillonOrder_tchoukaillonOrderEquiv_symm {k : ℕ} (hk : 1 ≤ k) (M : ℕ+) :
    tchoukaillonOrder k ((tchoukaillonOrderEquiv hk).symm M).1.1
        ((tchoukaillonOrderEquiv hk).symm M).1.2 = (M : ℕ) := by
  have h := Equiv.apply_symm_apply (tchoukaillonOrderEquiv hk) M
  rw [tchoukaillonOrderEquiv_apply] at h
  exact congrArg Subtype.val h

/-- For every order `k ≥ 1`, evaluating `tchoukaillonOrder k` on valid cells
`{p : ℕ × ℕ // p.2 < k}` defines a bijection onto `{M : ℕ | 1 ≤ M}`. -/
theorem bijOn_tchoukaillonOrder {k : ℕ} (hk : 1 ≤ k) :
    Set.BijOn (fun p : {p : ℕ × ℕ // p.2 < k} ↦ tchoukaillonOrder k p.1.1 p.1.2)
      Set.univ {M : ℕ | 1 ≤ M} := by
  refine ⟨fun p _ ↦ tchoukaillonOrder_pos hk, ?_, ?_⟩
  · intro p₁ _ p₂ _ heq
    apply (tchoukaillonOrderEquiv hk).injective
    apply Subtype.ext
    simpa using heq
  · intro M hM
    refine ⟨(tchoukaillonOrderEquiv hk).symm ⟨M, hM⟩, Set.mem_univ _, ?_⟩
    exact tchoukaillonOrder_tchoukaillonOrderEquiv_symm hk ⟨M, hM⟩

private lemma tchoukaillonOrder_injective {k i₁ j₁ i₂ j₂ : ℕ} (hj₁ : j₁ < k) (hj₂ : j₂ < k)
    (heq : tchoukaillonOrder k i₁ j₁ = tchoukaillonOrder k i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hk : 1 ≤ k := by omega
  have hsub : (⟨(i₁, j₁), hj₁⟩ : {p : ℕ × ℕ // p.2 < k}) = ⟨(i₂, j₂), hj₂⟩ := by
    apply (tchoukaillonOrderEquiv hk).injective
    apply Subtype.ext
    simpa using heq
  exact Prod.mk.inj (Subtype.mk.inj hsub)

/-- Injectivity of the limiting Tchoukaillon array: if `tchoukaillon i₁ j₁ = tchoukaillon i₂ j₂`,
then `(i₁, j₁) = (i₂, j₂)`. -/
theorem tchoukaillon_injective {i₁ j₁ i₂ j₂ : ℕ}
    (heq : tchoukaillon i₁ j₁ = tchoukaillon i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  let k := max (i₁ + j₁ + 1) (i₂ + j₂ + 1)
  have h1 : tchoukaillonOrder k i₁ j₁ = tchoukaillon i₁ j₁ :=
    tchoukaillonOrder_eq_tchoukaillon (le_max_left _ _)
  have h2 : tchoukaillonOrder k i₂ j₂ = tchoukaillon i₂ j₂ :=
    tchoukaillonOrder_eq_tchoukaillon (le_max_right _ _)
  exact tchoukaillonOrder_injective
    (lt_of_lt_of_le (by omega : j₁ < i₁ + j₁ + 1) (le_max_left _ _))
    (lt_of_lt_of_le (by omega : j₂ < i₂ + j₂ + 1) (le_max_right _ _))
    (by rw [h1, h2, heq])

private def tracePair (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (M - 1, M)
  | k + 2 =>
    let p := tracePair M (k + 1)
    (p.1 - p.2 / (k + 2), p.2 - p.1 / (k + 2))

private lemma stepFwdPair_coords {n x j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    (stepFwdPair n (x, j)).1 = x - (x + j + 1) / (n + 1) ∧
      (stepFwdPair n (x, j)).1 + (stepFwdPair n (x, j)).2 + 1 = (x + j + 1) - x / (n + 1) := by
  set q := x / (n + 1)
  set s := x % (n + 1)
  have hs : s < n + 1 := Nat.mod_lt x (by omega)
  have hqn : q * (n + 1) = q * n + q := Nat.mul_succ q n
  have hx : q * n + q + s = x := by
    rw [← hqn, Nat.mul_comm]
    exact Nat.div_add_mod x (n + 1)
  change (if s + j < n then (q * n + s, j) else (q * n + s - 1, j + 1)).1 =
      x - (x + j + 1) / (n + 1) ∧
    (if s + j < n then (q * n + s, j) else (q * n + s - 1, j + 1)).1 +
      (if s + j < n then (q * n + s, j) else (q * n + s - 1, j + 1)).2 + 1 = x + j + 1 - q
  split_ifs with h
  · have hlt : s + j + 1 < n + 1 := by omega
    have hy : q * (n + 1) + (s + j + 1) = x + j + 1 := by omega
    have hdiv : (x + j + 1) / (n + 1) = q := by
      rw [← hy, mul_add_div_eq_of_lt hlt]
    dsimp only
    rw [hdiv]
    omega
  · have hlt : s + j + 1 - (n + 1) < n + 1 := by omega
    have hy : (q + 1) * (n + 1) + (s + j + 1 - (n + 1)) = x + j + 1 := by
      rw [Nat.succ_mul, hqn]
      omega
    have hdiv : (x + j + 1) / (n + 1) = q + 1 := by
      rw [← hy, mul_add_div_eq_of_lt hlt]
    dsimp only
    rw [hdiv]
    omega

private lemma tracePair_invariant {M : ℕ} (hM : 1 ≤ M) :
    ∀ {k : ℕ}, 1 ≤ k →
      (tracePair M k).1 < (tracePair M k).2 ∧
      (tracePair M k).2 - (tracePair M k).1 ≤ k ∧
      tchoukaillonOrder k (tracePair M k).1 ((tracePair M k).2 - (tracePair M k).1 - 1) = M := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    dsimp [tracePair]
    exact ⟨by omega, by omega, by omega⟩
  | succ m ih =>
    have hn : 1 ≤ m + 1 := by omega
    obtain ⟨hlt, hle, hval⟩ := ih hn
    set x := (tracePair M (m + 1)).1
    set y := (tracePair M (m + 1)).2
    set d := y - x - 1
    have hd : d < m + 1 := by omega
    have hy : y = x + d + 1 := by omega
    obtain ⟨hx', hy'⟩ := stepFwdPair_coords (x := x) hn hd
    set x' := (stepFwdPair (m + 1) (x, d)).1
    set d' := (stepFwdPair (m + 1) (x, d)).2
    have hd' : d' < m + 2 := stepFwdPair_lt hd
    have hstep : tracePair M (m + 2) = (x', x' + d' + 1) := by
      change (x - y / (m + 2), y - x / (m + 2)) = (x', x' + d' + 1)
      rw [hy, ← hx', ← hy']
    rw [hstep]
    have hsub : x' + d' + 1 - x' - 1 = d' := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hsub]
    exact (tchoukaillonOrder_tchoukaillonStepEquiv_symm hn ⟨(x, d), hd⟩).trans hval

/-- Row trace coordinate `X_k` of the cell occupied by `tchoukaillon i j` at order `k`:
`0` at `k = 0`, `tchoukaillon i j - 1` at `k = 1`, and updated for `k ≥ 2` by
`X_k = X_{k - 1} - Y_{k - 1} / k`. -/
def tchoukaillonTraceX (i j k : ℕ) : ℕ :=
  (tracePair (tchoukaillon i j) k).1

/-- Shifted anti-diagonal trace coordinate `Y_k = I_k + J_k + 1` of the cell occupied by
`tchoukaillon i j` at order `k`: `0` at `k = 0`, `tchoukaillon i j` at `k = 1`, and updated
for `k ≥ 2` by `Y_k = Y_{k - 1} - X_{k - 1} / k`. -/
def tchoukaillonTraceY (i j k : ℕ) : ℕ :=
  (tracePair (tchoukaillon i j) k).2

@[simp] theorem tchoukaillonTraceX_zero (i j : ℕ) : tchoukaillonTraceX i j 0 = 0 := by rfl
@[simp] theorem tchoukaillonTraceY_zero (i j : ℕ) : tchoukaillonTraceY i j 0 = 0 := by rfl

@[simp] theorem tchoukaillonTraceX_one (i j : ℕ) :
    tchoukaillonTraceX i j 1 = tchoukaillon i j - 1 := by rfl

@[simp] theorem tchoukaillonTraceY_one (i j : ℕ) :
    tchoukaillonTraceY i j 1 = tchoukaillon i j := by rfl

/-- Exact floor recurrence for `tchoukaillonTraceX`: for every `k ≥ 2`,
`X_k = X_{k - 1} - Y_{k - 1} / k`. -/
theorem tchoukaillonTraceX_succ {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceX i j k =
      tchoukaillonTraceX i j (k - 1) - tchoukaillonTraceY i j (k - 1) / k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Exact floor recurrence for `tchoukaillonTraceY`: for every `k ≥ 2`,
`Y_k = Y_{k - 1} - X_{k - 1} / k`. -/
theorem tchoukaillonTraceY_succ {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceY i j k =
      tchoukaillonTraceY i j (k - 1) - tchoukaillonTraceX i j (k - 1) / k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Strict separation `X_k < Y_k` of the trace coordinates at every order `k ≥ 1`. -/
theorem tchoukaillonTrace_lt {i j k : ℕ} (hk : 1 ≤ k) :
    tchoukaillonTraceX i j k < tchoukaillonTraceY i j k :=
  (tracePair_invariant (tchoukaillon_pos i j) hk).1

/-- Two-sided gap bound `1 ≤ Y_k - X_k ≤ k` for the trace coordinates at every order `k ≥ 1`. -/
theorem tchoukaillonTrace_gap {i j k : ℕ} (hk : 1 ≤ k) :
    1 ≤ tchoukaillonTraceY i j k - tchoukaillonTraceX i j k ∧
      tchoukaillonTraceY i j k - tchoukaillonTraceX i j k ≤ k := by
  have hlt : tchoukaillonTraceX i j k < tchoukaillonTraceY i j k := tchoukaillonTrace_lt hk
  exact ⟨by omega, (tracePair_invariant (tchoukaillon_pos i j) hk).2.1⟩

/-- No-underflow bound for the `X`-drop: for every `k ≥ 2`, the floor drop `Y_{k - 1} / k` does
not exceed `X_{k - 1}`. -/
theorem div_tchoukaillonTraceY_le {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceY i j (k - 1) / k ≤ tchoukaillonTraceX i j (k - 1) := by
  have hgap := (tchoukaillonTrace_gap (i := i) (j := j) (k := k - 1) (by omega)).2
  set x := tchoukaillonTraceX i j (k - 1)
  set y := tchoukaillonTraceY i j (k - 1)
  rcases x with _ | x'
  · have hyk : y < k := by omega
    exact Nat.le_of_eq (Nat.div_eq_of_lt hyk)
  · refine Nat.div_le_of_le_mul ?_
    rcases k with _ | _ | k'
    · omega
    · omega
    · have hmul : x' * (k' + 1) + (x' + 1 + (k' + 1)) = (k' + 1 + 1) * (x' + 1) := by ring
      omega

/-- No-underflow bound for the `Y`-drop: for every `k ≥ 2`, the floor drop `X_{k - 1} / k` does
not exceed `Y_{k - 1}`. -/
theorem div_tchoukaillonTraceX_le {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceX i j (k - 1) / k ≤ tchoukaillonTraceY i j (k - 1) :=
  le_trans (Nat.div_le_self _ _) (Nat.le_of_lt (tchoukaillonTrace_lt (by omega)))

/-- For every order `k ≥ 1`, the recovered column `Y_k - X_k - 1` of the traced cell satisfies
`Y_k - X_k - 1 < k`. -/
theorem tchoukaillonTrace_col_lt {i j k : ℕ} (hk : 1 ≤ k) :
    tchoukaillonTraceY i j k - tchoukaillonTraceX i j k - 1 < k := by
  have h := tchoukaillonTrace_gap (i := i) (j := j) hk
  omega

/-- For every order `k ≥ 1`, the cell `(X_k, Y_k - X_k - 1)` of the order-`k` Tchoukaillon array
holds the traced value `tchoukaillon i j`. -/
theorem tchoukaillonOrder_tchoukaillonTrace {i j k : ℕ} (hk : 1 ≤ k) :
    tchoukaillonOrder k (tchoukaillonTraceX i j k)
        (tchoukaillonTraceY i j k - tchoukaillonTraceX i j k - 1) =
      tchoukaillon i j :=
  (tracePair_invariant (tchoukaillon_pos i j) hk).2.2

/-- Strictly before the stabilizing order `i + j + 1`, the trace coordinate `Y_k` satisfies
`k < Y_k`. -/
theorem lt_tchoukaillonTraceY {i j k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < i + j + 1) :
    k < tchoukaillonTraceY i j k := by
  by_contra hle
  have hyk : tchoukaillonTraceY i j k ≤ k := Nat.not_lt.mp hle
  have hlt : tchoukaillonTraceX i j k < tchoukaillonTraceY i j k := tchoukaillonTrace_lt hk₁
  set x := tchoukaillonTraceX i j k
  set d := tchoukaillonTraceY i j k - x - 1
  have hxd : x + d + 1 ≤ k := by omega
  have heq : tchoukaillon x d = tchoukaillon i j := by
    rw [← tchoukaillonOrder_eq_tchoukaillon hxd]
    exact tchoukaillonOrder_tchoukaillonTrace hk₁
  obtain ⟨hx, hd⟩ := tchoukaillon_injective heq
  omega

/-- Stationary extension of `tchoukaillonTraceX`: for every `k ≥ i + j + 1`, `X_k = i`. -/
theorem tchoukaillonTraceX_stationary {i j k : ℕ} (hk : i + j + 1 ≤ k) :
    tchoukaillonTraceX i j k = i := by
  have hk1 : 1 ≤ k := by omega
  have heq : tchoukaillonOrder k (tchoukaillonTraceX i j k)
      (tchoukaillonTraceY i j k - tchoukaillonTraceX i j k - 1) = tchoukaillonOrder k i j := by
    rw [tchoukaillonOrder_tchoukaillonTrace hk1, tchoukaillonOrder_eq_tchoukaillon hk]
  exact (tchoukaillonOrder_injective (tchoukaillonTrace_col_lt hk1) (by omega) heq).1

/-- Stationary extension of `tchoukaillonTraceY`: for every `k ≥ i + j + 1`,
`Y_k = i + j + 1`. -/
theorem tchoukaillonTraceY_stationary {i j k : ℕ} (hk : i + j + 1 ≤ k) :
    tchoukaillonTraceY i j k = i + j + 1 := by
  have hk1 : 1 ≤ k := by omega
  have hlt : tchoukaillonTraceX i j k < tchoukaillonTraceY i j k := tchoukaillonTrace_lt hk1
  have heq : tchoukaillonOrder k (tchoukaillonTraceX i j k)
      (tchoukaillonTraceY i j k - tchoukaillonTraceX i j k - 1) = tchoukaillonOrder k i j := by
    rw [tchoukaillonOrder_tchoukaillonTrace hk1, tchoukaillonOrder_eq_tchoukaillon hk]
  obtain ⟨hx, hj'⟩ := tchoukaillonOrder_injective (tchoukaillonTrace_col_lt hk1) (by omega) heq
  omega

@[simp]
theorem tchoukaillonTraceX_end (i j : ℕ) : tchoukaillonTraceX i j (i + j + 1) = i :=
  tchoukaillonTraceX_stationary le_rfl

@[simp]
theorem tchoukaillonTraceY_end (i j : ℕ) : tchoukaillonTraceY i j (i + j + 1) = i + j + 1 :=
  tchoukaillonTraceY_stationary le_rfl

/-! ### Locating algorithm and global bijection -/

private lemma locate_step_lt {X Y k : ℕ} (hXY : X < Y) :
    X - Y / (k + 1) < Y - X / (k + 1) := by
  have hdiv_le : X / (k + 1) ≤ Y / (k + 1) := Nat.div_le_div_right (Nat.le_of_lt hXY)
  have hdiv_self : X / (k + 1) ≤ X := Nat.div_le_self X (k + 1)
  omega

private lemma locate_step_le {X Y k : ℕ} (hXY : X < Y) (hkY : k < Y) :
    k + 1 ≤ Y - X / (k + 1) := by
  set q := X / (k + 1)
  have hq : q * (k + 1) ≤ X := Nat.div_mul_le_self X (k + 1)
  rcases q with _ | q'
  · omega
  · have hmul : k + 1 + (q' + 1) + q' * k = (q' + 1) * (k + 1) + 1 := by ring
    omega

private def locateAux : ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ) × ℕ
  | 0, X, _, k => ((X, k - X - 1), 0)
  | fuel + 1, X, Y, k =>
    if Y ≠ k then
      let res := locateAux fuel (X - Y / (k + 1)) (Y - X / (k + 1)) (k + 1)
      (res.1, res.2 + 1)
    else
      ((X, k - X - 1), 0)

private lemma locateAux_spec {M : ℕ} (hM : 1 ≤ M) :
    ∀ (fuel X Y k : ℕ), 1 ≤ k → X < Y → k ≤ Y → Y - k ≤ fuel → tracePair M k = (X, Y) →
      tchoukaillon (locateAux fuel X Y k).1.1 (locateAux fuel X Y k).1.2 = M ∧
        (locateAux fuel X Y k).1.1 + (locateAux fuel X Y k).1.2 + 1 =
          k + (locateAux fuel X Y k).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro X Y k hk hXY hkY hfuel htr
    obtain rfl : Y = k := by omega
    dsimp only [locateAux]
    have hinv := (tracePair_invariant hM hk).2.2
    rw [htr] at hinv
    dsimp only at hinv
    have hsum : X + (Y - X - 1) + 1 = Y := by omega
    refine ⟨?_, by omega⟩
    rw [tchoukaillon_def, hsum]
    exact hinv
  | succ fuel ih =>
    intro X Y k hk hXY hkY hfuel htr
    dsimp only [locateAux]
    split_ifs with h
    · have hklt : k < Y := lt_of_le_of_ne hkY h.symm
      set X' := X - Y / (k + 1)
      set Y' := Y - X / (k + 1)
      have hY'le : Y' ≤ Y := Nat.sub_le Y (X / (k + 1))
      have htr_next : tracePair M (k + 1) = (X', Y') := by
        rcases k with _ | m
        · omega
        · change (let p := tracePair M (m + 1)
            (p.1 - p.2 / (m + 2), p.2 - p.1 / (m + 2))) = _
          rw [htr]
      obtain ⟨hval, hsteps⟩ := ih X' Y' (k + 1) (by omega)
        (locate_step_lt hXY) (locate_step_le hXY hklt) (by omega) htr_next
      dsimp only
      exact ⟨hval, by omega⟩
    · obtain rfl : Y = k := by omega
      dsimp only
      have hinv := (tracePair_invariant hM hk).2.2
      rw [htr] at hinv
      dsimp only at hinv
      have hsum : X + (Y - X - 1) + 1 = Y := by omega
      refine ⟨?_, by omega⟩
      rw [tchoukaillon_def, hsum]
      exact hinv

/-- Computable algorithm locating the unique row and column `(i, j)` with `tchoukaillon i j = M`
for `1 ≤ M` (returning `(0, 0)` at `M = 0`): initialize `(X, Y, k) = (M - 1, M, 1)`, iterate
`(X, Y, k) ↦ (X - Y / (k + 1), Y - X / (k + 1), k + 1)` while `Y ≠ k`, and output
`(X, k - X - 1)`. -/
def tchoukaillonLocate (M : ℕ) : ℕ × ℕ :=
  (locateAux (M - 1) (M - 1) M 1).1

/-- Number of while-loop iterations performed by `tchoukaillonLocate M` (returning `0` when
`M ≤ 1`). -/
def tchoukaillonLocateSteps (M : ℕ) : ℕ :=
  (locateAux (M - 1) (M - 1) M 1).2

/-- For every positive integer `M ≥ 1`, `tchoukaillonLocate M` returns coordinates `(i, j)`
whose Tchoukaillon array entry equals `M`. -/
theorem tchoukaillon_tchoukaillonLocate {M : ℕ} (hM : 1 ≤ M) :
    tchoukaillon (tchoukaillonLocate M).1 (tchoukaillonLocate M).2 = M :=
  (locateAux_spec hM (M - 1) (M - 1) M 1 le_rfl (by omega) hM le_rfl rfl).1

/-- `tchoukaillonLocate` is the left inverse of `tchoukaillon`. -/
@[simp]
theorem tchoukaillonLocate_tchoukaillon (i j : ℕ) :
    tchoukaillonLocate (tchoukaillon i j) = (i, j) := by
  have h := tchoukaillon_tchoukaillonLocate (tchoukaillon_pos i j)
  obtain ⟨hi, hj⟩ := tchoukaillon_injective h
  exact Prod.ext hi hj

/-- For every positive integer `M ≥ 1`, the while-loop in `tchoukaillonLocate M` performs
exactly `i + j` iterations, where `(i, j) = tchoukaillonLocate M`. -/
theorem tchoukaillonLocateSteps_eq {M : ℕ} (hM : 1 ≤ M) :
    tchoukaillonLocateSteps M = (tchoukaillonLocate M).1 + (tchoukaillonLocate M).2 := by
  have h := (locateAux_spec hM (M - 1) (M - 1) M 1 le_rfl (by omega) hM le_rfl rfl).2
  dsimp only [tchoukaillonLocateSteps, tchoukaillonLocate]
  omega

/-- Locating `tchoukaillon i j` takes `i + j` while-loop iterations. -/
@[simp]
theorem tchoukaillonLocateSteps_tchoukaillon (i j : ℕ) :
    tchoukaillonLocateSteps (tchoukaillon i j) = i + j := by
  rw [tchoukaillonLocateSteps_eq (tchoukaillon_pos i j), tchoukaillonLocate_tchoukaillon]

@[simp] theorem tchoukaillonLocate_one : tchoukaillonLocate 1 = (0, 0) := by rfl

/-- Locating `M = 1` performs `0` while-loop iterations. -/
@[simp] theorem tchoukaillonLocateSteps_one : tchoukaillonLocateSteps 1 = 0 := by rfl

/-- Concrete evaluation at `(i, j) = (5, 9)`: `tchoukaillon 5 9 = 100`. -/
theorem tchoukaillon_five_nine : tchoukaillon 5 9 = 100 := by decide

/-- Concrete trace trajectory `(X_k, Y_k)` for `(i, j) = (5, 9)` (`M = 100`) across orders
`k = 1, ..., 15`, migrating from `(99, 100)` to `(5, 15)`. -/
theorem tchoukaillonTrace_five_nine :
    (List.range 15).map
        (fun k ↦ (tchoukaillonTraceX 5 9 (k + 1), tchoukaillonTraceY 5 9 (k + 1))) =
      [(99, 100), (49, 51), (32, 35), (24, 27), (19, 23), (16, 20), (14, 18), (12, 17),
       (11, 16), (10, 15), (9, 15), (8, 15), (7, 15), (6, 15), (5, 15)] := by decide

/-- Concrete run of `tchoukaillonLocate` and `tchoukaillonLocateSteps` at `M = 100`,
halting after `14` updates with output `(5, 9)`. -/
theorem tchoukaillonLocate_hundred :
    tchoukaillonLocate 100 = (5, 9) ∧ tchoukaillonLocateSteps 100 = 14 := by decide

/-- Explicit computable equivalence `ℕ × ℕ ≃ ℕ+` given in the forward direction by
`tchoukaillon` and in the inverse direction by `tchoukaillonLocate`. -/
def tchoukaillonEquiv : ℕ × ℕ ≃ ℕ+ where
  toFun p := ⟨tchoukaillon p.1 p.2, tchoukaillon_pos p.1 p.2⟩
  invFun M := tchoukaillonLocate M.1
  left_inv p := tchoukaillonLocate_tchoukaillon p.1 p.2
  right_inv M := Subtype.ext (tchoukaillon_tchoukaillonLocate M.2)

@[simp] theorem tchoukaillonEquiv_apply (p : ℕ × ℕ) :
    tchoukaillonEquiv p = ⟨tchoukaillon p.1 p.2, tchoukaillon_pos p.1 p.2⟩ := by rfl

/-- Coercion to `ℕ` of `tchoukaillonEquiv p`. -/
theorem coe_tchoukaillonEquiv_apply (p : ℕ × ℕ) :
    (tchoukaillonEquiv p : ℕ) = tchoukaillon p.1 p.2 := by rfl

@[simp] theorem tchoukaillonEquiv_symm_apply (M : ℕ+) :
    tchoukaillonEquiv.symm M = tchoukaillonLocate (M : ℕ) := by rfl

private def sublevelEquivFin (V : ℕ) : {p : ℕ × ℕ // tchoukaillon p.1 p.2 ≤ V} ≃ Fin V where
  toFun p := ⟨tchoukaillon p.1.1 p.1.2 - 1, by
    have := tchoukaillon_pos p.1.1 p.1.2; have := p.2; omega⟩
  invFun m := ⟨tchoukaillonLocate (m.1 + 1), by
    rw [tchoukaillon_tchoukaillonLocate (Nat.succ_pos m.1)]; omega⟩
  left_inv p := by
    ext1
    have hpos := tchoukaillon_pos p.1.1 p.1.2
    have hsub : tchoukaillon p.1.1 p.1.2 - 1 + 1 = tchoukaillon p.1.1 p.1.2 := by omega
    dsimp only
    rw [hsub, tchoukaillonLocate_tchoukaillon]
  right_inv m := by
    ext; dsimp only; rw [tchoukaillon_tchoukaillonLocate (Nat.succ_pos m.1)]; omega

/-- For every `V : ℕ`, the sublevel set `{p : ℕ × ℕ | tchoukaillon p.1 p.2 ≤ V}` is finite. -/
theorem finite_tchoukaillon_le_nat (V : ℕ) : {p : ℕ × ℕ | tchoukaillon p.1 p.2 ≤ V}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (Fin V) (sublevelEquivFin V).symm)

/-- For every real threshold `V : ℝ`, the sublevel set
`{p : ℕ × ℕ | (tchoukaillon p.1 p.2 : ℝ) ≤ V}` is finite. -/
theorem finite_tchoukaillon_le (V : ℝ) :
    {p : ℕ × ℕ | (tchoukaillon p.1 p.2 : ℝ) ≤ V}.Finite := by
  refine (finite_tchoukaillon_le_nat ⌊max V 0⌋₊).subset fun p hp ↦ ?_
  exact (Nat.le_floor_iff (le_max_right V 0)).mpr (le_trans hp (le_max_left V 0))

/-- For every `V : ℕ`, the number of cells `(i, j)` with `tchoukaillon i j ≤ V` equals `V`. -/
@[simp]
theorem ncard_tchoukaillon_le_nat (V : ℕ) :
    {p : ℕ × ℕ | tchoukaillon p.1 p.2 ≤ V}.ncard = V := by
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr (sublevelEquivFin V)).trans (Nat.card_fin V)

/-- For every nonnegative real threshold `0 ≤ V`, the number of cells `(i, j)` with
`tchoukaillon i j ≤ V` equals `⌊V⌋₊`. -/
theorem ncard_tchoukaillon_le {V : ℝ} (hV : 0 ≤ V) :
    {p : ℕ × ℕ | (tchoukaillon p.1 p.2 : ℝ) ≤ V}.ncard = ⌊V⌋₊ := by
  have hset : {p : ℕ × ℕ | (tchoukaillon p.1 p.2 : ℝ) ≤ V} =
      {p : ℕ × ℕ | tchoukaillon p.1 p.2 ≤ ⌊V⌋₊} := by
    ext p
    exact (Nat.le_floor_iff hV).symm
  rw [hset, ncard_tchoukaillon_le_nat]

end Papers.arxiv_2608_17517

end
