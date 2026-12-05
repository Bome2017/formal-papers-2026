module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Matthew Pocrnic, "Halving
   the cost of QROM", arXiv:2605.20334, https://arxiv.org/abs/2605.20334. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20334.CircuitModel
import Mathlib.Data.Nat.Log

/-!
# Binary Addressing and Unary Iteration

This module implements Babbush et al.'s unary iteration (`arXiv:1805.03662`, Figs. 7 and 10)
using Gidney's temporary logical-AND (`computeAnd` / `uncomputeAnd` from `CircuitModel.lean`),
as used in `arXiv:2605.20334` for both the `\textsc{Sel}` (address quotient `|q⟩`) and
`\textsc{Copy}` (address remainder `|r⟩`) subroutines.

## Main definitions

- `Papers.arxiv_2605_20334.natOfMSB`: big-endian integer value of a wire list.
- `Papers.arxiv_2605_20334.UnaryBodySpec`: interface for a body circuit parameterized by
  an index `j` and a single control wire `w` from a reserved wire set `R`.
- `Papers.arxiv_2605_20334.controlledUnaryIter`: controlled unary iteration over
  `{0, ..., L - 1}` using `L - 1` Toffolis and `⌈log₂ L⌉` clean ancillas.
- `Papers.arxiv_2605_20334.uncontrolledUnaryIter`: uncontrolled unary iteration over
  `{0, ..., L - 1}` (`L ≥ 2`) using `L - 2` Toffolis and `⌈log₂ L⌉ - 1` clean ancillas.
- `Papers.arxiv_2605_20334.controlledUnaryIterPos`,
  `Papers.arxiv_2605_20334.uncontrolledUnaryIterPos`: unary iteration over positive indices
  `{1, ..., 2^k - 1}` (not firing at `0`) using `2^k - 1` (controlled) and `2^k - 2`
  (uncontrolled) Toffolis and `k` / `k - 1` clean ancillas.

## Main results

- `Papers.arxiv_2605_20334.toffoliCount_controlledUnaryIter`,
  `Papers.arxiv_2605_20334.realizesOn_controlledUnaryIter`: exact Toffoli cost and
  deterministic realization of controlled unary iteration.
- `Papers.arxiv_2605_20334.toffoliCount_uncontrolledUnaryIter`,
  `Papers.arxiv_2605_20334.realizesOn_uncontrolledUnaryIter`: exact Toffoli cost and
  deterministic realization of uncontrolled unary iteration.
- `Papers.arxiv_2605_20334.toffoliCount_uncontrolledUnaryIterPos`,
  `Papers.arxiv_2605_20334.realizesOn_uncontrolledUnaryIterPos`: exact Toffoli cost and
  deterministic realization of uncontrolled positive-index unary iteration.
-/

public section

namespace Papers.arxiv_2605_20334

/-! ### Big-endian binary register encoding -/

/-- Big-endian natural number encoded by a wire list `ws` (most-significant bit first) in basis
state `x`. -/
def natOfMSB {n : ℕ} (x : Fin n → Bool) : List (Fin n) → ℕ
  | [] => 0
  | w :: ws => (if x w then 2 ^ ws.length else 0) + natOfMSB x ws

@[simp] theorem natOfMSB_nil {n : ℕ} (x : Fin n → Bool) : natOfMSB x [] = 0 := by
  simp [natOfMSB]

@[simp] theorem natOfMSB_cons {n : ℕ} (x : Fin n → Bool) (w : Fin n) (ws : List (Fin n)) :
    natOfMSB x (w :: ws) = (if x w then 2 ^ ws.length else 0) + natOfMSB x ws := by
  simp [natOfMSB]

/-- The value encoded by `ws` is strictly less than `2 ^ ws.length`. -/
theorem natOfMSB_lt {n : ℕ} (x : Fin n → Bool) (ws : List (Fin n)) :
    natOfMSB x ws < 2 ^ ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [natOfMSB_cons, List.length_cons, pow_succ']
    cases x w <;> simp <;> omega

/-- Splitting an address register into quotient wires `qs` and remainder wires `rs` realizes
`x = q * 2 ^ rs.length + r` (Equation (2) of `arXiv:2605.20334`). -/
theorem natOfMSB_append {n : ℕ} (x : Fin n → Bool) (qs rs : List (Fin n)) :
    natOfMSB x (qs ++ rs) = natOfMSB x qs * 2 ^ rs.length + natOfMSB x rs := by
  induction qs with
  | nil => simp
  | cons w ws ih =>
    simp only [List.cons_append, natOfMSB_cons, List.length_append, pow_add, ih]
    cases x w
    · simp
    · simp; ring

/-- `natOfMSB` depends only on the values of `x` on the wires in `ws`. -/
theorem natOfMSB_congr {n : ℕ} {x y : Fin n → Bool} {ws : List (Fin n)}
    (h : ∀ w ∈ ws, x w = y w) : natOfMSB x ws = natOfMSB y ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [natOfMSB_cons, natOfMSB_cons, h w (List.mem_cons_self ..),
      ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu)]

/-- Updating a wire outside `ws` does not change `natOfMSB x ws`. -/
theorem natOfMSB_update_of_not_mem {n : ℕ} (x : Fin n → Bool) {ws : List (Fin n)} {t : Fin n}
    (ht : t ∉ ws) (b : Bool) :
    natOfMSB (Function.update x t b) ws = natOfMSB x ws :=
  natOfMSB_congr fun w hw ↦ Function.update_of_ne (by rintro rfl; exact ht hw) b x

/-- Test-bit extraction in MSB-first order: bit `i` of a `k`-bit encoding of `v`. -/
def bitMSB (k v : ℕ) (i : Fin k) : Bool :=
  v.testBit (k - 1 - i.val)

/-- Any `v < 2 ^ ws.length` can be reconstructed from its MSB-first `testBit` representation. -/
theorem natOfMSB_of_testBit {n : ℕ} (x : Fin n → Bool) (ws : List (Fin n)) (v : ℕ)
    (hv : v < 2 ^ ws.length)
    (hbits : ∀ (i : ℕ) (hi : i < ws.length), x ws[i] = v.testBit (ws.length - 1 - i)) :
    natOfMSB x ws = v := by
  induction ws generalizing v with
  | nil =>
    simp only [List.length_nil, pow_zero] at hv
    simp [Nat.lt_one_iff.mp hv]
  | cons w ws ih =>
    simp only [List.length_cons, pow_succ'] at hv
    rw [natOfMSB_cons]
    have hw : x w = v.testBit ws.length := by
      have h0 := hbits 0 (by simp)
      simpa only [List.getElem_cons_zero, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
        using h0
    have hlow : natOfMSB x ws = v % 2 ^ ws.length := by
      refine ih (v % 2 ^ ws.length) (Nat.mod_lt _ (by positivity)) fun i hi ↦ ?_
      have h1 := hbits (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ, List.length_cons] at h1
      rw [h1, Nat.testBit_mod_two_pow]
      have hlt : ws.length - 1 - i < ws.length := by omega
      have heq : ws.length + 1 - 1 - (i + 1) = ws.length - 1 - i := by omega
      rw [heq]
      simp [hlt]
    rw [hw, hlow]
    have hdiv : v / 2 ^ ws.length < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith
    have hcases : v / 2 ^ ws.length = 0 ∨ v / 2 ^ ws.length = 1 := by
      generalize v / 2 ^ ws.length = q at hdiv ⊢
      omega
    have htb : v.testBit ws.length = decide (v / 2 ^ ws.length = 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rcases hcases with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htb]
    have hmod := Nat.div_add_mod v (2 ^ ws.length)
    rcases hcases with h0 | h1
    · rw [h0] at hmod ⊢; simp at hmod ⊢; omega
    · rw [h1] at hmod ⊢; simp at hmod ⊢; omega

/-! ### Unary-iteration body specification -/

/-- Specification of a controlled body circuit family `body j w` used inside unary iteration,
where `R` is the reserved set of control/address/unary-ancilla wires and `Inv` is a data-register
invariant independent of `R`. -/
structure UnaryBodySpec {n : ℕ} (R : Finset (Fin n)) (body : ℕ → Fin n → AdaptiveCircuit n)
    (Inv : (Fin n → Bool) → Prop) (phase : ℕ → (Fin n → Bool) → ℂ)
    (act : ℕ → (Fin n → Bool) → (Fin n → Bool)) (lo hi : ℕ) : Prop where
  /-- `Inv` depends only on wires outside `R`. -/
  inv_congr : ∀ x y, (∀ i, i ∉ R → x i = y i) → Inv x → Inv y
  /-- `phase j` depends only on wires outside `R`. -/
  phase_congr : ∀ j, lo ≤ j → j < hi → ∀ x y, (∀ i, i ∉ R → x i = y i) → phase j x = phase j y
  /-- `act j` leaves every wire in `R` untouched. -/
  act_mem : ∀ j, lo ≤ j → j < hi → ∀ x, Inv x → ∀ i, i ∈ R → act j x i = x i
  /-- On wires outside `R`, `act j` depends only on wires outside `R`. -/
  act_congr : ∀ j, lo ≤ j → j < hi → ∀ x y, (∀ i, i ∉ R → x i = y i) →
    ∀ i, i ∉ R → act j x i = act j y i
  /-- `act j` preserves the data invariant `Inv`. -/
  act_inv : ∀ j, lo ≤ j → j < hi → ∀ x, Inv x → Inv (act j x)
  /-- For every control wire `w ∈ R`, `body j w` acts as `(phase j, act j)` when `x w = true`
  and as the identity when `x w = false`. -/
  realizes : ∀ j, lo ≤ j → j < hi → ∀ w ∈ R,
    RealizesOn (body j w) Inv
      (fun x ↦ if x w then phase j x else 1)
      (fun x ↦ if x w then act j x else x)

/-- Restrict a `UnaryBodySpec` to a subinterval `[lo', hi'] ⊆ [lo, hi]`. -/
theorem UnaryBodySpec.subinterval {n : ℕ} {R : Finset (Fin n)}
    {body : ℕ → Fin n → AdaptiveCircuit n} {Inv : (Fin n → Bool) → Prop}
    {phase : ℕ → (Fin n → Bool) → ℂ} {act : ℕ → (Fin n → Bool) → (Fin n → Bool)}
    {lo hi lo' hi' : ℕ} (h : UnaryBodySpec R body Inv phase act lo hi)
    (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    UnaryBodySpec R body Inv phase act lo' hi' where
  inv_congr := h.inv_congr
  phase_congr j hj1 hj2 := h.phase_congr j (by omega) (by omega)
  act_mem j hj1 hj2 := h.act_mem j (by omega) (by omega)
  act_congr j hj1 hj2 := h.act_congr j (by omega) (by omega)
  act_inv j hj1 hj2 := h.act_inv j (by omega) (by omega)
  realizes j hj1 hj2 := h.realizes j (by omega) (by omega)

/-! ### Reusable helpers and branching combinators -/

private theorem update_act_update_eq {n : ℕ} {R : Finset (Fin n)} {a : Fin n} (haR : a ∈ R)
    {body : ℕ → Fin n → AdaptiveCircuit n} {Inv : (Fin n → Bool) → Prop}
    {phase : ℕ → (Fin n → Bool) → ℂ} {act : ℕ → (Fin n → Bool) → (Fin n → Bool)}
    {lo hi j : ℕ} (hspec : UnaryBodySpec R body Inv phase act lo hi) (hj1 : lo ≤ j) (hj2 : j < hi)
    {x : Fin n → Bool} (hx : Inv x) (hxa : x a = false) :
    Function.update (act j (Function.update x a true)) a false = act j x := by
  have hUpd : ∀ i, i ∉ R → x i = Function.update x a true i :=
    fun i hi ↦ (Function.update_of_ne (by rintro rfl; exact hi haR) true x).symm
  have hInv1 : Inv (Function.update x a true) := hspec.inv_congr x _ hUpd hx
  funext i
  by_cases hi : i ∈ R
  · rw [hspec.act_mem j hj1 hj2 x hx i hi]
    by_cases hia : i = a
    · subst hia; simp [hxa]
    · rw [Function.update_of_ne hia, hspec.act_mem j hj1 hj2 _ hInv1 i hi,
        Function.update_of_ne hia]
  · rw [Function.update_of_ne (by rintro rfl; exact hi haR)]
    exact hspec.act_congr j hj1 hj2 _ x (fun k hk ↦ (hUpd k hk).symm) i hi

private theorem update_eq_self_of_eq {n : ℕ} (x : Fin n → Bool) (a : Fin n) (b : Bool)
    (h : x a = b) : Function.update x a b = x := by
  funext i
  by_cases hi : i = a
  · subst hi; simp [h]
  · simp [hi]

private theorem realizesOn_branchControlled {n : ℕ} {R : Finset (Fin n)}
    {c w a : Fin n} (hcw : c ≠ w) (hca : c ≠ a) (hwa : w ≠ a)
    (hcR : c ∈ R) (hwR : w ∈ R) (haR : a ∈ R)
    {P PL PR : (Fin n → Bool) → Prop}
    {CL CR : AdaptiveCircuit n}
    {phL phR : (Fin n → Bool) → ℂ} {actL actR : (Fin n → Bool) → (Fin n → Bool)}
    (hPa : ∀ x, P x → x a = false)
    (hCL : RealizesOn CL PL phL actL)
    (hCR : RealizesOn CR PR phR actR)
    (hPL : ∀ x, P x → PL (Function.update x a (x c && !x w)))
    (hL_id : ∀ x, P x → (x c && !x w) = false → phL x = 1 ∧ actL x = x)
    (hL_R : ∀ x, P x → x c = true → x w = false →
      ∀ i ∈ R, actL (Function.update x a true) i = Function.update x a true i)
    (hPR : ∀ x, P x →
      PR (Function.update (actL (Function.update x a (x c && !x w))) a
        (actL (Function.update x a (x c && !x w)) a ^^
          actL (Function.update x a (x c && !x w)) c)))
    (hR_id : ∀ x, P x → (x c && x w) = false →
      let x₂ := actL (Function.update x a (x c && !x w))
      let x₃ := Function.update x₂ a (x₂ a ^^ x₂ c)
      phR x₃ = 1 ∧ actR x₃ = x₃)
    (hR_R : ∀ x, P x → x c = true → x w = true →
      ∀ i ∈ R, actR (Function.update x a true) i = Function.update x a true i) :
    RealizesOn
      (computeAnd c true w false a hcw hca hwa ++ CL ++ [.cnot c a hca] ++ CR ++
        uncomputeAnd c true w true a hcw)
      P
      (fun x ↦ if x c = true then
        if x w = false then phL (Function.update x a true) else phR (Function.update x a true)
        else 1)
      (fun x ↦ if x c = true then
        if x w = false then Function.update (actL (Function.update x a true)) a false
        else Function.update (actR (Function.update x a true)) a false
        else x) := by
  have h1 : RealizesOn (computeAnd c true w false a hcw hca hwa) P (fun _ ↦ 1)
      (fun x ↦ Function.update x a (x c && !x w)) :=
    (realizesOn_computeAnd c true w false a hcw hca hwa P).congr (fun _ _ ↦ rfl)
      (fun x hx ↦ by simp [hPa x hx])
  have h12 := h1.append hCL hPL
  have h123 := h12.append (realizesOn_cnot c a hca fun _ ↦ True) (fun _ _ ↦ trivial)
  have h1234 := h123.append hCR hPR
  have hAux : ∀ x (hx : P x),
      let x₁ := Function.update x a (x c && !x w)
      let x₂ := actL x₁
      let x₃ := Function.update x₂ a (x₂ a ^^ x₂ c)
      let x₄ := actR x₃
      (x c = false → x₁ = x ∧ x₂ = x ∧ x₃ = x ∧ x₄ = x ∧ phL x₁ = 1 ∧ phR x₃ = 1) ∧
      (x c = true → x w = false →
        x₁ = Function.update x a true ∧ x₃ = Function.update x₂ a false ∧ x₄ = x₃ ∧
        x₃ a = false ∧ x₃ c = true ∧ x₃ w = false ∧ phR x₃ = 1) ∧
      (x c = true → x w = true →
        x₁ = x ∧ x₂ = x ∧ x₃ = Function.update x a true ∧ phL x₁ = 1 ∧
        ∀ i ∈ R, x₄ i = x₃ i) := by
    intro x hx
    have hxf : Function.update x a false = x := update_eq_self_of_eq x a false (hPa x hx)
    refine ⟨fun hxc ↦ ?_, fun hxc hxw ↦ ?_, fun hxc hxw ↦ ?_⟩
    · have h1e : Function.update x a (x c && !x w) = x := by simp [hxc, hxf]
      have hL := hL_id x hx (by simp [hxc])
      have h2e : actL (Function.update x a (x c && !x w)) = x := by rw [h1e, hL.2]
      have h3e : Function.update (actL (Function.update x a (x c && !x w))) a
          (actL (Function.update x a (x c && !x w)) a ^^
            actL (Function.update x a (x c && !x w)) c) = x := by
        rw [h2e, hPa x hx, hxc]; simp [hxf]
      have hR := hR_id x hx (by simp [hxc])
      exact ⟨h1e, h2e, h3e, by rw [hR.2, h3e], by rw [h1e, hL.1], hR.1⟩
    · have h1e : Function.update x a (x c && !x w) = Function.update x a true := by
        simp [hxc, hxw]
      have h2R : ∀ i ∈ R, actL (Function.update x a (x c && !x w)) i =
          Function.update x a true i := by
        intro i hi; rw [h1e]; exact hL_R x hx hxc hxw i hi
      have h2a : actL (Function.update x a (x c && !x w)) a = true := by
        rw [h2R a haR, Function.update_self]
      have h2c : actL (Function.update x a (x c && !x w)) c = true := by
        rw [h2R c hcR, Function.update_of_ne hca, hxc]
      have h2w : actL (Function.update x a (x c && !x w)) w = false := by
        rw [h2R w hwR, Function.update_of_ne hwa, hxw]
      have h3e : Function.update (actL (Function.update x a (x c && !x w))) a
          (actL (Function.update x a (x c && !x w)) a ^^
            actL (Function.update x a (x c && !x w)) c) =
          Function.update (actL (Function.update x a (x c && !x w))) a false := by
        rw [h2a, h2c]; rfl
      have hR := hR_id x hx (by simp [hxw])
      refine ⟨h1e, h3e, hR.2, by rw [h3e, Function.update_self],
        by rw [h3e, Function.update_of_ne hca, h2c],
        by rw [h3e, Function.update_of_ne hwa, h2w], hR.1⟩
    · have h1e : Function.update x a (x c && !x w) = x := by simp [hxw, hxf]
      have hL := hL_id x hx (by simp [hxw])
      have h2e : actL (Function.update x a (x c && !x w)) = x := by rw [h1e, hL.2]
      have h3e : Function.update (actL (Function.update x a (x c && !x w))) a
          (actL (Function.update x a (x c && !x w)) a ^^
            actL (Function.update x a (x c && !x w)) c) = Function.update x a true := by
        rw [h2e, hPa x hx, hxc]; rfl
      exact ⟨h1e, h2e, h3e, by rw [h1e, hL.1], fun i hi ↦ by rw [h3e]; exact hR_R x hx hxc hxw i hi⟩
  have h12345 := h1234.append (realizesOn_uncomputeAnd c true w true a hcw hca hwa) (fun x hx ↦ by
    obtain ⟨hF, hTF, hTT⟩ := hAux x hx
    simp only [Function.comp_apply]
    have hxc_or : x c = false ∨ x c = true := by cases x c <;> simp
    have hxw_or : x w = false ∨ x w = true := by cases x w <;> simp
    rcases hxc_or with hxc | hxc
    · obtain ⟨_, _, _, h4, _, _⟩ := hF hxc
      rw [h4, hPa x hx, hxc]; rfl
    · rcases hxw_or with hxw | hxw
      · obtain ⟨_, _, h4, h3a, h3c, h3w, _⟩ := hTF hxc hxw
        rw [h4, h3a, h3c, h3w]; rfl
      · obtain ⟨_, _, h3, _, h4R⟩ := hTT hxc hxw
        rw [h4R a haR, h4R c hcR, h4R w hwR, h3]
        simp [hca, hwa, hxc, hxw])
  refine h12345.congr ?_ ?_
  · intro x hx
    obtain ⟨hF, hTF, hTT⟩ := hAux x hx
    simp only [Function.comp_apply, one_mul, mul_one]
    have hxc_or : x c = false ∨ x c = true := by cases x c <;> simp
    have hxw_or : x w = false ∨ x w = true := by cases x w <;> simp
    rcases hxc_or with hxc | hxc
    · obtain ⟨_, _, _, _, hL1, hR1⟩ := hF hxc
      rw [hL1, hR1, hxc]; simp
    · rcases hxw_or with hxw | hxw
      · obtain ⟨h1e, _, _, _, _, _, hR1⟩ := hTF hxc hxw
        rw [hR1, h1e, hxc, hxw]; simp
      · obtain ⟨_, _, h3e, hL1, _⟩ := hTT hxc hxw
        rw [hL1, h3e, hxc, hxw]; simp
  · intro x hx
    obtain ⟨hF, hTF, hTT⟩ := hAux x hx
    simp only [Function.comp_apply]
    have hxc_or : x c = false ∨ x c = true := by cases x c <;> simp
    have hxw_or : x w = false ∨ x w = true := by cases x w <;> simp
    rcases hxc_or with hxc | hxc
    · obtain ⟨_, _, _, h4e, _, _⟩ := hF hxc
      rw [h4e, hxc]; simp [update_eq_self_of_eq x a false (hPa x hx)]
    · rcases hxw_or with hxw | hxw
      · obtain ⟨h1e, h3e, h4e, _, _, _, _⟩ := hTF hxc hxw
        rw [h4e, h3e, h1e, hxc, hxw]; simp
      · obtain ⟨_, _, h3e, _, _⟩ := hTT hxc hxw
        rw [h3e, hxc, hxw]; simp

private theorem realizesOn_branchUncontrolled {n : ℕ} {R : Finset (Fin n)}
    {w : Fin n} (hwR : w ∈ R)
    {P PL PR : (Fin n → Bool) → Prop}
    {CL CR : AdaptiveCircuit n}
    {phL phR : (Fin n → Bool) → ℂ} {actL actR : (Fin n → Bool) → (Fin n → Bool)}
    (hCL : RealizesOn CL PL phL actL)
    (hCR : RealizesOn CR PR phR actR)
    (hPL : ∀ x, P x → PL (Function.update x w (!x w)))
    (hL_id : ∀ x, P x → x w = true →
      phL (Function.update x w false) = 1 ∧
      actL (Function.update x w false) = Function.update x w false)
    (hL_R : ∀ x, P x → x w = false →
      ∀ i ∈ R, actL (Function.update x w true) i = Function.update x w true i)
    (hPR : ∀ x, P x →
      PR (Function.update (actL (Function.update x w (!x w))) w
        (!actL (Function.update x w (!x w)) w)))
    (hR_id : ∀ x, P x → x w = false →
      let x₃ := Function.update (actL (Function.update x w true)) w false
      phR x₃ = 1 ∧ actR x₃ = x₃) :
    RealizesOn ([.x w] ++ CL ++ [.x w] ++ CR) P
      (fun x ↦ if x w = false then phL (Function.update x w true) else phR x)
      (fun x ↦ if x w = false then Function.update (actL (Function.update x w true)) w false
        else actR x) := by
  have h1 := realizesOn_x w P
  have h12 := h1.append hCL hPL
  have h123 := h12.append (realizesOn_x w fun _ ↦ True) (fun _ _ ↦ trivial)
  have h1234 := h123.append hCR hPR
  refine h1234.congr ?_ ?_
  · intro x hx
    simp only [Function.comp_apply, one_mul, mul_one]
    have hxw_or : x w = false ∨ x w = true := by cases x w <;> simp
    rcases hxw_or with hxw | hxw
    · have h2w : actL (Function.update x w true) w = true := by
        rw [hL_R x hx hxw w hwR, Function.update_self]
      have hR1 := (hR_id x hx hxw).1
      rw [hxw]; simp only [Bool.not_false, h2w, Bool.not_true, ↓reduceIte, hR1, mul_one]
    · have hL := hL_id x hx hxw
      have h3e : Function.update (Function.update x w false) w (!Function.update x w false w) =
          x := by
        simp only [Function.update_self, Bool.not_false, Function.update_idem]
        exact update_eq_self_of_eq x w true hxw
      rw [hxw]
      simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, hL.1, hL.2, one_mul, h3e]
  · intro x hx
    simp only [Function.comp_apply]
    have hxw_or : x w = false ∨ x w = true := by cases x w <;> simp
    rcases hxw_or with hxw | hxw
    · have h2w : actL (Function.update x w true) w = true := by
        rw [hL_R x hx hxw w hwR, Function.update_self]
      have hR2 := (hR_id x hx hxw).2
      rw [hxw]; simp only [Bool.not_false, h2w, Bool.not_true, ↓reduceIte, hR2]
    · have hL := hL_id x hx hxw
      have h3e : Function.update (Function.update x w false) w (!Function.update x w false w) =
          x := by
        simp only [Function.update_self, Bool.not_false, Function.update_idem]
        exact update_eq_self_of_eq x w true hxw
      rw [hxw]
      simp only [Bool.not_true, Bool.true_eq_false, ↓reduceIte, hL.2, h3e]

/-! ### Controlled unary iteration over `{0, ..., L - 1}` -/

/-- Controlled unary iteration over `L` consecutive indices `[offset, offset + L)` controlled on
wire `c`, branching MSB-first on `addr` and using clean ancillas from `anc`. -/
def controlledUnaryIter {n : ℕ} (offset : ℕ) :
    ℕ → Fin n → List (Fin n) → List (Fin n) → (ℕ → Fin n → AdaptiveCircuit n) →
    AdaptiveCircuit n
  | _, c, [], _, body => body offset c
  | L, c, w :: ws, anc, body =>
    if L ≤ 1 then
      body offset c
    else if L ≤ 2 ^ ws.length then
      controlledUnaryIter offset L c ws anc body
    else
      match anc with
      | [] => []
      | a :: rest =>
        if h : c ≠ w ∧ c ≠ a ∧ w ≠ a then
          computeAnd c true w false a h.1 h.2.1 h.2.2 ++
          controlledUnaryIter offset (2 ^ ws.length) a ws rest body ++
          [.cnot c a h.2.1] ++
          controlledUnaryIter (offset + 2 ^ ws.length) (L - 2 ^ ws.length) a ws rest body ++
          uncomputeAnd c true w true a h.1
        else []

private theorem controlledUnaryIter_step {n : ℕ} (offset L : ℕ) (c w a : Fin n)
    (ws rest : List (Fin n)) (body : ℕ → Fin n → AdaptiveCircuit n)
    (hle1 : ¬ L ≤ 1) (hle2 : ¬ L ≤ 2 ^ ws.length)
    (hnd : c ≠ w ∧ c ≠ a ∧ w ≠ a) :
    controlledUnaryIter offset L c (w :: ws) (a :: rest) body =
      computeAnd c true w false a hnd.1 hnd.2.1 hnd.2.2 ++
      controlledUnaryIter offset (2 ^ ws.length) a ws rest body ++
      [.cnot c a hnd.2.1] ++
      controlledUnaryIter (offset + 2 ^ ws.length) (L - 2 ^ ws.length) a ws rest body ++
      uncomputeAnd c true w true a hnd.1 := by
  conv_lhs => unfold controlledUnaryIter
  simp [hle1, hle2, hnd]

private theorem nodup_head_sub {α : Type*} {c w a : α} {ws rest : List α}
    (hnd : (c :: (w :: ws) ++ a :: rest).Nodup) :
    (c ≠ w ∧ c ≠ a ∧ w ≠ a) ∧ (a :: ws ++ rest).Nodup ∧ a ∉ ws ∧ a ∉ rest := by
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd
  have hcw : c ≠ w := fun h ↦ hnd.1 (Or.inl h)
  have hca : c ≠ a := fun h ↦ hnd.1 (Or.inr (Or.inr (Or.inl h)))
  have hwa : w ≠ a := fun h ↦ hnd.2.1 (Or.inr (Or.inl h))
  have hws_nd : (ws ++ a :: rest).Nodup := hnd.2.2
  have ha_ws : a ∉ ws := fun ha ↦
    (List.nodup_append.mp hws_nd).2.2 a ha a (List.mem_cons_self ..) rfl
  have ha_rest : a ∉ rest := (List.nodup_cons.mp (List.nodup_append.mp hws_nd).2.1).1
  have hws_rest : (ws ++ rest).Nodup := by
    rw [List.nodup_append] at hws_nd ⊢
    exact ⟨hws_nd.1, (List.nodup_cons.mp hws_nd.2.1).2, fun u hu v hv ↦
      hws_nd.2.2 u hu v (List.mem_cons_of_mem _ hv)⟩
  refine ⟨⟨hcw, hca, hwa⟩, ?_, ha_ws, ha_rest⟩
  simp only [List.cons_append, List.nodup_cons, List.mem_append]
  exact ⟨fun h ↦ h.elim ha_ws ha_rest, hws_rest⟩

/-- Exact Toffoli gate count of `controlledUnaryIter`: `(L - 1)` unary-iteration Toffolis plus the
sum of body Toffoli counts across all `L` indices. -/
theorem toffoliCount_controlledUnaryIter {n : ℕ} {R : Finset (Fin n)}
    (offset L : ℕ) (c : Fin n) (addr anc : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n) (bodyCost : ℕ → ℕ)
    (hL1 : 1 ≤ L) (hL2 : L ≤ 2 ^ addr.length) (hanc : Nat.clog 2 L ≤ anc.length)
    (hnd : (c :: addr ++ anc).Nodup)
    (hR : ∀ u ∈ c :: addr ++ anc, u ∈ R)
    (hcost : ∀ j, offset ≤ j → j < offset + L → ∀ w ∈ R, toffoliCount (body j w) = bodyCost j) :
    toffoliCount (controlledUnaryIter offset L c addr anc body) =
      (L - 1) + ∑ j ∈ Finset.range L, bodyCost (offset + j) := by
  induction addr generalizing offset L c anc with
  | nil =>
    have hL : L = 1 := by simp at hL2; omega
    subst hL
    simp only [controlledUnaryIter, Nat.sub_self, zero_add, Finset.range_one,
      Finset.sum_singleton, add_zero]
    exact hcost offset (le_refl _) (by omega) c (hR c (by simp))
  | cons w ws ih =>
    by_cases hle1 : L ≤ 1
    · have hL : L = 1 := by omega
      subst hL
      simp only [controlledUnaryIter, le_refl, ↓reduceIte, Nat.sub_self, zero_add,
        Finset.range_one, Finset.sum_singleton, add_zero]
      exact hcost offset (le_refl _) (by omega) c (hR c (by simp))
    · by_cases hle2 : L ≤ 2 ^ ws.length
      · simp only [controlledUnaryIter, hle1, hle2, ↓reduceIte]
        have hnd' : (c :: ws ++ anc).Nodup := by
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
          exact ⟨fun hc ↦ hnd.1 (Or.inr hc), hnd.2.2⟩
        have hR' : ∀ u ∈ c :: ws ++ anc, u ∈ R := fun u hu ↦
          hR u (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hu ⊢; tauto)
        exact ih offset L c anc hL1 hle2 hanc hnd' hR' hcost
      · have hlt : 2 ^ ws.length < L := by omega
        have hclog_gt : ws.length < Nat.clog 2 L :=
          (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mpr hlt
        cases anc with
        | nil => simp at hanc; omega
        | cons a rest =>
          simp only [List.length_cons] at hanc hL2
          obtain ⟨hnd', hnd_sub, _, _⟩ := nodup_head_sub hnd
          rw [controlledUnaryIter_step offset L c w a ws rest body hle1 hle2 hnd']
          have hR_sub : ∀ u ∈ a :: ws ++ rest, u ∈ R := fun u hu ↦ by
            simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
            refine hR u ?_
            simp only [List.cons_append, List.mem_cons, List.mem_append]
            tauto
          have hclog_left : Nat.clog 2 (2 ^ ws.length) ≤ rest.length := by
            rw [Nat.clog_pow _ _ (by omega)]; omega
          have hL_right_le : L - 2 ^ ws.length ≤ 2 ^ ws.length := by
            rw [pow_succ'] at hL2; omega
          have hclog_right : Nat.clog 2 (L - 2 ^ ws.length) ≤ rest.length := by
            have := Nat.clog_le_of_le_pow hL_right_le; omega
          have hLeft := ih offset (2 ^ ws.length) a rest Nat.one_le_two_pow (le_refl _)
            hclog_left hnd_sub hR_sub (fun j hj1 hj2 ↦ hcost j hj1 (by omega))
          have hRight := ih (offset + 2 ^ ws.length) (L - 2 ^ ws.length) a rest (by omega)
            hL_right_le hclog_right hnd_sub hR_sub (fun j hj1 hj2 ↦ hcost j (by omega) (by omega))
          simp only [toffoliCount_append, toffoliCount_computeAnd, toffoliCount_uncomputeAnd,
            toffoliCount_cons, toffoliCount_nil, opToffoliCount_cnot, add_zero, hLeft, hRight]
          have hsplit : ∑ j ∈ Finset.range L, bodyCost (offset + j) =
              (∑ j ∈ Finset.range (2 ^ ws.length), bodyCost (offset + j)) +
              ∑ j ∈ Finset.range (L - 2 ^ ws.length), bodyCost (offset + 2 ^ ws.length + j) := by
            have hEq : L = 2 ^ ws.length + (L - 2 ^ ws.length) := by omega
            conv_lhs => rw [hEq, Finset.sum_range_add]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_assoc]
          rw [hsplit]
          have hpow_pos : 1 ≤ 2 ^ ws.length := Nat.one_le_two_pow
          omega

/-- Deterministic realization of `controlledUnaryIter`:
when all clean ancillas in `anc` start in `false` and `(x c = true → natOfMSB x addr < L)`,
it restores all wires in `R` (including `anc` to `false`), applies `body (offset + natOfMSB x addr)`
when `x c = true`, and acts as the identity when `x c = false`. -/
theorem realizesOn_controlledUnaryIter {n : ℕ} {R : Finset (Fin n)}
    (offset L : ℕ) (c : Fin n) (addr anc : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n)
    (Inv : (Fin n → Bool) → Prop) (phase : ℕ → (Fin n → Bool) → ℂ)
    (act : ℕ → (Fin n → Bool) → (Fin n → Bool))
    (hspec : UnaryBodySpec R body Inv phase act offset (offset + L))
    (hL1 : 1 ≤ L) (hL2 : L ≤ 2 ^ addr.length) (hanc : Nat.clog 2 L ≤ anc.length)
    (hnd : (c :: addr ++ anc).Nodup)
    (hR : ∀ u ∈ c :: addr ++ anc, u ∈ R) :
    RealizesOn (controlledUnaryIter offset L c addr anc body)
      (fun x ↦ Inv x ∧ (∀ a ∈ anc, x a = false) ∧ (x c = true → natOfMSB x addr < L))
      (fun x ↦ if x c then phase (offset + natOfMSB x addr) x else 1)
      (fun x ↦ if x c then act (offset + natOfMSB x addr) x else x) := by
  induction addr generalizing offset L c anc with
  | nil =>
    have hL : L = 1 := by simp at hL2; omega
    subst hL
    have h0 := hspec.realizes offset (le_refl _) (by omega) c (hR c (by simp))
    refine (h0.mono fun x hx ↦ hx.1).congr (fun x _ ↦ by simp) (fun x _ ↦ by simp)
  | cons w ws ih =>
    by_cases hle1 : L ≤ 1
    · have hL : L = 1 := by omega
      subst hL
      simp only [controlledUnaryIter, le_refl, ↓reduceIte]
      have h0 := hspec.realizes offset (le_refl _) (by omega) c (hR c (by simp))
      refine (h0.mono fun x hx ↦ hx.1).congr ?_ ?_
      · intro x hx
        by_cases hc : x c = true
        · have hzero : natOfMSB x (w :: ws) = 0 := by have := hx.2.2 hc; omega
          simp [hc, hzero]
        · simp [hc]
      · intro x hx
        by_cases hc : x c = true
        · have hzero : natOfMSB x (w :: ws) = 0 := by have := hx.2.2 hc; omega
          simp [hc, hzero]
        · simp [hc]
    · by_cases hle2 : L ≤ 2 ^ ws.length
      · simp only [controlledUnaryIter, hle1, hle2, ↓reduceIte]
        have hnd' : (c :: ws ++ anc).Nodup := by
          simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
          exact ⟨fun hc ↦ hnd.1 (Or.inr hc), hnd.2.2⟩
        have hR' : ∀ u ∈ c :: ws ++ anc, u ∈ R := fun u hu ↦
          hR u (by simp only [List.cons_append, List.mem_cons, List.mem_append] at hu ⊢; tauto)
        have hsub := ih offset L c anc hspec hL1 hle2 hanc hnd' hR'
        have hzero_w : ∀ x, (x c = true → natOfMSB x (w :: ws) < L) →
            x c = true → natOfMSB x (w :: ws) = natOfMSB x ws := by
          intro x hlt hc
          have h1 := hlt hc
          rw [natOfMSB_cons] at h1 ⊢
          cases hxw : x w
          · simp
          · simp [hxw] at h1; omega
        refine (hsub.mono fun x hx ↦ ⟨hx.1, hx.2.1, fun hc ↦ ?_⟩).congr ?_ ?_
        · rw [← hzero_w x hx.2.2 hc]; exact hx.2.2 hc
        · intro x hx
          by_cases hc : x c = true
          · simp [hc, hzero_w x hx.2.2 hc]
          · simp [hc]
        · intro x hx
          by_cases hc : x c = true
          · simp [hc, hzero_w x hx.2.2 hc]
          · simp [hc]
      · have hlt : 2 ^ ws.length < L := by omega
        have hclog_gt : ws.length < Nat.clog 2 L :=
          (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mpr hlt
        cases anc with
        | nil => simp at hanc; omega
        | cons a rest =>
          simp only [List.length_cons] at hanc hL2
          obtain ⟨hnd', hnd_sub, ha_ws, ha_rest⟩ := nodup_head_sub hnd
          rw [controlledUnaryIter_step offset L c w a ws rest body hle1 hle2 hnd']
          have hR_sub : ∀ u ∈ a :: ws ++ rest, u ∈ R := fun u hu ↦ by
            simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
            refine hR u ?_
            simp only [List.cons_append, List.mem_cons, List.mem_append]
            tauto
          have haR : a ∈ R := hR_sub a (by simp)
          have hcR : c ∈ R := hR c (by simp)
          have hwR : w ∈ R := hR w (by simp)
          have hclog_left : Nat.clog 2 (2 ^ ws.length) ≤ rest.length := by
            rw [Nat.clog_pow _ _ (by omega)]; omega
          have hL_right_le : L - 2 ^ ws.length ≤ 2 ^ ws.length := by
            rw [pow_succ'] at hL2; omega
          have hclog_right : Nat.clog 2 (L - 2 ^ ws.length) ≤ rest.length := by
            have := Nat.clog_le_of_le_pow hL_right_le; omega
          have hSpecL := hspec.subinterval (lo' := offset) (hi' := offset + 2 ^ ws.length)
            (le_refl _) (by omega)
          have hSpecR := hspec.subinterval (lo' := offset + 2 ^ ws.length)
            (hi' := offset + 2 ^ ws.length + (L - 2 ^ ws.length)) (by omega) (by omega)
          have hCL := ih offset (2 ^ ws.length) a rest hSpecL Nat.one_le_two_pow (le_refl _)
            hclog_left hnd_sub hR_sub
          have hCR := ih (offset + 2 ^ ws.length) (L - 2 ^ ws.length) a rest hSpecR (by omega)
            hL_right_le hclog_right hnd_sub hR_sub
          have hUpd : ∀ (x : Fin n → Bool) (b : Bool), ∀ i, i ∉ R → x i = Function.update x a b i :=
            fun x b i hi ↦ (Function.update_of_ne (by rintro rfl; exact hi haR) b x).symm
          have hBr := realizesOn_branchControlled (R := R) hnd'.1 hnd'.2.1 hnd'.2.2 hcR hwR haR
            (P := fun x ↦ Inv x ∧ (∀ u ∈ a :: rest, x u = false) ∧
              (x c = true → natOfMSB x (w :: ws) < L))
            (fun x hx ↦ hx.2.1 a (List.mem_cons_self ..)) hCL hCR
            (fun x hx ↦ ⟨hspec.inv_congr x _ (hUpd x _) hx.1,
              fun u hu ↦ by
                rw [Function.update_of_ne (by rintro rfl; exact ha_rest hu)]
                exact hx.2.1 u (List.mem_cons_of_mem _ hu),
              fun _ ↦ natOfMSB_lt _ _⟩)
            (fun x hx _ ↦ by simp [hx.2.1 a (List.mem_cons_self ..)])
            (fun x hx _ _ i hi ↦ by
              simp only [Function.update_self, ↓reduceIte]
              exact hspec.act_mem _ (by omega)
                (by have := natOfMSB_lt (Function.update x a true) ws; omega) _
                (hspec.inv_congr x _ (hUpd x true) hx.1) i hi)
            (fun x hx ↦ by
              let x₁ := Function.update x a (x c && !x w)
              have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
              let x₂ := if x₁ a = true then act (offset + natOfMSB x₁ ws) x₁ else x₁
              have hInv2 : Inv x₂ := by
                change Inv (if x₁ a = true then act (offset + natOfMSB x₁ ws) x₁ else x₁)
                split_ifs with h1a
                · exact hspec.act_inv _ (by omega) (by have := natOfMSB_lt x₁ ws; omega) x₁ hInv1
                · exact hInv1
              have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
                change (if x₁ a = true then act (offset + natOfMSB x₁ ws) x₁ else x₁) i = x₁ i
                split_ifs with h1a
                · exact hspec.act_mem _ (by omega)
                    (by have := natOfMSB_lt x₁ ws; omega) x₁ hInv1 i hi
                · rfl
              change Inv (Function.update x₂ a (x₂ a ^^ x₂ c)) ∧
                (∀ u ∈ rest, Function.update x₂ a (x₂ a ^^ x₂ c) u = false) ∧
                (Function.update x₂ a (x₂ a ^^ x₂ c) a = true →
                  natOfMSB (Function.update x₂ a (x₂ a ^^ x₂ c)) ws < L - 2 ^ ws.length)
              refine ⟨hspec.inv_congr x₂ _ (hUpd x₂ _) hInv2, fun u hu ↦ ?_, fun h3a ↦ ?_⟩
              · have hne : u ≠ a := fun h ↦ ha_rest (h ▸ hu)
                rw [Function.update_of_ne hne, hx2R u (hR_sub u (by simp [hu]))]
                simp only [x₁, Function.update_of_ne hne]
                exact hx.2.1 u (List.mem_cons_of_mem _ hu)
              · have h2a : x₂ a = (x c && !x w) := by rw [hx2R a haR]; simp [x₁]
                have h2c : x₂ c = x c := by
                  rw [hx2R c hcR]; simp [x₁, Function.update_of_ne hnd'.2.1]
                have hcw : x c = true ∧ x w = true := by
                  rw [Function.update_self, h2a, h2c] at h3a
                  cases hxc : x c <;> cases hxw : x w <;> simp [hxc, hxw] at h3a ⊢
                have hnat : natOfMSB (Function.update x₂ a (x₂ a ^^ x₂ c)) ws = natOfMSB x ws :=
                  natOfMSB_congr fun u hu ↦ by
                    have hne : u ≠ a := fun h ↦ ha_ws (h ▸ hu)
                    rw [Function.update_of_ne hne, hx2R u (hR_sub u (by simp [hu]))]
                    simp [x₁, Function.update_of_ne hne]
                have hlt_all := hx.2.2 hcw.1
                rw [natOfMSB_cons, hcw.2] at hlt_all
                simp only [↓reduceIte] at hlt_all
                omega)
            (fun x hx h ↦ by
              dsimp only
              let x₁ := Function.update x a (x c && !x w)
              have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
              let x₂ := if x₁ a = true then act (offset + natOfMSB x₁ ws) x₁ else x₁
              have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
                change (if x₁ a = true then act (offset + natOfMSB x₁ ws) x₁ else x₁) i = x₁ i
                split_ifs with h1a
                · exact hspec.act_mem _ (by omega)
                    (by have := natOfMSB_lt x₁ ws; omega) x₁ hInv1 i hi
                · rfl
              have h3a : (Function.update x₂ a (x₂ a ^^ x₂ c)) a = false := by
                rw [Function.update_self, hx2R a haR, hx2R c hcR]
                simp only [x₁, Function.update_self, Function.update_of_ne hnd'.2.1]
                cases hxc : x c <;> cases hxw : x w <;> simp [hxc, hxw] at h ⊢
              change (if Function.update x₂ a (x₂ a ^^ x₂ c) a = true then _ else 1) = 1 ∧
                (if Function.update x₂ a (x₂ a ^^ x₂ c) a = true then _ else _) = _
              rw [h3a]; simp)
            (fun x hx hxc hxw i hi ↦ by
              simp only [Function.update_self, ↓reduceIte]
              have hnat : natOfMSB (Function.update x a true) ws = natOfMSB x ws :=
                natOfMSB_update_of_not_mem x ha_ws true
              have hlt_all := hx.2.2 hxc
              rw [natOfMSB_cons, hxw] at hlt_all
              simp only [↓reduceIte] at hlt_all
              exact hspec.act_mem _ (by omega) (by omega) _
                (hspec.inv_congr x _ (hUpd x true) hx.1) i hi)
          refine hBr.congr ?_ ?_
          · intro x hx
            cases hxc : x c
            · simp
            · cases hxw : x w
              · simp only [↓reduceIte, Function.update_self, natOfMSB_cons, hxw, Bool.false_eq_true,
                  zero_add, natOfMSB_update_of_not_mem x ha_ws true]
                exact hspec.phase_congr _ (by omega) (by have := natOfMSB_lt x ws; omega) _ x
                  fun i hi ↦ (hUpd x true i hi).symm
              · simp only [Bool.true_eq_false, ↓reduceIte, Function.update_self, natOfMSB_cons, hxw,
                  natOfMSB_update_of_not_mem x ha_ws true, Nat.add_assoc]
                have hlt_all := hx.2.2 hxc
                rw [natOfMSB_cons, hxw] at hlt_all
                simp only [↓reduceIte] at hlt_all
                exact hspec.phase_congr _ (by omega) (by omega) _ x
                  fun i hi ↦ (hUpd x true i hi).symm
          · intro x hx
            cases hxc : x c
            · simp
            · cases hxw : x w
              · simp only [↓reduceIte, Function.update_self, natOfMSB_cons, hxw, Bool.false_eq_true,
                  zero_add, natOfMSB_update_of_not_mem x ha_ws true]
                exact update_act_update_eq haR hspec (by omega) (by have := natOfMSB_lt x ws; omega)
                  hx.1 (hx.2.1 a (List.mem_cons_self ..))
              · simp only [Bool.true_eq_false, ↓reduceIte, Function.update_self, natOfMSB_cons, hxw,
                  natOfMSB_update_of_not_mem x ha_ws true, Nat.add_assoc]
                have hlt_all := hx.2.2 hxc
                rw [natOfMSB_cons, hxw] at hlt_all
                simp only [↓reduceIte] at hlt_all
                exact update_act_update_eq haR hspec (by omega) (by omega)
                  hx.1 (hx.2.1 a (List.mem_cons_self ..))

/-! ### Uncontrolled unary iteration over `{0, ..., L - 1}` (`L ≥ 2`) -/

/-- Uncontrolled unary iteration over `L ≥ 2` consecutive indices `[offset, offset + L)` on
`addr` using `L - 2` Toffolis and `⌈log₂ L⌉ - 1` clean ancillas. -/
def uncontrolledUnaryIter {n : ℕ} (offset : ℕ) :
    ℕ → List (Fin n) → List (Fin n) → (ℕ → Fin n → AdaptiveCircuit n) → AdaptiveCircuit n
  | _, [], _, _ => []
  | L, w :: ws, anc, body =>
    if L ≤ 2 ^ ws.length then
      uncontrolledUnaryIter offset L ws anc body
    else
      [.x w] ++
      controlledUnaryIter offset (2 ^ ws.length) w ws anc body ++
      [.x w] ++
      controlledUnaryIter (offset + 2 ^ ws.length) (L - 2 ^ ws.length) w ws anc body

/-- Exact Toffoli gate count of `uncontrolledUnaryIter`: `(L - 2)` unary-iteration Toffolis plus
the sum of body Toffoli counts across all `L` indices. -/
theorem toffoliCount_uncontrolledUnaryIter {n : ℕ} {R : Finset (Fin n)}
    (offset L : ℕ) (addr anc : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n) (bodyCost : ℕ → ℕ)
    (hL2 : 2 ≤ L) (hLpow : L ≤ 2 ^ addr.length) (hanc : Nat.clog 2 L - 1 ≤ anc.length)
    (hnd : (addr ++ anc).Nodup)
    (hR : ∀ u ∈ addr ++ anc, u ∈ R)
    (hcost : ∀ j, offset ≤ j → j < offset + L → ∀ w ∈ R, toffoliCount (body j w) = bodyCost j) :
    toffoliCount (uncontrolledUnaryIter offset L addr anc body) =
      (L - 2) + ∑ j ∈ Finset.range L, bodyCost (offset + j) := by
  induction addr generalizing offset L with
  | nil => simp at hLpow; omega
  | cons w ws ih =>
    by_cases hle : L ≤ 2 ^ ws.length
    · simp only [uncontrolledUnaryIter, hle, ↓reduceIte]
      have hnd' : (ws ++ anc).Nodup := (List.nodup_cons.mp hnd).2
      have hR' : ∀ u ∈ ws ++ anc, u ∈ R := fun u hu ↦ hR u (List.mem_cons_of_mem _ hu)
      exact ih offset L hL2 hle hanc hnd' hR' hcost
    · simp only [uncontrolledUnaryIter, hle, ↓reduceIte]
      simp only [List.length_cons, pow_succ'] at hLpow
      have hlt : 2 ^ ws.length < L := by omega
      have hclog_gt : ws.length < Nat.clog 2 L :=
        (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mpr hlt
      have hclog_left : Nat.clog 2 (2 ^ ws.length) ≤ anc.length := by
        rw [Nat.clog_pow _ _ (by omega)]; omega
      have hL_right_le : L - 2 ^ ws.length ≤ 2 ^ ws.length := by omega
      have hclog_right : Nat.clog 2 (L - 2 ^ ws.length) ≤ anc.length := by
        have := Nat.clog_le_of_le_pow hL_right_le; omega
      have hLeft := toffoliCount_controlledUnaryIter (R := R) offset (2 ^ ws.length) w ws anc
        body bodyCost Nat.one_le_two_pow (le_refl _) hclog_left hnd hR
        (fun j hj1 hj2 ↦ hcost j hj1 (by omega))
      have hRight := toffoliCount_controlledUnaryIter (R := R) (offset + 2 ^ ws.length)
        (L - 2 ^ ws.length) w ws anc body bodyCost (by omega) hL_right_le hclog_right hnd hR
        (fun j hj1 hj2 ↦ hcost j (by omega) (by omega))
      simp only [toffoliCount_append, toffoliCount_cons, toffoliCount_nil, opToffoliCount_x,
        zero_add, add_zero, hLeft, hRight]
      have hsplit : ∑ j ∈ Finset.range L, bodyCost (offset + j) =
          (∑ j ∈ Finset.range (2 ^ ws.length), bodyCost (offset + j)) +
          ∑ j ∈ Finset.range (L - 2 ^ ws.length), bodyCost (offset + 2 ^ ws.length + j) := by
        have hEq : L = 2 ^ ws.length + (L - 2 ^ ws.length) := by omega
        conv_lhs => rw [hEq, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_assoc]
      rw [hsplit]
      have hpow_pos : 1 ≤ 2 ^ ws.length := Nat.one_le_two_pow
      omega

/-- Deterministic realization of `uncontrolledUnaryIter` over `{0, ..., L - 1}` (`L ≥ 2`). -/
theorem realizesOn_uncontrolledUnaryIter {n : ℕ} {R : Finset (Fin n)}
    (offset L : ℕ) (addr anc : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n)
    (Inv : (Fin n → Bool) → Prop) (phase : ℕ → (Fin n → Bool) → ℂ)
    (act : ℕ → (Fin n → Bool) → (Fin n → Bool))
    (hspec : UnaryBodySpec R body Inv phase act offset (offset + L))
    (hL2 : 2 ≤ L) (hLpow : L ≤ 2 ^ addr.length) (hanc : Nat.clog 2 L - 1 ≤ anc.length)
    (hnd : (addr ++ anc).Nodup)
    (hR : ∀ u ∈ addr ++ anc, u ∈ R) :
    RealizesOn (uncontrolledUnaryIter offset L addr anc body)
      (fun x ↦ Inv x ∧ (∀ a ∈ anc, x a = false) ∧ natOfMSB x addr < L)
      (fun x ↦ phase (offset + natOfMSB x addr) x)
      (fun x ↦ act (offset + natOfMSB x addr) x) := by
  induction addr generalizing offset L with
  | nil => simp at hLpow; omega
  | cons w ws ih =>
    by_cases hle : L ≤ 2 ^ ws.length
    · simp only [uncontrolledUnaryIter, hle, ↓reduceIte]
      have hnd' : (ws ++ anc).Nodup := (List.nodup_cons.mp hnd).2
      have hR' : ∀ u ∈ ws ++ anc, u ∈ R := fun u hu ↦ hR u (List.mem_cons_of_mem _ hu)
      have hsub := ih offset L hspec hL2 hle hanc hnd' hR'
      have hzero_w : ∀ x, natOfMSB x (w :: ws) < L → natOfMSB x (w :: ws) = natOfMSB x ws := by
        intro x hlt
        rw [natOfMSB_cons] at hlt ⊢
        cases hxw : x w
        · simp
        · simp [hxw] at hlt; omega
      refine (hsub.mono fun x hx ↦ ⟨hx.1, hx.2.1, ?_⟩).congr ?_ ?_
      · rw [← hzero_w x hx.2.2]; exact hx.2.2
      · intro x hx; rw [hzero_w x hx.2.2]
      · intro x hx; rw [hzero_w x hx.2.2]
    · simp only [uncontrolledUnaryIter, hle, ↓reduceIte]
      simp only [List.length_cons, pow_succ'] at hLpow
      have hlt : 2 ^ ws.length < L := by omega
      have hclog_gt : ws.length < Nat.clog 2 L :=
        (Nat.lt_clog_iff_pow_lt (b := 2) (by omega)).mpr hlt
      have hclog_left : Nat.clog 2 (2 ^ ws.length) ≤ anc.length := by
        rw [Nat.clog_pow _ _ (by omega)]; omega
      have hL_right_le : L - 2 ^ ws.length ≤ 2 ^ ws.length := by omega
      have hclog_right : Nat.clog 2 (L - 2 ^ ws.length) ≤ anc.length := by
        have := Nat.clog_le_of_le_pow hL_right_le; omega
      have hwR : w ∈ R := hR w (by simp)
      have hw_ws : w ∉ ws := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
        exact fun h ↦ hnd.1 (Or.inl h)
      have hw_anc : w ∉ anc := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
        exact fun h ↦ hnd.1 (Or.inr h)
      have hSpecL := hspec.subinterval (lo' := offset) (hi' := offset + 2 ^ ws.length)
        (le_refl _) (by omega)
      have hSpecR := hspec.subinterval (lo' := offset + 2 ^ ws.length)
        (hi' := offset + 2 ^ ws.length + (L - 2 ^ ws.length)) (by omega) (by omega)
      have hCL := realizesOn_controlledUnaryIter offset (2 ^ ws.length) w ws anc body Inv phase act
        hSpecL Nat.one_le_two_pow (le_refl _) hclog_left hnd hR
      have hCR := realizesOn_controlledUnaryIter (offset + 2 ^ ws.length) (L - 2 ^ ws.length)
        w ws anc body Inv phase act hSpecR (by omega) hL_right_le hclog_right hnd hR
      have hUpd : ∀ (x : Fin n → Bool) (b : Bool), ∀ i, i ∉ R → x i = Function.update x w b i :=
        fun x b i hi ↦ (Function.update_of_ne (by rintro rfl; exact hi hwR) b x).symm
      have hBr := realizesOn_branchUncontrolled (R := R) hwR
        (P := fun x ↦ Inv x ∧ (∀ a ∈ anc, x a = false) ∧ natOfMSB x (w :: ws) < L) hCL hCR
        (fun x hx ↦ ⟨hspec.inv_congr x _ (hUpd x _) hx.1,
          fun a ha ↦ by
            rw [Function.update_of_ne (by rintro rfl; exact hw_anc ha)]
            exact hx.2.1 a ha,
          fun _ ↦ natOfMSB_lt _ _⟩)
        (fun _ _ _ ↦ by simp)
        (fun x hx _ i hi ↦ by
          simp only [Function.update_self, ↓reduceIte]
          exact hspec.act_mem _ (by omega)
            (by have := natOfMSB_lt (Function.update x w true) ws; omega) _
            (hspec.inv_congr x _ (hUpd x true) hx.1) i hi)
        (fun x hx ↦ by
          let x₁ := Function.update x w (!x w)
          have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
          let x₂ := if x₁ w = true then act (offset + natOfMSB x₁ ws) x₁ else x₁
          have hInv2 : Inv x₂ := by
            change Inv (if x₁ w = true then act (offset + natOfMSB x₁ ws) x₁ else x₁)
            split_ifs with h1w
            · exact hspec.act_inv _ (by omega) (by have := natOfMSB_lt x₁ ws; omega) x₁ hInv1
            · exact hInv1
          have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
            change (if x₁ w = true then act (offset + natOfMSB x₁ ws) x₁ else x₁) i = x₁ i
            split_ifs with h1w
            · exact hspec.act_mem _ (by omega) (by have := natOfMSB_lt x₁ ws; omega) x₁ hInv1 i hi
            · rfl
          change Inv (Function.update x₂ w (!x₂ w)) ∧
            (∀ a ∈ anc, Function.update x₂ w (!x₂ w) a = false) ∧
            (Function.update x₂ w (!x₂ w) w = true →
              natOfMSB (Function.update x₂ w (!x₂ w)) ws < L - 2 ^ ws.length)
          refine ⟨hspec.inv_congr x₂ _ (hUpd x₂ _) hInv2, fun a ha ↦ ?_, fun h3w ↦ ?_⟩
          · have hne : a ≠ w := fun h ↦ hw_anc (h ▸ ha)
            rw [Function.update_of_ne hne, hx2R a (hR a (by simp [ha]))]
            simp only [x₁, Function.update_of_ne hne]
            exact hx.2.1 a ha
          · have hx3w : (Function.update x₂ w (!x₂ w)) w = x w := by
              rw [Function.update_self, hx2R w hwR]; simp [x₁]
            have hxw : x w = true := hx3w ▸ h3w
            have hnat : natOfMSB (Function.update x₂ w (!x₂ w)) ws = natOfMSB x ws :=
              natOfMSB_congr fun u hu ↦ by
                have hne : u ≠ w := fun h ↦ hw_ws (h ▸ hu)
                rw [Function.update_of_ne hne, hx2R u (hR u (by simp [hu]))]
                simp [x₁, Function.update_of_ne hne]
            have hlt_all := hx.2.2
            rw [natOfMSB_cons, hxw] at hlt_all
            simp only [↓reduceIte] at hlt_all
            omega)
        (fun _ _ _ ↦ by simp)
      refine hBr.congr ?_ ?_
      · intro x hx
        cases hxw : x w
        · simp only [↓reduceIte, Function.update_self, natOfMSB_cons, hxw, Bool.false_eq_true,
            zero_add, natOfMSB_update_of_not_mem x hw_ws true]
          exact hspec.phase_congr _ (by omega) (by have := natOfMSB_lt x ws; omega) _ x
            fun i hi ↦ (hUpd x true i hi).symm
        · simp [natOfMSB_cons, hxw, Nat.add_assoc]
      · intro x hx
        cases hxw : x w
        · simp only [↓reduceIte, Function.update_self, natOfMSB_cons, hxw, Bool.false_eq_true,
            zero_add, natOfMSB_update_of_not_mem x hw_ws true]
          exact update_act_update_eq hwR hspec (by omega) (by have := natOfMSB_lt x ws; omega)
            hx.1 hxw
        · simp [natOfMSB_cons, hxw, Nat.add_assoc]

/-! ### Positive-index unary iteration over `{1, ..., 2^k - 1}` (skipping `0`) -/

/-- Controlled unary iteration over positive indices `{1, ..., 2^k - 1}` on `k ≥ 1` address wires
(acting as the identity when the address is `0` or `c = false`), using `2^k - 1` Toffolis and `k`
clean ancillas. -/
def controlledUnaryIterPos {n : ℕ} :
    Fin n → List (Fin n) → List (Fin n) → (ℕ → Fin n → AdaptiveCircuit n) → AdaptiveCircuit n
  | _, [], _, _ => []
  | c, [w], a :: _, body =>
    if h : c ≠ w ∧ c ≠ a ∧ w ≠ a then
      computeAnd c true w true a h.1 h.2.1 h.2.2 ++
      body 1 a ++
      uncomputeAnd c true w true a h.1
    else []
  | c, w :: w' :: ws, a :: rest, body =>
    if h : c ≠ w ∧ c ≠ a ∧ w ≠ a then
      computeAnd c true w false a h.1 h.2.1 h.2.2 ++
      controlledUnaryIterPos a (w' :: ws) rest body ++
      [.cnot c a h.2.1] ++
      controlledUnaryIter (2 ^ (w' :: ws).length) (2 ^ (w' :: ws).length) a (w' :: ws) rest body ++
      uncomputeAnd c true w true a h.1
    else []
  | _, _ :: _, [], _ => []

private theorem controlledUnaryIterPos_single {n : ℕ} (c w a : Fin n) (rest : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n) (hnd : c ≠ w ∧ c ≠ a ∧ w ≠ a) :
    controlledUnaryIterPos c [w] (a :: rest) body =
      computeAnd c true w true a hnd.1 hnd.2.1 hnd.2.2 ++
      body 1 a ++
      uncomputeAnd c true w true a hnd.1 := by
  conv_lhs => unfold controlledUnaryIterPos
  simp [hnd]

private theorem controlledUnaryIterPos_step {n : ℕ} (c w w' a : Fin n) (ws' rest : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n) (hnd : c ≠ w ∧ c ≠ a ∧ w ≠ a) :
    controlledUnaryIterPos c (w :: w' :: ws') (a :: rest) body =
      computeAnd c true w false a hnd.1 hnd.2.1 hnd.2.2 ++
      controlledUnaryIterPos a (w' :: ws') rest body ++
      [.cnot c a hnd.2.1] ++
      controlledUnaryIter (2 ^ (w' :: ws').length) (2 ^ (w' :: ws').length) a (w' :: ws') rest
        body ++
      uncomputeAnd c true w true a hnd.1 := by
  conv_lhs => unfold controlledUnaryIterPos
  simp [hnd]

/-- Exact Toffoli count of `controlledUnaryIterPos`: `(2^k - 1)` unary-iteration Toffolis plus
the sum of body costs for `r ∈ {1, ..., 2^k - 1}`. -/
theorem toffoliCount_controlledUnaryIterPos {n : ℕ} {R : Finset (Fin n)}
    (c : Fin n) (addr anc : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n) (bodyCost : ℕ → ℕ)
    (haddr : 1 ≤ addr.length) (hanc : addr.length ≤ anc.length)
    (hnd : (c :: addr ++ anc).Nodup)
    (hR : ∀ u ∈ c :: addr ++ anc, u ∈ R)
    (hcost : ∀ r, 1 ≤ r → r < 2 ^ addr.length → ∀ w ∈ R, toffoliCount (body r w) = bodyCost r) :
    toffoliCount (controlledUnaryIterPos c addr anc body) =
      (2 ^ addr.length - 1) + ∑ r ∈ Finset.Ico 1 (2 ^ addr.length), bodyCost r := by
  induction addr generalizing c anc with
  | nil => simp at haddr
  | cons w ws ih =>
    cases anc with
    | nil => simp at hanc
    | cons a rest =>
      obtain ⟨hnd', hnd_sub, _, _⟩ := nodup_head_sub hnd
      cases ws with
      | nil =>
        rw [controlledUnaryIterPos_single c w a rest body hnd']
        have haR : a ∈ R := hR a (by simp)
        simp only [toffoliCount_append, toffoliCount_computeAnd, toffoliCount_uncomputeAnd,
          add_zero, List.length_singleton, pow_one, hcost 1 (le_refl _) (by simp) a haR]
        have hIco : Finset.Ico 1 2 = {1} := by decide
        rw [hIco, Finset.sum_singleton]
      | cons w' ws' =>
        rw [controlledUnaryIterPos_step c w w' a ws' rest body hnd']
        have hR_sub : ∀ u ∈ a :: (w' :: ws') ++ rest, u ∈ R := fun u hu ↦ by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
          refine hR u ?_
          simp only [List.cons_append, List.mem_cons, List.mem_append]
          tauto
        simp only [List.length_cons] at hanc
        have hLeft := ih a rest (by simp) (by simp; omega) hnd_sub hR_sub
          (fun r hr1 hr2 ↦ hcost r hr1 (by simp only [List.length_cons, pow_succ'] at hr2 ⊢; omega))
        have hclog_right : Nat.clog 2 (2 ^ (w' :: ws').length) ≤ rest.length := by
          rw [Nat.clog_pow _ _ (by omega)]; simp; omega
        have hRight := toffoliCount_controlledUnaryIter (R := R) (2 ^ (w' :: ws').length)
          (2 ^ (w' :: ws').length) a (w' :: ws') rest body bodyCost Nat.one_le_two_pow
          (le_refl _) hclog_right hnd_sub hR_sub (fun r hr1 hr2 ↦
            hcost r (by have := Nat.one_le_two_pow (n := (w' :: ws').length); omega)
              (by simp only [List.length_cons, pow_succ'] at hr2 ⊢; omega))
        simp only [toffoliCount_append, toffoliCount_computeAnd, toffoliCount_uncomputeAnd,
          toffoliCount_cons, toffoliCount_nil, opToffoliCount_cnot, add_zero, hLeft, hRight]
        set m := (w' :: ws').length
        have hpow_ge2 : 2 ≤ 2 ^ m := by
          have : 1 ≤ m := by simp [m]
          exact Nat.le_self_pow (by omega) 2
        have hsplit : ∑ r ∈ Finset.Ico 1 (2 ^ (m + 1)), bodyCost r =
            (∑ r ∈ Finset.Ico 1 (2 ^ m), bodyCost r) +
            ∑ j ∈ Finset.range (2 ^ m), bodyCost (2 ^ m + j) := by
          have h1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; omega
          rw [h1, ← Finset.sum_Ico_consecutive (f := bodyCost) (n := 2 ^ m)
            (by omega) (Nat.le_add_right _ _)]
          congr 1
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
        have hlen : (w :: w' :: ws').length = m + 1 := rfl
        rw [hlen, hsplit, pow_succ']
        omega

/-- Deterministic realization of `controlledUnaryIterPos` over `{1, ..., 2^k - 1}`. -/
theorem realizesOn_controlledUnaryIterPos {n : ℕ} {R : Finset (Fin n)}
    (c : Fin n) (addr anc : List (Fin n))
    (body : ℕ → Fin n → AdaptiveCircuit n)
    (Inv : (Fin n → Bool) → Prop) (phase : ℕ → (Fin n → Bool) → ℂ)
    (act : ℕ → (Fin n → Bool) → (Fin n → Bool))
    (hspec : UnaryBodySpec R body Inv phase act 1 (2 ^ addr.length))
    (haddr : 1 ≤ addr.length) (hanc : addr.length ≤ anc.length)
    (hnd : (c :: addr ++ anc).Nodup)
    (hR : ∀ u ∈ c :: addr ++ anc, u ∈ R) :
    RealizesOn (controlledUnaryIterPos c addr anc body)
      (fun x ↦ Inv x ∧ ∀ a ∈ anc, x a = false)
      (fun x ↦ if x c = true ∧ 0 < natOfMSB x addr then phase (natOfMSB x addr) x else 1)
      (fun x ↦ if x c = true ∧ 0 < natOfMSB x addr then act (natOfMSB x addr) x else x) := by
  induction addr generalizing c anc with
  | nil => simp at haddr
  | cons w ws ih =>
    cases anc with
    | nil => simp at hanc
    | cons a rest =>
      obtain ⟨hnd', hnd_sub, ha_ws, ha_rest⟩ := nodup_head_sub hnd
      have haR : a ∈ R := hR a (by simp)
      have hcR : c ∈ R := hR c (by simp)
      have hwR : w ∈ R := hR w (by simp)
      have hUpd : ∀ (x : Fin n → Bool) (b : Bool), ∀ i, i ∉ R → x i = Function.update x a b i :=
        fun x b i hi ↦ (Function.update_of_ne (by rintro rfl; exact hi haR) b x).symm
      cases ws with
      | nil =>
        rw [controlledUnaryIterPos_single c w a rest body hnd']
        have h1 := realizesOn_computeAnd c true w true a hnd'.1 hnd'.2.1 hnd'.2.2
          (fun x ↦ Inv x ∧ ∀ u ∈ a :: rest, x u = false)
        have h2 := hspec.realizes 1 (le_refl _) (by simp) a haR
        have h3 := realizesOn_uncomputeAnd c true w true a hnd'.1 hnd'.2.1 hnd'.2.2
        have h12 := h1.append h2 (fun x hx ↦ hspec.inv_congr x _ (hUpd x _) hx.1)
        have h123 := h12.append h3 (fun x hx ↦ by
          let x₁ := Function.update x a (x a ^^ ((x c == true) && (x w == true)))
          have hxa : x a = false := hx.2 a (List.mem_cons_self ..)
          have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
          let x₂ := if x₁ a = true then act 1 x₁ else x₁
          have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
            change (if x₁ a = true then act 1 x₁ else x₁) i = x₁ i
            split_ifs with h1a
            · exact hspec.act_mem 1 (le_refl _) (by simp) x₁ hInv1 i hi
            · rfl
          change x₂ a = ((x₂ c == true) && (x₂ w == true))
          rw [hx2R a haR, hx2R c hcR, hx2R w hwR]
          simp [x₁, hxa, hnd'.2.1, hnd'.2.2])
        refine h123.congr ?_ ?_
        · intro x hx
          have hxa : x a = false := hx.2 a (List.mem_cons_self ..)
          change 1 * (if Function.update x a _ a = true then phase 1 _ else 1) * 1 = _
          simp only [one_mul, mul_one, natOfMSB_cons, natOfMSB_nil, List.length_nil, pow_zero,
            add_zero, hxa]
          cases hxc : x c <;> cases hxw : x w
          · simp
          · simp
          · simp
          · simp only [BEq.rfl, Bool.and_self, Bool.bne_true, Bool.not_false,
              Function.update_self, ↓reduceIte, Order.lt_one_iff, and_self]
            exact hspec.phase_congr 1 (le_refl _) (by simp) _ x fun i hi ↦ (hUpd x true i hi).symm
        · intro x hx
          have hxa : x a = false := hx.2 a (List.mem_cons_self ..)
          change Function.update (if Function.update x a _ a = true then act 1 _ else _) a false = _
          simp only [natOfMSB_cons, natOfMSB_nil, List.length_nil, pow_zero, add_zero, hxa]
          cases hxc : x c <;> cases hxw : x w
          · simp [update_eq_self_of_eq x a false hxa]
          · simp [update_eq_self_of_eq x a false hxa]
          · simp [update_eq_self_of_eq x a false hxa]
          · simp only [Function.update_self, beq_self_eq_true, Bool.and_self, Bool.false_xor,
              ↓reduceIte, Nat.zero_lt_one, and_self]
            exact update_act_update_eq haR hspec (le_refl _) (by simp) hx.1 hxa
      | cons w' ws' =>
        rw [controlledUnaryIterPos_step c w w' a ws' rest body hnd']
        have hR_sub : ∀ u ∈ a :: (w' :: ws') ++ rest, u ∈ R := fun u hu ↦ by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hu
          refine hR u ?_
          simp only [List.cons_append, List.mem_cons, List.mem_append]
          tauto
        simp only [List.length_cons] at hanc
        set ws := w' :: ws'
        have hSpecL := hspec.subinterval (lo' := 1) (hi' := 2 ^ ws.length)
          (le_refl _) (by simp only [List.length_cons, pow_succ']; omega)
        have hSpecR := hspec.subinterval (lo' := 2 ^ ws.length)
          (hi' := 2 ^ ws.length + 2 ^ ws.length)
          Nat.one_le_two_pow (by simp only [List.length_cons, pow_succ']; omega)
        have hclog_right : Nat.clog 2 (2 ^ ws.length) ≤ rest.length := by
          rw [Nat.clog_pow _ _ (by omega)]; simp only [ws, List.length_cons] at hanc ⊢; omega
        have hCL := ih a rest hSpecL (by simp [ws])
          (by simp only [ws, List.length_cons] at hanc ⊢; omega) hnd_sub hR_sub
        have hCR := realizesOn_controlledUnaryIter (2 ^ ws.length) (2 ^ ws.length) a ws rest
          body Inv phase act hSpecR Nat.one_le_two_pow (le_refl _) hclog_right hnd_sub hR_sub
        have hBr := realizesOn_branchControlled (R := R) hnd'.1 hnd'.2.1 hnd'.2.2 hcR hwR haR
          (P := fun x ↦ Inv x ∧ ∀ u ∈ a :: rest, x u = false)
          (fun x hx ↦ hx.2 a (List.mem_cons_self ..)) hCL hCR
          (fun x hx ↦ ⟨hspec.inv_congr x _ (hUpd x _) hx.1,
            fun u hu ↦ by
              rw [Function.update_of_ne (by rintro rfl; exact ha_rest hu)]
              exact hx.2 u (List.mem_cons_of_mem _ hu)⟩)
          (fun x hx _ ↦ by simp [hx.2 a (List.mem_cons_self ..)])
          (fun x hx _ _ i hi ↦ by
            simp only [Function.update_self, true_and]
            split_ifs with hpos
            · exact hSpecL.act_mem _ hpos (natOfMSB_lt _ ws) _
                (hspec.inv_congr x _ (hUpd x true) hx.1) i hi
            · rfl)
          (fun x hx ↦ by
            let x₁ := Function.update x a (x c && !x w)
            have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
            let x₂ := if x₁ a = true ∧ 0 < natOfMSB x₁ ws then act (natOfMSB x₁ ws) x₁ else x₁
            have hInv2 : Inv x₂ := by
              change Inv (if x₁ a = true ∧ 0 < natOfMSB x₁ ws then act (natOfMSB x₁ ws) x₁ else x₁)
              split_ifs with h2c
              · exact hSpecL.act_inv _ h2c.2 (natOfMSB_lt x₁ ws) x₁ hInv1
              · exact hInv1
            have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
              change (if x₁ a = true ∧ 0 < natOfMSB x₁ ws then
                act (natOfMSB x₁ ws) x₁ else x₁) i = x₁ i
              split_ifs with h2c
              · exact hSpecL.act_mem _ h2c.2 (natOfMSB_lt x₁ ws) x₁ hInv1 i hi
              · rfl
            change Inv (Function.update x₂ a (x₂ a ^^ x₂ c)) ∧
              (∀ u ∈ rest, Function.update x₂ a (x₂ a ^^ x₂ c) u = false) ∧
              (Function.update x₂ a (x₂ a ^^ x₂ c) a = true →
                natOfMSB (Function.update x₂ a (x₂ a ^^ x₂ c)) ws < 2 ^ ws.length)
            refine ⟨hspec.inv_congr x₂ _ (hUpd x₂ _) hInv2, fun u hu ↦ ?_,
              fun _ ↦ natOfMSB_lt _ _⟩
            have hne : u ≠ a := fun h ↦ ha_rest (h ▸ hu)
            rw [Function.update_of_ne hne, hx2R u (hR_sub u (by simp [hu]))]
            simp only [x₁, Function.update_of_ne hne]
            exact hx.2 u (List.mem_cons_of_mem _ hu))
          (fun x hx h ↦ by
            dsimp only
            let x₁ := Function.update x a (x c && !x w)
            have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
            let x₂ := if x₁ a = true ∧ 0 < natOfMSB x₁ ws then act (natOfMSB x₁ ws) x₁ else x₁
            have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
              change (if x₁ a = true ∧ 0 < natOfMSB x₁ ws then
                act (natOfMSB x₁ ws) x₁ else x₁) i = x₁ i
              split_ifs with h2c
              · exact hSpecL.act_mem _ h2c.2 (natOfMSB_lt x₁ ws) x₁ hInv1 i hi
              · rfl
            have h3a : (Function.update x₂ a (x₂ a ^^ x₂ c)) a = false := by
              rw [Function.update_self, hx2R a haR, hx2R c hcR]
              simp only [x₁, Function.update_self, Function.update_of_ne hnd'.2.1]
              cases hxc : x c <;> cases hxw : x w <;> simp [hxc, hxw] at h ⊢
            change (if Function.update x₂ a (x₂ a ^^ x₂ c) a = true then _ else 1) = 1 ∧
              (if Function.update x₂ a (x₂ a ^^ x₂ c) a = true then _ else _) = _
            rw [h3a]; simp)
          (fun x hx _ _ i hi ↦ by
            simp only [Function.update_self, ↓reduceIte]
            have hlt3 := natOfMSB_lt (Function.update x a true) ws
            exact hSpecR.act_mem _ (by omega) (by omega) _
              (hspec.inv_congr x _ (hUpd x true) hx.1) i hi)
        refine hBr.congr ?_ ?_
        · intro x hx
          cases hxc : x c
          · simp
          · cases hxw : x w
            · simp only [↓reduceIte, Function.update_self, true_and, natOfMSB_cons, hxw,
                Bool.false_eq_true, zero_add, natOfMSB_update_of_not_mem x ha_ws true]
              split_ifs with hpos
              · exact hSpecL.phase_congr _ hpos (natOfMSB_lt x ws) _ x
                  fun i hi ↦ (hUpd x true i hi).symm
              · rfl
            · have hpos : 0 < 2 ^ ws.length + natOfMSB x ws := by
                have := Nat.one_le_two_pow (n := ws.length); omega
              simp only [Bool.true_eq_false, ↓reduceIte, Function.update_self, natOfMSB_cons, hxw,
                natOfMSB_update_of_not_mem x ha_ws true, hpos, and_self]
              exact hSpecR.phase_congr _ (by omega) (by have := natOfMSB_lt x ws; omega) _ x
                fun i hi ↦ (hUpd x true i hi).symm
        · intro x hx
          cases hxc : x c
          · simp
          · cases hxw : x w
            · simp only [↓reduceIte, Function.update_self, true_and, natOfMSB_cons, hxw,
                Bool.false_eq_true, zero_add, natOfMSB_update_of_not_mem x ha_ws true]
              by_cases hpos : 0 < natOfMSB x ws
              · simp only [hpos, ↓reduceIte]
                exact update_act_update_eq haR hSpecL hpos (natOfMSB_lt x ws) hx.1
                  (hx.2 a (List.mem_cons_self ..))
              · simp [hpos, update_eq_self_of_eq x a false (hx.2 a (List.mem_cons_self ..))]
            · have hpos : 0 < 2 ^ ws.length + natOfMSB x ws := by
                have := Nat.one_le_two_pow (n := ws.length); omega
              simp only [Bool.true_eq_false, ↓reduceIte, Function.update_self, natOfMSB_cons, hxw,
                natOfMSB_update_of_not_mem x ha_ws true, hpos, and_self]
              exact update_act_update_eq haR hSpecR (by omega)
                (by have := natOfMSB_lt x ws; omega) hx.1 (hx.2 a (List.mem_cons_self ..))

/-- Uncontrolled unary iteration over positive indices `{1, ..., 2^k - 1}` on `k ≥ 1` address
wires (acting as the identity when the address is `0`), using `2^k - 2` Toffolis and `k - 1`
clean ancillas. -/
def uncontrolledUnaryIterPos {n : ℕ} :
    List (Fin n) → List (Fin n) → (ℕ → Fin n → AdaptiveCircuit n) → AdaptiveCircuit n
  | [], _, _ => []
  | [w], _, body => body 1 w
  | w :: w' :: ws, anc, body =>
    [.x w] ++
    controlledUnaryIterPos w (w' :: ws) anc body ++
    [.x w] ++
    controlledUnaryIter (2 ^ (w' :: ws).length) (2 ^ (w' :: ws).length) w (w' :: ws) anc body

/-- Exact Toffoli count of `uncontrolledUnaryIterPos`: `(2^k - 2)` unary-iteration Toffolis plus
the sum of body costs over `r ∈ {1, ..., 2^k - 1}`. -/
theorem toffoliCount_uncontrolledUnaryIterPos {n : ℕ} {R : Finset (Fin n)}
    (addr anc : List (Fin n)) (body : ℕ → Fin n → AdaptiveCircuit n) (bodyCost : ℕ → ℕ)
    (haddr : 1 ≤ addr.length) (hanc : addr.length - 1 ≤ anc.length)
    (hnd : (addr ++ anc).Nodup) (hR : ∀ u ∈ addr ++ anc, u ∈ R)
    (hcost : ∀ r, 1 ≤ r → r < 2 ^ addr.length → ∀ w ∈ R, toffoliCount (body r w) = bodyCost r) :
    toffoliCount (uncontrolledUnaryIterPos addr anc body) =
      (2 ^ addr.length - 2) + ∑ r ∈ Finset.Ico 1 (2 ^ addr.length), bodyCost r := by
  cases addr with
  | nil => simp at haddr
  | cons w ws =>
    cases ws with
    | nil =>
      simp only [uncontrolledUnaryIterPos]
      have hwR : w ∈ R := hR w (by simp)
      simp only [List.length_singleton, pow_one, Nat.sub_self, zero_add,
        hcost 1 (le_refl _) (by simp) w hwR]
      have hIco : Finset.Ico 1 2 = {1} := by decide
      rw [hIco, Finset.sum_singleton]
    | cons w' ws' =>
      simp only [uncontrolledUnaryIterPos]
      set rest := w' :: ws'
      simp only [List.length_cons] at hanc
      have hLeft := toffoliCount_controlledUnaryIterPos (R := R) w rest anc body bodyCost
        (by simp [rest]) (by omega) hnd hR
        (fun r hr1 hr2 ↦ hcost r hr1 (by simp only [List.length_cons, pow_succ'] at hr2 ⊢; omega))
      have hclog_right : Nat.clog 2 (2 ^ rest.length) ≤ anc.length := by
        rw [Nat.clog_pow _ _ (by omega)]; omega
      have hRight := toffoliCount_controlledUnaryIter (R := R) (2 ^ rest.length) (2 ^ rest.length)
        w rest anc body bodyCost Nat.one_le_two_pow (le_refl _) hclog_right hnd hR
        (fun r hr1 hr2 ↦ hcost r (by have := Nat.one_le_two_pow (n := rest.length); omega)
          (by simp only [List.length_cons, pow_succ']; omega))
      simp only [toffoliCount_append, toffoliCount_cons, toffoliCount_nil, opToffoliCount_x,
        zero_add, add_zero, hLeft, hRight]
      set m := rest.length
      have hpow_ge2 : 2 ≤ 2 ^ m := by
        have : 1 ≤ m := by simp [m, rest]
        exact Nat.le_self_pow (by omega) 2
      have hsplit : ∑ r ∈ Finset.Ico 1 (2 ^ (m + 1)), bodyCost r =
          (∑ r ∈ Finset.Ico 1 (2 ^ m), bodyCost r) +
          ∑ j ∈ Finset.range (2 ^ m), bodyCost (2 ^ m + j) := by
        have h1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ']; omega
        have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hle2 : 2 ^ m ≤ 2 ^ m + 2 ^ m := Nat.le_add_right _ _
        rw [h1, ← Finset.sum_Ico_consecutive (f := bodyCost) h1le hle2]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hlen : (w :: rest).length = m + 1 := rfl
      rw [hlen, hsplit, pow_succ']
      omega

/-- Deterministic realization of `uncontrolledUnaryIterPos` over `{1, ..., 2^k - 1}`:
acts as `(phase r, act r)` when `r = natOfMSB x addr > 0`, and as the identity when `r = 0`. -/
theorem realizesOn_uncontrolledUnaryIterPos {n : ℕ} {R : Finset (Fin n)}
    (addr anc : List (Fin n)) (body : ℕ → Fin n → AdaptiveCircuit n)
    (Inv : (Fin n → Bool) → Prop) (phase : ℕ → (Fin n → Bool) → ℂ)
    (act : ℕ → (Fin n → Bool) → (Fin n → Bool))
    (hspec : UnaryBodySpec R body Inv phase act 1 (2 ^ addr.length))
    (haddr : 1 ≤ addr.length) (hanc : addr.length - 1 ≤ anc.length)
    (hnd : (addr ++ anc).Nodup) (hR : ∀ u ∈ addr ++ anc, u ∈ R) :
    RealizesOn (uncontrolledUnaryIterPos addr anc body)
      (fun x ↦ Inv x ∧ ∀ a ∈ anc, x a = false)
      (fun x ↦ if 0 < natOfMSB x addr then phase (natOfMSB x addr) x else 1)
      (fun x ↦ if 0 < natOfMSB x addr then act (natOfMSB x addr) x else x) := by
  cases addr with
  | nil => simp at haddr
  | cons w ws =>
    cases ws with
    | nil =>
      simp only [uncontrolledUnaryIterPos]
      have h1 := hspec.realizes 1 (le_refl _) (by simp) w (hR w (by simp))
      refine (h1.mono fun x hx ↦ hx.1).congr ?_ ?_
      · intro x _
        simp only [natOfMSB_cons, natOfMSB_nil, List.length_nil, pow_zero, add_zero]
        cases x w <;> simp
      · intro x _
        simp only [natOfMSB_cons, natOfMSB_nil, List.length_nil, pow_zero, add_zero]
        cases x w <;> simp
    | cons w' ws' =>
      simp only [uncontrolledUnaryIterPos]
      set rest := w' :: ws'
      simp only [List.length_cons] at hanc
      have hwR : w ∈ R := hR w (by simp)
      have hw_rest : w ∉ rest := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
        exact fun h ↦ hnd.1 (Or.inl h)
      have hw_anc : w ∉ anc := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
        exact fun h ↦ hnd.1 (Or.inr h)
      have hSpecL := hspec.subinterval (lo' := 1) (hi' := 2 ^ rest.length)
        (le_refl _) (by simp only [List.length_cons, pow_succ']; omega)
      have hSpecR := hspec.subinterval (lo' := 2 ^ rest.length)
        (hi' := 2 ^ rest.length + 2 ^ rest.length)
        Nat.one_le_two_pow (by simp only [List.length_cons, pow_succ']; omega)
      have hclog_right : Nat.clog 2 (2 ^ rest.length) ≤ anc.length := by
        rw [Nat.clog_pow _ _ (by omega)]; omega
      have hCL := realizesOn_controlledUnaryIterPos w rest anc body Inv phase act
        hSpecL (by simp [rest]) (by omega) hnd hR
      have hCR := realizesOn_controlledUnaryIter (2 ^ rest.length) (2 ^ rest.length) w rest anc
        body Inv phase act hSpecR Nat.one_le_two_pow (le_refl _) hclog_right hnd hR
      have hUpd : ∀ (x : Fin n → Bool) (b : Bool), ∀ i, i ∉ R → x i = Function.update x w b i :=
        fun x b i hi ↦ (Function.update_of_ne (by rintro rfl; exact hi hwR) b x).symm
      have hBr := realizesOn_branchUncontrolled (R := R) hwR
        (P := fun x ↦ Inv x ∧ ∀ a ∈ anc, x a = false) hCL hCR
        (fun x hx ↦ ⟨hspec.inv_congr x _ (hUpd x _) hx.1,
          fun a ha ↦ by
            rw [Function.update_of_ne (by rintro rfl; exact hw_anc ha)]
            exact hx.2 a ha⟩)
        (fun _ _ _ ↦ by simp)
        (fun x hx _ i hi ↦ by
          simp only [Function.update_self, true_and]
          split_ifs with hpos
          · exact hSpecL.act_mem _ hpos (natOfMSB_lt _ rest) _
              (hspec.inv_congr x _ (hUpd x true) hx.1) i hi
          · rfl)
        (fun x hx ↦ by
          let x₁ := Function.update x w (!x w)
          have hInv1 : Inv x₁ := hspec.inv_congr x x₁ (hUpd x _) hx.1
          let x₂ := if x₁ w = true ∧ 0 < natOfMSB x₁ rest then act (natOfMSB x₁ rest) x₁ else x₁
          have hInv2 : Inv x₂ := by
            change Inv (if x₁ w = true ∧ 0 < natOfMSB x₁ rest then
              act (natOfMSB x₁ rest) x₁ else x₁)
            split_ifs with h2c
            · exact hSpecL.act_inv _ h2c.2 (natOfMSB_lt x₁ rest) x₁ hInv1
            · exact hInv1
          have hx2R : ∀ i ∈ R, x₂ i = x₁ i := fun i hi ↦ by
            change (if x₁ w = true ∧ 0 < natOfMSB x₁ rest then
              act (natOfMSB x₁ rest) x₁ else x₁) i = x₁ i
            split_ifs with h2c
            · exact hSpecL.act_mem _ h2c.2 (natOfMSB_lt x₁ rest) x₁ hInv1 i hi
            · rfl
          change Inv (Function.update x₂ w (!x₂ w)) ∧
            (∀ a ∈ anc, Function.update x₂ w (!x₂ w) a = false) ∧
            (Function.update x₂ w (!x₂ w) w = true →
              natOfMSB (Function.update x₂ w (!x₂ w)) rest < 2 ^ rest.length)
          refine ⟨hspec.inv_congr x₂ _ (hUpd x₂ _) hInv2, fun a ha ↦ ?_,
            fun _ ↦ natOfMSB_lt _ _⟩
          have hne : a ≠ w := fun h ↦ hw_anc (h ▸ ha)
          rw [Function.update_of_ne hne, hx2R a (hR a (by simp [ha]))]
          simp only [x₁, Function.update_of_ne hne]
          exact hx.2 a ha)
        (fun _ _ _ ↦ by simp)
      refine hBr.congr ?_ ?_
      · intro x hx
        cases hxw : x w
        · simp only [↓reduceIte, Function.update_self, true_and, natOfMSB_cons, hxw,
            Bool.false_eq_true, zero_add, natOfMSB_update_of_not_mem x hw_rest true]
          split_ifs with hpos
          · exact hSpecL.phase_congr _ hpos (natOfMSB_lt x rest) _ x
              fun i hi ↦ (hUpd x true i hi).symm
          · rfl
        · have hpos : 0 < 2 ^ rest.length + natOfMSB x rest := by
            have := Nat.one_le_two_pow (n := rest.length); omega
          simp [natOfMSB_cons, hxw, hpos]
      · intro x hx
        cases hxw : x w
        · simp only [↓reduceIte, Function.update_self, true_and, natOfMSB_cons, hxw,
            Bool.false_eq_true, zero_add, natOfMSB_update_of_not_mem x hw_rest true]
          by_cases hpos : 0 < natOfMSB x rest
          · simp only [hpos, ↓reduceIte]
            exact update_act_update_eq hwR hSpecL hpos (natOfMSB_lt x rest) hx.1 hxw
          · simp [hpos, update_eq_self_of_eq x w false hxw]
        · have hpos : 0 < 2 ^ rest.length + natOfMSB x rest := by
            have := Nat.one_le_two_pow (n := rest.length); omega
          simp [natOfMSB_cons, hxw, hpos]

end Papers.arxiv_2605_20334
