module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Schrottenloher, "Optimized Point
   Addition Circuits for Elliptic Curve Discrete Logarithms", arXiv:2606.02235,
   https://arxiv.org/abs/2606.02235. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02235.Defs
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Section 2: High-Level Structure and Reversible Point Addition (`arXiv:2606.02235`)

Formalizes Section 2 (`sec:high-level`, `main.tex:258-355`) of André Schrottenloher,
*Optimized Point Addition Circuits for Elliptic Curve Discrete Logarithms* (`arXiv:2606.02235`):

- Unified affine representation $(x, y, b) \in \mathbb{F}_q \times \mathbb{F}_q \times \{0, 1\}$
  for points on short Weierstrass curves $y^2 = x^3 + ax + b$ (`main.tex:267`).
- Windowed base-$2^w$ decomposition of scalar point multiplication
  $[u]P + [v]Q = \sum_{i=0}^{\ell-1} [u_i]([2^{iw}]P) + \sum_{i=0}^{\ell-1} [v_i]([2^{iw}]Q)$
  (`main.tex:292-309`, Equations (2)–(5)) and the `secp256k1` count of 28 windowed additions
  (`main.tex:354`).
- Algorithm 1 (`algo:point-addition`, `main.tex:324-350`): exact 17-step reversible windowed point
  addition circuit (from Gouzien et al. 2023, modified to handle $i = 0$ / addition of
  $\mathcal{O}$), proved faithful to the Mathlib group law on `WeierstrassCurve.Affine.Point`,
  lifted to a genuine unitary operator `pointAdditionUnitary`, and accompanied by a concrete
  non-degenerate witness on $y^2 = x^3 + 7$ over $\mathbb{F}_{251}$.

## Main definitions

* `Papers.arxiv_2606_02235.toUnifiedAffine`: injective encoding of `W.Point` into
  `F × F × Bool`.
* `Papers.arxiv_2606_02235.windowDigit`, `windowTable`, `runWindowedAdditions`: windowed
  decomposition and sequential windowed point addition.
* `Papers.arxiv_2606_02235.pointAdditionCore`: literal algebraic steps 1–17 of Algorithm 1.
* `Papers.arxiv_2606_02235.PointAddState`, `pointAdditionPerm`, `pointAdditionUnitary`:
  full-state reversible permutation and unitary operator implementing all 17 steps of Algorithm 1
  including temporary lookup registers and control bit uncomputation.

## Main results

* `Papers.arxiv_2606_02235.windowed_point_mul_eq`: Equation (4) (`main.tex:301`).
* `Papers.arxiv_2606_02235.runWindowedAdditions_eq`: reduction of point multiplication to
  $2\ell$ windowed point additions (`main.tex:304-309`).
* `Papers.arxiv_2606_02235.pointAdditionCore_eq_add_of_ne_zero`,
  `pointAdditionCore_eq_self_of_zero`: correctness of Algorithm 1 for both $i \neq 0$ and $i = 0$.
* `Papers.arxiv_2606_02235.pointAdditionPerm_correct_of_ne_zero`,
  `pointAdditionPerm_correct_of_zero`, `pointAdditionUnitary_ket`: full-register correctness,
  clean ancilla uncomputation, and unitary basis-state action of Algorithm 1.
* `Papers.arxiv_2606_02235.pointAddition_witness_251`: unconditional non-degenerate witness on
  $y^2 = x^3 + 7$ over $\mathbb{F}_{251}$.
-/

public section

namespace Papers.arxiv_2606_02235

open Cslib.Quantum

/-! ### Unified affine point representation (`main.tex:267`) -/

/-- Unified affine representation $(x, y, b) \in F \times F \times \{0, 1\}$ mapping the point at
infinity $\mathcal{O}$ to `(0, 0, false)` and an affine point `(x, y)` to `(x, y, true)`
(`main.tex:267`). -/
def toUnifiedAffine {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F} :
    W.Point → F × F × Bool
  | .zero => (0, 0, false)
  | .some x y _ => (x, y, true)

@[simp]
theorem toUnifiedAffine_zero {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F} :
    toUnifiedAffine (0 : W.Point) = (0, 0, false) := by rfl

@[simp]
theorem toUnifiedAffine_some {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F}
    {x y : F} (h : W.Nonsingular x y) :
    toUnifiedAffine (WeierstrassCurve.Affine.Point.some x y h) = (x, y, true) := by rfl

/-- The unified affine encoding `(x, y, b)` uniquely represents every point on `W`. -/
theorem toUnifiedAffine_injective {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F} :
    Function.Injective (@toUnifiedAffine F _ W) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [toUnifiedAffine] at h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => simp [toUnifiedAffine] at h
    | some x₂ y₂ h₂ =>
      simp only [toUnifiedAffine, Prod.mk.injEq, and_true] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

/-! ### Windowed base-$2^w$ decomposition and Shor point multiplication (`main.tex:292-309`) -/

/-- The `i`-th base-$2^w$ digit $u_i = \lfloor u / 2^{iw} \rfloor \bmod 2^w$ (`main.tex:295`). -/
def windowDigit (w u i : ℕ) : ℕ :=
  (u / 2 ^ (i * w)) % 2 ^ w

/-- Every window digit lies strictly below $2^w$. -/
theorem windowDigit_lt (w u i : ℕ) : windowDigit w u i < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- Base-$2^w$ expansion identity $u = \sum_{i=0}^{\ell-1} 2^{iw} u_i$ for $u < 2^{\ell w}$
(`main.tex:295-296`, Equation (3)). -/
theorem sum_windowDigit_mul_pow (w ℓ u : ℕ) (hu : u < 2 ^ (ℓ * w)) :
    ∑ i ∈ Finset.range ℓ, 2 ^ (i * w) * windowDigit w u i = u := by
  induction ℓ generalizing u with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, Nat.lt_one_iff] at hu
    simp [hu]
  | succ ℓ ih =>
    rw [Finset.sum_range_succ']
    have hq : u / 2 ^ w < 2 ^ (ℓ * w) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), ← pow_add, ← Nat.succ_mul]
      exact hu
    have hshift : ∀ k : ℕ, windowDigit w u (k + 1) = windowDigit w (u / 2 ^ w) k := by
      intro k
      simp only [windowDigit, Nat.add_mul, Nat.one_mul, pow_add, Nat.div_div_eq_div_mul,
        mul_comm (2 ^ w)]
    have hsum :
        ∑ k ∈ Finset.range ℓ, 2 ^ ((k + 1) * w) * windowDigit w u (k + 1) =
          2 ^ w * ∑ k ∈ Finset.range ℓ, 2 ^ (k * w) * windowDigit w (u / 2 ^ w) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hshift k, Nat.add_mul, Nat.one_mul, pow_add]
      ring
    rw [hsum, ih (u / 2 ^ w) hq]
    simp only [windowDigit, Nat.zero_mul, pow_zero, Nat.div_one, one_mul]
    exact Nat.div_add_mod u (2 ^ w)

/-- Windowed point multiplication identity (`main.tex:301`, Equation (4)):
$$[u]P + [v]Q = \sum_{i=0}^{\ell-1} [u_i]([2^{iw}]P) + \sum_{i=0}^{\ell-1} [v_i]([2^{iw}]Q)$$
proved for any additive commutative group (and in particular `W.Point`). -/
theorem windowed_point_mul_eq {G : Type*} [AddCommGroup G] (w ℓ u v : ℕ) (P Q : G)
    (hu : u < 2 ^ (ℓ * w)) (hv : v < 2 ^ (ℓ * w)) :
    u • P + v • Q =
      (∑ i ∈ Finset.range ℓ, windowDigit w u i • (2 ^ (i * w) • P)) +
        (∑ i ∈ Finset.range ℓ, windowDigit w v i • (2 ^ (i * w) • Q)) := by
  have hsingle : ∀ (n : ℕ) (hn : n < 2 ^ (ℓ * w)) (R : G),
      n • R = ∑ i ∈ Finset.range ℓ, windowDigit w n i • (2 ^ (i * w) • R) := by
    intro n hn R
    conv_lhs => rw [← sum_windowDigit_mul_pow w ℓ n hn]
    have hsmul : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∑ i ∈ s, f i) • R = ∑ i ∈ s, f i • R := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, add_nsmul, ih, Finset.sum_insert ha]
    rw [hsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, mul_nsmul']
  rw [hsingle u hu P, hsingle v hv Q]

/-- Precomputed window table $P_i = [i] B$ for $0 \le i < 2^w$, with $P_0 = \mathcal{O}$
(`main.tex:304,309`). -/
def windowTable {G : Type*} [AddCommGroup G] (w : ℕ) (B : G) (i : Fin (2 ^ w)) : G :=
  i.val • B

/-- Entry `0` of `windowTable` is the neutral element $\mathcal{O}$ (`main.tex:309`). -/
@[simp]
theorem windowTable_zero {G : Type*} [AddCommGroup G] (w : ℕ) (B : G) :
    windowTable w B 0 = 0 := by
  simp [windowTable]

/-- Sequential execution of $2\ell$ windowed point additions
$\ket{i}\ket{R} \mapsto \ket{i}\ket{R + P_i}$ starting from $\mathcal{O}$
(`main.tex:306-309`, Equation (5)). -/
def runWindowedAdditions {G : Type*} [AddCommGroup G] (w ℓ u v : ℕ) (P Q : G) : G :=
  let rP := (List.range ℓ).foldl
    (fun acc i => acc + windowTable w (2 ^ (i * w) • P) ⟨windowDigit w u i, windowDigit_lt w u i⟩)
    (0 : G)
  (List.range ℓ).foldl
    (fun acc i => acc + windowTable w (2 ^ (i * w) • Q) ⟨windowDigit w v i, windowDigit_lt w v i⟩)
    rP

private lemma foldl_add_range {G : Type*} [AddCommGroup G] (ℓ : ℕ) (f : ℕ → G) (init : G) :
    (List.range ℓ).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range ℓ, f i := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ, add_assoc]

/-- Running $2\ell$ windowed point additions from $\mathcal{O}$ computes $[u]P + [v]Q$
(`main.tex:304-309`). -/
theorem runWindowedAdditions_eq {G : Type*} [AddCommGroup G] (w ℓ u v : ℕ) (P Q : G)
    (hu : u < 2 ^ (ℓ * w)) (hv : v < 2 ^ (ℓ * w)) :
    runWindowedAdditions w ℓ u v P Q = u • P + v • Q := by
  unfold runWindowedAdditions
  rw [foldl_add_range, foldl_add_range, zero_add]
  simpa only [windowTable] using (windowed_point_mul_eq w ℓ u v P Q hu hv).symm

/-- For `secp256k1` ($n = 256, w = 16$), $2\ell = 32$; replacing the first addition by a lookup
and omitting the last three leaves $28$ windowed point additions (`main.tex:354`). -/
theorem secp256k1_numAdditions_eq :
    2 * (256 / secp256k1WindowSize) - 1 - 3 = secp256k1NumAdditions := by
  rw [secp256k1WindowSize_eq, secp256k1NumAdditions_eq]

/-! ### Algorithm 1: Reversible Point Addition (`algo:point-addition`, `main.tex:324-350`) -/

/-- Coordinate lookup for a curve point: returns `(0, 0)` when $P = \mathcal{O}$ and `(x₁, y₁)`
when $P = (x_1, y_1)$ (`main.tex:332-333`). -/
def lookupPointCoords {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F} :
    W.Point → F × F
  | .zero => (0, 0)
  | .some x₁ y₁ _ => (x₁, y₁)

@[simp]
theorem lookupPointCoords_zero {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F} :
    lookupPointCoords (0 : W.Point) = (0, 0) := by rfl

@[simp]
theorem lookupPointCoords_some {F : Type*} [CommRing F] {W : WeierstrassCurve.Affine F}
    {x₁ y₁ : F} (h : W.Nonsingular x₁ y₁) :
    lookupPointCoords (WeierstrassCurve.Affine.Point.some x₁ y₁ h) = (x₁, y₁) := by rfl

/-- Literal 17-step algebraic execution of Algorithm 1 (`algo:point-addition`, `main.tex:331-348`)
on registers `(x₂, y₂)` with window `P : Fin (2 ^ w) → W.Point` and index `i : Fin (2 ^ w)`. -/
def pointAdditionCore {F : Type*} [Field F] {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point)
    (i : Fin (2 ^ w)) (x₂ y₂ : F) : F × F :=
  let c : Bool := decide (i.val ≠ 0)
  let (x₁, y₁) := lookupPointCoords (P i)
  -- Steps 3–4: x₂ ← x₂ - x₁, y₂ ← y₂ - y₁
  let x₂ := x₂ - x₁
  let y₂ := y₂ - y₁
  -- Step 6: y₂ ← y₂ · x₂⁻¹ (inverse of in-place multiplication)
  let y₂ := y₂ * x₂⁻¹
  -- Steps 7–9: x₂ ← x₂ + 3 x₁
  let x₂ := x₂ + 3 * x₁
  -- Step 10: if c then x₂ ← x₂ - y₂²
  let x₂ := if c then x₂ - y₂ ^ 2 else x₂
  -- Step 11: y₂ ← y₂ · x₂ (in-place multiplication)
  let y₂ := y₂ * x₂
  -- Step 12: if c then x₂ ← -x₂
  let x₂ := if c then -x₂ else x₂
  -- Steps 14–15: y₂ ← y₂ - y₁, x₂ ← x₂ + x₁
  let y₂ := y₂ - y₁
  let x₂ := x₂ + x₁
  (x₂, y₂)

/-- **Algorithm 1 correctness (affine case $i \neq 0$)** (`algo:point-addition`,
`main.tex:324-350`): when $i \neq 0$, $P_i = (x_1, y_1)$ and $R = (x_2, y_2)$ are affine points on
$y^2 = x^3 + ax + b$ with $x_2 \neq x_1$, `pointAdditionCore` outputs the exact affine
coordinates $(x_3, y_3)$ of $R + P_i$ in `WeierstrassCurve.Affine.Point`. -/
theorem pointAdditionCore_eq_add_of_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point)
    {i : Fin (2 ^ w)} (hi : i.val ≠ 0)
    {x₁ y₁ x₂ y₂ : F}
    (h₁ : (shortWeierstrassCurve a b).Nonsingular x₁ y₁)
    (h₂ : (shortWeierstrassCurve a b).Nonsingular x₂ y₂)
    (hPi : P i = .some x₁ y₁ h₁)
    (hx : x₂ ≠ x₁) :
    let res := pointAdditionCore P i x₂ y₂
    ∃ h₃ : (shortWeierstrassCurve a b).Nonsingular res.1 res.2,
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ + P i =
        WeierstrassCurve.Affine.Point.some res.1 res.2 h₃ := by
  have hadd : WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ + P i =
      WeierstrassCurve.Affine.Point.some
        ((shortWeierstrassCurve a b).addX x₂ x₁ ((shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁))
        ((shortWeierstrassCurve a b).addY x₂ x₁ y₂ ((shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁))
        (WeierstrassCurve.Affine.nonsingular_add h₂ h₁ fun hxy => hx hxy.1) := by
    rw [hPi, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hdiff : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
  have hslope : (shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁ = (y₂ - y₁) * (x₂ - x₁)⁻¹ := by
    rw [shortWeierstrassCurve_slope_of_X_ne a b x₂ x₁ y₂ y₁ hx, div_eq_mul_inv]
  have hx_eq : (pointAdditionCore P i x₂ y₂).1 =
      (shortWeierstrassCurve a b).addX x₂ x₁ ((shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁) := by
    simp only [pointAdditionCore, hi, ne_eq, not_false_eq_true, decide_true, hPi,
      lookupPointCoords_some, ↓reduceIte, shortWeierstrassCurve_addX, hslope]
    ring
  have hy_eq : (pointAdditionCore P i x₂ y₂).2 =
      (shortWeierstrassCurve a b).addY x₂ x₁ y₂
        ((shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁) := by
    simp only [pointAdditionCore, hi, ne_eq, not_false_eq_true, decide_true, hPi,
      lookupPointCoords_some, ↓reduceIte, shortWeierstrassCurve_addY, shortWeierstrassCurve_addX,
      hslope]
    field_simp [hdiff]
    ring
  have hns : (shortWeierstrassCurve a b).Nonsingular
      (pointAdditionCore P i x₂ y₂).1 (pointAdditionCore P i x₂ y₂).2 := by
    rw [hx_eq, hy_eq]
    exact WeierstrassCurve.Affine.nonsingular_add h₂ h₁ fun hxy => hx hxy.1
  refine ⟨hns, ?_⟩
  rw [hadd]
  congr 1 <;> [exact hx_eq.symm; exact hy_eq.symm]

/-- **Algorithm 1 correctness (neutral-element case $i = 0$)** (`algo:point-addition`,
`main.tex:324-350`): when $i = 0$ (with $P_0 = \mathcal{O}$) and $x_2 \neq 0$, `pointAdditionCore`
leaves $(x_2, y_2)$ unchanged, matching $R + \mathcal{O} = R$. -/
theorem pointAdditionCore_eq_self_of_zero {F : Type*} [Field F]
    {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point)
    (hP0 : P ⟨0, Nat.two_pow_pos w⟩ = 0)
    {x₂ y₂ : F} (hx₂ : x₂ ≠ 0) :
    pointAdditionCore P ⟨0, Nat.two_pow_pos w⟩ x₂ y₂ = (x₂, y₂) := by
  simp only [pointAdditionCore, ne_eq, not_true_eq_false, decide_false, hP0,
    lookupPointCoords_zero, sub_zero, mul_zero, add_zero, Bool.false_eq_true, ↓reduceIte,
    inv_mul_cancel_right₀ hx₂]

/-- Full-register state of Algorithm 1 (`algo:point-addition`, `main.tex:324-350`), carrying the
window index `idx`, affine coordinates `(x₂, y₂)`, control qubit `ctrl`, first/third lookup
ancillas `(lx₁, ly₁)`, and second lookup ancilla `lx3`. -/
@[ext]
structure PointAddState (F : Type*) (w : ℕ) where
  /-- Window index register $i$. -/
  idx : Fin (2 ^ w)
  /-- Affine $x$-coordinate register $x_2$. -/
  x₂ : F
  /-- Affine $y$-coordinate register $y_2$. -/
  y₂ : F
  /-- Control qubit $c = (i \neq 0)$. -/
  ctrl : Bool
  /-- Lookup ancilla register $x_1$. -/
  lx₁ : F
  /-- Lookup ancilla register $y_1$. -/
  ly₁ : F
  /-- Lookup ancilla register $x$ for $3 x_{P_i}$. -/
  lx3 : F
  deriving DecidableEq

/-- Explicit equivalence identifying `PointAddState F w` with a nested tuple, providing a
`Fintype` instance over finite fields `ZMod q`. -/
def pointAddStateEquiv (F : Type*) (w : ℕ) :
    PointAddState F w ≃ Fin (2 ^ w) × F × F × Bool × F × F × F where
  toFun s := (s.idx, s.x₂, s.y₂, s.ctrl, s.lx₁, s.ly₁, s.lx3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rfl

instance instFintypePointAddState {F : Type*} [Fintype F] (w : ℕ) :
    Fintype (PointAddState F w) :=
  Fintype.ofEquiv _ (pointAddStateEquiv F w).symm

/-- Reversible field in-place multiplication `(x, y) ↦ (x, y · x)` on nonzero `x` (and identity on
`x = 0`), a genuine bijection on `F × F`. -/
def inPlaceFieldMulPerm {F : Type*} [Field F] [DecidableEq F] : Equiv.Perm (F × F) where
  toFun p := (p.1, if p.1 = 0 then p.2 else p.2 * p.1)
  invFun p := (p.1, if p.1 = 0 then p.2 else p.2 * p.1⁻¹)
  left_inv p := by
    rcases p with ⟨x, y⟩
    by_cases h : x = 0 <;> simp [h]
  right_inv p := by
    rcases p with ⟨x, y⟩
    by_cases h : x = 0 <;> simp [h]

/-- Reversible step 1 / 17: toggle `ctrl` by `decide (idx.val ≠ 0)`. -/
def paStepCtrl {F : Type*} (w : ℕ) : Equiv.Perm (PointAddState F w) where
  toFun s := { s with ctrl := s.ctrl ^^ decide (s.idx.val ≠ 0) }
  invFun s := { s with ctrl := s.ctrl ^^ decide (s.idx.val ≠ 0) }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Reversible lookup / unlookup of `(x₁, y₁) = Lookup(P_i)` into `(lx₁, ly₁)`
(Steps 2, 5, 13, 16). -/
def paStepLookupP {F : Type*} [CommRing F] {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point) :
    Equiv.Perm (PointAddState F w) where
  toFun s :=
    let p := lookupPointCoords (P s.idx)
    { s with lx₁ := s.lx₁ + p.1, ly₁ := s.ly₁ + p.2 }
  invFun s :=
    let p := lookupPointCoords (P s.idx)
    { s with lx₁ := s.lx₁ - p.1, ly₁ := s.ly₁ - p.2 }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Reversible subtraction `x₂ ← x₂ - lx₁, y₂ ← y₂ - ly₁` (Steps 3–4). -/
def paStepSubXY {F : Type*} [CommRing F] (w : ℕ) : Equiv.Perm (PointAddState F w) where
  toFun s := { s with x₂ := s.x₂ - s.lx₁, y₂ := s.y₂ - s.ly₁ }
  invFun s := { s with x₂ := s.x₂ + s.lx₁, y₂ := s.y₂ + s.ly₁ }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Reversible step 6 / 11: apply an `Equiv.Perm (F × F)` to `(x₂, y₂)`. -/
def paStepXY {F : Type*} (w : ℕ) (σ : Equiv.Perm (F × F)) :
    Equiv.Perm (PointAddState F w) where
  toFun s :=
    let p := σ (s.x₂, s.y₂)
    { s with x₂ := p.1, y₂ := p.2 }
  invFun s :=
    let p := σ.symm (s.x₂, s.y₂)
    { s with x₂ := p.1, y₂ := p.2 }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Reversible lookup / unlookup of `3 x_{P_i}` into `lx3` (Steps 7, 9). -/
def paStepLookup3X {F : Type*} [CommRing F] {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point) :
    Equiv.Perm (PointAddState F w) where
  toFun s := { s with lx3 := s.lx3 + 3 * (lookupPointCoords (P s.idx)).1 }
  invFun s := { s with lx3 := s.lx3 - 3 * (lookupPointCoords (P s.idx)).1 }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Reversible step 8: `x₂ ← x₂ + lx3`. -/
def paStepAdd3X {F : Type*} [CommRing F] (w : ℕ) : Equiv.Perm (PointAddState F w) where
  toFun s := { s with x₂ := s.x₂ + s.lx3 }
  invFun s := { s with x₂ := s.x₂ - s.lx3 }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Reversible step 10 (`step:square`): controlled modular squaring
`if ctrl then x₂ ← x₂ - y₂^2`. -/
def paStepCtrlSubSq {F : Type*} [CommRing F] (w : ℕ) : Equiv.Perm (PointAddState F w) where
  toFun s := { s with x₂ := if s.ctrl then s.x₂ - s.y₂ ^ 2 else s.x₂ }
  invFun s := { s with x₂ := if s.ctrl then s.x₂ + s.y₂ ^ 2 else s.x₂ }
  left_inv s := by rcases s with ⟨_, _, _, c, _, _, _⟩; cases c <;> simp
  right_inv s := by rcases s with ⟨_, _, _, c, _, _, _⟩; cases c <;> simp

/-- Reversible step 12: controlled modular negation `if ctrl then x₂ ← -x₂`. -/
def paStepCtrlNeg {F : Type*} [CommRing F] (w : ℕ) : Equiv.Perm (PointAddState F w) where
  toFun s := { s with x₂ := if s.ctrl then -s.x₂ else s.x₂ }
  invFun s := { s with x₂ := if s.ctrl then -s.x₂ else s.x₂ }
  left_inv s := by rcases s with ⟨_, _, _, c, _, _, _⟩; cases c <;> simp
  right_inv s := by rcases s with ⟨_, _, _, c, _, _, _⟩; cases c <;> simp

/-- Reversible steps 14–15: `y₂ ← y₂ - ly₁, x₂ ← x₂ + lx₁`. -/
def paStepFinalShift {F : Type*} [CommRing F] (w : ℕ) : Equiv.Perm (PointAddState F w) where
  toFun s := { s with x₂ := s.x₂ + s.lx₁, y₂ := s.y₂ - s.ly₁ }
  invFun s := { s with x₂ := s.x₂ - s.lx₁, y₂ := s.y₂ + s.ly₁ }
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Full 17-step reversible permutation of Algorithm 1 (`algo:point-addition`, `main.tex:331-348`),
composed 1-to-1 from its elementary reversible steps. -/
def pointAdditionPerm {F : Type*} [Field F] [DecidableEq F] {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point) :
    Equiv.Perm (PointAddState F w) :=
  (paStepCtrl w)
    |>.trans (paStepLookupP P)
    |>.trans (paStepSubXY w)
    |>.trans (paStepLookupP P).symm
    |>.trans (paStepXY w inPlaceFieldMulPerm.symm)
    |>.trans (paStepLookup3X P)
    |>.trans (paStepAdd3X w)
    |>.trans (paStepLookup3X P).symm
    |>.trans (paStepCtrlSubSq w)
    |>.trans (paStepXY w inPlaceFieldMulPerm)
    |>.trans (paStepCtrlNeg w)
    |>.trans (paStepLookupP P)
    |>.trans (paStepFinalShift w)
    |>.trans (paStepLookupP P).symm
    |>.trans (paStepCtrl w)

/-- Genuine quantum unitary operator implementing Algorithm 1 on
`EuclideanSpace ℂ (PointAddState F w)` over any finite field `F` (in particular `ZMod q`). -/
noncomputable def pointAdditionUnitary {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point) :
    EuclideanSpace ℂ (PointAddState F w) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (PointAddState F w) :=
  statePermUnitary (pointAdditionPerm P)

/-- **Full-state correctness and clean ancilla uncomputation of Algorithm 1 ($i \neq 0$)**
(`algo:point-addition`, `main.tex:324-350`): starting with zeroed ancillas `(false, 0, 0, 0)`,
whenever $x_2 \neq x_1$ and $x_3 \neq x_1$ (so both in-place multiplications at Steps 6 and 11
have nonzero multipliers), `pointAdditionPerm` maps `(i, x₂, y₂, false, 0, 0, 0)` to
`(i, x₃, y₃, false, 0, 0, 0)` where $(x_3, y_3)$ are the coordinates of $R + P_i$. -/
theorem pointAdditionPerm_correct_of_ne_zero {F : Type*} [Field F] [DecidableEq F]
    {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point)
    {i : Fin (2 ^ w)} (hi : i.val ≠ 0)
    {x₁ y₁ x₂ y₂ : F}
    (h₁ : (shortWeierstrassCurve a b).Nonsingular x₁ y₁)
    (hPi : P i = .some x₁ y₁ h₁)
    (hx : x₂ ≠ x₁)
    (hx₃ : (shortWeierstrassCurve a b).addX x₂ x₁
      ((shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁) ≠ x₁) :
    let res := pointAdditionCore P i x₂ y₂
    pointAdditionPerm P ⟨i, x₂, y₂, false, 0, 0, 0⟩ = ⟨i, res.1, res.2, false, 0, 0, 0⟩ := by
  have hstep6 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx
  have hstep11 : x₂ - x₁ + 3 * x₁ - ((y₂ - y₁) * (x₂ - x₁)⁻¹) ^ 2 ≠ 0 := by
    have hslope : (shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁ = (y₂ - y₁) * (x₂ - x₁)⁻¹ := by
      rw [shortWeierstrassCurve_slope_of_X_ne a b x₂ x₁ y₂ y₁ hx, div_eq_mul_inv]
    have hrew : x₂ - x₁ + 3 * x₁ - ((y₂ - y₁) * (x₂ - x₁)⁻¹) ^ 2 =
        x₁ - (shortWeierstrassCurve a b).addX x₂ x₁
          ((shortWeierstrassCurve a b).slope x₂ x₁ y₂ y₁) := by
      rw [shortWeierstrassCurve_addX, hslope]
      ring
    rw [hrew]
    exact sub_ne_zero.mpr hx₃.symm
  simp only [pointAdditionPerm, pointAdditionCore, Equiv.trans_apply,
    paStepCtrl, paStepLookupP, paStepSubXY, paStepXY, paStepLookup3X, paStepAdd3X,
    paStepCtrlSubSq, paStepCtrlNeg, paStepFinalShift, inPlaceFieldMulPerm,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, hi, ne_eq, not_false_eq_true, decide_true,
    Bool.false_xor, Bool.xor_self, hPi, lookupPointCoords_some, zero_add, sub_self,
    ↓reduceIte, hstep6, hstep11]

/-- **Full-state correctness and clean ancilla uncomputation of Algorithm 1 ($i = 0$)**
(`algo:point-addition`, `main.tex:324-350`): when $i = 0$ ($P_0 = \mathcal{O}$) and $x_2 \neq 0$,
`pointAdditionPerm` fixes `(0, x₂, y₂, false, 0, 0, 0)` with all ancillas cleanly uncomputed. -/
theorem pointAdditionPerm_correct_of_zero {F : Type*} [Field F] [DecidableEq F]
    {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point)
    (hP0 : P ⟨0, Nat.two_pow_pos w⟩ = 0)
    {x₂ y₂ : F} (hx₂ : x₂ ≠ 0) :
    pointAdditionPerm P ⟨⟨0, Nat.two_pow_pos w⟩, x₂, y₂, false, 0, 0, 0⟩ =
      ⟨⟨0, Nat.two_pow_pos w⟩, x₂, y₂, false, 0, 0, 0⟩ := by
  simp only [pointAdditionPerm, Equiv.trans_apply,
    paStepCtrl, paStepLookupP, paStepSubXY, paStepXY, paStepLookup3X, paStepAdd3X,
    paStepCtrlSubSq, paStepCtrlNeg, paStepFinalShift, inPlaceFieldMulPerm,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ne_eq, not_true_eq_false, decide_false,
    Bool.false_xor, hP0, lookupPointCoords_zero, sub_zero, mul_zero, add_zero,
    Bool.false_eq_true, ↓reduceIte, hx₂]
  rw [inv_mul_cancel_right₀ hx₂]

/-- Quantum basis-state action of `pointAdditionUnitary` (`main.tex:306,324-350`). -/
theorem pointAdditionUnitary_ket {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : F} {w : ℕ}
    (P : Fin (2 ^ w) → (shortWeierstrassCurve a b).Point)
    (s : PointAddState F w) :
    pointAdditionUnitary P (ket s) = ket (pointAdditionPerm P s) :=
  statePermUnitary_ket (pointAdditionPerm P) s

/-! ### Sharpness ($x_2 = 0$ at $i = 0$) and non-degenerate witness over $\mathbb{F}_{251}$ -/

/-- Prime witness `Nat.Prime 251`, used for concrete non-degenerate elliptic-curve and
pseudo-Mersenne ($251 = 2^8 - 5$) witnesses. -/
theorem prime_251 : Nat.Prime 251 := by norm_num

section Witness251

local instance instFactPrime251 : Fact (Nat.Prime 251) := ⟨prime_251⟩

private lemma curve251_nonsingular (x y : ZMod 251)
    (heq : (shortWeierstrassCurve (0 : ZMod 251) 7).Equation x y) :
    (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular x y := by
  have hΔ : (shortWeierstrassCurve (0 : ZMod 251) 7).Δ ≠ 0 := by
    rw [shortWeierstrassCurve_Δ]
    decide
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp heq

/-- **Sharpness witness for $x_2 \neq 0$ in Algorithm 1 when $i = 0$**: on the nonsingular curve
$y^2 = x^3 + 7$ over $\mathbb{F}_{251}$, the affine point $(0, 42)$ satisfies the curve equation,
yet `pointAdditionCore` at $i = 0$ returns $(0, 0) \neq (0, 42)$ because Step 6 multiplies by
$0^{-1} = 0$. -/
theorem pointAdditionCore_zero_x_sharpness :
    ∃ (_ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 0 42),
      pointAdditionCore
        (fun _ : Fin (2 ^ 2) => (0 : (shortWeierstrassCurve (0 : ZMod 251) 7).Point))
        ⟨0, by norm_num⟩ (0 : ZMod 251) (42 : ZMod 251) ≠ (0, 42) := by
  have heq : (shortWeierstrassCurve (0 : ZMod 251) 7).Equation 0 42 := by
    rw [shortWeierstrassCurve_equation_iff]
    decide
  refine ⟨curve251_nonsingular 0 42 heq, ?_⟩
  simp only [pointAdditionCore, ne_eq, not_true_eq_false, decide_false, lookupPointCoords_zero,
    sub_zero, inv_zero, mul_zero, add_zero, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
    true_and]
  decide

/-- **Joint non-degenerate witness for Section 2 and Algorithm 1**: over the prime field
$\mathbb{F}_{251}$ on the smooth short Weierstrass curve $E : y^2 = x^3 + 7$, the affine points
$P_1 = (2, 39)$ and $R = (8, 45)$ satisfy all hypotheses of `pointAdditionCore_eq_add_of_ne_zero`,
`pointAdditionPerm_correct_of_ne_zero`, and `pointAdditionPerm_correct_of_zero`, and Algorithm 1
maps $(8, 45) \mapsto (242, 223) = R + P_1$ while cleanly restoring all ancillas. -/
theorem pointAddition_witness_251 :
    ∃ (h₁ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 2 39)
      (h₂ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 8 45)
      (h₃ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 242 223),
      let P : Fin (2 ^ 2) → (shortWeierstrassCurve (0 : ZMod 251) 7).Point :=
        fun i => if i.val = 0 then 0 else .some 2 39 h₁
      WeierstrassCurve.Affine.Point.some 8 45 h₂ + P ⟨1, by norm_num⟩ =
        WeierstrassCurve.Affine.Point.some 242 223 h₃ ∧
      pointAdditionPerm P ⟨⟨1, by norm_num⟩, (8 : ZMod 251), 45, false, 0, 0, 0⟩ =
        ⟨⟨1, by norm_num⟩, (242 : ZMod 251), 223, false, 0, 0, 0⟩ ∧
      pointAdditionPerm P ⟨⟨0, by norm_num⟩, (8 : ZMod 251), 45, false, 0, 0, 0⟩ =
        ⟨⟨0, by norm_num⟩, (8 : ZMod 251), 45, false, 0, 0, 0⟩ := by
  have h₁ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 2 39 :=
    curve251_nonsingular 2 39 (by rw [shortWeierstrassCurve_equation_iff]; decide)
  have h₂ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 8 45 :=
    curve251_nonsingular 8 45 (by rw [shortWeierstrassCurve_equation_iff]; decide)
  have h₃ : (shortWeierstrassCurve (0 : ZMod 251) 7).Nonsingular 242 223 :=
    curve251_nonsingular 242 223 (by rw [shortWeierstrassCurve_equation_iff]; decide)
  have hslope1 : ((45 : ZMod 251) - 39) * ((8 : ZMod 251) - 2)⁻¹ = 1 := by
    have h6 : (6 : ZMod 251) ≠ 0 := by decide
    rw [show (45 : ZMod 251) - 39 = 6 by decide, show (8 : ZMod 251) - 2 = 6 by decide,
      mul_inv_cancel₀ h6]
  have hdiv1 : ((45 : ZMod 251) - 39) / ((8 : ZMod 251) - 2) = 1 := by
    rw [div_eq_mul_inv, hslope1]
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_⟩
  · have hx : (8 : ZMod 251) ≠ 2 := by decide
    dsimp only
    rw [ite_eq_right (by norm_num), WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    congr 1
    · rw [shortWeierstrassCurve_addX, shortWeierstrassCurve_slope_of_X_ne _ _ _ _ _ _ hx, hdiv1]
      decide
    · rw [shortWeierstrassCurve_addY, shortWeierstrassCurve_addX,
        shortWeierstrassCurve_slope_of_X_ne _ _ _ _ _ _ hx, hdiv1]
      decide
  · have hx : (8 : ZMod 251) ≠ 2 := by decide
    have hx₃ : (shortWeierstrassCurve (0 : ZMod 251) 7).addX 8 2
        ((shortWeierstrassCurve (0 : ZMod 251) 7).slope 8 2 45 39) ≠ 2 := by
      rw [shortWeierstrassCurve_addX, shortWeierstrassCurve_slope_of_X_ne _ _ _ _ _ _ hx, hdiv1]
      decide
    have hperm := pointAdditionPerm_correct_of_ne_zero
      (P := fun i : Fin (2 ^ 2) =>
        if i.val = 0 then (0 : (shortWeierstrassCurve (0 : ZMod 251) 7).Point)
        else .some 2 39 h₁)
      (i := ⟨1, by norm_num⟩) (by norm_num) h₁ rfl hx hx₃
    have hcore : pointAdditionCore
        (fun i : Fin (2 ^ 2) =>
          if i.val = 0 then (0 : (shortWeierstrassCurve (0 : ZMod 251) 7).Point)
          else .some 2 39 h₁)
        ⟨1, by norm_num⟩ 8 45 = (242, 223) := by
      simp only [pointAdditionCore, ne_eq, one_ne_zero, not_false_eq_true, decide_true,
        ↓reduceIte, lookupPointCoords_some, Prod.mk.injEq, hslope1]
      decide
    rw [hcore] at hperm
    exact hperm
  · exact pointAdditionPerm_correct_of_zero
      (P := fun i : Fin (2 ^ 2) =>
        if i.val = 0 then (0 : (shortWeierstrassCurve (0 : ZMod 251) 7).Point)
        else .some 2 39 h₁)
      rfl (by decide)

end Witness251

end Papers.arxiv_2606_02235
