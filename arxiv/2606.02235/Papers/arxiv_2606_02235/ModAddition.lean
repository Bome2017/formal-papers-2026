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

public import Papers.arxiv_2606_02235.ModDoubling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlled Modular Addition Circuits (Section 4, Algorithms 8–11)

This module formalizes the four reversible controlled modular addition circuits from Section 4
(`sec:arithmetic`, `main.tex:576-655`) of arXiv:2606.02235:

- **Algorithm 8 (`algo:add`, `main.tex:579-593`)**: exact controlled modular addition
  (`exactCtrlModAddPerm` / `exactCtrlModAddUnitary`) following Roetteler et al. (2017), proved
  unconditionally exact for all `control : Bool`, $p < 2^n$, and $x, y < p$.
- **Algorithm 9 (`algo:efficient-add`, `main.tex:597-612`)**: non-exact controlled modular addition
  (`efficientCtrlModAddPerm` / `efficientCtrlModAddUnitary`) using MSB-truncated comparisons on
  the top `msbs` bits, together with its exact success characterization, full-precision exactness
  (`msbs = n`), and explicit failure-count upper bounds (`≤ q * 2^(n - msbs)` for `control = false`,
  `≤ 2 * q * 2^(n - msbs)` for `control = true`).
- **Algorithm 10 (`algo:special-add`, `main.tex:617-629`)**: pseudo-Mersenne controlled modular
  addition (`pseudoMersenneCtrlModAddPerm` / `pseudoMersenneCtrlModAddUnitary`) for $q = 2^n - f$,
  with exact correctness away from carry/gap/MSB-collision regions, explicit demonstration that
  $x + y = q$ is not reduced to $0$ (`pseudoMersenneCtrlModAdd_fails_sum_eq_q`), and explicit
  failure-count bound.
- **Algorithm 11 (`algo:special-add-handleq`, `main.tex:635-654`)**: pseudo-Mersenne controlled
  modular addition handling $x + y = q$ (`pseudoMersenneCtrlModAddHandleQPerm` /
  `pseudoMersenneCtrlModAddHandleQUnitary`), proved to reduce $x + y = q$ cleanly to `0` with all
  ancillas restored whenever $f < 2^{n - \text{msbs}} \le x$, alongside exact general-input
  correctness, failure-count bound, and the boundary ancilla observation on
  $y < 2^{n - \text{msbs}}$ when `control = false`
  (`pseudoMersenneCtrlModAddHandleQ_zero_ancilla_defect`).

## Main definitions

- `CtrlAddState`, `EffCtrlAddState`, `HandleQCtrlAddState`: register states for Algorithms 8–11.
- `exactCtrlModAddPerm`, `exactCtrlModAddUnitary`: Algorithm 8.
- `efficientCtrlModAddPerm`, `efficientCtrlModAddUnitary`: Algorithm 9.
- `pseudoMersenneCtrlModAddPerm`, `pseudoMersenneCtrlModAddUnitary`: Algorithm 10.
- `pseudoMersenneCtrlModAddHandleQPerm`, `pseudoMersenneCtrlModAddHandleQUnitary`: Algorithm 11.

## Main results

- `exactCtrlModAdd_correct`: unconditional exactness of Algorithm 8.
- `efficientCtrlModAdd_correct_false`, `efficientCtrlModAdd_correct_true`,
  `efficientCtrlModAdd_exact_of_full_msbs`, `efficientCtrlModAdd_fail_card_le`: Algorithm 9.
- `pseudoMersenneCtrlModAdd_correct_false`, `pseudoMersenneCtrlModAdd_correct_true`,
  `pseudoMersenneCtrlModAdd_fails_sum_eq_q`, `pseudoMersenneCtrlModAdd_fail_card_le`: Algorithm 10.
- `pseudoMersenneCtrlModAddHandleQ_sum_eq_q`, `pseudoMersenneCtrlModAddHandleQ_correct_false`,
  `pseudoMersenneCtrlModAddHandleQ_correct_true_lt`,
  `pseudoMersenneCtrlModAddHandleQ_correct_true_ge`,
  `pseudoMersenneCtrlModAddHandleQ_zero_ancilla_defect`,
  `pseudoMersenneCtrlModAddHandleQ_fail_card_le`: Algorithm 11.
- `modAddition_witness_251`: concrete joint witness on $q = 251 = 2^8 - 5$.
-/

namespace Papers.arxiv_2606_02235

public section

/-! ### Register states for Algorithms 8–11 -/

/-- Five-register state `(control, x_reg, y_reg, anc_x, anc_y)` for Algorithms 8 and 10
(`main.tex:582-586,620-624`). -/
@[ext]
structure CtrlAddState (n : ℕ) where
  /-- Control qubit governing whether addition is performed. -/
  control : Bool
  /-- First `n`-bit modular operand register `x_reg`. -/
  x : Fin (2 ^ n)
  /-- Second `n`-bit modular operand / accumulator register `y_reg`. -/
  y : Fin (2 ^ n)
  /-- High-bit padding ancilla `anc_x` appended to `x_reg`. -/
  ancX : Bool
  /-- High-bit overflow / borrow ancilla `anc_y` appended to `y_reg`. -/
  ancY : Bool
  deriving DecidableEq

/-- Equivalence between `CtrlAddState n` and its underlying product type. -/
def ctrlAddStateEquiv (n : ℕ) :
    CtrlAddState n ≃ Bool × Fin (2 ^ n) × Fin (2 ^ n) × Bool × Bool where
  toFun s := (s.control, s.x, s.y, s.ancX, s.ancY)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCtrlAddState (n : ℕ) : Fintype (CtrlAddState n) :=
  Fintype.ofEquiv _ (ctrlAddStateEquiv n).symm

/-- Six-register state `(control, x_reg, y_reg, anc_x, anc_y, anc)` for Algorithm 9
(`main.tex:600-606`). -/
@[ext]
structure EffCtrlAddState (n : ℕ) where
  /-- Control qubit governing whether addition is performed. -/
  control : Bool
  /-- First `n`-bit modular operand register `x_reg`. -/
  x : Fin (2 ^ n)
  /-- Second `n`-bit modular operand / accumulator register `y_reg`. -/
  y : Fin (2 ^ n)
  /-- High-bit padding ancilla `anc_x` appended to `x_reg`. -/
  ancX : Bool
  /-- High-bit overflow ancilla `anc_y` appended to `y_reg`. -/
  ancY : Bool
  /-- Auxiliary comparison ancilla `anc` controlling subtraction of `q`. -/
  anc : Bool
  deriving DecidableEq

/-- Equivalence between `EffCtrlAddState n` and its underlying product type. -/
def effCtrlAddStateEquiv (n : ℕ) :
    EffCtrlAddState n ≃ Bool × Fin (2 ^ n) × Fin (2 ^ n) × Bool × Bool × Bool where
  toFun s := (s.control, s.x, s.y, s.ancX, s.ancY, s.anc)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeEffCtrlAddState (n : ℕ) : Fintype (EffCtrlAddState n) :=
  Fintype.ofEquiv _ (effCtrlAddStateEquiv n).symm

/-- Seven-register state `(control, x_reg, y_reg, anc_x, anc_y, anc, y_is_q)` for Algorithm 11
(`main.tex:638-645`). -/
@[ext]
structure HandleQCtrlAddState (n : ℕ) where
  /-- Control qubit governing whether addition is performed. -/
  control : Bool
  /-- First `n`-bit modular operand register `x_reg`. -/
  x : Fin (2 ^ n)
  /-- Second `n`-bit modular operand / accumulator register `y_reg`. -/
  y : Fin (2 ^ n)
  /-- High-bit padding ancilla `anc_x` appended to `x_reg`. -/
  ancX : Bool
  /-- High-bit overflow ancilla `anc_y` appended to `y_reg`. -/
  ancY : Bool
  /-- Auxiliary ancilla `anc` coordinating overflow reduction and comparison uncomputation. -/
  anc : Bool
  /-- Detection ancilla `y_is_q` flagging `all(y_reg[-msbs:])` to handle `x + y = q`. -/
  yIsQ : Bool
  deriving DecidableEq

/-- Equivalence between `HandleQCtrlAddState n` and its underlying product type. -/
def handleQCtrlAddStateEquiv (n : ℕ) :
    HandleQCtrlAddState n ≃
      Bool × Fin (2 ^ n) × Fin (2 ^ n) × Bool × Bool × Bool × Bool where
  toFun s := (s.control, s.x, s.y, s.ancX, s.ancY, s.anc, s.yIsQ)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeHandleQCtrlAddState (n : ℕ) : Fintype (HandleQCtrlAddState n) :=
  Fintype.ofEquiv _ (handleQCtrlAddStateEquiv n).symm

/-! ### Elementary reversible gates on register states -/

/-- Helper: reversible controlled addition `cadd_uint(ctrl, x + ancX, y + ancY)` on
`(y, ancY)` given `(ctrl, x, ancX)`. -/
private def caddXYPair (n : ℕ) (ctrl : Bool) (x : Fin (2 ^ n)) (ancX : Bool) :
    Equiv.Perm (Fin (2 ^ n) × Bool) where
  toFun ya :=
    if ctrl then
      (packReg1 n).symm (addConstFin (n + 1) (packReg1 n (x, ancX)).val (packReg1 n ya))
    else ya
  invFun ya :=
    if ctrl then
      (packReg1 n).symm ((addConstFin (n + 1) (packReg1 n (x, ancX)).val).symm (packReg1 n ya))
    else ya
  left_inv ya := by
    cases ctrl <;> simp
  right_inv ya := by
    cases ctrl <;> simp

/-- Helper: reversible subtraction `sub_uint(p, y + ancY)` on `(y, ancY)`. -/
private def subConstPair (n p : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool) :=
  (packReg1 n).trans ((addConstFin (n + 1) p).symm.trans (packReg1 n).symm)

/-- Helper: reversible addition of `f` to bottom `lsbs` bits of `y` modulo $2^{\text{lsbs}}$. -/
private def addLsbsFin (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) : Equiv.Perm (Fin (2 ^ n)) where
  toFun y := (caddLsbsReg1 n lsbs f hlsbs (y, true)).1
  invFun y := ((caddLsbsReg1 n lsbs f hlsbs).symm (y, true)).1
  left_inv y := by
    dsimp only
    have h := (caddLsbsReg1 n lsbs f hlsbs).symm_apply_apply (y, true)
    have h2 : (caddLsbsReg1 n lsbs f hlsbs (y, true)).2 = true :=
      caddLsbsReg1_snd n lsbs f hlsbs (y, true)
    have h3 : ((caddLsbsReg1 n lsbs f hlsbs (y, true)).1, true) =
        caddLsbsReg1 n lsbs f hlsbs (y, true) := Prod.ext rfl h2.symm
    rw [h3, h]
  right_inv y := by
    dsimp only
    have h := (caddLsbsReg1 n lsbs f hlsbs).apply_symm_apply (y, true)
    have h2 : ((caddLsbsReg1 n lsbs f hlsbs).symm (y, true)).2 = true :=
      caddLsbsReg1_symm_snd n lsbs f hlsbs (y, true)
    have h3 : (((caddLsbsReg1 n lsbs f hlsbs).symm (y, true)).1, true) =
        (caddLsbsReg1 n lsbs f hlsbs).symm (y, true) := Prod.ext rfl h2.symm
    rw [h3, h]

/-- Helper: bitwise XOR of a constant `c < 2^n` on `Fin (2 ^ n)`. -/
private def xorConstFin (n c : ℕ) (hc : c < 2 ^ n) : Equiv.Perm (Fin (2 ^ n)) where
  toFun y := ⟨y.val ^^^ c, Nat.xor_lt_two_pow y.isLt hc⟩
  invFun y := ⟨y.val ^^^ c, Nat.xor_lt_two_pow y.isLt hc⟩
  left_inv y := by
    ext
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  right_inv y := by
    ext
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- MSB all-ones predicate `all(y_reg[-msbs:])`: true iff the top `msbs` bits of `y` are all 1,
equivalently `2^n - 2^(n - msbs) ≤ y.val` (`main.tex:645`). -/
def allMsbsOne (n msbs : ℕ) (y : Fin (2 ^ n)) : Bool :=
  decide (2 ^ n - 2 ^ (n - msbs) ≤ y.val)

/-- MSB all-zeros predicate `all(not y_reg[-msbs:])`: true iff the top `msbs` bits of `y` are all
0, equivalently `y.val < 2^(n - msbs)` (`main.tex:652`). -/
def allMsbsZero (n msbs : ℕ) (y : Fin (2 ^ n)) : Bool :=
  decide (y.val < 2 ^ (n - msbs))

/-- Bit-level characterization of `allMsbsOne`: for `msbs ≤ n`, `allMsbsOne n msbs y = true` iff
`y.val / 2 ^ (n - msbs) = 2 ^ msbs - 1`. -/
theorem allMsbsOne_iff_div {n msbs : ℕ} (hmsbs : msbs ≤ n) (y : Fin (2 ^ n)) :
    allMsbsOne n msbs y = true ↔ y.val / 2 ^ (n - msbs) = 2 ^ msbs - 1 := by
  simp only [allMsbsOne, decide_eq_true_eq]
  have hpos := Nat.two_pow_pos (n - msbs)
  have hpow : 2 ^ n = 2 ^ msbs * 2 ^ (n - msbs) := by
    rw [← pow_add, Nat.add_sub_cancel' hmsbs]
  have hlt : y.val / 2 ^ (n - msbs) < 2 ^ msbs := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact y.isLt
  have h1 : 1 ≤ 2 ^ msbs := Nat.two_pow_pos msbs
  have hmul : (2 ^ msbs - 1) * 2 ^ (n - msbs) = 2 ^ n - 2 ^ (n - msbs) := by
    rw [Nat.sub_mul, one_mul, hpow]
  constructor
  · intro hge
    have hle : 2 ^ msbs - 1 ≤ y.val / 2 ^ (n - msbs) := by
      rw [Nat.le_div_iff_mul_le hpos, hmul]
      exact hge
    omega
  · intro heq
    rw [← hmul, ← heq]
    exact Nat.div_mul_le_self _ _

/-- Bit-level characterization of `allMsbsZero`: `allMsbsZero n msbs y = true` iff
`y.val / 2 ^ (n - msbs) = 0`. -/
theorem allMsbsZero_iff_div (n msbs : ℕ) (y : Fin (2 ^ n)) :
    allMsbsZero n msbs y = true ↔ y.val / 2 ^ (n - msbs) = 0 := by
  simp only [allMsbsZero, decide_eq_true_eq]
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).symm

private lemma caddXYPair_false (n : ℕ) (ctrl : Bool) (x y : Fin (2 ^ n))
    (hsum : ctrl = true → x.val + y.val < 2 ^ (n + 1)) :
    (packReg1 n (caddXYPair n ctrl x false (y, false))).val =
      if ctrl then x.val + y.val else y.val := by
  cases ctrl
  · simp [caddXYPair, packReg1_val]
  · simp only [caddXYPair, Equiv.coe_fn_mk, ↓reduceIte, Equiv.apply_symm_apply, addConstFin_val,
      packReg1_val, Bool.toNat_false, zero_mul, add_zero]
    rw [Nat.add_comm, Nat.mod_eq_of_lt (hsum rfl)]

/-! ### Algorithm 8: Exact Controlled Modular Addition (`algo:add`, `main.tex:579-593`) -/

/-- Step 1 of Algorithm 8/10: `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`. -/
def caddXYStep5 (n : ℕ) : Equiv.Perm (CtrlAddState n) where
  toFun s :=
    let ya := caddXYPair n s.control s.x s.ancX (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2⟩
  invFun s :=
    let ya := (caddXYPair n s.control s.x s.ancX).symm (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2⟩
  left_inv s := by
    cases s
    simp
  right_inv s := by
    cases s
    simp

/-- Step 2 of Algorithm 8: `sub_uint(p, y_reg + anc_y)`. -/
def subPStep5 (n p : ℕ) : Equiv.Perm (CtrlAddState n) where
  toFun s :=
    let ya := subConstPair n p (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2⟩
  invFun s :=
    let ya := (subConstPair n p).symm (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2⟩
  left_inv s := by
    cases s
    simp
  right_inv s := by
    cases s
    simp

/-- Step 3 of Algorithm 8: `cadd_uint(anc_y, p, y_reg)`. -/
def caddPYStep5 (n p : ℕ) : Equiv.Perm (CtrlAddState n) where
  toFun s :=
    if s.ancY then ⟨s.control, s.x, addConstFin n p s.y, s.ancX, true⟩ else s
  invFun s :=
    if s.ancY then ⟨s.control, s.x, (addConstFin n p).symm s.y, s.ancX, true⟩ else s
  left_inv s := by
    rcases s with ⟨c, x, y, ax, ay⟩
    cases ay <;> simp
  right_inv s := by
    rcases s with ⟨c, x, y, ax, ay⟩
    cases ay <;> simp

/-- Step 4 of Algorithm 8 (and Step 3 of Algorithm 10):
`clt_uint(control, y_reg[-msbs:], x_reg[-msbs:], anc_y)` with shift `s`. -/
def cltYXStep5 (n s : ℕ) : Equiv.Perm (CtrlAddState n) where
  toFun st :=
    ⟨st.control, st.x, st.y, st.ancX,
      st.ancY ^^ (st.control && decide (st.y.val / 2 ^ s < st.x.val / 2 ^ s))⟩
  invFun st :=
    ⟨st.control, st.x, st.y, st.ancX,
      st.ancY ^^ (st.control && decide (st.y.val / 2 ^ s < st.x.val / 2 ^ s))⟩
  left_inv st := by
    cases st
    simp
  right_inv st := by
    cases st
    simp

/-- Step 5 of Algorithm 8: `x(anc_y)`. -/
def xAncYStep5 (n : ℕ) : Equiv.Perm (CtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, !s.ancY⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, !s.ancY⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- **Algorithm 8 (`algo:add`, `main.tex:579-593`)**: exact controlled modular addition circuit
from Roetteler et al. (2017):
1. `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`
2. `sub_uint(p, y_reg + anc_y)`
3. `cadd_uint(anc_y, p, y_reg)`
4. `clt_uint(control, y_reg, x_reg, anc_y)`
5. `x(anc_y)`. -/
def exactCtrlModAddPerm (n p : ℕ) : Equiv.Perm (CtrlAddState n) :=
  (caddXYStep5 n)
    |>.trans (subPStep5 n p)
    |>.trans (caddPYStep5 n p)
    |>.trans (cltYXStep5 n 0)
    |>.trans (xAncYStep5 n)

/-- Quantum unitary operator realizing Algorithm 8 on `EuclideanSpace ℂ (CtrlAddState n)`. -/
noncomputable def exactCtrlModAddUnitary (n p : ℕ) :
    EuclideanSpace ℂ (CtrlAddState n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CtrlAddState n) :=
  statePermUnitary (exactCtrlModAddPerm n p)

/-- **Algorithm 8 unconditional exactness (`algo:add`, `main.tex:579-593`)**:
for every modulus $p < 2^n$, every `ctrl : Bool`, and every $x, y < p$, Algorithm 8 maps
`⟨ctrl, x, y, false, false⟩` to `⟨ctrl, x, (if ctrl then (x + y) % p else y), false, false⟩`
with all ancillas cleanly restored to `false`. -/
theorem exactCtrlModAdd_correct {n p : ℕ} (hpn : p < 2 ^ n) (ctrl : Bool)
    (x y : Fin (2 ^ n)) (hxp : x.val < p) (hyp : y.val < p) :
    exactCtrlModAddPerm n p ⟨ctrl, x, y, false, false⟩ =
      ⟨ctrl, x,
        ⟨if ctrl then (x.val + y.val) % p else y.val, by
          cases ctrl
          · exact lt_trans hyp hpn
          · exact lt_trans (Nat.mod_lt _ (by omega)) hpn⟩,
        false, false⟩ := by
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hY : (packReg1 n (caddXYPair n ctrl x false (y, false))).val =
      if ctrl then x.val + y.val else y.val :=
    caddXYPair_false n ctrl x y (fun _ => by omega)
  set Y : ℕ := if ctrl then x.val + y.val else y.val
  have hY_lt : Y < 2 * p := by
    cases ctrl <;> simp only [Y, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hp_mod : p % 2 ^ (n + 1) = p := Nat.mod_eq_of_lt (by omega)
  set ya2 := subConstPair n p (caddXYPair n ctrl x false (y, false))
  have hya2_val : (packReg1 n ya2).val = (Y + (2 ^ (n + 1) - p)) % 2 ^ (n + 1) := by
    simp only [ya2, subConstPair, Equiv.trans_apply, Equiv.apply_symm_apply, addConstFin_symm_val,
      hY, hp_mod, Y]
  have hchain : exactCtrlModAddPerm n p ⟨ctrl, x, y, false, false⟩ =
      xAncYStep5 n (cltYXStep5 n 0 (caddPYStep5 n p ⟨ctrl, x, ya2.1, false, ya2.2⟩)) := rfl
  by_cases hge : p ≤ Y
  · have hctrl : ctrl = true := by
      cases ctrl
      · simp only [Y, Bool.false_eq_true, ↓reduceIte] at hge; omega
      · rfl
    have hY_eq : Y = x.val + y.val := by simp [Y, hctrl]
    have hmod_sub : (Y + (2 ^ (n + 1) - p)) % 2 ^ (n + 1) = Y - p := by
      have h1 : Y + (2 ^ (n + 1) - p) = (Y - p) + 2 ^ (n + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hya2_eq : ya2 = (⟨Y - p, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      rw [hya2_val, hmod_sub, packReg1_val]
      simp
    have hmod_p : (x.val + y.val) % p = Y - p := by
      rw [← hY_eq, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hlt_x : Y - p < x.val := by omega
    rw [hchain, hya2_eq]
    subst hctrl
    simp only [caddPYStep5, cltYXStep5, xAncYStep5, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
      pow_zero, Nat.div_one, hlt_x, decide_true, Bool.true_and, Bool.false_xor, Bool.not_true,
      hmod_p]
  · have hY_lt_p : Y < p := not_le.mp hge
    have hmod_sub : (Y + (2 ^ (n + 1) - p)) % 2 ^ (n + 1) = 2 ^ (n + 1) + Y - p := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hya2_eq : ya2 = (⟨2 ^ n + Y - p, by omega⟩, true) := by
      apply (packReg1 n).injective
      ext
      rw [hya2_val, hmod_sub, packReg1_val]
      simp only [Bool.toNat_true, one_mul]
      omega
    have hadd_p : addConstFin n p ⟨2 ^ n + Y - p, by omega⟩ = ⟨Y, by omega⟩ := by
      ext
      rw [addConstFin_val]
      have hsum : 2 ^ n + Y - p + p = Y + 2 ^ n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hchain, hya2_eq]
    simp only [caddPYStep5, cltYXStep5, xAncYStep5, Equiv.coe_fn_mk, ↓reduceIte, hadd_p,
      pow_zero, Nat.div_one]
    cases ctrl
    · simp [Y]
    · have hge_x : ¬ (x.val + y.val < x.val) := by omega
      have hmod_p : (x.val + y.val) % p = x.val + y.val := Nat.mod_eq_of_lt hY_lt_p
      simp [Y, hge_x, hmod_p]

/-! ### Algorithm 9: Non-Exact Controlled Modular Addition (`algo:efficient-add`) -/

/-- Step 1 of Algorithm 9: `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`. -/
def caddXYStep6 (n : ℕ) : Equiv.Perm (EffCtrlAddState n) where
  toFun s :=
    let ya := caddXYPair n s.control s.x s.ancX (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2, s.anc⟩
  invFun s :=
    let ya := (caddXYPair n s.control s.x s.ancX).symm (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2, s.anc⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 2 of Algorithm 9: `lt_uint(y_reg[-msbs:] + anc_y, q_msbs, anc)` with shift `s`. -/
def ltYMsbStep6 (n s qMsbs : ℕ) : Equiv.Perm (EffCtrlAddState n) where
  toFun st :=
    let yMsb := (packReg1 n (st.y, st.ancY)).val / 2 ^ s
    ⟨st.control, st.x, st.y, st.ancX, st.ancY, st.anc ^^ decide (yMsb < qMsbs)⟩
  invFun st :=
    let yMsb := (packReg1 n (st.y, st.ancY)).val / 2 ^ s
    ⟨st.control, st.x, st.y, st.ancX, st.ancY, st.anc ^^ decide (yMsb < qMsbs)⟩
  left_inv st := by cases st; simp
  right_inv st := by cases st; simp

/-- Step 3 of Algorithm 9: `x(anc)`. -/
def xAncStep6 (n : ℕ) : Equiv.Perm (EffCtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, !s.anc⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, !s.anc⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 4 of Algorithm 9: `csub_uint(anc, q, y_reg + anc_y)`. -/
def csubQStep6 (n q : ℕ) : Equiv.Perm (EffCtrlAddState n) where
  toFun s :=
    if s.anc then
      let ya := subConstPair n q (s.y, s.ancY)
      ⟨s.control, s.x, ya.1, s.ancX, ya.2, true⟩
    else s
  invFun s :=
    if s.anc then
      let ya := (subConstPair n q).symm (s.y, s.ancY)
      ⟨s.control, s.x, ya.1, s.ancX, ya.2, true⟩
    else s
  left_inv s := by rcases s with ⟨c, x, y, ax, ay, a⟩; cases a <;> simp
  right_inv s := by rcases s with ⟨c, x, y, ax, ay, a⟩; cases a <;> simp

/-- Step 5 of Algorithm 9: `clt_uint(control, y_reg[-msbs:], x_reg[-msbs:], anc)`. -/
def cltYXMsbStep6 (n s : ℕ) : Equiv.Perm (EffCtrlAddState n) where
  toFun st :=
    ⟨st.control, st.x, st.y, st.ancX, st.ancY,
      st.anc ^^ (st.control && decide (st.y.val / 2 ^ s < st.x.val / 2 ^ s))⟩
  invFun st :=
    ⟨st.control, st.x, st.y, st.ancX, st.ancY,
      st.anc ^^ (st.control && decide (st.y.val / 2 ^ s < st.x.val / 2 ^ s))⟩
  left_inv st := by cases st; simp
  right_inv st := by cases st; simp

/-- **Algorithm 9 (`algo:efficient-add`, `main.tex:597-612`)**: non-exact controlled modular
addition using `msbs`-bit MSB-truncated comparisons (`s = n - msbs`):
1. `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`
2. `lt_uint(y_reg[-msbs:] + anc_y, q_msbs, anc)`
3. `x(anc)`
4. `csub_uint(anc, q, y_reg + anc_y)`
5. `clt_uint(control, y_reg[-msbs:], x_reg[-msbs:], anc)`. -/
def efficientCtrlModAddPerm (n msbs q : ℕ) : Equiv.Perm (EffCtrlAddState n) :=
  let s := n - msbs
  (caddXYStep6 n)
    |>.trans (ltYMsbStep6 n s (q / 2 ^ s))
    |>.trans (xAncStep6 n)
    |>.trans (csubQStep6 n q)
    |>.trans (cltYXMsbStep6 n s)

/-- Quantum unitary operator realizing Algorithm 9 on `EuclideanSpace ℂ (EffCtrlAddState n)`. -/
noncomputable def efficientCtrlModAddUnitary (n msbs q : ℕ) :
    EuclideanSpace ℂ (EffCtrlAddState n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (EffCtrlAddState n) :=
  statePermUnitary (efficientCtrlModAddPerm n msbs q)

/-- **Algorithm 9 correctness (`control = false`)**: leaves `y` unchanged and all ancillas `false`
whenever $y < \lfloor q / 2^{n - \text{msbs}} \rfloor \cdot 2^{n - \text{msbs}}$. -/
theorem efficientCtrlModAdd_correct_false {n msbs q : ℕ}
    (x y : Fin (2 ^ n)) (hy : y.val < q / 2 ^ (n - msbs) * 2 ^ (n - msbs)) :
    efficientCtrlModAddPerm n msbs q ⟨false, x, y, false, false, false⟩ =
      ⟨false, x, y, false, false, false⟩ := by
  have hpos := Nat.two_pow_pos (n - msbs)
  have hlt : y.val / 2 ^ (n - msbs) < q / 2 ^ (n - msbs) :=
    (Nat.div_lt_iff_lt_mul hpos).mpr hy
  simp only [efficientCtrlModAddPerm, Equiv.trans_apply, caddXYStep6, ltYMsbStep6, xAncStep6,
    csubQStep6, cltYXMsbStep6, caddXYPair, packReg1_val, Equiv.coe_fn_mk, Bool.false_eq_true,
    ↓reduceIte, Bool.toNat_false, zero_mul, add_zero, Bool.false_xor, hlt, decide_true,
    Bool.not_true, Bool.false_and, Bool.xor_false]

/-- **Algorithm 9 correctness (`control = true`)**: maps `⟨true, x, y, false, false, false⟩`
cleanly to `⟨true, x, (x + y) % q, false, false, false⟩` whenever:
- $x + y$ does not fall in the MSB-truncation window
  $[\lfloor q / 2^s \rfloor 2^s, q)$, and
- if $q \le x + y$, then $(x + y - q) / 2^s < x / 2^s$ (no MSB collision on uncomputation). -/
theorem efficientCtrlModAdd_correct_true {n msbs q : ℕ} (hqn : q < 2 ^ n)
    (x y : Fin (2 ^ n)) (hxq : x.val < q) (hyq : y.val < q)
    (hwin : ¬ (q / 2 ^ (n - msbs) * 2 ^ (n - msbs) ≤ x.val + y.val ∧ x.val + y.val < q))
    (hcmp : q ≤ x.val + y.val →
      (x.val + y.val - q) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs)) :
    efficientCtrlModAddPerm n msbs q ⟨true, x, y, false, false, false⟩ =
      ⟨true, x, ⟨(x.val + y.val) % q, lt_trans (Nat.mod_lt _ (by omega)) hqn⟩,
        false, false, false⟩ := by
  set s := n - msbs
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hpos := Nat.two_pow_pos s
  have hY : (packReg1 n (caddXYPair n true x false (y, false))).val = x.val + y.val :=
    caddXYPair_false n true x y (fun _ => by omega)
  have hiff : (x.val + y.val) / 2 ^ s < q / 2 ^ s ↔ x.val + y.val < q := by
    constructor
    · intro hlt
      have h1 : (x.val + y.val) / 2 ^ s + 1 ≤ q / 2 ^ s := hlt
      have hmul : ((x.val + y.val) / 2 ^ s + 1) * 2 ^ s ≤ q / 2 ^ s * 2 ^ s :=
        Nat.mul_le_mul_right _ h1
      have h2 : x.val + y.val < ((x.val + y.val) / 2 ^ s + 1) * 2 ^ s := by
        have := Nat.div_add_mod (x.val + y.val) (2 ^ s)
        have := Nat.mod_lt (x.val + y.val) hpos
        linarith
      have h3 : q / 2 ^ s * 2 ^ s ≤ q := Nat.div_mul_le_self q (2 ^ s)
      omega
    · intro hlt
      by_contra hge
      have hle : q / 2 ^ s ≤ (x.val + y.val) / 2 ^ s := not_lt.mp hge
      have hmul : q / 2 ^ s * 2 ^ s ≤ (x.val + y.val) / 2 ^ s * 2 ^ s :=
        Nat.mul_le_mul_right _ hle
      have hle2 : (x.val + y.val) / 2 ^ s * 2 ^ s ≤ x.val + y.val := Nat.div_mul_le_self _ _
      exact hwin ⟨le_trans hmul hle2, hlt⟩
  have hdec : decide ((x.val + y.val) / 2 ^ (n - msbs) < q / 2 ^ (n - msbs)) =
      decide (x.val + y.val < q) := by
    simp only [show n - msbs = s from rfl, hiff]
  have hstep13 : xAncStep6 n (ltYMsbStep6 n (n - msbs) (q / 2 ^ (n - msbs))
      (caddXYStep6 n ⟨true, x, y, false, false, false⟩)) =
      ⟨true, x, (caddXYPair n true x false (y, false)).1, false,
        (caddXYPair n true x false (y, false)).2, !decide (x.val + y.val < q)⟩ := by
    simp only [caddXYStep6, ltYMsbStep6, xAncStep6, Equiv.coe_fn_mk, Prod.mk.eta, hY, hdec,
      Bool.false_xor]
  have hchain : efficientCtrlModAddPerm n msbs q ⟨true, x, y, false, false, false⟩ =
      cltYXMsbStep6 n (n - msbs) (csubQStep6 n q (xAncStep6 n
        (ltYMsbStep6 n (n - msbs) (q / 2 ^ (n - msbs))
          (caddXYStep6 n ⟨true, x, y, false, false, false⟩)))) := rfl
  rw [hchain, hstep13]
  by_cases hge : q ≤ x.val + y.val
  · have hlt_f : decide (x.val + y.val < q) = false := decide_eq_false (not_lt.mpr hge)
    have hq_mod : q % 2 ^ (n + 1) = q := Nat.mod_eq_of_lt (by omega)
    have hsub : subConstPair n q (caddXYPair n true x false (y, false)) =
        (⟨x.val + y.val - q, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      simp only [subConstPair, Equiv.trans_apply, Equiv.apply_symm_apply, addConstFin_symm_val,
        hY, hq_mod]
      have h1 : x.val + y.val + (2 ^ (n + 1) - q) = (x.val + y.val - q) + 2 ^ (n + 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), packReg1_val]
      simp
    have hmod : (x.val + y.val) % q = x.val + y.val - q := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have hcmp' : (x.val + y.val - q) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs) := hcmp hge
    rw [hlt_f]
    simp [csubQStep6, cltYXMsbStep6, hsub, hcmp', hmod]
  · have hlt : x.val + y.val < q := not_le.mp hge
    have hlt_t : decide (x.val + y.val < q) = true := decide_eq_true hlt
    have hya : caddXYPair n true x false (y, false) = (⟨x.val + y.val, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      rw [hY, packReg1_val]
      simp
    have hmod : (x.val + y.val) % q = x.val + y.val := Nat.mod_eq_of_lt hlt
    have hge_div : ¬ ((x.val + y.val) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs)) :=
      not_lt.mpr (Nat.div_le_div_right (Nat.le_add_right _ _))
    rw [hlt_t, hya]
    simp [csubQStep6, cltYXMsbStep6, hge_div, hmod]

/-- **Full-precision exactness of Algorithm 9**: when `msbs = n`, Algorithm 9 is 100% exact on
all inputs `ctrl : Bool` and $x, y < q$. -/
theorem efficientCtrlModAdd_exact_of_full_msbs {n q : ℕ} (hqn : q < 2 ^ n) (ctrl : Bool)
    (x y : Fin (2 ^ n)) (hxq : x.val < q) (hyq : y.val < q) :
    efficientCtrlModAddPerm n n q ⟨ctrl, x, y, false, false, false⟩ =
      ⟨ctrl, x,
        ⟨if ctrl then (x.val + y.val) % q else y.val, by
          cases ctrl
          · exact lt_trans hyq hqn
          · exact lt_trans (Nat.mod_lt _ (by omega)) hqn⟩,
        false, false, false⟩ := by
  cases ctrl
  · apply efficientCtrlModAdd_correct_false
    simpa using hyq
  · apply efficientCtrlModAdd_correct_true hqn x y hxq hyq
    · simp
    · intro hge
      simp only [Nat.sub_self, pow_zero, Nat.div_one]
      omega

/-- Helper: if `x < q`, `y < q`, `q ≤ x + y`, and `(x + y - q) / 2^s ≥ x / 2^s`, then
`(x, y) ∈ Finset.range q ×ˢ Finset.Ico (q - 2^s) (q - 2^s + 2^s)`. -/
private lemma mem_badCmp_of_div_ge {q s x y : ℕ} (hxq : x < q) (hyq : y < q) (hge : q ≤ x + y)
    (hdiv_ge : x / 2 ^ s ≤ (x + y - q) / 2 ^ s) :
    (x, y) ∈ Finset.range q ×ˢ Finset.Ico (q - 2 ^ s) (q - 2 ^ s + 2 ^ s) := by
  have hdiv_le : (x + y - q) / 2 ^ s ≤ x / 2 ^ s := Nat.div_le_div_right (by omega)
  have hdiv_eq : (x + y - q) / 2 ^ s = x / 2 ^ s := le_antisymm hdiv_le hdiv_ge
  have hpos := Nat.two_pow_pos s
  have hdm1 := Nat.div_add_mod x (2 ^ s)
  have hdm2 := Nat.div_add_mod (x + y - q) (2 ^ s)
  rw [hdiv_eq] at hdm2
  have hmod1 := Nat.mod_lt x hpos
  have hmod2 := Nat.mod_lt (x + y - q) hpos
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hxq, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩

/-- Helper: if `x, y < q`, `2^n ≤ x + y`, and `(x + y - 2^n) % 2^lsbs + f ≥ 2^lsbs`, then
`(x, y)` lies in the `badCarry` image finset of size at most `q * f * 2^(n - lsbs)`. -/
private lemma mem_badCarry_of_carry {n lsbs f q x y : ℕ} (hlsbs : lsbs ≤ n) (hf0 : 0 < f)
    (hfl : f < 2 ^ lsbs) (hq : q = 2 ^ n - f) (hxq : x < q) (hyq : y < q)
    (hge : 2 ^ n ≤ x + y) (hcar : ¬ ((x + y - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs)) :
    (x, y) ∈ (Finset.range q ×ˢ (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f)).image
      fun t => (t.1, 2 ^ n + t.2.1 * 2 ^ lsbs + (2 ^ lsbs - f + t.2.2) - t.1) := by
  have hpos := Nat.two_pow_pos lsbs
  have hpow : 2 ^ n = 2 ^ (n - lsbs) * 2 ^ lsbs := by
    rw [← pow_add, Nat.sub_add_cancel hlsbs]
  have hdiff_lt : x + y - 2 ^ n < 2 ^ n := by omega
  have hhi_lt : (x + y - 2 ^ n) / 2 ^ lsbs < 2 ^ (n - lsbs) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]
    exact hdiff_lt
  have hlo_lt : (x + y - 2 ^ n) % 2 ^ lsbs < 2 ^ lsbs := Nat.mod_lt _ hpos
  have hdm := Nat.div_add_mod (x + y - 2 ^ n) (2 ^ lsbs)
  have hmul : (x + y - 2 ^ n) / 2 ^ lsbs * 2 ^ lsbs + (x + y - 2 ^ n) % 2 ^ lsbs =
      x + y - 2 ^ n := by linarith
  rw [Finset.mem_image]
  refine ⟨(x, (x + y - 2 ^ n) / 2 ^ lsbs, (x + y - 2 ^ n) % 2 ^ lsbs - (2 ^ lsbs - f)), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hxq,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hhi_lt,
        Finset.mem_range.mpr (show (x + y - 2 ^ n) % 2 ^ lsbs - (2 ^ lsbs - f) < f by omega)⟩⟩
  · refine Prod.ext rfl ?_; dsimp; omega

/-- **Quantitative failure-count bound for Algorithm 9 (`main.tex:595`)**:
on $(x, y) \in \{0, \dots, q-1\}^2$, Algorithm 9 fails on at most $2 q \cdot 2^{n - \text{msbs}}$
input pairs (and at most $q \cdot 2^{n - \text{msbs}}$ when `control = false`). -/
theorem efficientCtrlModAdd_fail_card_le {n msbs q : ℕ} (hqn : q < 2 ^ n) (ctrl : Bool) :
    ((Finset.range q ×ˢ Finset.range q).filter fun p =>
      if h : p.1 < q ∧ p.2 < q then
        efficientCtrlModAddPerm n msbs q
            ⟨ctrl, ⟨p.1, lt_trans h.1 hqn⟩, ⟨p.2, lt_trans h.2 hqn⟩, false, false, false⟩ ≠
          ⟨ctrl, ⟨p.1, lt_trans h.1 hqn⟩,
            ⟨if ctrl then (p.1 + p.2) % q else p.2, by
              cases ctrl
              · exact lt_trans h.2 hqn
              · exact lt_trans (Nat.mod_lt _ (by omega)) hqn⟩,
            false, false, false⟩
      else False).card ≤ (if ctrl then 2 else 1) * q * 2 ^ (n - msbs) := by
  set s := n - msbs
  have hpos := Nat.two_pow_pos s
  cases ctrl
  · set badF : Finset (ℕ × ℕ) :=
      Finset.range q ×ˢ Finset.Ico (q / 2 ^ s * 2 ^ s) (q / 2 ^ s * 2 ^ s + 2 ^ s)
    have hsub : ((Finset.range q ×ˢ Finset.range q).filter fun p =>
        if h : p.1 < q ∧ p.2 < q then
          efficientCtrlModAddPerm n msbs q
            ⟨false, ⟨p.1, lt_trans h.1 hqn⟩, ⟨p.2, lt_trans h.2 hqn⟩, false, false, false⟩ ≠
          ⟨false, ⟨p.1, lt_trans h.1 hqn⟩, ⟨p.2, lt_trans h.2 hqn⟩, false, false, false⟩
        else False) ⊆ badF := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      have hlt : p.1 < q ∧ p.2 < q := hp.1
      simp only [hlt] at hp
      have hge : q / 2 ^ s * 2 ^ s ≤ p.2 := by
        by_contra hnot
        exact hp.2 (efficientCtrlModAdd_correct_false ⟨p.1, lt_trans hlt.1 hqn⟩
          ⟨p.2, lt_trans hlt.2 hqn⟩ (not_le.mp hnot))
      have hq_lt : q < q / 2 ^ s * 2 ^ s + 2 ^ s := by
        have := Nat.div_add_mod q (2 ^ s)
        have := Nat.mod_lt q hpos
        linarith
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1,
        Finset.mem_Ico.mpr ⟨hge, lt_trans hlt.2 hq_lt⟩⟩
    have hcard : badF.card = 1 * q * 2 ^ s := by
      simp [badF]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard)
  · set bad1 : Finset (ℕ × ℕ) :=
      (Finset.range q ×ˢ Finset.range (2 ^ s)).image
        fun p => (p.1, q / 2 ^ s * 2 ^ s + p.2 - p.1)
    set bad2 : Finset (ℕ × ℕ) :=
      Finset.range q ×ˢ Finset.Ico (q - 2 ^ s) (q - 2 ^ s + 2 ^ s)
    have hsub : ((Finset.range q ×ˢ Finset.range q).filter fun p =>
        if h : p.1 < q ∧ p.2 < q then
          efficientCtrlModAddPerm n msbs q
            ⟨true, ⟨p.1, lt_trans h.1 hqn⟩, ⟨p.2, lt_trans h.2 hqn⟩, false, false, false⟩ ≠
          ⟨true, ⟨p.1, lt_trans h.1 hqn⟩, ⟨(p.1 + p.2) % q,
            lt_trans (Nat.mod_lt _ (by omega)) hqn⟩, false, false, false⟩
        else False) ⊆ bad1 ∪ bad2 := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      have hlt : p.1 < q ∧ p.2 < q := hp.1
      simp only [hlt] at hp
      rw [Finset.mem_union]
      by_cases hwin : q / 2 ^ s * 2 ^ s ≤ p.1 + p.2 ∧ p.1 + p.2 < q
      · left
        have hq_lt : q < q / 2 ^ s * 2 ^ s + 2 ^ s := by
          have := Nat.div_add_mod q (2 ^ s)
          have := Nat.mod_lt q hpos
          linarith
        rw [Finset.mem_image]
        refine ⟨(p.1, p.1 + p.2 - q / 2 ^ s * 2 ^ s), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt.1,
            Finset.mem_range.mpr (by omega)⟩
        · refine Prod.ext rfl ?_; dsimp only; omega
      · right
        have hcmp_fail : ¬ (q ≤ p.1 + p.2 → (p.1 + p.2 - q) / 2 ^ s < p.1 / 2 ^ s) := by
          intro hcmp
          exact hp.2 (efficientCtrlModAdd_correct_true hqn ⟨p.1, lt_trans hlt.1 hqn⟩
            ⟨p.2, lt_trans hlt.2 hqn⟩ hlt.1 hlt.2 hwin hcmp)
        rcases not_imp.mp hcmp_fail with ⟨hge, hnotlt⟩
        exact mem_badCmp_of_div_ge hlt.1 hlt.2 hge (not_lt.mp hnotlt)
    have hc1 : bad1.card ≤ q * 2 ^ s := by
      calc bad1.card ≤ (Finset.range q ×ˢ Finset.range (2 ^ s)).card := Finset.card_image_le
        _ = q * 2 ^ s := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
    have hc2 : bad2.card = q * 2 ^ s := by simp [bad2]
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (by simp only [↓reduceIte]; linarith))

/-! ### Algorithm 10: Pseudo-Mersenne Controlled Addition (`algo:special-add`) -/

/-- Step 2 of Algorithm 10: `cadd_uint(anc_y, f, y_reg[:lsbs])`. -/
def caddLsbsAncYStep5 (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) : Equiv.Perm (CtrlAddState n) where
  toFun s :=
    if s.ancY then ⟨s.control, s.x, addLsbsFin n lsbs f hlsbs s.y, s.ancX, true⟩ else s
  invFun s :=
    if s.ancY then ⟨s.control, s.x, (addLsbsFin n lsbs f hlsbs).symm s.y, s.ancX, true⟩ else s
  left_inv s := by rcases s with ⟨c, x, y, ax, ay⟩; cases ay <;> simp
  right_inv s := by rcases s with ⟨c, x, y, ax, ay⟩; cases ay <;> simp

/-- **Algorithm 10 (`algo:special-add`, `main.tex:617-629`)**: pseudo-Mersenne controlled modular
addition for $q = 2^n - f$ (does not handle $x + y = q$):
1. `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`
2. `cadd_uint(anc_y, f, y_reg[:lsbs])`
3. `clt_uint(control, y_reg[-msbs:], x_reg[-msbs:], anc_y)`. -/
def pseudoMersenneCtrlModAddPerm (n lsbs msbs f : ℕ) (hlsbs : lsbs ≤ n) :
    Equiv.Perm (CtrlAddState n) :=
  (caddXYStep5 n)
    |>.trans (caddLsbsAncYStep5 n lsbs f hlsbs)
    |>.trans (cltYXStep5 n (n - msbs))

/-- Quantum unitary operator realizing Algorithm 10 on `EuclideanSpace ℂ (CtrlAddState n)`. -/
noncomputable def pseudoMersenneCtrlModAddUnitary (n lsbs msbs f : ℕ) (hlsbs : lsbs ≤ n) :
    EuclideanSpace ℂ (CtrlAddState n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (CtrlAddState n) :=
  statePermUnitary (pseudoMersenneCtrlModAddPerm n lsbs msbs f hlsbs)

private lemma addLsbsFin_val_of_lt {n lsbs f : ℕ} (hlsbs : lsbs ≤ n) (y : Fin (2 ^ n))
    (hnocarry : y.val % 2 ^ lsbs + f < 2 ^ lsbs) :
    (addLsbsFin n lsbs f hlsbs y).val = y.val + f := by
  simp only [addLsbsFin, Equiv.coe_fn_mk, caddLsbsReg1_fst_true, Nat.mod_eq_of_lt hnocarry]
  have hdm := Nat.div_add_mod y.val (2 ^ lsbs)
  have hmul : y.val / 2 ^ lsbs * 2 ^ lsbs + y.val % 2 ^ lsbs = y.val := by linarith
  omega

/-- **Algorithm 10 correctness (`control = false`)**: unconditionally exact for all $x, y < 2^n$. -/
theorem pseudoMersenneCtrlModAdd_correct_false {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (x y : Fin (2 ^ n)) :
    pseudoMersenneCtrlModAddPerm n lsbs msbs f hlsbs ⟨false, x, y, false, false⟩ =
      ⟨false, x, y, false, false⟩ := by
  simp [pseudoMersenneCtrlModAddPerm, caddXYStep5, caddLsbsAncYStep5, cltYXStep5, caddXYPair]

/-- **Algorithm 10 correctness (`control = true`)**: for $q = 2^n - f$ ($0 < f < 2^n$),
Algorithm 10 maps `⟨true, x, y, false, false⟩` cleanly to `⟨true, x, (x + y) % q, false, false⟩`
whenever either:
- $x + y < q$, OR
- $2^n \le x + y$, adding $f$ to the bottom `lsbs` bits of $x + y - 2^n$ does not carry, and
  $(x + y - q) / 2^{n - \text{msbs}} < x / 2^{n - \text{msbs}}$. -/
theorem pseudoMersenneCtrlModAdd_correct_true {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (x y : Fin (2 ^ n))
    (hxq : x.val < 2 ^ n - f) (hyq : y.val < 2 ^ n - f)
    (hgood : x.val + y.val < 2 ^ n - f ∨
      (2 ^ n ≤ x.val + y.val ∧
        (x.val + y.val - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs ∧
        (x.val + y.val - (2 ^ n - f)) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs))) :
    pseudoMersenneCtrlModAddPerm n lsbs msbs f hlsbs ⟨true, x, y, false, false⟩ =
      ⟨true, x,
        ⟨(x.val + y.val) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
        false, false⟩ := by
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hY : (packReg1 n (caddXYPair n true x false (y, false))).val = x.val + y.val :=
    caddXYPair_false n true x y (fun _ => by omega)
  rcases hgood with hlt | ⟨hge, hnocarry, hcmp⟩
  · have hya : caddXYPair n true x false (y, false) = (⟨x.val + y.val, by omega⟩, false) := by
      apply (packReg1 n).injective
      ext
      rw [hY, packReg1_val]
      simp
    have hmod : (x.val + y.val) % (2 ^ n - f) = x.val + y.val := Nat.mod_eq_of_lt hlt
    have hge_div : ¬ ((x.val + y.val) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs)) :=
      not_lt.mpr (Nat.div_le_div_right (Nat.le_add_right _ _))
    simp only [pseudoMersenneCtrlModAddPerm, Equiv.trans_apply, caddXYStep5, caddLsbsAncYStep5,
      cltYXStep5, Equiv.coe_fn_mk, hya, Bool.false_eq_true, ↓reduceIte, hge_div, decide_false,
      Bool.true_and, Bool.xor_false, hmod]
  · have hya : caddXYPair n true x false (y, false) =
        (⟨x.val + y.val - 2 ^ n, by omega⟩, true) := by
      apply (packReg1 n).injective
      ext
      rw [hY, packReg1_val]
      simp only [Bool.toNat_true, one_mul]
      omega
    have hadd_f : addLsbsFin n lsbs f hlsbs ⟨x.val + y.val - 2 ^ n, by omega⟩ =
        ⟨x.val + y.val - (2 ^ n - f), by omega⟩ := by
      ext
      rw [addLsbsFin_val_of_lt hlsbs _ hnocarry]
      dsimp only
      omega
    have hmod : (x.val + y.val) % (2 ^ n - f) = x.val + y.val - (2 ^ n - f) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [pseudoMersenneCtrlModAddPerm, Equiv.trans_apply, caddXYStep5, caddLsbsAncYStep5,
      cltYXStep5, Equiv.coe_fn_mk, hya, ↓reduceIte, hadd_f, hcmp, decide_true, Bool.true_and,
      Bool.xor_self, hmod]

/-- **Algorithm 10 does not handle $x + y = q$ (`main.tex:618`)**:
when `control = true` and $x + y = q = 2^n - f$, Algorithm 10 leaves `y_reg = q` instead of `0`. -/
theorem pseudoMersenneCtrlModAdd_fails_sum_eq_q {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (x y : Fin (2 ^ n)) (hsum : x.val + y.val = 2 ^ n - f) :
    pseudoMersenneCtrlModAddPerm n lsbs msbs f hlsbs ⟨true, x, y, false, false⟩ =
      ⟨true, x, ⟨2 ^ n - f, by omega⟩, false, false⟩ := by
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hY : (packReg1 n (caddXYPair n true x false (y, false))).val = 2 ^ n - f := by
    rw [caddXYPair_false n true x y (fun _ => by omega)]
    simpa using hsum
  have hya : caddXYPair n true x false (y, false) = (⟨2 ^ n - f, by omega⟩, false) := by
    apply (packReg1 n).injective
    ext
    rw [hY, packReg1_val]
    simp
  have hge_div : ¬ ((2 ^ n - f) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs)) :=
    not_lt.mpr (Nat.div_le_div_right (by omega))
  simp only [pseudoMersenneCtrlModAddPerm, Equiv.trans_apply, caddXYStep5, caddLsbsAncYStep5,
    cltYXStep5, Equiv.coe_fn_mk, hya, Bool.false_eq_true, ↓reduceIte, hge_div, decide_false,
    Bool.true_and, Bool.xor_false]

/-- **Quantitative failure-count bound for Algorithm 10 (`main.tex:615-631`)**:
for $q = 2^n - f$ ($0 < f < 2^{\text{lsbs}}$, `lsbs ≤ n`) and `control = true`, the number of
failing pairs $(x, y) \in \{0, \dots, q - 1\}^2$ is at most
$q \cdot (f + f \cdot 2^{n - \text{lsbs}} + 2^{n - \text{msbs}})$. -/
theorem pseudoMersenneCtrlModAdd_fail_card_le {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfl : f < 2 ^ lsbs) :
    have hfn : f < 2 ^ n := lt_of_lt_of_le hfl (Nat.pow_le_pow_right (by norm_num) hlsbs)
    ((Finset.range (2 ^ n - f) ×ˢ Finset.range (2 ^ n - f)).filter fun p =>
      if h : p.1 < 2 ^ n ∧ p.2 < 2 ^ n then
        pseudoMersenneCtrlModAddPerm n lsbs msbs f hlsbs
          ⟨true, ⟨p.1, h.1⟩, ⟨p.2, h.2⟩, false, false⟩ ≠
        ⟨true, ⟨p.1, h.1⟩,
          ⟨(p.1 + p.2) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
          false, false⟩
      else False).card ≤ (2 ^ n - f) * (f + f * 2 ^ (n - lsbs) + 2 ^ (n - msbs)) := by
  have hfn : f < 2 ^ n := lt_of_lt_of_le hfl (Nat.pow_le_pow_right (by norm_num) hlsbs)
  set q := 2 ^ n - f
  set s := n - msbs
  set badGap : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ Finset.range f).image fun p => (p.1, q + p.2 - p.1)
  set badCarry : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f)).image
      fun t => (t.1, 2 ^ n + t.2.1 * 2 ^ lsbs + (2 ^ lsbs - f + t.2.2) - t.1)
  set badCmp : Finset (ℕ × ℕ) :=
    Finset.range q ×ˢ Finset.Ico (q - 2 ^ s) (q - 2 ^ s + 2 ^ s)
  have hsub : ((Finset.range q ×ˢ Finset.range q).filter fun p =>
      if h : p.1 < 2 ^ n ∧ p.2 < 2 ^ n then
        pseudoMersenneCtrlModAddPerm n lsbs msbs f hlsbs
          ⟨true, ⟨p.1, h.1⟩, ⟨p.2, h.2⟩, false, false⟩ ≠
        ⟨true, ⟨p.1, h.1⟩,
          ⟨(p.1 + p.2) % q, lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
          false, false⟩
      else False) ⊆ badGap ∪ (badCarry ∪ badCmp) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : p.1 < 2 ^ n := by omega
    have h2 : p.2 < 2 ^ n := by omega
    have hlt : p.1 < 2 ^ n ∧ p.2 < 2 ^ n := ⟨h1, h2⟩
    simp only [hlt] at hp
    have hbad : ¬ (p.1 + p.2 < q ∨
        (2 ^ n ≤ p.1 + p.2 ∧ (p.1 + p.2 - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs ∧
          (p.1 + p.2 - q) / 2 ^ s < p.1 / 2 ^ s)) :=
      fun hg => hp.2 (pseudoMersenneCtrlModAdd_correct_true hlsbs hf0 hfn ⟨p.1, h1⟩ ⟨p.2, h2⟩
        hp.1.1 hp.1.2 hg)
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hge : 2 ^ n ≤ p.1 + p.2
    · right
      by_cases hcar : (p.1 + p.2 - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs
      · right
        have hdiv_ge : p.1 / 2 ^ s ≤ (p.1 + p.2 - q) / 2 ^ s := by
          by_contra hnot
          exact hbad (Or.inr ⟨hge, hcar, not_le.mp hnot⟩)
        exact mem_badCmp_of_div_ge hp.1.1 hp.1.2 (by omega) hdiv_ge
      · left
        exact mem_badCarry_of_carry hlsbs hf0 hfl rfl hp.1.1 hp.1.2 hge hcar
    · left
      rw [Finset.mem_image]
      refine ⟨(p.1, p.1 + p.2 - q), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
          Finset.mem_range.mpr (by omega)⟩
      · refine Prod.ext rfl ?_; dsimp only; omega
  have hc1 : badGap.card ≤ q * f := by
    calc badGap.card ≤ (Finset.range q ×ˢ Finset.range f).card := Finset.card_image_le
      _ = q * f := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hc2 : badCarry.card ≤ q * (f * 2 ^ (n - lsbs)) := by
    calc badCarry.card
        ≤ (Finset.range q ×ˢ (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f)).card :=
          Finset.card_image_le
      _ = q * (2 ^ (n - lsbs) * f) := by
          simp [Finset.card_product]
      _ = q * (f * 2 ^ (n - lsbs)) := by ring
  have hc3 : badCmp.card = q * 2 ^ s := by simp [badCmp]
  have hle := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le badGap (badCarry ∪ badCmp)
  have hu2 := Finset.card_union_le badCarry badCmp
  have hrhs : q * (f + f * 2 ^ (n - lsbs) + 2 ^ s) =
      q * f + q * (f * 2 ^ (n - lsbs)) + q * 2 ^ s := by ring
  linarith

/-! ### Algorithm 11: Pseudo-Mersenne Controlled Addition Handling `x + y = q` -/

/-- Step 1 of Algorithm 11: `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`. -/
def caddXYStep7 (n : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s :=
    let ya := caddXYPair n s.control s.x s.ancX (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2, s.anc, s.yIsQ⟩
  invFun s :=
    let ya := (caddXYPair n s.control s.x s.ancX).symm (s.y, s.ancY)
    ⟨s.control, s.x, ya.1, s.ancX, ya.2, s.anc, s.yIsQ⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 2 of Algorithm 11: `y_is_q = all(y_reg[-msbs:])`. -/
def allMsbsOneStep7 (n msbs : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc, s.yIsQ ^^ allMsbsOne n msbs s.y⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc, s.yIsQ ^^ allMsbsOne n msbs s.y⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 3 of Algorithm 11: `cxor(y_is_q, q, y_reg)`. -/
def cxorQStep7 (n q : ℕ) (hqn : q < 2 ^ n) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s :=
    if s.yIsQ then ⟨s.control, s.x, xorConstFin n q hqn s.y, s.ancX, s.ancY, s.anc, true⟩ else s
  invFun s :=
    if s.yIsQ then ⟨s.control, s.x, (xorConstFin n q hqn).symm s.y, s.ancX, s.ancY, s.anc, true⟩
    else s
  left_inv s := by rcases s with ⟨c, x, y, ax, ay, a, yq⟩; cases yq <;> simp
  right_inv s := by rcases s with ⟨c, x, y, ax, ay, a, yq⟩; cases yq <;> simp

/-- Step 4 of Algorithm 11: `cx(anc_y, anc)`. -/
def cxAncYAncStep7 (n : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc ^^ s.ancY, s.yIsQ⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc ^^ s.ancY, s.yIsQ⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 5 of Algorithm 11: `cadd_uint(anc, f, y_reg[:lsbs])`. -/
def caddLsbsAncStep7 (n lsbs f : ℕ) (hlsbs : lsbs ≤ n) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s :=
    if s.anc then ⟨s.control, s.x, addLsbsFin n lsbs f hlsbs s.y, s.ancX, s.ancY, true, s.yIsQ⟩
    else s
  invFun s :=
    if s.anc then
      ⟨s.control, s.x, (addLsbsFin n lsbs f hlsbs).symm s.y, s.ancX, s.ancY, true, s.yIsQ⟩
    else s
  left_inv s := by rcases s with ⟨c, x, y, ax, ay, a, yq⟩; cases a <;> simp
  right_inv s := by rcases s with ⟨c, x, y, ax, ay, a, yq⟩; cases a <;> simp

/-- Step 6 of Algorithm 11: `cx(anc, anc_y)`. -/
def cxAncAncYStep7 (n : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY ^^ s.anc, s.anc, s.yIsQ⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY ^^ s.anc, s.anc, s.yIsQ⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 7 of Algorithm 11: `clt_uint(control, y_reg[-msbs:], x_reg[-msbs:], anc)`. -/
def cltYXMsbStep7 (n s : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun st :=
    ⟨st.control, st.x, st.y, st.ancX, st.ancY,
      st.anc ^^ (st.control && decide (st.y.val / 2 ^ s < st.x.val / 2 ^ s)), st.yIsQ⟩
  invFun st :=
    ⟨st.control, st.x, st.y, st.ancX, st.ancY,
      st.anc ^^ (st.control && decide (st.y.val / 2 ^ s < st.x.val / 2 ^ s)), st.yIsQ⟩
  left_inv st := by cases st; simp
  right_inv st := by cases st; simp

/-- Step 8 of Algorithm 11: `cx(y_is_q, anc)`. -/
def cxYIsQAncStep7 (n : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc ^^ s.yIsQ, s.yIsQ⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc ^^ s.yIsQ, s.yIsQ⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- Step 9 of Algorithm 11: `y_is_q = all(not y_reg[-msbs:])`. -/
def allMsbsZeroStep7 (n msbs : ℕ) : Equiv.Perm (HandleQCtrlAddState n) where
  toFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc, s.yIsQ ^^ allMsbsZero n msbs s.y⟩
  invFun s := ⟨s.control, s.x, s.y, s.ancX, s.ancY, s.anc, s.yIsQ ^^ allMsbsZero n msbs s.y⟩
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp

/-- **Algorithm 11 (`algo:special-add-handleq`, `main.tex:635-654`)**: pseudo-Mersenne controlled
modular addition for $q = 2^n - f$ that handles $x + y = q$:
1. `cadd_uint(control, x_reg + anc_x, y_reg + anc_y)`
2. `y_is_q = all(y_reg[-msbs:])`
3. `cxor(y_is_q, q, y_reg)`
4. `cx(anc_y, anc)`
5. `cadd_uint(anc, f, y_reg[:lsbs])`
6. `cx(anc, anc_y)`
7. `clt_uint(control, y_reg[-msbs:], x_reg[-msbs:], anc)`
8. `cx(y_is_q, anc)`
9. `y_is_q = all(not y_reg[-msbs:])`. -/
def pseudoMersenneCtrlModAddHandleQPerm (n lsbs msbs f : ℕ) (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) : Equiv.Perm (HandleQCtrlAddState n) :=
  (caddXYStep7 n)
    |>.trans (allMsbsOneStep7 n msbs)
    |>.trans (cxorQStep7 n (2 ^ n - f) (by omega))
    |>.trans (cxAncYAncStep7 n)
    |>.trans (caddLsbsAncStep7 n lsbs f hlsbs)
    |>.trans (cxAncAncYStep7 n)
    |>.trans (cltYXMsbStep7 n (n - msbs))
    |>.trans (cxYIsQAncStep7 n)
    |>.trans (allMsbsZeroStep7 n msbs)

/-- Quantum unitary operator realizing Algorithm 11 on `EuclideanSpace ℂ _`. -/
noncomputable def pseudoMersenneCtrlModAddHandleQUnitary (n lsbs msbs f : ℕ) (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) :
    EuclideanSpace ℂ (HandleQCtrlAddState n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (HandleQCtrlAddState n) :=
  statePermUnitary (pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn)

/-- **Algorithm 11 handles $x + y = q$ (`algo:special-add-handleq`, `main.tex:633-654`)**:
for $q = 2^n - f$ with $0 < f < 2^{n - \text{msbs}} \le x$ and $x + y = q$, Algorithm 11 maps
`⟨true, x, y, false, false, false, false⟩` cleanly to `⟨true, x, 0, false, false, false, false⟩`
with all four ancillas restored to `false`. -/
theorem pseudoMersenneCtrlModAddHandleQ_sum_eq_q {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (hf_msbs : f < 2 ^ (n - msbs))
    (x y : Fin (2 ^ n)) (hsum : x.val + y.val = 2 ^ n - f)
    (hx_msbs : 2 ^ (n - msbs) ≤ x.val) :
    pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
        ⟨true, x, y, false, false, false, false⟩ =
      ⟨true, x, ⟨0, Nat.two_pow_pos n⟩, false, false, false, false⟩ := by
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hY : (packReg1 n (caddXYPair n true x false (y, false))).val = 2 ^ n - f := by
    rw [caddXYPair_false n true x y (fun _ => by omega)]
    simpa using hsum
  have hya : caddXYPair n true x false (y, false) = (⟨2 ^ n - f, by omega⟩, false) := by
    apply (packReg1 n).injective
    ext
    rw [hY, packReg1_val]
    simp
  have hall1 : allMsbsOne n msbs ⟨2 ^ n - f, by omega⟩ = true := by
    simp only [allMsbsOne, decide_eq_true_eq]
    omega
  have hxor0 : xorConstFin n (2 ^ n - f) (by omega) ⟨2 ^ n - f, by omega⟩ =
      ⟨0, Nat.two_pow_pos n⟩ := by
    ext
    simp [xorConstFin]
  have hlt_x : 0 / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs) := by
    rw [Nat.zero_div]
    exact Nat.div_pos hx_msbs (Nat.two_pow_pos _)
  have hall0 : allMsbsZero n msbs ⟨0, Nat.two_pow_pos n⟩ = true := by
    simp [allMsbsZero]
  simp only [pseudoMersenneCtrlModAddHandleQPerm, Equiv.trans_apply, caddXYStep7, allMsbsOneStep7,
    cxorQStep7, cxAncYAncStep7, caddLsbsAncStep7, cxAncAncYStep7, cltYXMsbStep7, cxYIsQAncStep7,
    allMsbsZeroStep7, Equiv.coe_fn_mk, hya, hall1, Bool.false_xor, ↓reduceIte, hxor0,
    Bool.false_eq_true, hlt_x, decide_true, Bool.true_and, Bool.xor_self, hall0]

/-- **Algorithm 11 correctness (`control = false`)**: leaves `y` unchanged and all ancillas
`false` whenever $2^{n - \text{msbs}} \le y < 2^n - 2^{n - \text{msbs}}$. -/
theorem pseudoMersenneCtrlModAddHandleQ_correct_false {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (x y : Fin (2 ^ n))
    (hy_lo : 2 ^ (n - msbs) ≤ y.val) (hy_hi : y.val < 2 ^ n - 2 ^ (n - msbs)) :
    pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
        ⟨false, x, y, false, false, false, false⟩ =
      ⟨false, x, y, false, false, false, false⟩ := by
  have hall1 : allMsbsOne n msbs y = false := by
    simp only [allMsbsOne, decide_eq_false_iff_not, not_le]
    exact hy_hi
  have hall0 : allMsbsZero n msbs y = false := by
    simp only [allMsbsZero, decide_eq_false_iff_not, not_lt]
    exact hy_lo
  simp only [pseudoMersenneCtrlModAddHandleQPerm, Equiv.trans_apply, caddXYStep7, allMsbsOneStep7,
    cxorQStep7, cxAncYAncStep7, caddLsbsAncStep7, cxAncAncYStep7, cltYXMsbStep7, cxYIsQAncStep7,
    allMsbsZeroStep7, caddXYPair, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, hall1, hall0,
    Bool.xor_false, Bool.false_and]

/-- **Algorithm 11 correctness (`control = true`, no overflow $x + y < q$)**: maps
`⟨true, x, y, false, false, false, false⟩` cleanly to `⟨true, x, x + y, false, false, false, false⟩`
whenever $2^{n - \text{msbs}} \le x + y < 2^n - 2^{n - \text{msbs}}$ and $x + y < 2^n - f$. -/
theorem pseudoMersenneCtrlModAddHandleQ_correct_true_lt {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (x y : Fin (2 ^ n))
    (hlt : x.val + y.val < 2 ^ n - f)
    (hlo : 2 ^ (n - msbs) ≤ x.val + y.val)
    (hhi : x.val + y.val < 2 ^ n - 2 ^ (n - msbs)) :
    pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
        ⟨true, x, y, false, false, false, false⟩ =
      ⟨true, x,
        ⟨(x.val + y.val) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
        false, false, false, false⟩ := by
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hY : (packReg1 n (caddXYPair n true x false (y, false))).val = x.val + y.val :=
    caddXYPair_false n true x y (fun _ => by omega)
  have hya : caddXYPair n true x false (y, false) = (⟨x.val + y.val, by omega⟩, false) := by
    apply (packReg1 n).injective
    ext
    rw [hY, packReg1_val]
    simp
  have hall1 : allMsbsOne n msbs ⟨x.val + y.val, by omega⟩ = false := by
    simp only [allMsbsOne, decide_eq_false_iff_not, not_le]
    exact hhi
  have hall0 : allMsbsZero n msbs ⟨x.val + y.val, by omega⟩ = false := by
    simp only [allMsbsZero, decide_eq_false_iff_not, not_lt]
    exact hlo
  have hge_div : ¬ ((x.val + y.val) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs)) :=
    not_lt.mpr (Nat.div_le_div_right (Nat.le_add_right _ _))
  have hmod : (x.val + y.val) % (2 ^ n - f) = x.val + y.val := Nat.mod_eq_of_lt hlt
  simp only [pseudoMersenneCtrlModAddHandleQPerm, Equiv.trans_apply, caddXYStep7, allMsbsOneStep7,
    cxorQStep7, cxAncYAncStep7, caddLsbsAncStep7, cxAncAncYStep7, cltYXMsbStep7, cxYIsQAncStep7,
    allMsbsZeroStep7, Equiv.coe_fn_mk, hya, hall1, hall0, Bool.false_eq_true,
    ↓reduceIte, hge_div, decide_false, Bool.true_and, Bool.xor_false, hmod]

/-- **Algorithm 11 correctness (`control = true`, overflow $2^n \le x + y$)**: maps
`⟨true, x, y, false, false, false, false⟩` cleanly to
`⟨true, x, (x + y) % q, false, false, false, false⟩` when $x + y - 2^n < 2^n - 2^{n - \text{msbs}}$,
adding $f$ to the bottom `lsbs` bits does not carry, $2^{n - \text{msbs}} \le x + y - q$, and
$(x + y - q) / 2^{n - \text{msbs}} < x / 2^{n - \text{msbs}}$. -/
theorem pseudoMersenneCtrlModAddHandleQ_correct_true_ge {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (x y : Fin (2 ^ n))
    (hxq : x.val < 2 ^ n - f) (hyq : y.val < 2 ^ n - f)
    (hge : 2 ^ n ≤ x.val + y.val)
    (hhi : x.val + y.val - 2 ^ n < 2 ^ n - 2 ^ (n - msbs))
    (hnocarry : (x.val + y.val - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs)
    (hlo : 2 ^ (n - msbs) ≤ x.val + y.val - (2 ^ n - f))
    (hcmp : (x.val + y.val - (2 ^ n - f)) / 2 ^ (n - msbs) < x.val / 2 ^ (n - msbs)) :
    pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
        ⟨true, x, y, false, false, false, false⟩ =
      ⟨true, x,
        ⟨(x.val + y.val) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
        false, false, false, false⟩ := by
  have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hY : (packReg1 n (caddXYPair n true x false (y, false))).val = x.val + y.val :=
    caddXYPair_false n true x y (fun _ => by omega)
  have hya : caddXYPair n true x false (y, false) =
      (⟨x.val + y.val - 2 ^ n, by omega⟩, true) := by
    apply (packReg1 n).injective
    ext
    rw [hY, packReg1_val]
    simp only [Bool.toNat_true, one_mul]
    omega
  have hall1 : allMsbsOne n msbs ⟨x.val + y.val - 2 ^ n, by omega⟩ = false := by
    simp only [allMsbsOne, decide_eq_false_iff_not, not_le]
    exact hhi
  have hadd_f : addLsbsFin n lsbs f hlsbs ⟨x.val + y.val - 2 ^ n, by omega⟩ =
      ⟨x.val + y.val - (2 ^ n - f), by omega⟩ := by
    ext
    rw [addLsbsFin_val_of_lt hlsbs _ hnocarry]
    dsimp only
    omega
  have hall0 : allMsbsZero n msbs ⟨x.val + y.val - (2 ^ n - f), by omega⟩ = false := by
    simp only [allMsbsZero, decide_eq_false_iff_not, not_lt]
    exact hlo
  have hmod : (x.val + y.val) % (2 ^ n - f) = x.val + y.val - (2 ^ n - f) := by
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [pseudoMersenneCtrlModAddHandleQPerm, Equiv.trans_apply, caddXYStep7, allMsbsOneStep7,
    cxorQStep7, cxAncYAncStep7, caddLsbsAncStep7, cxAncAncYStep7, cltYXMsbStep7, cxYIsQAncStep7,
    allMsbsZeroStep7, Equiv.coe_fn_mk, hya, hall1, hall0, Bool.false_xor, Bool.false_eq_true,
    ↓reduceIte, hadd_f, hcmp, decide_true, Bool.true_and, Bool.xor_self, hmod]

/-- **Boundary ancilla behavior of Algorithm 11 (`main.tex:652`)**:
because the uncomputation `y_is_q = all(not y_reg[-msbs:])` is not controlled on `control`,
whenever `control = false`, `1 ≤ msbs ≤ n`, and $y < 2^{n - \text{msbs}}$ (in particular $y = 0$),
Algorithm 11 leaves the `y_is_q` ancilla equal to `true` rather than restoring it to `false`. -/
theorem pseudoMersenneCtrlModAddHandleQ_zero_ancilla_defect {n lsbs msbs f : ℕ}
    (hlsbs : lsbs ≤ n) (hmsbs1 : 1 ≤ msbs) (hmsbsn : msbs ≤ n)
    (hf0 : 0 < f) (hfn : f < 2 ^ n) (x y : Fin (2 ^ n))
    (hy_lt : y.val < 2 ^ (n - msbs)) :
    pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
        ⟨false, x, y, false, false, false, false⟩ =
      ⟨false, x, y, false, false, false, true⟩ := by
  have hpow : 2 ^ n = 2 ^ msbs * 2 ^ (n - msbs) := by
    rw [← pow_add, Nat.add_sub_cancel' hmsbsn]
  have h2m : 2 ≤ 2 ^ msbs := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ msbs := Nat.pow_le_pow_right (by norm_num) hmsbs1
  have hlo_lt_hi : 2 ^ (n - msbs) ≤ 2 ^ n - 2 ^ (n - msbs) := by
    have hmul : 2 * 2 ^ (n - msbs) ≤ 2 ^ n := by
      rw [hpow]
      exact Nat.mul_le_mul_right _ h2m
    omega
  have hall1 : allMsbsOne n msbs y = false := by
    simp only [allMsbsOne, decide_eq_false_iff_not, not_le]
    exact lt_of_lt_of_le hy_lt hlo_lt_hi
  have hall0 : allMsbsZero n msbs y = true := by
    simp only [allMsbsZero, decide_eq_true_eq]
    exact hy_lt
  simp only [pseudoMersenneCtrlModAddHandleQPerm, Equiv.trans_apply, caddXYStep7, allMsbsOneStep7,
    cxorQStep7, cxAncYAncStep7, caddLsbsAncStep7, cxAncAncYStep7, cltYXMsbStep7, cxYIsQAncStep7,
    allMsbsZeroStep7, caddXYPair, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, hall1, hall0,
    Bool.xor_false, Bool.false_xor, Bool.false_and]

/-- **Quantitative failure-count bound for Algorithm 11 (`main.tex:633-654`)**:
for $q = 2^n - f$ ($0 < f < 2^{\text{lsbs}}$, $f < 2^{n - \text{msbs}}$, `lsbs ≤ n`), on
`control = true` the number of failing pairs $(x, y) \in \{0, \dots, q - 1\}^2$ (including those
with $x + y = q$ and $x < 2^{n - \text{msbs}}$) is at most
$q \cdot (f + f \cdot 2^{n - \text{lsbs}} + 6 \cdot 2^{n - \text{msbs}})$. -/
theorem pseudoMersenneCtrlModAddHandleQ_fail_card_le {n lsbs msbs f : ℕ} (hlsbs : lsbs ≤ n)
    (hf0 : 0 < f) (hfl : f < 2 ^ lsbs) (hf_msbs : f < 2 ^ (n - msbs)) :
    have hfn : f < 2 ^ n := lt_of_lt_of_le hfl (Nat.pow_le_pow_right (by norm_num) hlsbs)
    ((Finset.range (2 ^ n - f) ×ˢ Finset.range (2 ^ n - f)).filter fun p =>
      if h : p.1 < 2 ^ n ∧ p.2 < 2 ^ n then
        pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
          ⟨true, ⟨p.1, h.1⟩, ⟨p.2, h.2⟩, false, false, false, false⟩ ≠
        ⟨true, ⟨p.1, h.1⟩,
          ⟨(p.1 + p.2) % (2 ^ n - f), lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
          false, false, false, false⟩
      else False).card ≤ (2 ^ n - f) * (f + f * 2 ^ (n - lsbs) + 6 * 2 ^ (n - msbs)) := by
  have hfn : f < 2 ^ n := lt_of_lt_of_le hfl (Nat.pow_le_pow_right (by norm_num) hlsbs)
  set q := 2 ^ n - f
  set s := n - msbs
  set badLo1 : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ Finset.range (2 ^ s)).image fun p => (p.1, p.2 - p.1)
  set badHi1 : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ Finset.range (2 ^ s)).image fun p => (p.1, 2 ^ n - 2 ^ s + p.2 - p.1)
  set badEqSmallX : Finset (ℕ × ℕ) :=
    (Finset.range (2 ^ s) ×ˢ Finset.range q).filter fun p => p.1 + p.2 = q
  set badGap : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ Finset.range f).image fun p => (p.1, q + p.2 - p.1)
  set badHi2 : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ Finset.range (2 ^ s)).image
      fun p => (p.1, 2 ^ n + (2 ^ n - 2 ^ s) + p.2 - p.1)
  set badLo2 : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ Finset.range (2 ^ s)).image fun p => (p.1, q + p.2 - p.1)
  set badCarry : Finset (ℕ × ℕ) :=
    (Finset.range q ×ˢ (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f)).image
      fun t => (t.1, 2 ^ n + t.2.1 * 2 ^ lsbs + (2 ^ lsbs - f + t.2.2) - t.1)
  set badCmp : Finset (ℕ × ℕ) :=
    Finset.range q ×ˢ Finset.Ico (q - 2 ^ s) (q - 2 ^ s + 2 ^ s)
  have hsub : ((Finset.range q ×ˢ Finset.range q).filter fun p =>
      if h : p.1 < 2 ^ n ∧ p.2 < 2 ^ n then
        pseudoMersenneCtrlModAddHandleQPerm n lsbs msbs f hlsbs hf0 hfn
          ⟨true, ⟨p.1, h.1⟩, ⟨p.2, h.2⟩, false, false, false, false⟩ ≠
        ⟨true, ⟨p.1, h.1⟩,
          ⟨(p.1 + p.2) % q, lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩,
          false, false, false, false⟩
      else False) ⊆
      badLo1 ∪ (badHi1 ∪ (badEqSmallX ∪ (badGap ∪ (badHi2 ∪ (badLo2 ∪ (badCarry ∪ badCmp)))))) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have h1 : p.1 < 2 ^ n := by omega
    have h2 : p.2 < 2 ^ n := by omega
    have hlt : p.1 < 2 ^ n ∧ p.2 < 2 ^ n := ⟨h1, h2⟩
    simp only [hlt] at hp
    simp only [Finset.mem_union]
    by_cases hltq : p.1 + p.2 < q
    · by_cases hlo : p.1 + p.2 < 2 ^ s
      · left
        rw [Finset.mem_image]
        exact ⟨(p.1, p.1 + p.2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
          Finset.mem_range.mpr hlo⟩, by refine Prod.ext rfl ?_; dsimp only; omega⟩
      · right; left
        have hhi : ¬ (p.1 + p.2 < 2 ^ n - 2 ^ s) := by
          intro hhi
          exact hp.2 (pseudoMersenneCtrlModAddHandleQ_correct_true_lt hlsbs hf0 hfn
            ⟨p.1, h1⟩ ⟨p.2, h2⟩ hltq (not_lt.mp hlo) hhi)
        rw [Finset.mem_image]
        refine ⟨(p.1, p.1 + p.2 - (2 ^ n - 2 ^ s)), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
            Finset.mem_range.mpr (by omega)⟩
        · refine Prod.ext rfl ?_; dsimp only; omega
    · by_cases heqq : p.1 + p.2 = q
      · right; right; left
        have hx_sm : p.1 < 2 ^ s := by
          by_contra hge
          have hok := pseudoMersenneCtrlModAddHandleQ_sum_eq_q hlsbs hf0 hfn hf_msbs
            ⟨p.1, h1⟩ ⟨p.2, h2⟩ heqq (not_lt.mp hge)
          have hmod0 : (p.1 + p.2) % q = 0 := by rw [heqq, Nat.mod_self]
          exact hp.2 (by simpa only [hmod0] using hok)
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx_sm,
          Finset.mem_range.mpr hp.1.2⟩, heqq⟩
      · by_cases hge2n : 2 ^ n ≤ p.1 + p.2
        · by_cases hhi2 : ¬ (p.1 + p.2 - 2 ^ n < 2 ^ n - 2 ^ s)
          · right; right; right; right; left
            rw [Finset.mem_image]
            refine ⟨(p.1, p.1 + p.2 - 2 ^ n - (2 ^ n - 2 ^ s)), ?_, ?_⟩
            · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
                Finset.mem_range.mpr (by omega)⟩
            · refine Prod.ext rfl ?_; dsimp only; omega
          · have hhi2' : p.1 + p.2 - 2 ^ n < 2 ^ n - 2 ^ s := not_not.mp hhi2
            by_cases hlo2 : p.1 + p.2 - q < 2 ^ s
            · right; right; right; right; right; left
              rw [Finset.mem_image]
              refine ⟨(p.1, p.1 + p.2 - q), ?_, ?_⟩
              · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
                  Finset.mem_range.mpr hlo2⟩
              · refine Prod.ext rfl ?_; dsimp only; omega
            · by_cases hcar : (p.1 + p.2 - 2 ^ n) % 2 ^ lsbs + f < 2 ^ lsbs
              · right; right; right; right; right; right; right
                have hdiv_ge : p.1 / 2 ^ s ≤ (p.1 + p.2 - q) / 2 ^ s := by
                  by_contra hnot
                  exact hp.2 (pseudoMersenneCtrlModAddHandleQ_correct_true_ge hlsbs hf0 hfn
                    ⟨p.1, h1⟩ ⟨p.2, h2⟩ hp.1.1 hp.1.2 hge2n hhi2' hcar (not_lt.mp hlo2)
                    (not_le.mp hnot))
                exact mem_badCmp_of_div_ge hp.1.1 hp.1.2 (by omega) hdiv_ge
              · right; right; right; right; right; right; left
                exact mem_badCarry_of_carry hlsbs hf0 hfl rfl hp.1.1 hp.1.2 hge2n hcar
        · right; right; right; left
          rw [Finset.mem_image]
          refine ⟨(p.1, p.1 + p.2 - q), ?_, ?_⟩
          · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
              Finset.mem_range.mpr (by omega)⟩
          · refine Prod.ext rfl ?_; dsimp only; omega
  have hcard_lo1 : badLo1.card ≤ q * 2 ^ s :=
    le_trans Finset.card_image_le (by simp)
  have hcard_hi1 : badHi1.card ≤ q * 2 ^ s :=
    le_trans Finset.card_image_le (by simp)
  have hcard_eqx : badEqSmallX.card ≤ 2 ^ s := by
    have hsub_eq : badEqSmallX ⊆ (Finset.range (2 ^ s)).image fun a => (a, q - a) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_image]
      exact ⟨p.1, Finset.mem_range.mpr hp.1.1, by refine Prod.ext rfl ?_; dsimp only; omega⟩
    exact le_trans (Finset.card_le_card hsub_eq) (le_trans Finset.card_image_le (by simp))
  have hcard_gap : badGap.card ≤ q * f :=
    le_trans Finset.card_image_le (by simp)
  have hcard_hi2 : badHi2.card ≤ q * 2 ^ s :=
    le_trans Finset.card_image_le (by simp)
  have hcard_lo2 : badLo2.card ≤ q * 2 ^ s :=
    le_trans Finset.card_image_le (by simp)
  have hcard_carry : badCarry.card ≤ q * (f * 2 ^ (n - lsbs)) := by
    calc badCarry.card
        ≤ (Finset.range q ×ˢ (Finset.range (2 ^ (n - lsbs)) ×ˢ Finset.range f)).card :=
          Finset.card_image_le
      _ = q * (2 ^ (n - lsbs) * f) := by simp [Finset.card_product]
      _ = q * (f * 2 ^ (n - lsbs)) := by ring
  have hcard_cmp : badCmp.card = q * 2 ^ s := by simp [badCmp]
  have hq_pos : 1 ≤ q := by omega
  have h2s_le : 2 ^ s ≤ q * 2 ^ s := Nat.le_mul_of_pos_left _ hq_pos
  have hu : (badLo1 ∪ (badHi1 ∪ (badEqSmallX ∪ (badGap ∪
      (badHi2 ∪ (badLo2 ∪ (badCarry ∪ badCmp))))))).card ≤
      badLo1.card + badHi1.card + badEqSmallX.card + badGap.card + badHi2.card + badLo2.card +
        badCarry.card + badCmp.card := by
    have u1 := Finset.card_union_le badLo1
      (badHi1 ∪ (badEqSmallX ∪ (badGap ∪ (badHi2 ∪ (badLo2 ∪ (badCarry ∪ badCmp))))))
    have u2 := Finset.card_union_le badHi1
      (badEqSmallX ∪ (badGap ∪ (badHi2 ∪ (badLo2 ∪ (badCarry ∪ badCmp)))))
    have u3 := Finset.card_union_le badEqSmallX
      (badGap ∪ (badHi2 ∪ (badLo2 ∪ (badCarry ∪ badCmp))))
    have u4 := Finset.card_union_le badGap (badHi2 ∪ (badLo2 ∪ (badCarry ∪ badCmp)))
    have u5 := Finset.card_union_le badHi2 (badLo2 ∪ (badCarry ∪ badCmp))
    have u6 := Finset.card_union_le badLo2 (badCarry ∪ badCmp)
    have u7 := Finset.card_union_le badCarry badCmp
    omega
  have hle := Finset.card_le_card hsub
  have hrhs : q * (f + f * 2 ^ (n - lsbs) + 6 * 2 ^ s) =
      q * f + q * (f * 2 ^ (n - lsbs)) + 6 * (q * 2 ^ s) := by ring
  linarith

/-! ### Concrete joint non-degenerate witness on $q = 251 = 2^8 - 5$ -/

/-- **Concrete joint non-degenerate witness for Algorithms 8, 9, 10, 11**:
for the odd pseudo-Mersenne prime $q = 251 = 2^8 - 5$ ($n = 8$, `lsbs = 5`, `msbs = 5`, $f = 5$):
- On $(x, y) = (200, 100)$ ($200 + 100 \bmod 251 = 49$), all four controlled addition circuits
  output `49` with cleanly uncomputed ancillas.
- On $(x, y) = (200, 51)$ ($200 + 51 = 251 = q$), Algorithm 10 leaves `y_reg = 251`, whereas
  Algorithm 11 cleanly outputs `0` with all ancillas restored to `false`.
- On `control = false` and $y = 0$, Algorithm 11 leaves `y_is_q = true`. -/
theorem modAddition_witness_251 :
    exactCtrlModAddPerm 8 251 ⟨true, ⟨200, by norm_num⟩, ⟨100, by norm_num⟩, false, false⟩ =
      ⟨true, ⟨200, by norm_num⟩, ⟨49, by norm_num⟩, false, false⟩ ∧
    efficientCtrlModAddPerm 8 5 251
        ⟨true, ⟨200, by norm_num⟩, ⟨100, by norm_num⟩, false, false, false⟩ =
      ⟨true, ⟨200, by norm_num⟩, ⟨49, by norm_num⟩, false, false, false⟩ ∧
    pseudoMersenneCtrlModAddPerm 8 5 5 5 (by norm_num)
        ⟨true, ⟨200, by norm_num⟩, ⟨100, by norm_num⟩, false, false⟩ =
      ⟨true, ⟨200, by norm_num⟩, ⟨49, by norm_num⟩, false, false⟩ ∧
    pseudoMersenneCtrlModAddHandleQPerm 8 5 5 5 (by norm_num) (by norm_num) (by norm_num)
        ⟨true, ⟨200, by norm_num⟩, ⟨100, by norm_num⟩, false, false, false, false⟩ =
      ⟨true, ⟨200, by norm_num⟩, ⟨49, by norm_num⟩, false, false, false, false⟩ ∧
    pseudoMersenneCtrlModAddPerm 8 5 5 5 (by norm_num)
        ⟨true, ⟨200, by norm_num⟩, ⟨51, by norm_num⟩, false, false⟩ =
      ⟨true, ⟨200, by norm_num⟩, ⟨251, by norm_num⟩, false, false⟩ ∧
    pseudoMersenneCtrlModAddHandleQPerm 8 5 5 5 (by norm_num) (by norm_num) (by norm_num)
        ⟨true, ⟨200, by norm_num⟩, ⟨51, by norm_num⟩, false, false, false, false⟩ =
      ⟨true, ⟨200, by norm_num⟩, ⟨0, by norm_num⟩, false, false, false, false⟩ ∧
    pseudoMersenneCtrlModAddHandleQPerm 8 5 5 5 (by norm_num) (by norm_num) (by norm_num)
        ⟨false, ⟨200, by norm_num⟩, ⟨0, by norm_num⟩, false, false, false, false⟩ =
      ⟨false, ⟨200, by norm_num⟩, ⟨0, by norm_num⟩, false, false, false, true⟩ := by
  have h8 := exactCtrlModAdd_correct (n := 8) (p := 251) (by norm_num) true
    ⟨200, by norm_num⟩ ⟨100, by norm_num⟩ (by norm_num) (by norm_num)
  have h9 := efficientCtrlModAdd_correct_true (n := 8) (msbs := 5) (q := 251) (by norm_num)
    ⟨200, by norm_num⟩ ⟨100, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := pseudoMersenneCtrlModAdd_correct_true (n := 8) (lsbs := 5) (msbs := 5) (f := 5)
    (by norm_num) (by norm_num) (by norm_num) ⟨200, by norm_num⟩ ⟨100, by norm_num⟩
    (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩)
  have h11 := pseudoMersenneCtrlModAddHandleQ_correct_true_ge (n := 8) (lsbs := 5) (msbs := 5)
    (f := 5) (by norm_num) (by norm_num) (by norm_num) ⟨200, by norm_num⟩ ⟨100, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h10q := pseudoMersenneCtrlModAdd_fails_sum_eq_q (n := 8) (lsbs := 5) (msbs := 5) (f := 5)
    (by norm_num) (by norm_num) (by norm_num) ⟨200, by norm_num⟩ ⟨51, by norm_num⟩ (by norm_num)
  have h11q := pseudoMersenneCtrlModAddHandleQ_sum_eq_q (n := 8) (lsbs := 5) (msbs := 5) (f := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨200, by norm_num⟩ ⟨51, by norm_num⟩
    (by norm_num) (by norm_num)
  have h11z := pseudoMersenneCtrlModAddHandleQ_zero_ancilla_defect (n := 8) (lsbs := 5) (msbs := 5)
    (f := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨200, by norm_num⟩ ⟨0, by norm_num⟩ (by norm_num)
  exact ⟨h8, h9, h10, h11, h10q, h11q, h11z⟩

end

end Papers.arxiv_2606_02235
