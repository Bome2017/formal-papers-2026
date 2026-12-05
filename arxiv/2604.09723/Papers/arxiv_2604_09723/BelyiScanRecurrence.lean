module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2604_09723.BelyiScan
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Low-Degree Order-2 Recurrence Obstruction for the Belyi Scan Sequences

This module formalizes Section 5.4 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`), proving that none of the $11$ raw coefficient sequences
$(a_n)_{n\ge 0}$ of Table 3 satisfies a polynomial recurrence
$$
  P_0(n) a_n + P_1(n) a_{n+1} + P_2(n) a_{n+2} = 0
$$
with $\deg P_j \le 12$:

1. For $0 \le n \le 38$, writing $P_j(n) = \sum_{d=0}^{12} p_{j,d} n^d$ yields a $39 \times 39$
   homogeneous linear system over $\mathbb{Q}$ (`belyiScanRecurrenceMatrix`).
2. Reducing modulo $p = 1000003$ via `belyiScanRatMod`, the $11$ determinants in scan order
   `#2, #3, #4, #5, #9, #10, #11, #12, #13, #14, #15` equal
   `[881437, 261488, 271237, 594271, 784564, 945202, 14170, 814591, 311594, 572039, 505664]`
   (`belyiScan_det_mod_1000003`).
3. Because every residue is nonzero modulo $1000003$, each $39 \times 39$ rational matrix is
   nonsingular, so only $P_0 = P_1 = P_2 = 0$ solves the system
   (`belyiScan_no_low_deg_order2_recurrence`).

## Main declarations

- `belyiScanRecurrenceMatrix`, `belyiScanRatMod`, `belyiScan_det_mod_1000003`,
  `belyiScan_no_low_deg_order2_recurrence`.

## Source correspondence

- `\label{rem:belyi-not-apery}`: `belyiScanRecurrenceMatrix`, `belyiScanRatMod`,
  `belyiScan_det_mod_1000003`, `belyiScan_no_low_deg_order2_recurrence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

section BelyiScanRecurrenceObstruction

/-- The $39 \times 39$ homogeneous linear system matrix over $\mathbb{Q}$ for an order-$2$
polynomial recurrence $P_0(n) a_n + P_1(n) a_{n+1} + P_2(n) a_{n+2} = 0$ with $\deg P_j \le 12$
and $0 \le n \le 38$, where column $13 j + d$ ($0 \le j \le 2$, $0 \le d \le 12$) corresponds to
the coefficient of $n^d$ in $P_j(n)$. -/
def belyiScanRecurrenceMatrix (r : BelyiScanRowId) : Matrix (Fin 39) (Fin 39) ℚ :=
  fun n col ↦ ((n.val : ℚ) ^ (col.val % 13)) * belyiScanCoeff r (n.val + col.val / 13)

private instance instFactPrime1000003 : Fact (Nat.Prime 1000003) := ⟨by norm_num⟩

private def zmPowAux (a : ZMod 1000003) (e : ℕ) : ℕ → ZMod 1000003
  | 0 => 1
  | fuel + 1 =>
    let half := zmPowAux a (e / 2) fuel
    if e % 2 = 0 then half * half else a * (half * half)

private def zmInv (a : ZMod 1000003) : ZMod 1000003 :=
  zmPowAux a 1000001 20

private theorem zmPowAux_eq_pow (a : ZMod 1000003) :
    ∀ fuel e, e < 2 ^ fuel → zmPowAux a e fuel = a ^ e
  | 0, e, he => by
    have he0 : e = 0 := by rw [pow_zero] at he; exact Nat.lt_one_iff.mp he
    subst he0; rfl
  | fuel + 1, e, he => by
    dsimp only [zmPowAux]
    have he2 : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he; omega
    rw [zmPowAux_eq_pow a fuel (e / 2) he2]
    by_cases hmod : e % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hdecomp : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [hdecomp, pow_add]
    · simp only [hmod, ↓reduceIte]
      have hdecomp : e = 1 + (e / 2 + e / 2) := by omega
      conv_rhs => rw [hdecomp, pow_add, pow_one, pow_add]

private theorem zmInv_eq_inv (a : ZMod 1000003) : zmInv a = a⁻¹ := by
  have hpow : zmInv a = a ^ 1000001 := zmPowAux_eq_pow a 20 1000001 (by norm_num)
  rw [hpow]
  by_cases ha : a = 0
  · subst ha; simp
  · have htot : a ^ 1000002 = 1 := by
      have h := ZMod.pow_card_sub_one_eq_one ha
      simpa using h
    have hmul1 : a * a ^ 1000001 = 1 := by
      calc a * a ^ 1000001 = a ^ 1000002 := by ring
        _ = 1 := htot
    calc a ^ 1000001 = 1 * a ^ 1000001 := (one_mul _).symm
      _ = (a⁻¹ * a) * a ^ 1000001 := by rw [inv_mul_cancel₀ ha]
      _ = a⁻¹ * (a * a ^ 1000001) := mul_assoc _ _ _
      _ = a⁻¹ * 1 := by rw [hmul1]
      _ = a⁻¹ := mul_one _

private theorem not_dvd_1000003 {d : ℕ} (hd : Nat.Coprime d 1000003) : ¬ 1000003 ∣ d :=
  (Fact.out : Nat.Prime 1000003).coprime_iff_not_dvd.mp hd.symm

/-- Reduction of a rational number modulo $1000003$ via $q \mapsto \mathrm{num}(q) \cdot
\mathrm{den}(q)^{-1} \pmod{1000003}$. -/
def belyiScanRatMod (q : ℚ) : ZMod 1000003 :=
  (q.num : ZMod 1000003) * (q.den : ZMod 1000003)⁻¹

private theorem coprime_add_den {x y : ℚ} {p : ℕ}
    (hx : Nat.Coprime x.den p) (hy : Nat.Coprime y.den p) :
    Nat.Coprime (x + y).den p := by
  rcases Rat.add_den_dvd x y with ⟨c, hc⟩
  exact Nat.Coprime.coprime_dvd_left ⟨c, hc⟩ (hx.mul_left hy)

private theorem coprime_mul_den {x y : ℚ} {p : ℕ}
    (hx : Nat.Coprime x.den p) (hy : Nat.Coprime y.den p) :
    Nat.Coprime (x * y).den p := by
  rcases Rat.mul_den_dvd x y with ⟨c, hc⟩
  exact Nat.Coprime.coprime_dvd_left ⟨c, hc⟩ (hx.mul_left hy)

private theorem belyiScanRatMod_intCast (z : ℤ) :
    belyiScanRatMod (z : ℚ) = (z : ZMod 1000003) := by
  simp [belyiScanRatMod]

private theorem belyiScanRatMod_natCast (n : ℕ) :
    belyiScanRatMod (n : ℚ) = (n : ZMod 1000003) := by
  simp [belyiScanRatMod]

private theorem zmod_den_ne_zero {d : ℕ} (hd : Nat.Coprime d 1000003) :
    ((d : ℕ) : ZMod 1000003) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact not_dvd_1000003 hd

private theorem belyiScanRatMod_add {x y : ℚ}
    (hx : Nat.Coprime x.den 1000003) (hy : Nat.Coprime y.den 1000003) :
    belyiScanRatMod (x + y) = belyiScanRatMod x + belyiScanRatMod y := by
  have hQ : ((x + y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      (x.num * (y.den : ℚ) + y.num * (x.den : ℚ)) * ((x + y).den : ℚ) := by
    have h1 : ((x + y).num : ℚ) / ((x + y).den : ℚ) =
        (x.num : ℚ) / (x.den : ℚ) + (y.num : ℚ) / (y.den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    field_simp [Nat.cast_ne_zero.mpr x.den_nz, Nat.cast_ne_zero.mpr y.den_nz,
      Nat.cast_ne_zero.mpr (x + y).den_nz] at h1
    linarith
  have hZ : (x + y).num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) * ((x + y).den : ℤ) := by exact_mod_cast hQ
  have hM := congrArg (Int.cast : ℤ → ZMod 1000003) hZ
  push_cast at hM
  dsimp only [belyiScanRatMod]
  simp only [← div_eq_mul_inv]
  field_simp [zmod_den_ne_zero hx, zmod_den_ne_zero hy, zmod_den_ne_zero (coprime_add_den hx hy)]
  rw [hM]; ring

private theorem belyiScanRatMod_mul {x y : ℚ}
    (hx : Nat.Coprime x.den 1000003) (hy : Nat.Coprime y.den 1000003) :
    belyiScanRatMod (x * y) = belyiScanRatMod x * belyiScanRatMod y := by
  have hQ : ((x * y).num : ℚ) * (x.den : ℚ) * (y.den : ℚ) =
      (x.num * y.num) * ((x * y).den : ℚ) := by
    have h1 : ((x * y).num : ℚ) / ((x * y).den : ℚ) =
        ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    field_simp [Nat.cast_ne_zero.mpr x.den_nz, Nat.cast_ne_zero.mpr y.den_nz,
      Nat.cast_ne_zero.mpr (x * y).den_nz] at h1
    linarith
  have hZ : (x * y).num * (x.den : ℤ) * (y.den : ℤ) =
      (x.num * y.num) * ((x * y).den : ℤ) := by exact_mod_cast hQ
  have hM := congrArg (Int.cast : ℤ → ZMod 1000003) hZ
  push_cast at hM
  dsimp only [belyiScanRatMod]
  simp only [← div_eq_mul_inv]
  field_simp [zmod_den_ne_zero hx, zmod_den_ne_zero hy, zmod_den_ne_zero (coprime_mul_den hx hy)]
  rw [hM]; ring

private theorem belyiScanRatMod_div {x y : ℚ}
    (hx : Nat.Coprime x.den 1000003) (hy_den : Nat.Coprime y.den 1000003)
    (hy_num : Nat.Coprime y.num.natAbs 1000003) :
    Nat.Coprime (x / y).den 1000003 ∧
      belyiScanRatMod (x / y) = belyiScanRatMod x * (belyiScanRatMod y)⁻¹ := by
  have hy_ne0 : y ≠ 0 := by intro h0; simp [h0] at hy_num
  have hy_num_ne0 : y.num ≠ 0 := Rat.num_ne_zero.mpr hy_ne0
  have hyinv_eq : y⁻¹ = Rat.divInt (y.num.sign * (y.den : ℤ)) y.num.natAbs := by
    apply inv_eq_of_mul_eq_one_right
    have h1 : (y.num : ℚ) = (y.num.sign : ℚ) * (y.num.natAbs : ℚ) := by
      have h : ((y.num.sign * (y.num.natAbs : ℤ) : ℤ) : ℚ) = (y.num : ℚ) := by
        rw [Int.sign_mul_natAbs]
      simpa using h.symm
    have hsign : (y.num.sign : ℚ) * (y.num.sign : ℚ) = 1 := by
      rcases lt_trichotomy y.num 0 with hneg | hzero | hpos
      · simp [Int.sign_eq_neg_one_of_neg hneg]
      · exact False.elim (hy_num_ne0 hzero)
      · simp [Int.sign_eq_one_of_pos hpos]
    have hrat : (Rat.divInt (y.num.sign * (y.den : ℤ)) y.num.natAbs : ℚ) =
        ((y.num.sign : ℚ) * (y.den : ℚ)) / (y.num.natAbs : ℚ) := by
      rw [Rat.divInt_eq_div, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    calc y * Rat.divInt (y.num.sign * (y.den : ℤ)) y.num.natAbs
        = (((y.num.sign : ℚ) * (y.num.natAbs : ℚ)) / (y.den : ℚ)) *
            (((y.num.sign : ℚ) * (y.den : ℚ)) / (y.num.natAbs : ℚ)) := by
          rw [hrat]; conv_lhs => arg 1; rw [← Rat.num_div_den y, h1]
      _ = (((y.num.sign : ℚ) * (y.num.sign : ℚ)) * (y.den : ℚ) * (y.num.natAbs : ℚ)) /
            ((y.den : ℚ) * (y.num.natAbs : ℚ)) := by rw [div_mul_div_comm]; congr 1; ring
      _ = 1 := by
          rw [hsign, one_mul]
          exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr y.den_nz)
            (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hy_num_ne0)))
  have hyinv_dvd : y⁻¹.den ∣ y.num.natAbs := by
    rw [hyinv_eq]
    exact Int.ofNat_dvd.mp (Rat.den_dvd (y.num.sign * (y.den : ℤ)) (y.num.natAbs : ℤ))
  have hdiv_den : Nat.Coprime (x / y).den 1000003 := by
    rw [div_eq_mul_inv]
    exact coprime_mul_den hx (hy_num.coprime_dvd_left hyinv_dvd)
  have hy_zm : belyiScanRatMod y ≠ 0 := by
    refine mul_ne_zero (fun h0 ↦ not_dvd_1000003 hy_num
      (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd y.num 1000003).mp h0)))
      (inv_ne_zero (zmod_den_ne_zero hy_den))
  refine ⟨hdiv_den, ?_⟩
  have hmul := belyiScanRatMod_mul (x := x / y) (y := y) hdiv_den hy_den
  rw [div_mul_cancel₀ _ hy_ne0] at hmul
  calc belyiScanRatMod (x / y)
      = (belyiScanRatMod (x / y) * belyiScanRatMod y) * (belyiScanRatMod y)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hy_zm, mul_one]
    _ = belyiScanRatMod x * (belyiScanRatMod y)⁻¹ := by rw [hmul]

private def zmHypergeomCoeff (a b c : ZMod 1000003) : ℕ → ZMod 1000003
  | 0 => 1
  | n + 1 =>
    ((a + (n : ZMod 1000003)) * (b + (n : ZMod 1000003)) *
        zmInv ((c + (n : ZMod 1000003)) * ((n : ZMod 1000003) + 1))) *
      zmHypergeomCoeff a b c n

private def zmMulAdd (a negFactor b : ZMod 1000003) : ZMod 1000003 :=
  ⟨(a.val + negFactor.val * b.val) % 1000003, Nat.mod_lt _ (by decide)⟩

private theorem zmMulAdd_eq (a negFactor b : ZMod 1000003) :
    zmMulAdd a negFactor b = a + negFactor * b := by
  apply Fin.ext
  change (a.val + negFactor.val * b.val) % 1000003 = (a + negFactor * b).val
  rw [ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]

private def zmForceElem (x : ZMod 1000003) : ZMod 1000003 :=
  match x with
  | ⟨0, _⟩ => 0
  | ⟨k + 1, hlt⟩ => ⟨k + 1, hlt⟩

private theorem zmForceElem_eq (x : ZMod 1000003) : zmForceElem x = x := by
  cases x with
  | mk v h => cases v <;> rfl

private def zmForceList : List (ZMod 1000003) → List (ZMod 1000003)
  | [] => []
  | x :: xs =>
    match zmForceList xs with
    | [] => [zmForceElem x]
    | y :: ys => zmForceElem x :: y :: ys

private theorem zmForceList_eq : ∀ xs : List (ZMod 1000003), zmForceList xs = xs
  | [] => rfl
  | x :: xs => by
    dsimp only [zmForceList]
    rw [zmForceList_eq xs, zmForceElem_eq]
    cases xs <;> rfl

private def zmDotAux : List (ZMod 1000003) → List (ZMod 1000003) → ZMod 1000003 → ZMod 1000003
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, b :: bs, acc =>
    match zmMulAdd acc a b with
    | ⟨0, _⟩ => zmDotAux as bs 0
    | ⟨k + 1, hlt⟩ => zmDotAux as bs ⟨k + 1, hlt⟩

private theorem zmDotAux_eq :
    ∀ (as bs : List (ZMod 1000003)) (acc : ZMod 1000003),
      zmDotAux as bs acc = acc + ((List.range as.length).map fun k ↦ as.getD k 0 * bs.getD k 0).sum
  | [], _, acc => by simp [zmDotAux]
  | _ :: _, [], acc => by simp [zmDotAux]
  | a :: as, b :: bs, acc => by
    dsimp only [zmDotAux]
    have hv : (match zmMulAdd acc a b with
        | ⟨0, _⟩ => (0 : ZMod 1000003)
        | ⟨k + 1, hlt⟩ => ⟨k + 1, hlt⟩) = acc + a * b := by
      rw [zmMulAdd_eq]
      cases acc + a * b with
      | mk v h => cases v <;> rfl
    have hsplit :
        ((List.range (as.length + 1)).map fun k ↦
          (a :: as).getD k 0 * (b :: bs).getD k 0).sum =
          a * b + ((List.range as.length).map fun k ↦ as.getD k 0 * bs.getD k 0).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      rfl
    split <;> simp_all [zmDotAux_eq, add_assoc]

private def zmTruncMulAux (q : List (ZMod 1000003)) :
    ℕ → List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003)
  | 0, _, _, acc => acc.reverse
  | n + 1, [], pRev, acc =>
    let pRev' := 0 :: pRev
    zmTruncMulAux q n [] pRev' (zmDotAux pRev' q 0 :: acc)
  | n + 1, x :: xs, pRev, acc =>
    let pRev' := x :: pRev
    zmTruncMulAux q n xs pRev' (zmDotAux pRev' q 0 :: acc)

private def zmTruncMul (N : ℕ) (p q : List (ZMod 1000003)) : List (ZMod 1000003) :=
  zmTruncMulAux q (N + 1) p [] []

private theorem zmTruncMul_eq (N : ℕ) (p q : List (ZMod 1000003)) :
    zmTruncMul N p q =
      (List.range (N + 1)).map fun i ↦
        ((List.range (i + 1)).map fun k ↦
          (p.getD k 0) * (q.getD (i - k) 0)).sum := by
  have hrev_get : ∀ (m k : ℕ), k < m →
      (((List.range m).map fun j ↦ p.getD j 0).reverse).getD k 0 = p.getD (m - 1 - k) 0 := by
    intro m k hk
    have hlen : ((List.range m).map fun j ↦ p.getD j 0).reverse.length = m := by simp
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_reverse, List.getElem_map,
      List.getElem_range]
    simp
  have hstep : ∀ (m : ℕ),
      zmDotAux (((List.range (m + 1)).map fun j ↦ p.getD j 0).reverse) q 0 =
        ((List.range (m + 1)).map fun k ↦ p.getD k 0 * q.getD (m - k) 0).sum := by
    intro m
    rw [zmDotAux_eq, zero_add]
    have hlen : ((List.range (m + 1)).map fun j ↦ p.getD j 0).reverse.length = m + 1 := by simp
    rw [hlen]
    have hcongr :
        ((List.range (m + 1)).map fun k ↦
          (((List.range (m + 1)).map fun j ↦ p.getD j 0).reverse).getD k 0 * q.getD k 0) =
          ((List.range (m + 1)).map fun k ↦ p.getD k 0 * q.getD (m - k) 0).reverse := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      have hk : k < m + 1 := by simpa using hk1
      rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_map,
        List.getElem_range, hrev_get (m + 1) k hk]
      simp only [List.length_map, List.length_range, Nat.add_sub_cancel]
      have hsub : m - (m - k) = k := by omega
      rw [hsub]
    rw [hcongr, List.sum_reverse]
  have haux : ∀ (n m : ℕ) (acc : List (ZMod 1000003)),
      zmTruncMulAux q n (p.drop m) (((List.range m).map fun j ↦ p.getD j 0).reverse) acc =
        acc.reverse ++
          ((List.range n).map fun j ↦
            ((List.range (m + j + 1)).map fun k ↦
              p.getD k 0 * q.getD (m + j - k) 0).sum) := by
    intro n; induction n with
    | zero => intro m acc; simp [zmTruncMulAux]
    | succ n ih =>
      intro m acc
      have hrev_succ :
          p.getD m 0 :: ((List.range m).map fun j ↦ p.getD j 0).reverse =
            ((List.range (m + 1)).map fun j ↦ p.getD j 0).reverse := by
        rw [List.range_succ, List.map_append, List.reverse_append]
        simp
      have hrange_shift :
          ((List.range (n + 1)).map fun j ↦
            ((List.range (m + j + 1)).map fun k ↦ p.getD k 0 * q.getD (m + j - k) 0).sum) =
            ((List.range (m + 1)).map fun k ↦ p.getD k 0 * q.getD (m - k) 0).sum ::
              ((List.range n).map fun j ↦
                ((List.range (m + 1 + j + 1)).map fun k ↦
                  p.getD k 0 * q.getD (m + 1 + j - k) 0).sum) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp_def]
        have heq : m + (j + 1) = m + 1 + j := by omega
        rw [heq]
      cases hdrop : p.drop m with
      | nil =>
        have hlen : p.length ≤ m := List.drop_eq_nil_iff.mp hdrop
        have hm0 : p.getD m 0 = 0 := List.getD_eq_default _ _ hlen
        have hdrop1 : p.drop (m + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        have h0_cons : (0 : ZMod 1000003) :: ((List.range m).map fun j ↦ p.getD j 0).reverse =
            p.getD m 0 :: ((List.range m).map fun j ↦ p.getD j 0).reverse := by rw [hm0]
        dsimp only [zmTruncMulAux]
        rw [h0_cons, hrev_succ, ← hdrop1, ih (m + 1), hstep m, hrange_shift]
        simp
      | cons x xs =>
        have hlt : m < p.length := by
          by_contra hge
          rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hge)] at hdrop
          cases hdrop
        have hx : p.getD m 0 = x := by
          rw [List.getD_eq_getElem _ _ hlt]
          have h1 := List.drop_eq_getElem_cons hlt
          rw [h1] at hdrop
          exact (List.cons.inj hdrop).1
        have hxs : p.drop (m + 1) = xs := by
          have h1 := List.drop_eq_getElem_cons hlt
          rw [h1] at hdrop
          exact (List.cons.inj hdrop).2
        dsimp only [zmTruncMulAux]
        rw [← hx, hrev_succ, ← hxs, ih (m + 1), hstep m, hrange_shift]
        simp
  have h0 := haux (N + 1) 0 []
  simpa [zmTruncMul] using h0

private def zmLinCombAux (c : ZMod 1000003) :
    List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003)
  | [], _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | a :: as, p :: ps, acc =>
    match zmMulAdd a c p with
    | ⟨0, _⟩ => zmLinCombAux c as ps (0 :: acc)
    | ⟨k + 1, hlt⟩ => zmLinCombAux c as ps (⟨k + 1, hlt⟩ :: acc)

private theorem zmLinCombAux_eq (c : ZMod 1000003) :
    ∀ (as ps acc : List (ZMod 1000003)),
      zmLinCombAux c as ps acc =
        acc.reverse ++ List.zipWith (fun a p ↦ a + c * p) as ps
  | [], _, acc => by simp [zmLinCombAux]
  | _ :: _, [], acc => by simp [zmLinCombAux]
  | a :: as, p :: ps, acc => by
    dsimp only [zmLinCombAux]
    have hv : (match zmMulAdd a c p with
        | ⟨0, _⟩ => (0 : ZMod 1000003)
        | ⟨k + 1, hlt⟩ => ⟨k + 1, hlt⟩) = a + c * p := by
      rw [zmMulAdd_eq]
      cases a + c * p with
      | mk v h => cases v <;> rfl
    split <;> simp_all [zmLinCombAux_eq]

private theorem zmZipWith_eq_range_map (N : ℕ) (c : ZMod 1000003)
    (as ps : List (ZMod 1000003)) (has : as.length = N + 1) (hps : ps.length = N + 1) :
    List.zipWith (fun a p ↦ a + c * p) as ps =
      (List.range (N + 1)).map fun i ↦ as.getD i 0 + c * ps.getD i 0 := by
  apply List.ext_getElem (by simp [has, hps])
  intro i hi1 hi2
  have hi : i < N + 1 := by simpa using hi2
  rw [List.getElem_zipWith, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

private def zmSubstLoop (N : ℕ) (F u : List (ZMod 1000003)) :
    ℕ → List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003)
  | 0, acc, _ => acc
  | _, acc, [] => acc
  | _, [], _ => []
  | m + 1, a0 :: as, p0 :: ps =>
    let acc := a0 :: as
    let curPow := p0 :: ps
    let c := F.getD (N - m) 0
    let nextAcc := zmLinCombAux c acc curPow []
    let nextPow := zmTruncMul N curPow u
    zmSubstLoop N F u m nextAcc nextPow

private def zmTruncSubst (N : ℕ) (F u : List (ZMod 1000003)) : List (ZMod 1000003) :=
  zmSubstLoop N F u (N + 1) (List.replicate (N + 1) 0) (1 :: List.replicate N 0)

private theorem zmSubstLoop_eq_foldl (N : ℕ) (F u : List (ZMod 1000003)) :
    ∀ k, k ≤ N + 1 → ∀ (acc curPow : List (ZMod 1000003)),
      acc.length = N + 1 → curPow.length = N + 1 →
      zmSubstLoop N F u k acc curPow =
        (((List.range k).map fun j ↦ N + 1 - k + j).foldl
          (fun (p : List (ZMod 1000003) × List (ZMod 1000003)) (m : ℕ) ↦
            ((List.range (N + 1)).map fun i ↦ p.1.getD i 0 + F.getD m 0 * p.2.getD i 0,
              zmTruncMul N p.2 u))
          (acc, curPow)).1
  | 0, _, acc, _, _, _ => rfl
  | k + 1, _, acc, curPow, hacc, hpow => by
    cases acc with
    | nil => simp at hacc
    | cons a0 as =>
      cases curPow with
      | nil => simp at hpow
      | cons p0 ps =>
        dsimp only [zmSubstLoop]
        have hlin : zmLinCombAux (F.getD (N - k) 0) (a0 :: as) (p0 :: ps) [] =
            (List.range (N + 1)).map fun i ↦
              (a0 :: as).getD i 0 + F.getD (N - k) 0 * (p0 :: ps).getD i 0 := by
          rw [zmLinCombAux_eq, List.reverse_nil, List.nil_append,
            zmZipWith_eq_range_map N _ _ _ hacc hpow]
        rw [hlin]
        have hrange :
            ((List.range (k + 1)).map fun j ↦ N + 1 - (k + 1) + j) =
              (N - k) :: ((List.range k).map fun j ↦ N + 1 - k + j) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1
          · omega
          · apply List.map_congr_left
            intro j _
            dsimp only [Function.comp_def]
            omega
        have hnextAcc_len :
            ((List.range (N + 1)).map fun i ↦
              (a0 :: as).getD i 0 + F.getD (N - k) 0 * (p0 :: ps).getD i 0).length = N + 1 := by
          simp
        have hnextPow_len : (zmTruncMul N (p0 :: ps) u).length = N + 1 := by
          simp [zmTruncMul_eq]
        rw [zmSubstLoop_eq_foldl N F u k (by omega) _ _ hnextAcc_len hnextPow_len,
          hrange, List.foldl_cons]

private theorem zmTruncSubst_eq_foldl (N : ℕ) (F u : List (ZMod 1000003)) :
    zmTruncSubst N F u =
      ((List.range (N + 1)).foldl
        (fun (p : List (ZMod 1000003) × List (ZMod 1000003)) (m : ℕ) ↦
          ((List.range (N + 1)).map fun i ↦ p.1.getD i 0 + F.getD m 0 * p.2.getD i 0,
            zmTruncMul N p.2 u))
        (List.replicate (N + 1) 0, 1 :: List.replicate N 0)).1 := by
  rw [zmTruncSubst, zmSubstLoop_eq_foldl N F u (N + 1) le_rfl _ _ (by simp) (by simp)]
  have hmap : ((List.range (N + 1)).map fun j ↦ N + 1 - (N + 1) + j) = List.range (N + 1) := by
    simp
  rw [hmap]

private def zmPullbackList (N : ℕ) : BelyiScanRowId → List (ZMod 1000003)
  | .row2 =>
    let inv4 := (List.range (N + 1)).map fun m ↦ (4 : ZMod 1000003) ^ m
    let inv4Sq := zmTruncMul N inv4 inv4
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 16 * inv4Sq.getD (m - 1) 0
  | .row3 | .row4 | .row5 | .row10 | .row12 | .row13 | .row14 =>
    let inv4 := (List.range (N + 1)).map fun m ↦ (4 : ZMod 1000003) ^ m
    let inv4Cu := zmTruncMul N (zmTruncMul N inv4 inv4) inv4
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 27 * inv4Cu.getD (m - 1) 0
  | .row9 =>
    let inv1 := List.replicate (N + 1) (1 : ZMod 1000003)
    let inv1Sq := zmTruncMul N inv1 inv1
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 4 * inv1Sq.getD (m - 1) 0
  | .row11 =>
    let inv16 := (List.range (N + 1)).map fun m ↦ (16 : ZMod 1000003) ^ m
    let inv16Cu := zmTruncMul N (zmTruncMul N inv16 inv16) inv16
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 108 * inv16Cu.getD (m - 1) 0
  | .row15 =>
    (List.range (N + 1)).map fun m ↦
      if m = 1 then 16 else if m = 2 then -64 else 0

private def zmScanParams : BelyiScanRowId → ZMod 1000003 × ZMod 1000003 × ZMod 1000003
  | .row2 => (500002, 500002, 2)
  | .row3 => (833336, 333335, 500003)
  | .row4 => (666669, 666669, 1)
  | .row5 => (833336, 500002, 500002)
  | .row9 => (250001, 750003, 500002)
  | .row10 => (666669, 333335, 500003)
  | .row11 => (250001, 750003, 500003)
  | .row12 => (666669, 333335, 1)
  | .row13 => (666669, 500002, 500002)
  | .row14 => (333335, 333335, 1)
  | .row15 => (500002, 500002, 1)

private theorem zmScanParams_eq (r : BelyiScanRowId) :
    zmScanParams r =
      let (a, b, c) := belyiScanParams r
      (belyiScanRatMod a, belyiScanRatMod b, belyiScanRatMod c) := by
  have h2 : (2 : ZMod 1000003)⁻¹ = 500002 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : ZMod 1000003)⁻¹ = 666669 := inv_eq_of_mul_eq_one_right (by decide)
  have h4 : (4 : ZMod 1000003)⁻¹ = 250001 := inv_eq_of_mul_eq_one_right (by decide)
  have h6 : (6 : ZMod 1000003)⁻¹ = 833336 := inv_eq_of_mul_eq_one_right (by decide)
  have hbp : ∀ r', belyiScanParams r' =
      match r' with
      | .row2 => (1 / 2, 1 / 2, 2) | .row3 => (1 / 6, 2 / 3, 3 / 2)
      | .row4 => (1 / 3, 1 / 3, 1) | .row5 => (1 / 6, 1 / 2, 1 / 2)
      | .row9 => (1 / 4, 3 / 4, 1 / 2) | .row10 => (1 / 3, 2 / 3, 3 / 2)
      | .row11 => (1 / 4, 3 / 4, 3 / 2) | .row12 => (1 / 3, 2 / 3, 1)
      | .row13 => (1 / 3, 1 / 2, 1 / 2) | .row14 => (2 / 3, 2 / 3, 1)
      | .row15 => (1 / 2, 1 / 2, 1) := fun r' ↦ by cases r' <;> rfl
  rw [hbp]
  cases r <;> dsimp only [zmScanParams] <;> simp only [belyiScanRatMod] <;> norm_num <;>
    simp only [h2, h3, h4, h6] <;> decide

private def zmCoeffList (N : ℕ) (r : BelyiScanRowId) : List (ZMod 1000003) :=
  let (za, zb, zc) := zmScanParams r
  let fList := (List.range (N + 1)).map fun m ↦ zmHypergeomCoeff za zb zc m
  let fuList := zmTruncSubst N fList (zmPullbackList N r)
  zmTruncMul N fuList fuList

private theorem belyiScanRatMod_getD (xs : List ℚ) (k : ℕ) :
    belyiScanRatMod (xs.getD k 0) = (xs.map belyiScanRatMod).getD k 0 := by
  induction xs generalizing k with
  | nil => simp [belyiScanRatMod]
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

private theorem getD_den_coprime : ∀ (L : List ℚ), (∀ x ∈ L, Nat.Coprime x.den 1000003) →
    ∀ k, Nat.Coprime (L.getD k 0).den 1000003
  | [], _, _ => by simp
  | x :: xs, hL, 0 => hL x (List.mem_cons_self ..)
  | _ :: xs, hL, k + 1 => getD_den_coprime xs (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) k

private theorem zmTruncMul_eq_map (N : ℕ) (p q : List ℚ)
    (hp : ∀ x ∈ p, Nat.Coprime x.den 1000003) (hq : ∀ x ∈ q, Nat.Coprime x.den 1000003) :
    (∀ x ∈ truncMul N p q, Nat.Coprime x.den 1000003) ∧
      (truncMul N p q).map belyiScanRatMod =
        zmTruncMul N (p.map belyiScanRatMod) (q.map belyiScanRatMod) := by
  have hsum : ∀ L : List ℚ, (∀ x ∈ L, Nat.Coprime x.den 1000003) →
      Nat.Coprime L.sum.den 1000003 ∧ belyiScanRatMod L.sum = (L.map belyiScanRatMod).sum := by
    intro L hL; induction L with
    | nil => simp [belyiScanRatMod]
    | cons x xs ih =>
      rcases ih (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)) with ⟨hxs_den, hxs_eq⟩
      have hx_den := hL x (List.mem_cons_self ..)
      rw [List.sum_cons, List.map_cons, List.sum_cons]
      exact ⟨coprime_add_den hx_den hxs_den,
        by rw [belyiScanRatMod_add hx_den hxs_den, hxs_eq]⟩
  change (∀ x ∈ (List.range (N + 1)).map (fun i ↦
      ((List.range (i + 1)).map fun k ↦ p.getD k 0 * q.getD (i - k) 0).sum),
      Nat.Coprime x.den 1000003) ∧
    ((List.range (N + 1)).map (fun i ↦
      ((List.range (i + 1)).map fun k ↦ p.getD k 0 * q.getD (i - k) 0).sum)).map
      belyiScanRatMod = zmTruncMul N (p.map belyiScanRatMod) (q.map belyiScanRatMod)
  rw [zmTruncMul_eq]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    refine (hsum _ fun y hy ↦ ?_).1
    rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    exact coprime_mul_den (getD_den_coprime p hp k) (getD_den_coprime q hq (i - k))
  · rw [List.map_map]; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_def]
    rw [(hsum _ fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
      exact coprime_mul_den (getD_den_coprime p hp k)
        (getD_den_coprime q hq (i - k))).2, List.map_map]
    congr 1; apply List.map_congr_left; intro k _
    dsimp only [Function.comp_def]
    rw [belyiScanRatMod_mul (getD_den_coprime p hp k) (getD_den_coprime q hq (i - k)),
      belyiScanRatMod_getD, belyiScanRatMod_getD]

private theorem zmTruncSubst_eq_map (N : ℕ) (F u : List ℚ)
    (hF : ∀ x ∈ F, Nat.Coprime x.den 1000003) (hu : ∀ x ∈ u, Nat.Coprime x.den 1000003) :
    (∀ x ∈ truncSubst N F u, Nat.Coprime x.den 1000003) ∧
      (truncSubst N F u).map belyiScanRatMod =
        zmTruncSubst N (F.map belyiScanRatMod) (u.map belyiScanRatMod) := by
  rw [zmTruncSubst_eq_foldl]
  let stepQ := fun (acc : List ℚ × List ℚ) (m : ℕ) ↦
    ((List.range (N + 1)).map fun i ↦ acc.1.getD i 0 + F.getD m 0 * acc.2.getD i 0,
      truncMul N acc.2 u)
  let stepZ := fun (acc : List (ZMod 1000003) × List (ZMod 1000003)) (m : ℕ) ↦
    ((List.range (N + 1)).map fun i ↦
      acc.1.getD i 0 + (F.map belyiScanRatMod).getD m 0 * acc.2.getD i 0,
      zmTruncMul N acc.2 (u.map belyiScanRatMod))
  let initQ : List ℚ × List ℚ := (List.replicate (N + 1) 0, 1 :: List.replicate N 0)
  let initZ : List (ZMod 1000003) × List (ZMod 1000003) :=
    (List.replicate (N + 1) 0, 1 :: List.replicate N 0)
  suffices hfold : ∀ L : List ℕ,
      (∀ x ∈ (L.foldl stepQ initQ).1, Nat.Coprime x.den 1000003) ∧
      (∀ x ∈ (L.foldl stepQ initQ).2, Nat.Coprime x.den 1000003) ∧
      ((L.foldl stepQ initQ).1.map belyiScanRatMod = (L.foldl stepZ initZ).1) ∧
      ((L.foldl stepQ initQ).2.map belyiScanRatMod = (L.foldl stepZ initZ).2) by
    rcases hfold (List.range (N + 1)) with ⟨h1, _, h3, _⟩; exact ⟨h1, h3⟩
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; decide
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · decide
      · rcases List.mem_replicate.mp hx' with ⟨_, rfl⟩; decide
    · simp [initQ, initZ, belyiScanRatMod]
    · simp [initQ, initZ, belyiScanRatMod]
  | append_singleton L m ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [stepQ, stepZ]
    rcases ih with ⟨h1, h2, h3, h4⟩
    rcases zmTruncMul_eq_map N (L.foldl stepQ initQ).2 u h2 hu with ⟨hmul_den, hmul_eq⟩
    refine ⟨?_, hmul_den, ?_, by rw [hmul_eq, h4]⟩
    · intro x hx; rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact coprime_add_den (getD_den_coprime _ h1 i)
        (coprime_mul_den (getD_den_coprime F hF m) (getD_den_coprime _ h2 i))
    · rw [List.map_map]; apply List.map_congr_left; intro i _
      dsimp only [Function.comp_def]
      have hp_den := coprime_mul_den (getD_den_coprime F hF m) (getD_den_coprime _ h2 i)
      rw [belyiScanRatMod_add (getD_den_coprime _ h1 i) hp_den,
        belyiScanRatMod_mul (getD_den_coprime F hF m) (getD_den_coprime _ h2 i),
        belyiScanRatMod_getD, belyiScanRatMod_getD, belyiScanRatMod_getD, h3, h4]

private theorem rat_nat_div_coprime {N D : ℕ} (hN1 : 1 ≤ N) (hN2 : N < 1000003)
    (hD1 : 1 ≤ D) (hD2 : D < 1000003) :
    Nat.Coprime ((N : ℚ) / (D : ℚ)).den 1000003 ∧
      Nat.Coprime ((N : ℚ) / (D : ℚ)).num.natAbs 1000003 := by
  have hp : Nat.Prime 1000003 := Fact.out
  have hD_cop : Nat.Coprime D 1000003 :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hD1 hD2)).symm
  have hN_cop : Nat.Coprime N 1000003 :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hN1 hN2)).symm
  have hdivInt : ((N : ℚ) / (D : ℚ)) = Rat.divInt (N : ℤ) (D : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  have hden_dvd : ((N : ℚ) / (D : ℚ)).den ∣ D := by
    rw [hdivInt]; exact Int.ofNat_dvd.mp (Rat.den_dvd (N : ℤ) (D : ℤ))
  have hden_cop : Nat.Coprime ((N : ℚ) / (D : ℚ)).den 1000003 :=
    hD_cop.coprime_dvd_left hden_dvd
  have hq : (((N : ℚ) / (D : ℚ)).num : ℚ) * (D : ℚ) =
      (N : ℚ) * (((N : ℚ) / (D : ℚ)).den : ℚ) := by
    have h1 := Rat.num_div_den ((N : ℚ) / (D : ℚ))
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden0 : (((N : ℚ) / (D : ℚ)).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((N : ℚ) / (D : ℚ)).den_nz
    field_simp [hD0, hden0] at h1 ⊢; linarith
  have hqZ : ((N : ℚ) / (D : ℚ)).num * (D : ℤ) =
      (N : ℤ) * (((N : ℚ) / (D : ℚ)).den : ℤ) := by exact_mod_cast hq
  have hqN : ((N : ℚ) / (D : ℚ)).num.natAbs * D = N * ((N : ℚ) / (D : ℚ)).den := by
    have h := congrArg Int.natAbs hqZ; simpa [Int.natAbs_mul] using h
  exact ⟨hden_cop, (hN_cop.mul_left hden_cop).coprime_dvd_left ⟨D, hqN.symm⟩⟩

private theorem step_rat_coprime (p q k : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 10)
    (hq1 : 1 ≤ q) (hq2 : q ≤ 10) (hk : k < 40) :
    Nat.Coprime ((((p : ℚ) / (q : ℚ)) + (k : ℚ)) * ((k : ℚ) + 1)).den 1000003 ∧
      Nat.Coprime ((((p : ℚ) / (q : ℚ)) + (k : ℚ)) * ((k : ℚ) + 1)).num.natAbs 1000003 := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (((p : ℚ) / (q : ℚ)) + (k : ℚ)) * ((k : ℚ) + 1) =
      (((p + q * k) * (k + 1) : ℕ) : ℚ) / (q : ℚ) := by field_simp [hq0]; push_cast; ring
  have hnum_pos : 1 ≤ (p + q * k) * (k + 1) :=
    Nat.mul_pos (Nat.add_pos_left (by omega : 0 < p) (q * k)) (by omega : 0 < k + 1)
  have hnum_lt : (p + q * k) * (k + 1) < 1000003 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add (by omega : p ≤ 10)
      (Nat.mul_le_mul (by omega : q ≤ 10) (by omega : k ≤ 39))) (by omega : k + 1 ≤ 40))
      (by norm_num)
  rw [heq]; exact rat_nat_div_coprime hnum_pos hnum_lt (by omega) (by omega)

private theorem zmCoeffList_40_eq_map (r : BelyiScanRowId) :
    zmCoeffList 40 r = (belyiScanCoeffList 40 r).map belyiScanRatMod := by
  have hpb : (∀ x ∈ belyiScanPullbackList 40 r, Nat.Coprime x.den 1000003) ∧
      (belyiScanPullbackList 40 r).map belyiScanRatMod = zmPullbackList 40 r := by
    have hpow : ∀ b : ℕ,
        (∀ x ∈ (List.range 41).map fun m ↦ ((b : ℚ) ^ m), Nat.Coprime x.den 1000003) ∧
          ((List.range 41).map fun m ↦ ((b : ℚ) ^ m)).map belyiScanRatMod =
            (List.range 41).map fun m ↦ ((b : ZMod 1000003) ^ m) := by
      intro b; refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        have hnat : ((b : ℚ) ^ m) = ((b ^ m : ℕ) : ℚ) := by push_cast; ring
        rw [hnat, Rat.den_natCast]; decide
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]
        have hnat : ((b : ℚ) ^ m) = ((b ^ m : ℕ) : ℚ) := by push_cast; ring
        rw [hnat, belyiScanRatMod_natCast, Nat.cast_pow]
    have hscale : ∀ (c : ℕ) (LQ : List ℚ) (LZ : List (ZMod 1000003)),
        (∀ x ∈ LQ, Nat.Coprime x.den 1000003) → LQ.map belyiScanRatMod = LZ →
        (∀ x ∈ (List.range 41).map (fun m ↦ if m = 0 then (0 : ℚ) else (c : ℚ) * LQ.getD (m - 1) 0),
          Nat.Coprime x.den 1000003) ∧
        ((List.range 41).map (fun m ↦ if m = 0 then (0 : ℚ) else (c : ℚ) * LQ.getD (m - 1) 0)).map
          belyiScanRatMod =
          (List.range 41).map fun m ↦
            if m = 0 then 0 else (c : ZMod 1000003) * LZ.getD (m - 1) 0 := by
      intro c LQ LZ hLQ_den hLQ_eq
      have hc_den : Nat.Coprime ((c : ℚ)).den 1000003 := by rw [Rat.den_natCast]; decide
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs
        · decide
        · exact coprime_mul_den hc_den (getD_den_coprime LQ hLQ_den (m - 1))
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]; split_ifs
        · simp [belyiScanRatMod]
        · rw [belyiScanRatMod_mul hc_den (getD_den_coprime LQ hLQ_den (m - 1)),
            belyiScanRatMod_natCast, belyiScanRatMod_getD, hLQ_eq]
    have hscale_pb : ∀ (r' : BelyiScanRowId) (c : ℕ) (LQ : List ℚ) (LZ : List (ZMod 1000003)),
        belyiScanPullbackList 40 r' =
          (List.range 41).map (fun m ↦ if m = 0 then (0 : ℚ) else (c : ℚ) * LQ.getD (m - 1) 0) →
        zmPullbackList 40 r' =
          (List.range 41).map (fun m ↦
            if m = 0 then 0 else (c : ZMod 1000003) * LZ.getD (m - 1) 0) →
        (∀ x ∈ LQ, Nat.Coprime x.den 1000003) → LQ.map belyiScanRatMod = LZ →
        (∀ x ∈ belyiScanPullbackList 40 r', Nat.Coprime x.den 1000003) ∧
          (belyiScanPullbackList 40 r').map belyiScanRatMod = zmPullbackList 40 r' := by
      intro r' c LQ LZ hq hz hLQ_den hLQ_eq
      rw [hq, hz]; exact hscale c LQ LZ hLQ_den hLQ_eq
    cases r with
    | row2 =>
      rcases hpow 4 with ⟨h4_den, h4_eq⟩
      rcases zmTruncMul_eq_map 40 _ _ h4_den h4_den with ⟨hsq_den, hsq_eq⟩
      exact hscale_pb .row2 16 _ _ rfl
        (by dsimp only [zmPullbackList]; rw [h4_eq]; simp) hsq_den hsq_eq
    | row3 | row4 | row5 | row10 | row12 | row13 | row14 =>
      rcases hpow 4 with ⟨h4_den, h4_eq⟩
      rcases zmTruncMul_eq_map 40 _ _ h4_den h4_den with ⟨hsq_den, hsq_eq⟩
      rcases zmTruncMul_eq_map 40 _ _ hsq_den h4_den with ⟨hcu_den, hcu_eq⟩
      exact hscale_pb _ 27 _ _ rfl
        (by dsimp only [zmPullbackList]; rw [hsq_eq, h4_eq]; simp) hcu_den hcu_eq
    | row9 =>
      have h1_den : ∀ x ∈ List.replicate 41 (1 : ℚ), Nat.Coprime x.den 1000003 := by
        intro x hx; rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; decide
      have h1_eq : (List.replicate 41 (1 : ℚ)).map belyiScanRatMod =
          List.replicate 41 (1 : ZMod 1000003) := by simp [belyiScanRatMod]
      rcases zmTruncMul_eq_map 40 _ _ h1_den h1_den with ⟨hsq_den, hsq_eq⟩
      exact hscale_pb .row9 4 _ _ rfl
        (by dsimp only [zmPullbackList]; rw [← h1_eq]; simp) hsq_den hsq_eq
    | row11 =>
      rcases hpow 16 with ⟨h16_den, h16_eq⟩
      rcases zmTruncMul_eq_map 40 _ _ h16_den h16_den with ⟨hsq_den, hsq_eq⟩
      rcases zmTruncMul_eq_map 40 _ _ hsq_den h16_den with ⟨hcu_den, hcu_eq⟩
      exact hscale_pb .row11 108 _ _ rfl
        (by dsimp only [zmPullbackList]; rw [hsq_eq, h16_eq]; simp) hcu_den hcu_eq
    | row15 =>
      change (∀ x ∈ (List.range 41).map
          (fun m ↦ if m = 1 then (16 : ℚ) else if m = 2 then -64 else 0),
          Nat.Coprime x.den 1000003) ∧
        ((List.range 41).map
          (fun m ↦ if m = 1 then (16 : ℚ) else if m = 2 then -64 else 0)).map
          belyiScanRatMod =
          (List.range 41).map fun m ↦ if m = 1 then 16 else if m = 2 then -64 else 0
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs <;> norm_num
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]; split_ifs <;> simp [belyiScanRatMod]
  have hF_ok : ∀ r' : BelyiScanRowId, ∀ m ≤ 40,
      let (a, b, c) := belyiScanParams r'
      Nat.Coprime (computableHypergeomCoeff a b c m).den 1000003 ∧
        belyiScanRatMod (computableHypergeomCoeff a b c m) =
          zmHypergeomCoeff (belyiScanRatMod a) (belyiScanRatMod b) (belyiScanRatMod c) m := by
    intro r' m hm
    rcases habc : belyiScanParams r' with ⟨a, b, c⟩
    have hstep_one : ∀ k : ℕ, k < 40 →
        Nat.Coprime (((1 : ℚ) + (k : ℚ)) * ((k : ℚ) + 1)).den 1000003 ∧
          Nat.Coprime (((1 : ℚ) + (k : ℚ)) * ((k : ℚ) + 1)).num.natAbs 1000003 := by
      intro k hk
      simpa using step_rat_coprime 1 1 k (by omega) (by omega) (by omega) (by omega) hk
    have habc_ok : Nat.Coprime a.den 1000003 ∧ Nat.Coprime b.den 1000003 ∧
        Nat.Coprime c.den 1000003 ∧
        (∀ k : ℕ, k < 40 → Nat.Coprime ((c + (k : ℚ)) * ((k : ℚ) + 1)).den 1000003 ∧
          Nat.Coprime ((c + (k : ℚ)) * ((k : ℚ) + 1)).num.natAbs 1000003) := by
      cases r' <;> change (_, _, _) = (a, b, c) at habc <;> rcases habc with ⟨rfl, rfl, rfl⟩ <;>
        refine ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_⟩
      all_goals
        first
        | exact step_rat_coprime 3 2 k (by omega) (by omega) (by omega) (by omega) hk
        | exact step_rat_coprime 1 2 k (by omega) (by omega) (by omega) (by omega) hk
        | exact hstep_one k hk
        | (rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) by norm_num]
           exact step_rat_coprime 2 1 k (by omega) (by omega) (by omega) (by omega) hk)
    rcases habc_ok with ⟨ha_den, hb_den, hc_den, hstep_ok⟩
    revert hm
    induction m with
    | zero =>
      intro _
      change Nat.Coprime (1 : ℚ).den 1000003 ∧ belyiScanRatMod 1 = 1
      simp [belyiScanRatMod]
    | succ k ih =>
      intro hm
      rcases ih (by omega) with ⟨ih_den, ih_eq⟩
      rcases hstep_ok k (by omega) with ⟨hs_den, hs_num⟩
      have hk_den : Nat.Coprime ((k : ℚ)).den 1000003 := by simp
      have h1_den : Nat.Coprime ((1 : ℚ)).den 1000003 := by simp
      have hak_den := coprime_add_den ha_den hk_den
      have hbk_den := coprime_add_den hb_den hk_den
      have hck_den := coprime_add_den hc_den hk_den
      have hk1_den := coprime_add_den hk_den h1_den
      rcases belyiScanRatMod_div (coprime_mul_den hak_den hbk_den) hs_den hs_num with
        ⟨hq_den, hq_eq⟩
      change Nat.Coprime
          (((a + (k : ℚ)) * (b + (k : ℚ)) / ((c + (k : ℚ)) * ((k : ℚ) + 1))) *
            computableHypergeomCoeff a b c k).den 1000003 ∧
        belyiScanRatMod
          (((a + (k : ℚ)) * (b + (k : ℚ)) / ((c + (k : ℚ)) * ((k : ℚ) + 1))) *
            computableHypergeomCoeff a b c k) =
        ((belyiScanRatMod a + (k : ZMod 1000003)) * (belyiScanRatMod b + (k : ZMod 1000003)) *
          zmInv ((belyiScanRatMod c + (k : ZMod 1000003)) * ((k : ZMod 1000003) + 1))) *
          zmHypergeomCoeff (belyiScanRatMod a) (belyiScanRatMod b) (belyiScanRatMod c) k
      rw [zmInv_eq_inv]
      refine ⟨coprime_mul_den hq_den ih_den, ?_⟩
      rw [belyiScanRatMod_mul hq_den ih_den, hq_eq, ih_eq,
        belyiScanRatMod_mul hak_den hbk_den,
        belyiScanRatMod_add ha_den hk_den, belyiScanRatMod_add hb_den hk_den,
        belyiScanRatMod_mul hck_den hk1_den,
        belyiScanRatMod_add hc_den hk_den, belyiScanRatMod_add hk_den h1_den,
        belyiScanRatMod_natCast]
      simp [belyiScanRatMod]
  rcases habc : belyiScanParams r with ⟨a, b, c⟩
  have hzm_def : zmCoeffList 40 r =
      let (za, zb, zc) := zmScanParams r
      let fList := (List.range 41).map fun m ↦ zmHypergeomCoeff za zb zc m
      let fuList := zmTruncSubst 40 fList (zmPullbackList 40 r)
      zmTruncMul 40 fuList fuList := rfl
  have hq_def : belyiScanCoeffList 40 r =
      let (a, b, c) := belyiScanParams r
      let fList := (List.range 41).map fun m ↦ computableHypergeomCoeff a b c m
      let fuList := truncSubst 40 fList (belyiScanPullbackList 40 r)
      truncMul 40 fuList fuList := rfl
  rw [hzm_def, hq_def, zmScanParams_eq r, habc]
  dsimp only
  have hF_list :
      (∀ x ∈ (List.range 41).map (fun m ↦ computableHypergeomCoeff a b c m),
        Nat.Coprime x.den 1000003) ∧
      ((List.range 41).map (fun m ↦ computableHypergeomCoeff a b c m)).map belyiScanRatMod =
        (List.range 41).map (fun m ↦
          zmHypergeomCoeff (belyiScanRatMod a) (belyiScanRatMod b) (belyiScanRatMod c) m) := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨m, hm, rfl⟩
      have h := hF_ok r m (Nat.lt_succ_iff.mp (List.mem_range.mp hm))
      rw [habc] at h; exact h.1
    · rw [List.map_map]; apply List.map_congr_left; intro m hm
      have h := hF_ok r m (Nat.lt_succ_iff.mp (List.mem_range.mp hm))
      rw [habc] at h; exact h.2
  rcases zmTruncSubst_eq_map 40 _ _ hF_list.1 hpb.1 with ⟨hfu_den, hfu_eq⟩
  rcases zmTruncMul_eq_map 40 _ _ hfu_den hfu_den with ⟨_, hres_eq⟩
  rw [hres_eq, hfu_eq, hF_list.2, hpb.2]

private def zmZipSubAux (negFactor : ZMod 1000003) :
    List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003) → List (ZMod 1000003)
  | [], _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | a :: as, b :: bs, acc =>
    match zmMulAdd a negFactor b with
    | ⟨0, _⟩ => zmZipSubAux negFactor as bs (0 :: acc)
    | ⟨k + 1, hlt⟩ => zmZipSubAux negFactor as bs (⟨k + 1, hlt⟩ :: acc)

private theorem zmZipSubAux_eq (negFactor : ZMod 1000003) :
    ∀ (as bs acc : List (ZMod 1000003)),
      zmZipSubAux negFactor as bs acc =
        acc.reverse ++ List.zipWith (fun a b ↦ a + negFactor * b) as bs
  | [], _, acc => by simp [zmZipSubAux]
  | _ :: _, [], acc => by simp [zmZipSubAux]
  | a :: as, b :: bs, acc => by
    dsimp only [zmZipSubAux]
    have hv : (match zmMulAdd a negFactor b with
        | ⟨0, _⟩ => (0 : ZMod 1000003)
        | ⟨k + 1, hlt⟩ => ⟨k + 1, hlt⟩) = a + negFactor * b := by
      rw [zmMulAdd_eq]
      cases a + negFactor * b with
      | mk v h => cases v <;> rfl
    split <;> simp_all [zmZipSubAux_eq]

private def zmElimRowsAux (invPiv : ZMod 1000003) (pivTail : List (ZMod 1000003)) :
    List (List (ZMod 1000003)) → List (List (ZMod 1000003)) → List (List (ZMod 1000003))
  | [], acc => acc.reverse
  | r :: rs, acc =>
    let negFactor := -(r.headD 0 * invPiv)
    zmElimRowsAux invPiv pivTail rs (zmZipSubAux negFactor r.tail pivTail [] :: acc)

private theorem zmElimRowsAux_eq (invPiv : ZMod 1000003) (pivTail : List (ZMod 1000003)) :
    ∀ (rows acc : List (List (ZMod 1000003))),
      zmElimRowsAux invPiv pivTail rows acc =
        acc.reverse ++ rows.map fun r ↦
          List.zipWith (fun a b ↦ a - (r.headD 0 * invPiv) * b) r.tail pivTail
  | [], acc => by simp [zmElimRowsAux]
  | r :: rs, acc => by
    dsimp only [zmElimRowsAux]
    rw [zmElimRowsAux_eq, zmZipSubAux_eq]
    simp [sub_eq_add_neg, neg_mul]

private def zmDetModAux : ℕ → ℕ → List (List (ZMod 1000003)) → ZMod 1000003
  | 0, acc, _ => (acc : ZMod 1000003)
  | _, acc, [] => (acc : ZMod 1000003)
  | _ + 1, 0, _ => 0
  | fuel + 1, acc + 1, r :: rs =>
    let rows := r :: rs
    match rows.findIdx? (fun r ↦ r.headD 0 ≠ 0) with
    | none => 0
    | some idx =>
      let pivRow := rows.getD idx []
      let piv := pivRow.headD 0
      let swapped :=
        if idx = 0 then rows
        else (rows.set 0 pivRow).set idx (rows.headD [])
      let sign : ℕ := if idx = 0 then 1 else 1000002
      let subRows := zmElimRowsAux (zmInv piv) pivRow.tail swapped.tail []
      let nextAcc := ((acc + 1) * sign * piv.val) % 1000003
      zmDetModAux fuel nextAcc subRows

private def zmDetMod (rows : List (List (ZMod 1000003))) : ZMod 1000003 :=
  zmDetModAux rows.length 1 rows

private theorem zmDetModAux_acc :
    ∀ (fuel acc : ℕ) (rows : List (List (ZMod 1000003))),
      zmDetModAux fuel acc rows = (acc : ZMod 1000003) * zmDetModAux fuel 1 rows
  | 0, _, _ => by simp [zmDetModAux]
  | _ + 1, _, [] => by simp [zmDetModAux]
  | _ + 1, 0, _ :: _ => by simp [zmDetModAux]
  | fuel + 1, acc + 1, r :: rs => by
    dsimp only [zmDetModAux]
    cases h : (r :: rs).findIdx? (fun r ↦ r.headD 0 ≠ 0) with
    | none => rw [mul_zero]
    | some idx =>
      dsimp only
      conv_lhs => rw [zmDetModAux_acc]
      conv_rhs => rw [zmDetModAux_acc]
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, ZMod.natCast_zmod_val, Nat.zero_add, Nat.cast_one, one_mul]
      ring

private theorem zmDetModAux_step (fuel : ℕ) (r : List (ZMod 1000003))
    (rs : List (List (ZMod 1000003))) :
    zmDetModAux (fuel + 1) 1 (r :: rs) =
      let rows := r :: rs
      match rows.findIdx? (fun r ↦ r.headD 0 ≠ 0) with
      | none => 0
      | some idx =>
        let pivRow := rows.getD idx []
        let piv := pivRow.headD 0
        let swapped :=
          if idx = 0 then rows
          else (rows.set 0 pivRow).set idx (rows.headD [])
        let sign : ZMod 1000003 := if idx = 0 then 1 else -1
        let subRows := swapped.tail.map fun r ↦
          let factor := r.headD 0 * piv⁻¹
          List.zipWith (fun a b ↦ a - factor * b) r.tail pivRow.tail
        sign * piv * zmDetModAux fuel 1 subRows := by
  dsimp only [zmDetModAux]
  cases h : (r :: rs).findIdx? (fun r ↦ r.headD 0 ≠ 0) with
  | none => dsimp only
  | some idx =>
    dsimp only
    rw [zmDetModAux_acc, ZMod.natCast_mod]
    simp only [zmElimRowsAux_eq, List.reverse_nil, List.nil_append, zmInv_eq_inv,
      Nat.cast_mul, ZMod.natCast_zmod_val, Nat.zero_add, one_mul]
    have hsign : ((if idx = 0 then (1 : ℕ) else 1000002 : ℕ) : ZMod 1000003) =
        if idx = 0 then 1 else -1 := by split_ifs <;> decide
    rw [hsign]

private def matToLists {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 1000003)) :
    List (List (ZMod 1000003)) :=
  (List.finRange n).map fun i ↦ (List.finRange n).map fun j ↦ M i j

private def elimRowsStep {n : ℕ} (M' : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 1000003)) :
    (k : ℕ) → k ≤ n → Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 1000003)
  | 0, _ => M'
  | k + 1, hk =>
    let prev := elimRowsStep M' k (by omega)
    let rowIdx : Fin (n + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    Matrix.updateRow prev rowIdx (prev rowIdx + (-(M' rowIdx 0 * (M' 0 0)⁻¹)) • prev 0)

private theorem zmDetMod_eq_det : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 1000003)),
    zmDetMod (matToLists M) = M.det
  | 0, M => by
    simp [matToLists, List.finRange_zero, zmDetMod, zmDetModAux]
  | n + 1, M => by
    have hmat_len : (matToLists M).length = n + 1 := by simp [matToLists]
    have hmat_cons : ∃ r rs, matToLists M = r :: rs :=
      ⟨(List.finRange (n + 1)).map fun j ↦ M 0 j,
        (List.finRange n).map fun i ↦ (List.finRange (n + 1)).map fun j ↦ M i.succ j,
        by simp [matToLists, List.finRange_succ]⟩
    have hfind :
        (matToLists M).findIdx? (fun r ↦ r.headD 0 ≠ 0) =
          (List.finRange (n + 1)).findIdx? (fun i ↦ M i 0 ≠ 0) := by
      dsimp only [matToLists]
      rw [List.findIdx?_map]
      congr 1
      ext i
      simp only [Function.comp_def, List.finRange_succ, List.map_cons, List.headD_cons]
      apply decide_eq_decide.mpr
      exact Iff.rfl
    cases hidx : (List.finRange (n + 1)).findIdx? (fun i ↦ M i 0 ≠ 0) with
    | none =>
      have hcol0 : ∀ i : Fin (n + 1), M i 0 = 0 := by
        intro i
        have hnot := List.findIdx?_eq_none_iff.mp hidx i (List.mem_finRange i)
        simpa using hnot
      have hdet0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
      rcases hmat_cons with ⟨r, rs, hmat⟩
      have hzm0 : zmDetMod (matToLists M) = 0 := by
        rw [zmDetMod, hmat_len, hmat, zmDetModAux_step]
        dsimp only
        rw [← hmat, hfind, hidx]
      rw [hzm0, hdet0]
    | some idx =>
      obtain ⟨hlt', hpiv_true, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
      have hlt : idx < n + 1 := by simpa using hlt'
      let i0 : Fin (n + 1) := ⟨idx, hlt⟩
      have hpiv_ne : M i0 0 ≠ 0 := by
        have h1 : decide (M (List.finRange (n + 1))[idx] 0 ≠ 0) = true := hpiv_true
        rw [List.getElem_finRange] at h1
        exact of_decide_eq_true h1
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i0
      let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 1000003) := M.submatrix σ id
      have hM'_det : (if idx = 0 then (1 : ZMod 1000003) else -1) * M'.det = M.det := by
        have hperm := Matrix.det_permute σ M
        by_cases h0 : idx = 0
        · have hi0 : i0 = 0 := Fin.ext h0
          have hσ : σ = 1 := by simp [σ, hi0]; rfl
          have hM' : M' = M := by ext a b; simp [M', hσ]
          simp [h0, hM']
        · have hi0 : (0 : Fin (n + 1)) ≠ i0 := fun h ↦ h0 (congrArg Fin.val h).symm
          have hite : (if idx = 0 then (1 : ZMod 1000003) else -1) = -1 :=
            ite_eq_right_iff.mpr fun h ↦ absurd h h0
          rw [hite, hperm, Equiv.Perm.sign_swap hi0]
          simp
      let M'' : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 1000003) :=
        Matrix.of fun r c ↦ if r = 0 then M' 0 c else M' r c - (M' r 0 * (M' 0 0)⁻¹) * M' 0 c
      have hM''_det : M''.det = M'.det := by
        have hstep_det : ∀ k (hk : k ≤ n), (elimRowsStep M' k hk).det = M'.det := by
          intro k hk; induction k with
          | zero => simp [elimRowsStep]
          | succ k ih =>
            simp only [elimRowsStep]
            rw [Matrix.det_updateRow_add_smul_self _ (by simp [Fin.ext_iff]), ih]
        have hstep_eq : elimRowsStep M' n le_rfl = M'' := by
          have hgen : ∀ k (hk : k ≤ n) (r c : Fin (n + 1)),
              elimRowsStep M' k hk r c =
                if r.val = 0 ∨ k < r.val then M' r c
                else M' r c - (M' r 0 * (M' 0 0)⁻¹) * M' 0 c := by
            intro k hk; induction k with
            | zero =>
              intro r c; simp only [elimRowsStep]
              by_cases hr0 : r = 0
              · subst hr0; simp
              · have hrval : r.val ≠ 0 := Fin.val_ne_of_ne hr0
                have hpos : 0 < r.val := by omega
                simp [hpos]
            | succ k ih =>
              intro r c; simp only [elimRowsStep]
              have hrow_lt : k + 1 < n + 1 := Nat.lt_succ_of_le hk
              by_cases hr_eq : r = ⟨k + 1, hrow_lt⟩
              · subst hr_eq
                rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  ih (by omega) ⟨k + 1, hrow_lt⟩ c, ih (by omega) 0 c]
                simp [sub_eq_add_neg]
              · rw [Matrix.updateRow_ne hr_eq, ih (by omega) r c]
                have hval : r.val ≠ k + 1 := fun h ↦ hr_eq (Fin.ext h)
                by_cases hcond : r = 0 ∨ k + 1 < r.val
                · have hcond' : r = 0 ∨ k < r.val := by rcases hcond with rfl | h <;> omega
                  simp [hcond, hcond']
                · have hcond' : ¬(r = 0 ∨ k < r.val) := by
                    intro h; apply hcond; rcases h with rfl | h <;> [left; right] <;> [rfl; omega]
                  simp [hcond, hcond']
          ext r c
          rw [hgen n le_rfl r c]
          have hnot_lt : ¬(n < r.val) := Nat.not_lt.mpr (Nat.le_of_lt_succ r.isLt)
          by_cases hr0 : r = 0
          · subst hr0; simp [M'']
          · simp [M'', hr0, hnot_lt]
        rw [← hstep_eq, hstep_det]
      have hM''_col0 : ∀ j : Fin n, M'' j.succ 0 = 0 := by
        intro j
        simp only [M'', Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte]
        have hpiv' : M' 0 0 ≠ 0 := by simpa [M', σ, i0] using hpiv_ne
        rw [mul_assoc, inv_mul_cancel₀ hpiv', mul_one, sub_self]
      have hM''_succ : M''.det = M' 0 0 * (M''.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : ∑ i : Fin n,
            (-1 : ZMod 1000003) ^ (i.succ : ℕ) * M'' i.succ 0 *
              (M''.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hM''_col0 i, mul_zero, zero_mul]
        rw [htail, add_zero]
        simp [M'']
      have hsub_lists :
          ((if idx = 0 then matToLists M
            else ((matToLists M).set 0 ((matToLists M).getD idx [])).set idx
              ((matToLists M).headD [])).tail.map fun r ↦
            List.zipWith (fun a b ↦ a - (r.headD 0 * (((matToLists M).getD idx []).headD 0)⁻¹) * b)
              r.tail ((matToLists M).getD idx []).tail) =
            matToLists (M''.submatrix Fin.succ Fin.succ) := by
        have hpivRow :
            (matToLists M).getD idx [] = (List.finRange (n + 1)).map fun c ↦ M' 0 c := by
          dsimp only [matToLists, M', σ, i0]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simpa using hlt), List.getElem_finRange]
          simp
        have hheadRow : (matToLists M).headD [] = (List.finRange (n + 1)).map fun c ↦ M 0 c := by
          simp [matToLists, List.finRange_succ]
        have hswapped_tail :
            (if idx = 0 then matToLists M
             else ((matToLists M).set 0 ((matToLists M).getD idx [])).set idx
               ((matToLists M).headD [])).tail =
              (List.finRange n).map fun j ↦ (List.finRange (n + 1)).map fun c ↦ M' j.succ c := by
          rw [hpivRow, hheadRow]
          apply List.ext_getElem
          · by_cases h0 : idx = 0 <;> simp [h0, matToLists]
          · intro k hk1 hk2
            have hk_lt : k < n := by
              by_cases h0 : idx = 0 <;> simpa [h0, matToLists] using hk1
            let j : Fin n := ⟨k, hk_lt⟩
            rw [List.getElem_map, List.getElem_finRange]
            by_cases h0 : idx = 0
            · have hσ : σ = 1 := by simp [σ, show i0 = 0 from Fin.ext h0]; rfl
              simp only [h0, ↓reduceIte, matToLists, List.finRange_succ,
                List.map_cons, List.tail_cons, List.getElem_map, List.getElem_finRange,
                M', hσ, Matrix.submatrix_apply, Equiv.Perm.coe_one, id_eq]
            · simp only [h0, ↓reduceIte, List.getElem_tail]
              by_cases hkj : k + 1 = idx
              · simp only [hkj, List.getElem_set_self, matToLists]
                apply List.map_congr_left; intro c _
                have hi : (⟨k + 1, by omega⟩ : Fin (n + 1)) = i0 := Fin.ext hkj
                change M 0 c = M (σ ⟨k + 1, by omega⟩) c
                rw [hi]; simp [σ]
              · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
                have hswap : σ ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩ :=
                  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff])
                    (fun h ↦ hkj (congrArg Fin.val h))
                simp [matToLists, M', hswap]
        rw [hswapped_tail, hpivRow, List.map_map]
        dsimp only [matToLists]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_def, List.finRange_succ, List.map_cons, List.tail_cons,
          List.headD_cons]
        apply List.ext_getElem (by simp)
        intro c hc1 hc2
        rw [List.getElem_zipWith, List.getElem_map, List.getElem_map, List.getElem_map,
          List.getElem_finRange]
        simp [M'']
      have hzm_step :
          zmDetMod (matToLists M) =
            (if idx = 0 then (1 : ZMod 1000003) else -1) * M' 0 0 *
              zmDetMod (matToLists (M''.submatrix Fin.succ Fin.succ)) := by
        rcases hmat_cons with ⟨r, rs, hmat⟩
        have hsub_len : (matToLists (M''.submatrix Fin.succ Fin.succ)).length = n := by
          simp [matToLists]
        rw [zmDetMod, hmat_len, hmat, zmDetModAux_step]
        dsimp only
        rw [← hmat, hfind, hidx]
        dsimp only
        have hpiv_eq : ((matToLists M).getD idx []).headD 0 = M' 0 0 := by
          dsimp only [matToLists, M', σ, i0]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by simpa using hlt), List.getElem_finRange]
          simp [List.finRange_succ]
        rw [hsub_lists, hpiv_eq]
        congr 1
        rw [zmDetMod, hsub_len]
      rw [hzm_step, zmDetMod_eq_det (M''.submatrix Fin.succ Fin.succ), mul_assoc,
        ← hM''_succ, hM''_det, hM'_det]

private def zmRecurrenceRowsOfCoeffs : List (ZMod 1000003) → List (List (ZMod 1000003))
  | [] => []
  | c0 :: cs' =>
    let cs := c0 :: cs'
    (List.range 39).map fun (n : ℕ) ↦
      (List.range 39).map fun (col : ℕ) ↦
        ((n : ZMod 1000003) ^ (col % 13)) * cs.getD (n + col / 13) 0

private def zmRecurrenceRows (r : BelyiScanRowId) : List (List (ZMod 1000003)) :=
  zmRecurrenceRowsOfCoeffs (zmForceList (zmCoeffList 40 r))

private theorem zmRecurrenceRows_eq_matToLists (r : BelyiScanRowId) :
    zmRecurrenceRows r = matToLists ((belyiScanRecurrenceMatrix r).map belyiScanRatMod) := by
  have hcs := zmCoeffList_40_eq_map r
  have hcoeff_zm :
      ∀ k ≤ 40, belyiScanRatMod (belyiScanCoeff r k) = (zmCoeffList 40 r).getD k 0 := by
    intro k hk
    have heq : belyiScanCoeff r k = (belyiScanCoeffList 40 r).getD k 0 := by
      rw [belyiScanCoeff_eq_coeff, belyiScanCoeffList_getD_eq_coeff r 40 k hk]
    rw [heq, hcs, belyiScanRatMod_getD]
  have hcs_ne : zmCoeffList 40 r ≠ [] := by
    dsimp only [zmCoeffList]
    rw [zmTruncMul_eq]
    simp
  rw [zmRecurrenceRows, zmForceList_eq]
  cases hcs_eq : zmCoeffList 40 r with
  | nil => exact False.elim (hcs_ne hcs_eq)
  | cons c0 cs' =>
    rw [hcs_eq] at hcoeff_zm
    dsimp only [zmRecurrenceRowsOfCoeffs, matToLists]
    refine List.ext_getElem (by simp) fun n hn1 hn2 ↦ ?_
    have hn_lt : n < 39 := by simpa using hn1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_finRange]
    refine List.ext_getElem (by simp) fun col hc1 hc2 ↦ ?_
    have hcol_lt : col < 39 := by simpa using hc1
    rw [List.getElem_map, List.getElem_range, List.getElem_map, List.getElem_finRange]
    simp only [Matrix.map_apply, belyiScanRecurrenceMatrix, Fin.val_cast]
    have hk_le : n + col / 13 ≤ 40 := by omega
    have hpow_nat : ((n : ℚ) ^ (col % 13)) = ((n ^ (col % 13) : ℕ) : ℚ) := by
      push_cast; ring
    have hpow_den : Nat.Coprime ((n : ℚ) ^ (col % 13)).den 1000003 := by
      rw [hpow_nat, Rat.den_natCast]; decide
    rcases belyiScan_integrality r with ⟨A, hA⟩
    have hcoeff_den : Nat.Coprime (belyiScanCoeff r (n + col / 13)).den 1000003 := by
      rw [belyiScanCoeff_eq_coeff, hA, PowerSeries.coeff_map, Int.coe_castRingHom,
        Rat.den_intCast]
      decide
    rw [belyiScanRatMod_mul hpow_den hcoeff_den, hpow_nat, belyiScanRatMod_natCast,
      Nat.cast_pow, hcoeff_zm (n + col / 13) hk_le]

private theorem zmCoeffList_row2 : zmForceList (zmCoeffList 40 .row2) =
    [1, 4, 60, 888, 13960, 231904, 25892, 372312, 943757, 148629, 344461, 77957, 171236,
      870439, 395022, 333926, 58842, 363660, 275455, 445920, 168461, 525659, 984731, 702877,
      965584, 119744, 668115, 494750, 870644, 934890, 569106, 492333, 505987, 492971, 987375,
      103315, 496316, 575895, 8343, 613763, 749406] := by decide

private theorem zmCoeffList_row3 : zmForceList (zmCoeffList 40 .row3) =
    [1, 4, 94, 2196, 56061, 535037, 202468, 10709, 709032, 575214, 623226, 13150, 395844,
      42753, 575455, 691228, 848524, 906476, 695992, 556302, 979792, 567443, 360974, 27098,
      43183, 896453, 206982, 548904, 903020, 400089, 834716, 765414, 224711, 489095, 850058,
      479397, 204448, 80899, 436815, 883842, 365431] := by decide

private theorem zmCoeffList_row4 : zmForceList (zmCoeffList 40 .row4) =
    [1, 6, 153, 3912, 108042, 161187, 340122, 925008, 615950, 622983, 146727, 488345, 380890,
      508579, 246645, 676268, 926905, 921626, 58070, 574869, 510407, 432246, 176254, 907045,
      796754, 70127, 484704, 191639, 661906, 200623, 1315, 898246, 169578, 331731, 90678,
      11022, 344395, 674441, 722672, 362683, 683264] := by decide

private theorem zmCoeffList_row5 : zmForceList (zmCoeffList 40 .row5) =
    [1, 9, 270, 8154, 259209, 529897, 328279, 353765, 790934, 495987, 626689, 98200, 77888,
      320749, 95350, 431307, 924914, 600330, 133710, 800135, 87346, 795457, 322002, 192234,
      126926, 6279, 110685, 301168, 914924, 247822, 335249, 280914, 346096, 756125, 822838,
      242766, 225513, 878202, 326573, 520107, 70187] := by decide

private theorem zmCoeffList_row9 : zmForceList (zmCoeffList 40 .row9) =
    [1, 3, 17, 95, 537, 3059, 17513, 100607, 579377, 342618, 311816, 696658, 612407, 973552,
      448227, 409324, 801290, 895706, 976295, 599641, 67488, 647130, 826620, 938467, 746950,
      116572, 653526, 98054, 288436, 604634, 906144, 69036, 580953, 79740, 273617, 666601,
      281989, 250625, 46724, 387343, 624690] := by decide

private theorem zmCoeffList_row10 : zmForceList (zmCoeffList 40 .row10) =
    [1, 8, 208, 5376, 148480, 317172, 350714, 588365, 674901, 420800, 710959, 590417, 174358,
      752843, 278533, 89572, 689123, 841811, 352890, 799314, 392018, 579257, 593183, 169658,
      405179, 738912, 299831, 805746, 729027, 761122, 173705, 317498, 79057, 634006, 653549,
      818729, 966449, 243167, 140642, 360072, 856944] := by decide

private theorem zmCoeffList_row11 : zmForceList (zmCoeffList 40 .row11) =
    [1, 27, 2754, 279855, 555972, 870015, 434759, 416092, 930890, 697089, 819137, 551271,
      704772, 449079, 254080, 566426, 979187, 376201, 710566, 211013, 867083, 542640, 859675,
      945279, 980153, 261615, 958878, 417856, 722411, 507276, 234837, 316417, 37246, 189546,
      346614, 616477, 875159, 670913, 325478, 443436, 544829] := by decide

private theorem zmCoeffList_row12 : zmForceList (zmCoeffList 40 .row12) =
    [1, 12, 360, 10776, 337656, 931586, 215002, 148794, 932906, 448782, 417785, 560975, 320724,
      69855, 260646, 829221, 407032, 574096, 576310, 313157, 937417, 658494, 151595, 436655,
      815842, 942625, 187663, 148822, 197586, 95359, 760543, 38929, 841882, 32335, 506733,
      151642, 297710, 284798, 157307, 361403, 616859] := by decide

private theorem zmCoeffList_row13 : zmForceList (zmCoeffList 40 .row13) =
    [1, 18, 621, 21168, 738090, 128686, 654632, 927747, 858210, 137963, 686812, 486304, 736660,
      39044, 604522, 831018, 526867, 611065, 853636, 254997, 880464, 123577, 367136, 477013,
      704271, 255581, 869380, 790410, 735313, 57438, 439000, 970628, 986535, 510731, 302016,
      945328, 483773, 167250, 34826, 501084, 53202] := by decide

private theorem zmCoeffList_row14 : zmForceList (zmCoeffList 40 .row14) =
    [1, 24, 882, 31560, 138566, 331189, 498503, 114046, 959090, 570986, 410767, 521269, 223749,
      117364, 22301, 180560, 745946, 386739, 588576, 492657, 126681, 843251, 1786, 394297,
      443609, 95644, 816455, 381278, 938193, 161279, 456090, 682768, 336423, 775941, 799540,
      365456, 631228, 104367, 125523, 724951, 370515] := by decide

private theorem zmCoeffList_row15 : zmForceList (zmCoeffList 40 .row15) =
    [1, 8, 56, 384, 2648, 18496, 131008, 940032, 821830, 985837, 257453, 620882, 632241,
      655361, 894081, 566582, 757019, 595690, 782406, 9108, 721125, 667083, 51565, 515842,
      835282, 972575, 200474, 792252, 761360, 319207, 362431, 979460, 456640, 244558, 424989,
      673612, 89870, 534166, 385142, 36982, 980869] := by decide

private theorem zmDetMod_row2 : zmDetMod (zmRecurrenceRows .row2) = 881437 := by
  rw [zmRecurrenceRows, zmCoeffList_row2]; decide

private theorem zmDetMod_row3 : zmDetMod (zmRecurrenceRows .row3) = 261488 := by
  rw [zmRecurrenceRows, zmCoeffList_row3]; decide

private theorem zmDetMod_row4 : zmDetMod (zmRecurrenceRows .row4) = 271237 := by
  rw [zmRecurrenceRows, zmCoeffList_row4]; decide

private theorem zmDetMod_row5 : zmDetMod (zmRecurrenceRows .row5) = 594271 := by
  rw [zmRecurrenceRows, zmCoeffList_row5]; decide

private theorem zmDetMod_row9 : zmDetMod (zmRecurrenceRows .row9) = 784564 := by
  rw [zmRecurrenceRows, zmCoeffList_row9]; decide

private theorem zmDetMod_row10 : zmDetMod (zmRecurrenceRows .row10) = 945202 := by
  rw [zmRecurrenceRows, zmCoeffList_row10]; decide

private theorem zmDetMod_row11 : zmDetMod (zmRecurrenceRows .row11) = 14170 := by
  rw [zmRecurrenceRows, zmCoeffList_row11]; decide

private theorem zmDetMod_row12 : zmDetMod (zmRecurrenceRows .row12) = 814591 := by
  rw [zmRecurrenceRows, zmCoeffList_row12]; decide

private theorem zmDetMod_row13 : zmDetMod (zmRecurrenceRows .row13) = 311594 := by
  rw [zmRecurrenceRows, zmCoeffList_row13]; decide

private theorem zmDetMod_row14 : zmDetMod (zmRecurrenceRows .row14) = 572039 := by
  rw [zmRecurrenceRows, zmCoeffList_row14]; decide

private theorem zmDetMod_row15 : zmDetMod (zmRecurrenceRows .row15) = 505664 := by
  rw [zmRecurrenceRows, zmCoeffList_row15]; decide

/-- **Remark 5.3**: for each of the $11$ rows of Table 3, the
$39 \times 39$ recurrence matrix has nonzero determinant modulo $1000003$, with exact residues
`[881437, 261488, 271237, 594271, 784564, 945202, 14170, 814591, 311594, 572039, 505664]` in
scan order. -/
theorem belyiScan_det_mod_1000003 :
    allBelyiScanRows.map (fun r ↦ ((belyiScanRecurrenceMatrix r).map belyiScanRatMod).det) =
      [881437, 261488, 271237, 594271, 784564, 945202, 14170, 814591, 311594, 572039, 505664] := by
  have hcomp :
      allBelyiScanRows.map (fun r ↦ zmDetMod (zmRecurrenceRows r)) =
        [881437, 261488, 271237, 594271, 784564, 945202,
          14170, 814591, 311594, 572039, 505664] := by
    let g : BelyiScanRowId → ZMod 1000003 := fun s ↦ zmDetMod (zmRecurrenceRows s)
    change [g .row2, g .row3, g .row4, g .row5, g .row9, g .row10,
      g .row11, g .row12, g .row13, g .row14, g .row15] = _
    dsimp only [g]
    simp only [zmDetMod_row2, zmDetMod_row3, zmDetMod_row4, zmDetMod_row5, zmDetMod_row9,
      zmDetMod_row10, zmDetMod_row11, zmDetMod_row12, zmDetMod_row13, zmDetMod_row14,
      zmDetMod_row15]
  simpa only [zmRecurrenceRows_eq_matToLists, zmDetMod_eq_det] using hcomp

private theorem belyiScanRecurrenceMatrix_det_ne_zero (r : BelyiScanRowId) :
    (belyiScanRecurrenceMatrix r).det ≠ 0 := by
  rcases belyiScan_integrality r with ⟨A, hA⟩
  let MInt : Matrix (Fin 39) (Fin 39) ℤ :=
    fun n col ↦ ((n.val : ℤ) ^ (col.val % 13)) * PowerSeries.coeff (n.val + col.val / 13) A
  have hM_Q : belyiScanRecurrenceMatrix r = MInt.map (Int.castRingHom ℚ) := by
    ext n col; rw [Matrix.map_apply]
    simp [belyiScanRecurrenceMatrix, MInt, belyiScanCoeff_eq_coeff, hA]
  have hM_Z : (belyiScanRecurrenceMatrix r).map belyiScanRatMod =
      MInt.map (Int.castRingHom (ZMod 1000003)) := by
    ext n col
    rw [Matrix.map_apply, hM_Q, Matrix.map_apply, Int.coe_castRingHom, belyiScanRatMod_intCast]
    rfl
  have hdet_mod : ((MInt.det : ℤ) : ZMod 1000003) ≠ 0 := by
    have hmap : ((MInt.det : ℤ) : ZMod 1000003) =
        ((belyiScanRecurrenceMatrix r).map belyiScanRatMod).det := by
      rw [hM_Z]; exact RingHom.map_det (Int.castRingHom (ZMod 1000003)) MInt
    rw [hmap]
    have hall := belyiScan_det_mod_1000003
    let f : BelyiScanRowId → ZMod 1000003 :=
      fun s ↦ ((belyiScanRecurrenceMatrix s).map belyiScanRatMod).det
    change [f .row2, f .row3, f .row4, f .row5, f .row9, f .row10,
      f .row11, f .row12, f .row13, f .row14, f .row15] = _ at hall
    simp only [List.cons.injEq] at hall
    rcases hall with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
    cases r <;> simp only [f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] <;> decide
  have hMInt_det : MInt.det ≠ 0 := fun h0 ↦ hdet_mod (by simp [h0])
  have hdet_Q : (belyiScanRecurrenceMatrix r).det = ((MInt.det : ℤ) : ℚ) := by
    rw [hM_Q]
    exact (RingHom.map_det (Int.castRingHom ℚ) MInt).symm
  rw [hdet_Q]
  exact Int.cast_ne_zero.mpr hMInt_det

/-- **Remark 5.3**: none of the $11$ raw coefficient sequences
$(a_n)_{n \ge 0}$ of Table 3 satisfies a polynomial recurrence
$P_0(n) a_n + P_1(n) a_{n+1} + P_2(n) a_{n+2} = 0$ with $\deg P_j \le 12$. -/
theorem belyiScan_no_low_deg_order2_recurrence (r : BelyiScanRowId)
    (P₀ P₁ P₂ : Polynomial ℚ)
    (hdeg₀ : P₀.natDegree ≤ 12) (hdeg₁ : P₁.natDegree ≤ 12) (hdeg₂ : P₂.natDegree ≤ 12)
    (hrec : ∀ n : ℕ,
      P₀.eval (n : ℚ) * belyiScanCoeff r n +
        P₁.eval (n : ℚ) * belyiScanCoeff r (n + 1) +
        P₂.eval (n : ℚ) * belyiScanCoeff r (n + 2) = 0) :
    P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 := by
  let polyAt : ℕ → Polynomial ℚ
    | 0 => P₀
    | 1 => P₁
    | _ => P₂
  have hdegAt : ∀ j ≤ 2, (polyAt j).natDegree ≤ 12 := by
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> assumption
  let v : Fin 39 → ℚ := fun col ↦ (polyAt (col.val / 13)).coeff (col.val % 13)
  have hmul : (belyiScanRecurrenceMatrix r).mulVec v = 0 := by
    ext n
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, belyiScanRecurrenceMatrix]
    rw [Finset.sum_fin_eq_sum_range]
    have hsplit : ∀ f : ℕ → ℚ,
        ∑ col ∈ Finset.range 39, f col =
          (∑ d ∈ Finset.range 13, f d) +
            (∑ d ∈ Finset.range 13, f (13 + d)) +
            (∑ d ∈ Finset.range 13, f (26 + d)) := by
      intro f
      have h39 : 39 = 26 + 13 := rfl
      have h26 : 26 = 13 + 13 := rfl
      rw [h39, Finset.sum_range_add, h26, Finset.sum_range_add]
    have hblock : ∀ j ≤ 2,
        (∑ d ∈ Finset.range 13,
          if h : 13 * j + d < 39 then
            ((n.val : ℚ) ^ ((13 * j + d) % 13)) *
              belyiScanCoeff r (n.val + (13 * j + d) / 13) * v ⟨13 * j + d, h⟩
          else 0) = (polyAt j).eval (n.val : ℚ) * belyiScanCoeff r (n.val + j) := by
      intro j hj
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdegAt j hj)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd13 : d < 13 := Finset.mem_range.mp hd
      have hlt39 : 13 * j + d < 39 := by omega
      have hdiv : (13 * j + d) / 13 = j := by omega
      have hmod : (13 * j + d) % 13 = d := by omega
      have hv : v ⟨13 * j + d, hlt39⟩ = (polyAt j).coeff d := by
        dsimp only [v]; rw [hdiv, hmod]
      simp only [hlt39, ↓reduceDIte, hv, hdiv, hmod]
      ring
    rw [hsplit]
    have hb0 := hblock 0 (by omega)
    have hb1 := hblock 1 (by omega)
    have hb2 := hblock 2 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one] at hb0 hb1
    rw [hb0, hb1, hb2]
    exact hrec n.val
  have hv0 : v = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (belyiScanRecurrenceMatrix_det_ne_zero r) hmul
  have hpoly0 : ∀ j ≤ 2, polyAt j = 0 := by
    intro j hj
    ext d
    by_cases hd : d < 13
    · have h := congrFun hv0 ⟨13 * j + d, by omega⟩
      have hdiv : (13 * j + d) / 13 = j := by omega
      have hmod : (13 * j + d) % 13 = d := by omega
      dsimp only [v] at h
      rw [hdiv, hmod] at h
      simpa using h
    · have := hdegAt j hj
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (polyAt j).natDegree < d)]
  exact ⟨hpoly0 0 (by omega), hpoly0 1 (by omega), hpoly0 2 (by omega)⟩

end BelyiScanRecurrenceObstruction

end Papers.arxiv_2604_09723
