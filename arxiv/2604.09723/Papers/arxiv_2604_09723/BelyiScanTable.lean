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

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2604_09723.DombPullback

/-!
# Belyi Pullback Scan Table and $p$-Adic Divisibility Bounds

This module formalizes Section 5.1 and the
$p$-adic divisibility lemmas for Section 5.2 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`):

1. **The $11$ scan output rows**:
   `BelyiScanRowId` (`#2, #3, #4, #5, #9, #10, #11, #12, #13, #14, #15`),
   `belyiScanParams`, `belyiScanScale`, `belyiScanPullback` ($\phi(\lambda x)$),
   `belyiScanSeries` ($A(x) = {}_2F_1(a, b; c; \phi(\lambda x))^2$), `belyiScanCoeff`
   (computable exact rational coefficient extractor), and `belyiScan_first_eight_terms`.
2. **$p$-adic divisibility bounds**:
   - `factorial_dvd_three_pow_mul_prodThreeSub`:
     $N! \mid 3^{\lfloor N/2 \rfloor} \prod_{j=1}^N (3j - r)$ for $r \in \{1, 2\}$.
   - `two_mul_add_one_factorial_dvd_row3`:
     $(2m + 1)! \mid 3^m \prod_{j=1}^{2m} (3j - 2)$.

## Main declarations

- `BelyiScanRowId`, `allBelyiScanRows`, `belyiScanParams`, `belyiScanScale`, `invOneSubNatX`,
  `belyiScanPullback`, `belyiScanSeries`, `belyiScanCoeff`, `belyiScanCoeff_eq_coeff`,
  `belyiScan_first_eight_terms`.
- `prodThreeSub`, `factorial_dvd_three_pow_mul_prodThreeSub`,
  `two_mul_add_one_factorial_dvd_row3`.

## Source correspondence

- `\label{tab:belyi-scan-11}`: `BelyiScanRowId`, `allBelyiScanRows`, `belyiScanParams`,
  `belyiScanScale`, `belyiScanPullback`, `belyiScanSeries`, `belyiScan_first_eight_terms`.
- `\label{thm:belyi-integrality}` ($p$-adic valuation lemmas):
  `factorial_dvd_three_pow_mul_prodThreeSub`, `two_mul_add_one_factorial_dvd_row3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

open scoped PowerSeries

section BelyiScanTable

/-- The $11$ output row identifiers from the Belyi-pullback scan. -/
inductive BelyiScanRowId : Type
  | row2
  | row3
  | row4
  | row5
  | row9
  | row10
  | row11
  | row12
  | row13
  | row14
  | row15
  deriving DecidableEq, Repr

/-- The ordered list of all $11$ scan row identifiers in Table 3. -/
def allBelyiScanRows : List BelyiScanRowId :=
  [.row2, .row3, .row4, .row5, .row9, .row10, .row11, .row12, .row13, .row14, .row15]

/-- Gauss parameters $(a, b, c)$ for each row of Table 3. -/
def belyiScanParams : BelyiScanRowId → ℚ × ℚ × ℚ
  | .row2 => (1 / 2, 1 / 2, 2)
  | .row3 => (1 / 6, 2 / 3, 3 / 2)
  | .row4 => (1 / 3, 1 / 3, 1)
  | .row5 => (1 / 6, 1 / 2, 1 / 2)
  | .row9 => (1 / 4, 3 / 4, 1 / 2)
  | .row10 => (1 / 3, 2 / 3, 3 / 2)
  | .row11 => (1 / 4, 3 / 4, 3 / 2)
  | .row12 => (1 / 3, 2 / 3, 1)
  | .row13 => (1 / 3, 1 / 2, 1 / 2)
  | .row14 => (2 / 3, 2 / 3, 1)
  | .row15 => (1 / 2, 1 / 2, 1)

/-- Scaling factor $\lambda$ for each row of Table 3. -/
def belyiScanScale : BelyiScanRowId → ℚ
  | .row2 => 4
  | .row3 => 1
  | .row4 => 1
  | .row5 => 1
  | .row9 => 1
  | .row10 => 1
  | .row11 => 4
  | .row12 => 1
  | .row13 => 1
  | .row14 => 1
  | .row15 => 4

/-- Formal geometric power series $(1 - \nu X)^{-1} = \sum_{m \ge 0} \nu^m X^m \in
\mathbb{Q}\llbracket X\rrbracket$. -/
def invOneSubNatX (ν : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ (ν : ℚ) ^ m

/-- Multiplicative inverse property $(1 - \nu X)(1 - \nu X)^{-1} = 1$ in
$\mathbb{Q}\llbracket X\rrbracket$. -/
theorem one_sub_nat_X_mul_invOneSubNatX (ν : ℕ) :
    (1 - (ν : PowerSeries ℚ) * PowerSeries.X) * invOneSubNatX ν = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_natCast_mul]
  cases n with
  | zero =>
    simp [invOneSubNatX, PowerSeries.coeff_zero_X_mul]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [invOneSubNatX, pow_succ']

/-- Rescaled Belyi pullback $\phi_r(\lambda_r X) \in \mathbb{Q}\llbracket X\rrbracket$ for each row
of Table 3. -/
noncomputable def belyiScanPullback : BelyiScanRowId → PowerSeries ℚ
  | .row2 => 16 * PowerSeries.X * invOneSubNatX 4 ^ 2
  | .row3 | .row4 | .row5 | .row10 | .row12 | .row13 | .row14 =>
      27 * PowerSeries.X * invOneSubNatX 4 ^ 3
  | .row9 => 4 * PowerSeries.X * invOneSubNatX 1 ^ 2
  | .row11 => 108 * PowerSeries.X * invOneSubNatX 16 ^ 3
  | .row15 => 16 * PowerSeries.X - 64 * PowerSeries.X ^ 2

/-- Every rescaled pullback $\phi_r(\lambda_r X)$ has zero constant term. -/
theorem belyiScanPullback_coeff_zero (r : BelyiScanRowId) :
    PowerSeries.coeff 0 (belyiScanPullback r) = 0 := by
  cases r <;> simp [belyiScanPullback, sq, pow_three, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Every rescaled pullback $\phi_r(\lambda_r X)$ is admissible for power-series substitution. -/
theorem belyiScanPullback_hasSubst (r : BelyiScanRowId) :
    PowerSeries.HasSubst (belyiScanPullback r) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact belyiScanPullback_coeff_zero r)

/-- Generating function $A_r(X) = {}_2F_1(a, b; c; \phi_r(\lambda_r X))^2 \in
\mathbb{Q}\llbracket X\rrbracket$ for row `r`. -/
noncomputable def belyiScanSeries (r : BelyiScanRowId) : PowerSeries ℚ :=
  let (a, b, c) := belyiScanParams r
  (PowerSeries.subst (belyiScanPullback r) (formalHypergeometric2F1 a b c)) ^ 2

/-- Computable hypergeometric coefficient $(a)_n (b)_n / ((c)_n n!)$ over $\mathbb{Q}$. -/
def computableHypergeomCoeff (a b c : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    ((a + (n : ℚ)) * (b + (n : ℚ)) / ((c + (n : ℚ)) * ((n : ℚ) + 1))) *
      computableHypergeomCoeff a b c n

/-- Computable truncated power-series multiplication up to degree $N$. -/
def truncMul (N : ℕ) (p q : List ℚ) : List ℚ :=
  (List.range (N + 1)).map fun i ↦
    ((List.range (i + 1)).map fun k ↦
      (p.getD k 0) * (q.getD (i - k) 0)).sum

/-- Computable truncated power-series composition $F(u(x)) \bmod x^{N+1}$ when $u(0) = 0$. -/
def truncSubst (N : ℕ) (F u : List ℚ) : List ℚ :=
  (List.range (N + 1)).foldl
    (fun (acc : List ℚ × List ℚ) (m : ℕ) ↦
      let c := F.getD m 0
      let nextAcc := (List.range (N + 1)).map fun i ↦ acc.1.getD i 0 + c * acc.2.getD i 0
      let nextPow := truncMul N acc.2 u
      (nextAcc, nextPow))
    (List.replicate (N + 1) 0, 1 :: List.replicate N 0) |>.1

/-- Computable coefficient list $[u_0, \dots, u_N]$ of $\phi(\lambda x)$ for each scan row. -/
def belyiScanPullbackList (N : ℕ) : BelyiScanRowId → List ℚ
  | .row2 =>
    let inv4 := (List.range (N + 1)).map fun m ↦ (4 : ℚ) ^ m
    let inv4Sq := truncMul N inv4 inv4
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 16 * inv4Sq.getD (m - 1) 0
  | .row3 | .row4 | .row5 | .row10 | .row12 | .row13 | .row14 =>
    let inv4 := (List.range (N + 1)).map fun m ↦ (4 : ℚ) ^ m
    let inv4Cu := truncMul N (truncMul N inv4 inv4) inv4
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 27 * inv4Cu.getD (m - 1) 0
  | .row9 =>
    let inv1 := List.replicate (N + 1) (1 : ℚ)
    let inv1Sq := truncMul N inv1 inv1
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 4 * inv1Sq.getD (m - 1) 0
  | .row11 =>
    let inv16 := (List.range (N + 1)).map fun m ↦ (16 : ℚ) ^ m
    let inv16Cu := truncMul N (truncMul N inv16 inv16) inv16
    (List.range (N + 1)).map fun m ↦ if m = 0 then 0 else 108 * inv16Cu.getD (m - 1) 0
  | .row15 =>
    (List.range (N + 1)).map fun m ↦
      if m = 1 then 16 else if m = 2 then -64 else 0

/-- Computable list $[a_0, \dots, a_N]$ of coefficients of
$A(x) = {}_2F_1(a, b; c; \phi(\lambda x))^2$ for row `r`. -/
def belyiScanCoeffList (N : ℕ) (r : BelyiScanRowId) : List ℚ :=
  let (a, b, c) := belyiScanParams r
  let fList := (List.range (N + 1)).map fun m ↦ computableHypergeomCoeff a b c m
  let fuList := truncSubst N fList (belyiScanPullbackList N r)
  truncMul N fuList fuList

/-- Computable $n$-th coefficient $a_n = [x^n]\,{}_2F_1(a, b; c; \phi(\lambda x))^2$. -/
def belyiScanCoeff (r : BelyiScanRowId) (n : ℕ) : ℚ :=
  (belyiScanCoeffList n r).getD n 0

private theorem list_getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) (i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem computableHypergeomCoeff_eq (a b c : ℚ) (hc : ∀ n : ℕ, c + (n : ℚ) ≠ 0) :
    ∀ n : ℕ, computableHypergeomCoeff a b c n = ordinaryHypergeometricCoefficient a b c n
  | 0 => by simp [computableHypergeomCoeff, ordinaryHypergeometricCoefficient]
  | n + 1 => by
    rw [computableHypergeomCoeff, computableHypergeomCoeff_eq a b c hc n]
    have h := mul_ordinaryHypergeometricCoefficient_succ a b c n (fun k _ ↦ hc k)
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hcn : c + (n : ℚ) ≠ 0 := hc n
    apply mul_left_cancel₀ (mul_ne_zero hn1 hcn)
    calc ((n : ℚ) + 1) * (c + (n : ℚ)) *
          (((a + (n : ℚ)) * (b + (n : ℚ)) / ((c + (n : ℚ)) * ((n : ℚ) + 1))) *
            ordinaryHypergeometricCoefficient a b c n)
        = (a + (n : ℚ)) * (b + (n : ℚ)) * ordinaryHypergeometricCoefficient a b c n := by
          field_simp [hn1, hcn]
      _ = ((n : ℚ) + 1) * (c + (n : ℚ)) *
            ordinaryHypergeometricCoefficient a b c (n + 1) := h.symm

private theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [CommRing R]
    {u : PowerSeries R} (hu0 : PowerSeries.coeff 0 u = 0) :
    ∀ {m i : ℕ}, i < m → PowerSeries.coeff i (u ^ m) = 0
  | 0, _, hi => by omega
  | m + 1, i, hi => by
    rw [pow_succ', PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    have hab' := Finset.mem_antidiagonal.mp hab
    cases ha : ab.1 with
    | zero =>
      rw [hu0, zero_mul]
    | succ a' =>
      have hb : ab.2 < m := by omega
      rw [coeff_pow_eq_zero_of_coeff_zero hu0 hb, mul_zero]

private theorem list_sum_map_range (m : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map f).sum = (Finset.range m).sum f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

private theorem truncMul_length (N : ℕ) (p q : List ℚ) :
    (truncMul N p q).length = N + 1 := by
  simp [truncMul]

private theorem truncMul_getD (N : ℕ) (p q : List ℚ) (f g : PowerSeries ℚ)
    (hp : ∀ k ≤ N, p.getD k 0 = PowerSeries.coeff k f)
    (hq : ∀ k ≤ N, q.getD k 0 = PowerSeries.coeff k g)
    {i : ℕ} (hi : i ≤ N) :
    (truncMul N p q).getD i 0 = PowerSeries.coeff i (f * g) := by
  dsimp only [truncMul]
  rw [list_getD_map_range (N + 1) _ 0 i (Nat.lt_succ_of_le hi), list_sum_map_range,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ PowerSeries.coeff k f * PowerSeries.coeff l g)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [hp k hk', hq (i - k) (by omega)]

private theorem truncSubst_foldl_aux (N : ℕ) (F u : List ℚ) (fg ug : PowerSeries ℚ)
    (hF : ∀ k ≤ N, F.getD k 0 = PowerSeries.coeff k fg)
    (hu : ∀ k ≤ N, u.getD k 0 = PowerSeries.coeff k ug) (M : ℕ) (hM : M ≤ N + 1) :
    let res := (List.range M).foldl
      (fun (acc : List ℚ × List ℚ) (m : ℕ) ↦
        let c := F.getD m 0
        let nextAcc := (List.range (N + 1)).map fun i ↦ acc.1.getD i 0 + c * acc.2.getD i 0
        let nextPow := truncMul N acc.2 u
        (nextAcc, nextPow))
      (List.replicate (N + 1) 0, 1 :: List.replicate N 0)
    res.1.length = N + 1 ∧ res.2.length = N + 1 ∧
      (∀ i ≤ N, res.1.getD i 0 =
        ∑ m ∈ Finset.range M, PowerSeries.coeff m fg * PowerSeries.coeff i (ug ^ m)) ∧
      (∀ i ≤ N, res.2.getD i 0 = PowerSeries.coeff i (ug ^ M)) := by
  induction M with
  | zero =>
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro i hi
      simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]
    · intro i hi
      cases i with
      | zero => simp [List.getD_eq_getElem?_getD]
      | succ i' =>
        simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hi]
  | succ M ih =>
    rw [List.range_succ (n := M), List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rcases ih (by omega) with ⟨hL1, hL2, hA, hP⟩
    refine ⟨by simp, truncMul_length N _ _, ?_, ?_⟩
    · intro i hi
      rw [list_getD_map_range (N + 1) _ 0 i (Nat.lt_succ_of_le hi), hA i hi, hP i hi,
        hF M (by omega), Finset.sum_range_succ]
    · intro i hi
      rw [pow_succ]
      exact truncMul_getD N _ _ (ug ^ M) ug hP hu hi

private theorem truncSubst_getD (N : ℕ) (F u : List ℚ) (fg ug : PowerSeries ℚ)
    (hu0 : PowerSeries.coeff 0 ug = 0)
    (hF : ∀ k ≤ N, F.getD k 0 = PowerSeries.coeff k fg)
    (hu : ∀ k ≤ N, u.getD k 0 = PowerSeries.coeff k ug)
    {i : ℕ} (hi : i ≤ N) :
    (truncSubst N F u).getD i 0 = PowerSeries.coeff i (PowerSeries.subst ug fg) := by
  have hsub : PowerSeries.HasSubst ug :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hu0)
  rw [truncSubst, (truncSubst_foldl_aux N F u fg ug hF hu (N + 1) le_rfl).2.2.1 i hi,
    PowerSeries.coeff_subst' hsub]
  symm
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
  · rfl
  · intro m hm
    rw [Function.mem_support, smul_eq_mul] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    push Not at hlt
    have hi_lt : i < m := by omega
    rw [coeff_pow_eq_zero_of_coeff_zero hu0 hi_lt, mul_zero] at hm
    exact hm rfl

private theorem belyiScanPullbackList_getD (N : ℕ) (r : BelyiScanRowId) (k : ℕ) (hk : k ≤ N) :
    (belyiScanPullbackList N r).getD k 0 = PowerSeries.coeff k (belyiScanPullback r) := by
  have hinv : ∀ (ν m : ℕ) (hm : m ≤ N),
      ((List.range (N + 1)).map fun j ↦ (ν : ℚ) ^ j).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX ν) := by
    intro ν m hm
    rw [list_getD_map_range (N + 1) _ 0 m (Nat.lt_succ_of_le hm)]
    dsimp only [invOneSubNatX]
    simp
  have hmulX : ∀ (c : ℚ) (p : List ℚ) (f : PowerSeries ℚ),
      (∀ m ≤ N, p.getD m 0 = PowerSeries.coeff m f) →
      ((List.range (N + 1)).map fun m ↦ if m = 0 then 0 else c * p.getD (m - 1) 0).getD k 0 =
        PowerSeries.coeff k ((PowerSeries.C c * PowerSeries.X) * f) := by
    intro c p f hp
    rw [list_getD_map_range (N + 1) _ 0 k (Nat.lt_succ_of_le hk)]
    cases k with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hp k' (by omega)]
  cases r with
  | row2 =>
    have hsq : ∀ m ≤ N, (truncMul N ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j)
        ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j)).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 4 * invOneSubNatX 4) := fun m hm ↦
      truncMul_getD N _ _ (invOneSubNatX 4) (invOneSubNatX 4) (hinv 4) (hinv 4) hm
    have hc16 : (16 : PowerSeries ℚ) = PowerSeries.C 16 := rfl
    dsimp only [belyiScanPullbackList, belyiScanPullback]
    rw [sq, hc16]
    exact hmulX 16 _ (invOneSubNatX 4 * invOneSubNatX 4) hsq
  | row3 | row4 | row5 | row10 | row12 | row13 | row14 =>
    have hsq : ∀ m ≤ N, (truncMul N ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j)
        ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j)).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 4 * invOneSubNatX 4) := fun m hm ↦
      truncMul_getD N _ _ (invOneSubNatX 4) (invOneSubNatX 4) (hinv 4) (hinv 4) hm
    have hcu : ∀ m ≤ N, (truncMul N (truncMul N ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j)
        ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j))
        ((List.range (N + 1)).map fun j ↦ (4 : ℚ) ^ j)).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 4 * invOneSubNatX 4 * invOneSubNatX 4) := fun m hm ↦
      truncMul_getD N _ _ (invOneSubNatX 4 * invOneSubNatX 4) (invOneSubNatX 4) hsq (hinv 4) hm
    simpa [belyiScanPullbackList, belyiScanPullback, pow_three, mul_assoc] using
      hmulX 27 _ (invOneSubNatX 4 * invOneSubNatX 4 * invOneSubNatX 4) hcu
  | row9 =>
    have h1 : ∀ m ≤ N, (List.replicate (N + 1) (1 : ℚ)).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 1) := by
      intro m hm
      dsimp only [invOneSubNatX]
      simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hm]
    have hsq : ∀ m ≤ N, (truncMul N (List.replicate (N + 1) (1 : ℚ))
        (List.replicate (N + 1) (1 : ℚ))).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 1 * invOneSubNatX 1) := fun m hm ↦
      truncMul_getD N _ _ (invOneSubNatX 1) (invOneSubNatX 1) h1 h1 hm
    have hc4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
    dsimp only [belyiScanPullbackList, belyiScanPullback]
    rw [sq, hc4]
    exact hmulX 4 _ (invOneSubNatX 1 * invOneSubNatX 1) hsq
  | row11 =>
    have hsq : ∀ m ≤ N, (truncMul N ((List.range (N + 1)).map fun j ↦ (16 : ℚ) ^ j)
        ((List.range (N + 1)).map fun j ↦ (16 : ℚ) ^ j)).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 16 * invOneSubNatX 16) := fun m hm ↦
      truncMul_getD N _ _ (invOneSubNatX 16) (invOneSubNatX 16) (hinv 16) (hinv 16) hm
    have hcu : ∀ m ≤ N, (truncMul N (truncMul N ((List.range (N + 1)).map fun j ↦ (16 : ℚ) ^ j)
        ((List.range (N + 1)).map fun j ↦ (16 : ℚ) ^ j))
        ((List.range (N + 1)).map fun j ↦ (16 : ℚ) ^ j)).getD m 0 =
        PowerSeries.coeff m (invOneSubNatX 16 * invOneSubNatX 16 * invOneSubNatX 16) := fun m hm ↦
      truncMul_getD N _ _ (invOneSubNatX 16 * invOneSubNatX 16) (invOneSubNatX 16) hsq (hinv 16) hm
    simpa [belyiScanPullbackList, belyiScanPullback, pow_three, mul_assoc] using
      hmulX 108 _ (invOneSubNatX 16 * invOneSubNatX 16 * invOneSubNatX 16) hcu
  | row15 =>
    dsimp only [belyiScanPullbackList, belyiScanPullback]
    rw [list_getD_map_range (N + 1) _ 0 k (Nat.lt_succ_of_le hk)]
    rcases k with _ | _ | k'
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · simp [PowerSeries.coeff_one_X]
    · rw [map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      by_cases hk0 : k' = 0 <;> simp [hk0]

/-- Exact agreement between `(belyiScanCoeffList N r).getD k 0` (for `k ≤ N`) and
`PowerSeries.coeff k (belyiScanSeries r)`. -/
theorem belyiScanCoeffList_getD_eq_coeff (r : BelyiScanRowId) (N k : ℕ) (hk : k ≤ N) :
    (belyiScanCoeffList N r).getD k 0 = PowerSeries.coeff k (belyiScanSeries r) := by
  have hc_pos : ∀ r' : BelyiScanRowId, ∀ m : ℕ, (belyiScanParams r').2.2 + (m : ℚ) ≠ 0 := by
    intro r' m
    cases r' <;> simp only [belyiScanParams] <;> positivity
  have hc_r := hc_pos r
  dsimp only [belyiScanCoeffList, belyiScanSeries]
  rcases habc : belyiScanParams r with ⟨a, b, c⟩
  rw [habc] at hc_r
  dsimp only at hc_r ⊢
  have hF : ∀ j ≤ N, ((List.range (N + 1)).map fun m ↦
      computableHypergeomCoeff a b c m).getD j 0 =
      PowerSeries.coeff j (formalHypergeometric2F1 a b c) := by
    intro j hj
    rw [list_getD_map_range (N + 1) _ 0 j (Nat.lt_succ_of_le hj),
      computableHypergeomCoeff_eq a b c hc_r j]
    simp only [coeff_formalHypergeometric2F1]
  have hfu : ∀ j ≤ N, (truncSubst N
      ((List.range (N + 1)).map fun m ↦ computableHypergeomCoeff a b c m)
      (belyiScanPullbackList N r)).getD j 0 =
      PowerSeries.coeff j (PowerSeries.subst (belyiScanPullback r)
        (formalHypergeometric2F1 a b c)) := by
    intro j hj
    exact truncSubst_getD N _ _ _ _ (belyiScanPullback_coeff_zero r) hF
      (belyiScanPullbackList_getD N r) hj
  rw [sq]
  exact truncMul_getD N _ _ _ _ hfu hfu hk

/-- Exact agreement between `belyiScanCoeff r n` and `PowerSeries.coeff n (belyiScanSeries r)`. -/
theorem belyiScanCoeff_eq_coeff (r : BelyiScanRowId) (n : ℕ) :
    belyiScanCoeff r n = PowerSeries.coeff n (belyiScanSeries r) :=
  belyiScanCoeffList_getD_eq_coeff r n n le_rfl

private def rpAdd (x y : ℤ × ℕ) : ℤ × ℕ :=
  (x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ), x.2 * y.2)

private def rpMul (x y : ℤ × ℕ) : ℤ × ℕ :=
  (x.1 * y.1, x.2 * y.2)

private def rpToRat (x : ℤ × ℕ) : ℚ :=
  (x.1 : ℚ) / (x.2 : ℚ)

private theorem rpToRat_add {x y : ℤ × ℕ} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    rpToRat (rpAdd x y) = rpToRat x + rpToRat y := by
  dsimp only [rpAdd, rpToRat]
  have hxQ : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx
  have hyQ : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy
  push_cast
  field_simp [hxQ, hyQ]

private theorem rpToRat_mul {x y : ℤ × ℕ} :
    rpToRat (rpMul x y) = rpToRat x * rpToRat y := by
  dsimp only [rpMul, rpToRat]
  push_cast
  ring

private def rpParams : BelyiScanRowId → (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)
  | .row2 => ((1, 2), (1, 2), (2, 1))
  | .row3 => ((1, 6), (2, 3), (3, 2))
  | .row4 => ((1, 3), (1, 3), (1, 1))
  | .row5 => ((1, 6), (1, 2), (1, 2))
  | .row9 => ((1, 4), (3, 4), (1, 2))
  | .row10 => ((1, 3), (2, 3), (3, 2))
  | .row11 => ((1, 4), (3, 4), (3, 2))
  | .row12 => ((1, 3), (2, 3), (1, 1))
  | .row13 => ((1, 3), (1, 2), (1, 2))
  | .row14 => ((2, 3), (2, 3), (1, 1))
  | .row15 => ((1, 2), (1, 2), (1, 1))

private def rpHypergeomCoeff (a b c : ℤ × ℕ) : ℕ → ℤ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
    let prev := rpHypergeomCoeff a b c n
    let num := (a.1 + (n : ℤ) * (a.2 : ℤ)) * (b.1 + (n : ℤ) * (b.2 : ℤ)) * (c.2 : ℤ)
    let den := (c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ)
    (prev.1 * num, prev.2 * den.natAbs)

private def rpTruncMul (N : ℕ) (p q : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  (List.range (N + 1)).map fun i ↦
    ((List.range (i + 1)).map fun k ↦
      rpMul (p.getD k (0, 1)) (q.getD (i - k) (0, 1))).foldl rpAdd (0, 1)

private def rpTruncSubst (N : ℕ) (F u : List (ℤ × ℕ)) : List (ℤ × ℕ) :=
  (List.range (N + 1)).foldl
    (fun (acc : List (ℤ × ℕ) × List (ℤ × ℕ)) (m : ℕ) ↦
      let c := F.getD m (0, 1)
      let nextAcc := (List.range (N + 1)).map fun i ↦
        rpAdd (acc.1.getD i (0, 1)) (rpMul c (acc.2.getD i (0, 1)))
      let nextPow := rpTruncMul N acc.2 u
      (nextAcc, nextPow))
    (List.replicate (N + 1) (0, 1), (1, 1) :: List.replicate N (0, 1)) |>.1

private def rpPullbackList (N : ℕ) : BelyiScanRowId → List (ℤ × ℕ)
  | .row2 =>
    let inv4 := (List.range (N + 1)).map fun m ↦ ((4 : ℤ) ^ m, 1)
    let inv4Sq := rpTruncMul N inv4 inv4
    (List.range (N + 1)).map fun m ↦
      if m = 0 then (0, 1) else rpMul (16, 1) (inv4Sq.getD (m - 1) (0, 1))
  | .row3 | .row4 | .row5 | .row10 | .row12 | .row13 | .row14 =>
    let inv4 := (List.range (N + 1)).map fun m ↦ ((4 : ℤ) ^ m, 1)
    let inv4Cu := rpTruncMul N (rpTruncMul N inv4 inv4) inv4
    (List.range (N + 1)).map fun m ↦
      if m = 0 then (0, 1) else rpMul (27, 1) (inv4Cu.getD (m - 1) (0, 1))
  | .row9 =>
    let inv1 := List.replicate (N + 1) ((1 : ℤ), (1 : ℕ))
    let inv1Sq := rpTruncMul N inv1 inv1
    (List.range (N + 1)).map fun m ↦
      if m = 0 then (0, 1) else rpMul (4, 1) (inv1Sq.getD (m - 1) (0, 1))
  | .row11 =>
    let inv16 := (List.range (N + 1)).map fun m ↦ ((16 : ℤ) ^ m, 1)
    let inv16Cu := rpTruncMul N (rpTruncMul N inv16 inv16) inv16
    (List.range (N + 1)).map fun m ↦
      if m = 0 then (0, 1) else rpMul (108, 1) (inv16Cu.getD (m - 1) (0, 1))
  | .row15 =>
    (List.range (N + 1)).map fun m ↦
      if m = 1 then (16, 1) else if m = 2 then (-64, 1) else (0, 1)

private def rpCoeffList (N : ℕ) (r : BelyiScanRowId) : List (ℤ × ℕ) :=
  let (a, b, c) := rpParams r
  let fList := (List.range (N + 1)).map fun m ↦ rpHypergeomCoeff a b c m
  let fuList := rpTruncSubst N fList (rpPullbackList N r)
  rpTruncMul N fuList fuList

private def rpListMatchesInts (xs : List (ℤ × ℕ)) (ys : List ℤ) : Bool :=
  xs.length == ys.length &&
    (List.zipWith (fun x y ↦ x.2 != 0 && x.1 == y * (x.2 : ℤ)) xs ys).all id

private theorem rpListMatchesInts_eq {xs : List (ℤ × ℕ)} {ys : List ℤ}
    (h : rpListMatchesInts xs ys = true) :
    xs.map rpToRat = ys.map Int.cast := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [rpListMatchesInts] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [rpListMatchesInts] at h
    | cons y ys =>
      simp only [rpListMatchesInts, List.length_cons, Nat.succ.injEq, List.zipWith_cons_cons,
        List.all_cons, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, id_eq] at h
      rcases h with ⟨hlen, ⟨hden, hnum⟩, hrest⟩
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih ?_⟩
      · dsimp only [rpToRat]
        have hdenQ : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden
        rw [hnum, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀ _ hdenQ]
      · simp [rpListMatchesInts, hlen, hrest]

private theorem rpHypergeomCoeff_toRat (a b c : ℤ × ℕ)
    (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (hc2 : c.2 ≠ 0)
    (hc : ∀ n : ℕ, 0 < c.1 + (n : ℤ) * (c.2 : ℤ)) :
    ∀ n : ℕ, (rpHypergeomCoeff a b c n).2 ≠ 0 ∧
      rpToRat (rpHypergeomCoeff a b c n) =
        computableHypergeomCoeff (rpToRat a) (rpToRat b) (rpToRat c) n
  | 0 => ⟨by simp [rpHypergeomCoeff], by simp [rpHypergeomCoeff, rpToRat, computableHypergeomCoeff]⟩
  | n + 1 => by
    rcases rpHypergeomCoeff_toRat a b c ha hb hc2 hc n with ⟨hden_prev, hval_prev⟩
    have hcpos := hc n
    have hden_pos : 0 < (c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ) := by
      have ha_pos : (0 : ℤ) < a.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      have hb_pos : (0 : ℤ) < b.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
      positivity
    have hden_ne :
        ((c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr hden_pos.ne'
    refine ⟨Nat.mul_ne_zero hden_prev hden_ne, ?_⟩
    dsimp only [rpHypergeomCoeff, computableHypergeomCoeff]
    rw [← hval_prev]
    dsimp only [rpToRat]
    have habs :
        ((((c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ)).natAbs : ℤ)) =
          (c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ) :=
      Int.natAbs_of_nonneg hden_pos.le
    have habsQ :
        ((((c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ)).natAbs : ℕ) : ℚ) =
          ((c.1 : ℚ) + (n : ℚ) * (c.2 : ℚ)) * ((n : ℚ) + 1) * (a.2 : ℚ) * (b.2 : ℚ) := by
      have h1 :
          ((((c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ)).natAbs : ℤ) : ℚ) =
            (((c.1 + (n : ℤ) * (c.2 : ℤ)) * ((n : ℤ) + 1) * (a.2 : ℤ) * (b.2 : ℤ) : ℤ) : ℚ) :=
        congrArg Int.cast habs
      simpa using h1
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_mul, habsQ]
    have haQ : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
    have hbQ : (b.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hcQ : (c.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc2
    have hpQ : ((rpHypergeomCoeff a b c n).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_prev
    have hcnQ : (c.1 : ℚ) / (c.2 : ℚ) + (n : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (c.1 : ℚ) + (n : ℚ) * (c.2 : ℚ) := by exact_mod_cast hcpos
      have : (c.1 : ℚ) / (c.2 : ℚ) + (n : ℚ) = ((c.1 : ℚ) + (n : ℚ) * (c.2 : ℚ)) / (c.2 : ℚ) := by
        field_simp [hcQ]
      rw [this]
      exact div_ne_zero (by linarith) hcQ
    have hn1Q : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [haQ, hbQ, hcQ, hpQ, hcnQ, hn1Q]

private theorem rp_foldl_add_toRat (xs : List (ℤ × ℕ)) (hxs : ∀ x ∈ xs, x.2 ≠ 0) :
    (xs.foldl rpAdd (0, 1)).2 ≠ 0 ∧
      rpToRat (xs.foldl rpAdd (0, 1)) = (xs.map rpToRat).sum := by
  suffices hgen : ∀ (init : ℤ × ℕ), init.2 ≠ 0 →
      (xs.foldl rpAdd init).2 ≠ 0 ∧
        rpToRat (xs.foldl rpAdd init) = rpToRat init + (xs.map rpToRat).sum by
    simpa [rpToRat] using hgen (0, 1) (by decide)
  induction xs with
  | nil =>
    intro init hinit
    simp [hinit]
  | cons x xs ih =>
    intro init hinit
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have hx : x.2 ≠ 0 := hxs x (List.mem_cons_self ..)
    rcases ih (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)) (rpAdd init x)
      (Nat.mul_ne_zero hinit hx) with ⟨hden, hval⟩
    refine ⟨hden, ?_⟩
    rw [hval, rpToRat_add hinit hx, add_assoc]

private theorem rpTruncMul_toRat (N : ℕ) (p q : List (ℤ × ℕ))
    (hp : ∀ x ∈ p, x.2 ≠ 0) (hq : ∀ x ∈ q, x.2 ≠ 0) :
    (∀ x ∈ rpTruncMul N p q, x.2 ≠ 0) ∧
      (rpTruncMul N p q).map rpToRat = truncMul N (p.map rpToRat) (q.map rpToRat) := by
  have hp_get : ∀ k,
      (p.getD k (0, 1)).2 ≠ 0 ∧ rpToRat (p.getD k (0, 1)) = (p.map rpToRat).getD k 0 := by
    intro k
    induction p generalizing k with
    | nil => simp [rpToRat]
    | cons x xs ih =>
      cases k with
      | zero => simp [hp x (List.mem_cons_self ..)]
      | succ k => exact ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy)) k
  have hq_get : ∀ k,
      (q.getD k (0, 1)).2 ≠ 0 ∧ rpToRat (q.getD k (0, 1)) = (q.map rpToRat).getD k 0 := by
    intro k
    induction q generalizing k with
    | nil => simp [rpToRat]
    | cons x xs ih =>
      cases k with
      | zero => simp [hq x (List.mem_cons_self ..)]
      | succ k => exact ih (fun y hy ↦ hq y (List.mem_cons_of_mem _ hy)) k
  dsimp only [rpTruncMul, truncMul]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    refine (rp_foldl_add_toRat _ (fun y hy ↦ ?_)).1
    rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    exact Nat.mul_ne_zero (hp_get k).1 (hq_get (i - k)).1
  · rw [List.map_map]
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_def]
    rw [(rp_foldl_add_toRat _ (fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
      exact Nat.mul_ne_zero (hp_get k).1 (hq_get (i - k)).1)).2, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_def]
    rw [rpToRat_mul, (hp_get k).2, (hq_get (i - k)).2]

private theorem rpTruncSubst_toRat (N : ℕ) (F u : List (ℤ × ℕ))
    (hF : ∀ x ∈ F, x.2 ≠ 0) (hu : ∀ x ∈ u, x.2 ≠ 0) :
    (∀ x ∈ rpTruncSubst N F u, x.2 ≠ 0) ∧
      (rpTruncSubst N F u).map rpToRat = truncSubst N (F.map rpToRat) (u.map rpToRat) := by
  have hF_get : ∀ k,
      (F.getD k (0, 1)).2 ≠ 0 ∧ rpToRat (F.getD k (0, 1)) = (F.map rpToRat).getD k 0 := by
    intro k
    induction F generalizing k with
    | nil => simp [rpToRat]
    | cons x xs ih =>
      cases k with
      | zero => simp [hF x (List.mem_cons_self ..)]
      | succ k => exact ih (fun y hy ↦ hF y (List.mem_cons_of_mem _ hy)) k
  let stepRP : List (ℤ × ℕ) × List (ℤ × ℕ) → ℕ → List (ℤ × ℕ) × List (ℤ × ℕ) :=
    fun acc m ↦
      let c := F.getD m (0, 1)
      let nextAcc := (List.range (N + 1)).map fun i ↦
        rpAdd (acc.1.getD i (0, 1)) (rpMul c (acc.2.getD i (0, 1)))
      let nextPow := rpTruncMul N acc.2 u
      (nextAcc, nextPow)
  let initRP : List (ℤ × ℕ) × List (ℤ × ℕ) :=
    (List.replicate (N + 1) (0, 1), (1, 1) :: List.replicate N (0, 1))
  let stepQ : List ℚ × List ℚ → ℕ → List ℚ × List ℚ :=
    fun acc m ↦
      let c := (F.map rpToRat).getD m 0
      let nextAcc := (List.range (N + 1)).map fun i ↦ acc.1.getD i 0 + c * acc.2.getD i 0
      let nextPow := truncMul N acc.2 (u.map rpToRat)
      (nextAcc, nextPow)
  let initQ : List ℚ × List ℚ :=
    (List.replicate (N + 1) 0, 1 :: List.replicate N 0)
  suffices hfold : ∀ L : List ℕ,
      (∀ x ∈ (L.foldl stepRP initRP).1, x.2 ≠ 0) ∧
      (∀ x ∈ (L.foldl stepRP initRP).2, x.2 ≠ 0) ∧
      ((L.foldl stepRP initRP).1.map rpToRat = (L.foldl stepQ initQ).1) ∧
      ((L.foldl stepRP initRP).2.map rpToRat = (L.foldl stepQ initQ).2) by
    rcases hfold (List.range (N + 1)) with ⟨h1, _, h3, _⟩
    exact ⟨h1, h3⟩
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
      decide
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · decide
      · rcases List.mem_replicate.mp hx' with ⟨_, rfl⟩
        decide
    · simp [initRP, initQ, rpToRat]
    · simp [initRP, initQ, rpToRat]
  | append_singleton L m ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [stepRP, stepQ]
    rcases ih with ⟨h1, h2, h3, h4⟩
    have ha1_get : ∀ i,
        ((L.foldl stepRP initRP).1.getD i (0, 1)).2 ≠ 0 ∧
          rpToRat ((L.foldl stepRP initRP).1.getD i (0, 1)) =
            ((L.foldl stepRP initRP).1.map rpToRat).getD i 0 := by
      intro i
      generalize (L.foldl stepRP initRP).1 = xs at h1 ⊢
      revert h1
      induction xs generalizing i with
      | nil => intro _; simp [rpToRat]
      | cons x xs ihs =>
        intro h1
        cases i with
        | zero => simp [h1 x (List.mem_cons_self ..)]
        | succ i => exact ihs i (fun y hy ↦ h1 y (List.mem_cons_of_mem _ hy))
    have ha2_get : ∀ i,
        ((L.foldl stepRP initRP).2.getD i (0, 1)).2 ≠ 0 ∧
          rpToRat ((L.foldl stepRP initRP).2.getD i (0, 1)) =
            ((L.foldl stepRP initRP).2.map rpToRat).getD i 0 := by
      intro i
      generalize (L.foldl stepRP initRP).2 = xs at h2 ⊢
      revert h2
      induction xs generalizing i with
      | nil => intro _; simp [rpToRat]
      | cons x xs ihs =>
        intro h2
        cases i with
        | zero => simp [h2 x (List.mem_cons_self ..)]
        | succ i => exact ihs i (fun y hy ↦ h2 y (List.mem_cons_of_mem _ hy))
    rcases rpTruncMul_toRat N _ u h2 hu with ⟨hmul1, hmul2⟩
    refine ⟨?_, hmul1, ?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact Nat.mul_ne_zero (ha1_get i).1 (Nat.mul_ne_zero (hF_get m).1 (ha2_get i).1)
    · rw [List.map_map, ← h3, ← h4]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_def]
      rw [rpToRat_add (ha1_get i).1 (Nat.mul_ne_zero (hF_get m).1 (ha2_get i).1),
        rpToRat_mul, (ha1_get i).2, (hF_get m).2, (ha2_get i).2]
    · rw [hmul2, h4]

private theorem rp_getD_den_ne_zero {xs : List (ℤ × ℕ)} (hxs : ∀ x ∈ xs, x.2 ≠ 0) (k : ℕ) :
    (xs.getD k (0, 1)).2 ≠ 0 := by
  induction xs generalizing k with
  | nil => simp
  | cons y ys ih =>
    cases k with
    | zero => exact hxs y (List.mem_cons_self ..)
    | succ k => exact ih (fun z hz ↦ hxs z (List.mem_cons_of_mem _ hz)) k

private theorem rp_getD_toRat (xs : List (ℤ × ℕ)) (k : ℕ) :
    rpToRat (xs.getD k (0, 1)) = (xs.map rpToRat).getD k 0 := by
  induction xs generalizing k with
  | nil => simp [rpToRat]
  | cons y ys ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

private theorem rpCoeffList_toRat (N : ℕ) (r : BelyiScanRowId) :
    (rpCoeffList N r).map rpToRat = belyiScanCoeffList N r := by
  have hp_ok : ∀ r' : BelyiScanRowId,
      let (a, b, c) := rpParams r'
      a.2 ≠ 0 ∧ b.2 ≠ 0 ∧ c.2 ≠ 0 ∧
        (∀ n : ℕ, 0 < c.1 + (n : ℤ) * (c.2 : ℤ)) ∧
        (rpToRat a, rpToRat b, rpToRat c) = belyiScanParams r' := by
    intro r'
    cases r' <;>
      refine ⟨by decide, by decide, by decide, fun n ↦ by positivity, ?_⟩ <;>
      simp [belyiScanParams, rpToRat]
  have hpr := hp_ok r
  have hpb : (∀ x ∈ rpPullbackList N r, x.2 ≠ 0) ∧
      (rpPullbackList N r).map rpToRat = belyiScanPullbackList N r := by
    cases r with
    | row2 =>
      have hinv : (∀ x ∈ (List.range (N + 1)).map fun m ↦ ((4 : ℤ) ^ m, (1 : ℕ)), x.2 ≠ 0) ∧
          ((List.range (N + 1)).map fun m ↦ ((4 : ℤ) ^ m, (1 : ℕ))).map rpToRat =
            (List.range (N + 1)).map fun m ↦ (4 : ℚ) ^ m := by
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; simp
        · rw [List.map_map]; apply List.map_congr_left; intro m _; simp [rpToRat]
      rcases rpTruncMul_toRat N _ _ hinv.1 hinv.1 with ⟨hsq1, hsq2⟩
      dsimp only [rpPullbackList, belyiScanPullbackList]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs
        · decide
        · exact Nat.mul_ne_zero (by decide) (rp_getD_den_ne_zero hsq1 _)
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]
        split_ifs
        · simp [rpToRat]
        · rw [rpToRat_mul, rp_getD_toRat, hsq2, hinv.2]; simp [rpToRat]
    | row3 | row4 | row5 | row10 | row12 | row13 | row14 =>
      have hinv : (∀ x ∈ (List.range (N + 1)).map fun m ↦ ((4 : ℤ) ^ m, (1 : ℕ)), x.2 ≠ 0) ∧
          ((List.range (N + 1)).map fun m ↦ ((4 : ℤ) ^ m, (1 : ℕ))).map rpToRat =
            (List.range (N + 1)).map fun m ↦ (4 : ℚ) ^ m := by
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; simp
        · rw [List.map_map]; apply List.map_congr_left; intro m _; simp [rpToRat]
      rcases rpTruncMul_toRat N _ _ hinv.1 hinv.1 with ⟨hsq1, hsq2⟩
      rcases rpTruncMul_toRat N _ _ hsq1 hinv.1 with ⟨hcu1, hcu2⟩
      dsimp only [rpPullbackList, belyiScanPullbackList]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs
        · decide
        · exact Nat.mul_ne_zero (by decide) (rp_getD_den_ne_zero hcu1 _)
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]
        split_ifs
        · simp [rpToRat]
        · rw [rpToRat_mul, rp_getD_toRat, hcu2, hsq2, hinv.2]; simp [rpToRat]
    | row9 =>
      have hinv : (∀ x ∈ List.replicate (N + 1) ((1 : ℤ), (1 : ℕ)), x.2 ≠ 0) ∧
          (List.replicate (N + 1) ((1 : ℤ), (1 : ℕ))).map rpToRat =
            List.replicate (N + 1) (1 : ℚ) := by
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_replicate.mp hx with ⟨_, rfl⟩; decide
        · simp [rpToRat]
      rcases rpTruncMul_toRat N _ _ hinv.1 hinv.1 with ⟨hsq1, hsq2⟩
      dsimp only [rpPullbackList, belyiScanPullbackList]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs
        · decide
        · exact Nat.mul_ne_zero (by decide) (rp_getD_den_ne_zero hsq1 _)
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]
        split_ifs
        · simp [rpToRat]
        · rw [rpToRat_mul, rp_getD_toRat, hsq2, hinv.2]; simp [rpToRat]
    | row11 =>
      have hinv : (∀ x ∈ (List.range (N + 1)).map fun m ↦ ((16 : ℤ) ^ m, (1 : ℕ)), x.2 ≠ 0) ∧
          ((List.range (N + 1)).map fun m ↦ ((16 : ℤ) ^ m, (1 : ℕ))).map rpToRat =
            (List.range (N + 1)).map fun m ↦ (16 : ℚ) ^ m := by
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; simp
        · rw [List.map_map]; apply List.map_congr_left; intro m _; simp [rpToRat]
      rcases rpTruncMul_toRat N _ _ hinv.1 hinv.1 with ⟨hsq1, hsq2⟩
      rcases rpTruncMul_toRat N _ _ hsq1 hinv.1 with ⟨hcu1, hcu2⟩
      dsimp only [rpPullbackList, belyiScanPullbackList]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs
        · decide
        · exact Nat.mul_ne_zero (by decide) (rp_getD_den_ne_zero hcu1 _)
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]
        split_ifs
        · simp [rpToRat]
        · rw [rpToRat_mul, rp_getD_toRat, hcu2, hsq2, hinv.2]; simp [rpToRat]
    | row15 =>
      dsimp only [rpPullbackList, belyiScanPullbackList]
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
        split_ifs <;> decide
      · rw [List.map_map]; apply List.map_congr_left; intro m _
        dsimp only [Function.comp_def]
        split_ifs <;> simp [rpToRat]
  dsimp only [rpCoeffList, belyiScanCoeffList]
  rcases hrp : rpParams r with ⟨a, b, c⟩
  rw [hrp] at hpr
  rcases hpr with ⟨ha, hb, hc2, hc, hp_eq⟩
  rw [← hp_eq]
  dsimp only
  have hf_ok : (∀ x ∈ (List.range (N + 1)).map fun m ↦ rpHypergeomCoeff a b c m, x.2 ≠ 0) ∧
      ((List.range (N + 1)).map fun m ↦ rpHypergeomCoeff a b c m).map rpToRat =
        (List.range (N + 1)).map fun m ↦
          computableHypergeomCoeff (rpToRat a) (rpToRat b) (rpToRat c) m := by
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
      exact (rpHypergeomCoeff_toRat a b c ha hb hc2 hc m).1
    · rw [List.map_map]; apply List.map_congr_left; intro m _
      exact (rpHypergeomCoeff_toRat a b c ha hb hc2 hc m).2
  rcases rpTruncSubst_toRat N _ _ hf_ok.1 hpb.1 with ⟨hfu1, hfu2⟩
  rcases rpTruncMul_toRat N _ _ hfu1 hfu1 with ⟨_, hres⟩
  rw [hres, hfu2, hf_ok.2, hpb.2]

/-- Expected first $8$ terms $(a_0, \dots, a_7)$ of each row of Table 3. -/
def belyiScanExpectedFirstEight : BelyiScanRowId → List ℚ
  | .row2 => [1, 4, 60, 888, 13960, 231904, 4025904, 72372528]
  | .row3 => [1, 4, 94, 2196, 56061, 1535040, 44202600, 1321014672]
  | .row4 => [1, 6, 153, 3912, 108042, 3161196, 96340410, 3024934080]
  | .row5 => [1, 9, 270, 8154, 259209, 8529921, 287329140, 9841383288]
  | .row9 => [1, 3, 17, 95, 537, 3059, 17513, 100607]
  | .row10 => [1, 8, 208, 5376, 148480, 4317184, 130351104, 4049600512]
  | .row11 => [1, 27, 2754, 279855, 30556062, 3525880590, 423488705220, 52412646653559]
  | .row12 => [1, 12, 360, 10776, 337656, 10931616, 362216088, 12210185424]
  | .row13 => [1, 18, 621, 21168, 738090, 26128764, 934657434, 33688028808]
  | .row14 => [1, 24, 882, 31560, 1138569, 41331312, 1507503024, 55190279616]
  | .row15 => [1, 8, 56, 384, 2648, 18496, 131008, 940032]

private def belyiScanExpectedFirstEightInt : BelyiScanRowId → List ℤ
  | .row2 => [1, 4, 60, 888, 13960, 231904, 4025904, 72372528]
  | .row3 => [1, 4, 94, 2196, 56061, 1535040, 44202600, 1321014672]
  | .row4 => [1, 6, 153, 3912, 108042, 3161196, 96340410, 3024934080]
  | .row5 => [1, 9, 270, 8154, 259209, 8529921, 287329140, 9841383288]
  | .row9 => [1, 3, 17, 95, 537, 3059, 17513, 100607]
  | .row10 => [1, 8, 208, 5376, 148480, 4317184, 130351104, 4049600512]
  | .row11 => [1, 27, 2754, 279855, 30556062, 3525880590, 423488705220, 52412646653559]
  | .row12 => [1, 12, 360, 10776, 337656, 10931616, 362216088, 12210185424]
  | .row13 => [1, 18, 621, 21168, 738090, 26128764, 934657434, 33688028808]
  | .row14 => [1, 24, 882, 31560, 1138569, 41331312, 1507503024, 55190279616]
  | .row15 => [1, 8, 56, 384, 2648, 18496, 131008, 940032]

/-- **Table 3**: exact verification of the first $8$ terms
$(a_0, \dots, a_7)$ for all $11$ rows of the Belyi-pullback scan. -/
theorem belyiScan_first_eight_terms :
    ∀ r : BelyiScanRowId,
      belyiScanCoeffList 7 r = belyiScanExpectedFirstEight r := by
  have hdec : ∀ r : BelyiScanRowId,
      rpListMatchesInts (rpCoeffList 7 r) (belyiScanExpectedFirstEightInt r) = true := by
    intro r
    cases r <;> decide
  intro r
  rw [← rpCoeffList_toRat 7 r, rpListMatchesInts_eq (hdec r)]
  cases r <;> rfl

end BelyiScanTable

section PadicDivisibility

/-- Product $\prod_{j=1}^N (3j - r)$ used in the $p$-adic divisibility bound of Theorem 5.1. -/
def prodThreeSub (r N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 N, (3 * j - r)

/-- Base value $\prod_{j=1}^0 (3j - r) = 1$. -/
theorem prodThreeSub_zero (r : ℕ) : prodThreeSub r 0 = 1 := by
  simp [prodThreeSub]

/-- Step relation $\prod_{j=1}^{N+1} (3j - r) = \left(\prod_{j=1}^N (3j - r)\right)(3(N+1) - r)$. -/
theorem prodThreeSub_succ (r N : ℕ) :
    prodThreeSub r (N + 1) = prodThreeSub r N * (3 * (N + 1) - r) := by
  simp [prodThreeSub, Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]

private theorem prodThreeSub_pos {r : ℕ} (hr : r ≤ 2) (N : ℕ) :
    0 < prodThreeSub r N := by
  induction N with
  | zero => simp [prodThreeSub]
  | succ N ih =>
    rw [prodThreeSub_succ]
    exact Nat.mul_pos ih (by omega)

private theorem three_pow_div_two_mul_prodThreeSub_pos {r : ℕ} (hr : r ≤ 2) (N : ℕ) :
    0 < 3 ^ (N / 2) * prodThreeSub r N :=
  Nat.mul_pos (pow_pos (by decide) _) (prodThreeSub_pos hr N)

private theorem sum_div_three_pow_le_div_two (N K : ℕ) :
    ∑ l ∈ Finset.Ico 1 (K + 1), N / 3 ^ l ≤ N / 2 := by
  suffices h2 : 2 * ∑ l ∈ Finset.Ico 1 (K + 1), N / 3 ^ l ≤ N by omega
  have hstep : ∀ l : ℕ, 2 * (N / 3 ^ (l + 1)) ≤ N / 3 ^ l - N / 3 ^ (l + 1) := by
    intro l
    have h3 : 3 * (N / 3 ^ (l + 1)) ≤ N / 3 ^ l := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (N / 3 ^ l) 3
    omega
  have hrec : ∀ M : ℕ, 2 * ∑ l ∈ Finset.Ico 1 (M + 1), N / 3 ^ l + N / 3 ^ M ≤ N := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 1), mul_add]
      have hsM := hstep M
      have hleM : N / 3 ^ (M + 1) ≤ N / 3 ^ M := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_self _ _
      omega
  have hrecK := hrec K
  have hnonneg : 0 ≤ N / 3 ^ K := Nat.zero_le _
  omega

private theorem block_has_mod_solution {p l r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : r ≤ 2) (m : ℕ) :
    ∃ j ∈ Finset.Icc (m * p ^ l + 1) ((m + 1) * p ^ l), p ^ l ∣ (3 * j - r) := by
  have hpl_pos : 0 < p ^ l := pow_pos hp.pos l
  have : NeZero (p ^ l) := ⟨hpl_pos.ne'⟩
  have hcop : Nat.Coprime 3 (p ^ l) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
        (Nat.prime_three.dvd_of_dvd_pow h)).symm)
  let u3 : (ZMod (p ^ l))ˣ := ZMod.unitOfCoprime 3 hcop
  let target : ZMod (p ^ l) :=
    u3⁻¹ * ((r : ZMod (p ^ l)) - ((m * p ^ l + 1 : ℕ) : ZMod (p ^ l)) * 3)
  let t : ℕ := target.val
  have ht_lt : t < p ^ l := ZMod.val_lt target
  refine ⟨m * p ^ l + 1 + t, Finset.mem_Icc.mpr ⟨by omega, by
    have : (m + 1) * p ^ l = m * p ^ l + p ^ l := by ring
    omega⟩, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : r ≤ 3 * (m * p ^ l + 1 + t))]
  have ht_cast : (t : ZMod (p ^ l)) = target := ZMod.natCast_zmod_val target
  have hu3_cast : ((u3 : ZMod (p ^ l))) = (3 : ZMod (p ^ l)) := ZMod.coe_unitOfCoprime 3 hcop
  push_cast
  rw [ht_cast]
  dsimp only [target]
  push_cast
  have hmul : (3 : ZMod (p ^ l)) * (u3⁻¹ * ((r : ZMod (p ^ l)) -
      ((m : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l + 1) * 3)) =
      (r : ZMod (p ^ l)) - ((m : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l + 1) * 3 := by
    rw [← hu3_cast, ← mul_assoc, Units.mul_inv, one_mul]
  calc (3 : ZMod (p ^ l)) * ((m : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l + 1 +
        u3⁻¹ * ((r : ZMod (p ^ l)) - ((m : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l + 1) * 3)) -
      (r : ZMod (p ^ l))
      = ((m : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l + 1) * 3 +
          (3 : ZMod (p ^ l)) * (u3⁻¹ * ((r : ZMod (p ^ l)) -
            ((m : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l + 1) * 3)) - (r : ZMod (p ^ l)) := by ring
    _ = 0 := by rw [hmul]; ring

private theorem card_dvd_prodThreeSub_ge {p l r N : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : r ≤ 2) :
    N / p ^ l ≤ ((Finset.Icc 1 N).filter (fun j ↦ p ^ l ∣ (3 * j - r))).card := by
  have hex : ∀ m : ℕ, ∃ j : ℕ,
      m < N / p ^ l →
        j ∈ (Finset.Icc 1 N).filter (fun j ↦ p ^ l ∣ (3 * j - r)) ∧
          j ∈ Finset.Icc (m * p ^ l + 1) ((m + 1) * p ^ l) := by
    intro m
    by_cases hm_lt : m < N / p ^ l
    · have hbound : (m + 1) * p ^ l ≤ N := by
        calc (m + 1) * p ^ l ≤ (N / p ^ l) * p ^ l := Nat.mul_le_mul_right _ hm_lt
          _ ≤ N := Nat.div_mul_le_self N _
      rcases block_has_mod_solution hp hp3 hr m with ⟨j, hj_blk, hj_dvd⟩
      have hj_icc := Finset.mem_Icc.mp hj_blk
      exact ⟨j, fun _ ↦
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj_dvd⟩, hj_blk⟩⟩
    · exact ⟨0, fun h ↦ absurd h hm_lt⟩
  choose f hf using hex
  have hinj : Set.InjOn f (Finset.range (N / p ^ l) : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    have hb1 := Finset.mem_Icc.mp (hf m1 (Finset.mem_range.mp hm1)).2
    have hb2 := Finset.mem_Icc.mp (hf m2 (Finset.mem_range.mp hm2)).2
    rw [heq] at hb1
    by_contra hne
    rcases lt_trichotomy m1 m2 with hlt | rfl | hgt
    · have : (m1 + 1) * p ^ l ≤ m2 * p ^ l := Nat.mul_le_mul_right _ hlt
      omega
    · exact hne rfl
    · have : (m2 + 1) * p ^ l ≤ m1 * p ^ l := Nat.mul_le_mul_right _ hgt
      omega
  calc N / p ^ l = (Finset.range (N / p ^ l)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.Icc 1 N).filter (fun j ↦ p ^ l ∣ (3 * j - r))).card :=
      Finset.card_le_card_of_injOn f
        (fun m hm ↦ (hf m (Finset.mem_range.mp hm)).1) hinj

private theorem finsupp_sum_apply {α : Type*} (s : Finset α) (f : α → ℕ →₀ ℕ) (p : ℕ) :
    (∑ x ∈ s, f x) p = ∑ x ∈ s, f x p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ih => simp [Finset.sum_insert ha]

private theorem factorial_factorization_le_prodThreeSub {p r N : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : r ≤ 2) :
    (N.factorial).factorization p ≤ (prodThreeSub r N).factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
  have hprod : (prodThreeSub r N).factorization p =
      ∑ j ∈ Finset.Icc 1 N, (3 * j - r).factorization p := by
    dsimp only [prodThreeSub]
    have hfp := Nat.factorization_prod (g := fun j : ℕ ↦ 3 * j - r)
      (S := Finset.Icc 1 N) (fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1
        omega)
    exact (congrArg (fun f ↦ f p) hfp).trans (finsupp_sum_apply _ _ _)
  rw [hprod]
  let K := Nat.log p N
  have h1 : ∑ l ∈ Finset.Ico 1 (K + 1), N / p ^ l ≤
      ∑ l ∈ Finset.Ico 1 (K + 1), ((Finset.Icc 1 N).filter (fun j ↦ p ^ l ∣ (3 * j - r))).card :=
    Finset.sum_le_sum fun _l _hl ↦
      card_dvd_prodThreeSub_ge hp hp3 hr
  have h2 : ∑ l ∈ Finset.Ico 1 (K + 1),
      ((Finset.Icc 1 N).filter (fun j ↦ p ^ l ∣ (3 * j - r))).card =
      ∑ j ∈ Finset.Icc 1 N,
        ((Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - r))).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have h3 : ∀ j ∈ Finset.Icc 1 N,
      ((Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - r))).card ≤
        (3 * j - r).factorization p := by
    intro j hj
    have hj_pos : 0 < 3 * j - r := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have hsub : (Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - r)) ⊆
        Finset.Ico 1 ((3 * j - r).factorization p + 1) := by
      intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hl_ico, hdvd⟩
      rw [Finset.mem_Ico] at hl_ico ⊢
      refine ⟨hl_ico.1, Nat.lt_succ_of_le ?_⟩
      exact (hp.pow_dvd_iff_le_factorization hj_pos.ne').mp hdvd
    calc ((Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - r))).card
        ≤ (Finset.Ico 1 ((3 * j - r).factorization p + 1)).card := Finset.card_le_card hsub
      _ = (3 * j - r).factorization p := by simp
  exact Eq.trans_le h2 (Finset.sum_le_sum h3) |> h1.trans

/-- **$p$-adic divisibility lemma (Theorem 5.1)**: for $r \in \{1, 2\}$ and $N \in \mathbb{N}$,
$N! \mid 3^{\lfloor N/2 \rfloor} \prod_{j=1}^N (3j - r)$. -/
theorem factorial_dvd_three_pow_mul_prodThreeSub {r : ℕ} (hr : r ≤ 2) (N : ℕ) :
    N.factorial ∣ 3 ^ (N / 2) * prodThreeSub r N := by
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero N)
    (three_pow_div_two_mul_prodThreeSub_pos hr N).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (prodThreeSub_pos hr N).ne',
      Finsupp.add_apply]
    by_cases hp3 : p = 3
    · subst hp3
      rw [Nat.factorization_factorial (by decide : Nat.Prime 3) (Nat.lt_succ_self _),
        Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same]
      exact (sum_div_three_pow_le_div_two N _).trans (Nat.le_add_right _ _)
    · exact (factorial_factorization_le_prodThreeSub hp hp3 hr).trans (Nat.le_add_left _ _)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Strengthened divisibility for Row `#3`:
$(2m + 1)! \mid 3^m \prod_{j=1}^{2m} (3j - 2)$. -/
theorem two_mul_add_one_factorial_dvd_row3 (m : ℕ) :
    (2 * m + 1).factorial ∣ 3 ^ m * prodThreeSub 2 (2 * m) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (by
      have hpos := three_pow_div_two_mul_prodThreeSub_pos (by decide : 2 ≤ 2) (2 * m)
      have hdiv : (2 * m) / 2 = m := by omega
      rw [hdiv] at hpos
      exact hpos.ne')]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (pow_ne_zero _ (by decide))
      (prodThreeSub_pos (by decide : 2 ≤ 2) (2 * m)).ne', Finsupp.add_apply]
    by_cases hp3 : p = 3
    · subst hp3
      rw [Nat.factorization_factorial (by decide : Nat.Prime 3) (Nat.lt_succ_self _),
        Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      exact ((sum_div_three_pow_le_div_two (2 * m + 1) _).trans_eq hdiv).trans
        (Nat.le_add_right _ _)
    · by_cases hp2 : p = 2
      · subst hp2
        have hfac2 : ((2 * m + 1).factorial).factorization 2 =
            ((2 * m).factorial).factorization 2 := by
          rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
            Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add]
        rw [hfac2]
        exact (factorial_factorization_le_prodThreeSub (by decide) (by decide) (by decide)).trans
          (Nat.le_add_left _ _)
      · rw [Nat.factorization_factorial hp (Nat.lt_succ_self _)]
        have hprod : (prodThreeSub 2 (2 * m)).factorization p =
            ∑ j ∈ Finset.Icc 1 (2 * m), (3 * j - 2).factorization p := by
          dsimp only [prodThreeSub]
          have hfp := Nat.factorization_prod (g := fun j : ℕ ↦ 3 * j - 2)
            (S := Finset.Icc 1 (2 * m)) (fun j hj ↦ by
              have := (Finset.mem_Icc.mp hj).1; omega)
          exact (congrArg (fun f ↦ f p) hfp).trans (finsupp_sum_apply _ _ _)
        rw [hprod]
        let K := Nat.log p (2 * m + 1)
        have hcnt : ∀ l ∈ Finset.Ico 1 (K + 1),
            (2 * m + 1) / p ^ l ≤
              ((Finset.Icc 1 (2 * m)).filter (fun j ↦ p ^ l ∣ (3 * j - 2))).card := by
          intro l hl
          have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
          have hpl_pos : 0 < p ^ l := pow_pos hp.pos l
          have hpl_gt2 : 2 < p ^ l := by
            have hp3_ge : 3 ≤ p := by
              have := hp.two_le; omega
            calc 2 < 3 := by decide
              _ ≤ p ^ 1 := by simp [hp3_ge]
              _ ≤ p ^ l := Nat.pow_le_pow_right hp.pos hl1
          have : NeZero (p ^ l) := ⟨hpl_pos.ne'⟩
          have hcop : Nat.Coprime 3 (p ^ l) :=
            (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
              (fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
                (Nat.prime_three.dvd_of_dvd_pow h)).symm)
          let u3 : (ZMod (p ^ l))ˣ := ZMod.unitOfCoprime 3 hcop
          have hex0 : ∀ q : ℕ, ∃ j : ℕ,
              q < (2 * m + 1) / p ^ l →
                j ∈ (Finset.Icc 1 (2 * m)).filter (fun j ↦ p ^ l ∣ (3 * j - 2)) ∧
                  j ∈ Finset.Icc (q * p ^ l) ((q + 1) * p ^ l - 1) := by
            intro q
            by_cases hq_lt : q < (2 * m + 1) / p ^ l
            · have hbound : (q + 1) * p ^ l ≤ 2 * m + 1 := by
                calc (q + 1) * p ^ l ≤ ((2 * m + 1) / p ^ l) * p ^ l :=
                      Nat.mul_le_mul_right _ hq_lt
                  _ ≤ 2 * m + 1 := Nat.div_mul_le_self _ _
              let target : ZMod (p ^ l) :=
                u3⁻¹ * ((2 : ZMod (p ^ l)) - ((q * p ^ l : ℕ) : ZMod (p ^ l)) * 3)
              let t : ℕ := target.val
              have ht_lt : t < p ^ l := ZMod.val_lt target
              have hjt_ne0 : q * p ^ l + t ≠ 0 := by
                intro hz
                have hq0 : q = 0 := by
                  by_contra hq_ne
                  have : p ^ l ≤ q * p ^ l :=
                    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hq_ne)
                  omega
                have ht0 : t = 0 := by omega
                have htar0 : target = 0 := by
                  have htv : target.val = 0 := ht0
                  rw [← ZMod.natCast_zmod_val target, htv, Nat.cast_zero]
                have h2eq0 : (2 : ZMod (p ^ l)) = 0 := by
                  have h3 := congrArg (fun x : ZMod (p ^ l) ↦ (3 : ZMod (p ^ l)) * x) htar0
                  have hu3_cast : ((u3 : ZMod (p ^ l))) = (3 : ZMod (p ^ l)) :=
                    ZMod.coe_unitOfCoprime 3 hcop
                  dsimp only [target] at h3
                  rw [hq0, zero_mul, Nat.cast_zero, zero_mul, sub_zero, ← hu3_cast,
                    ← mul_assoc, Units.mul_inv, one_mul, mul_zero] at h3
                  exact h3
                have h2val := congrArg ZMod.val h2eq0
                have hv2 : (2 : ZMod (p ^ l)).val = 2 := by
                  change ((2 : ℕ) : ZMod (p ^ l)).val = 2
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hpl_gt2]
                rw [hv2, ZMod.val_zero] at h2val
                omega
              refine ⟨q * p ^ l + t, fun _ ↦
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by
                  have : (q + 1) * p ^ l = q * p ^ l + p ^ l := by ring
                  omega⟩, ?_⟩, Finset.mem_Icc.mpr ⟨by omega, by
                  have : (q + 1) * p ^ l = q * p ^ l + p ^ l := by ring
                  omega⟩⟩⟩
              rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 2 ≤ 3 * (q * p ^ l + t))]
              have ht_cast : (t : ZMod (p ^ l)) = target := ZMod.natCast_zmod_val target
              have hu3_cast : ((u3 : ZMod (p ^ l))) = (3 : ZMod (p ^ l)) :=
                ZMod.coe_unitOfCoprime 3 hcop
              push_cast
              rw [ht_cast]
              dsimp only [target]
              push_cast
              have hmul : (3 : ZMod (p ^ l)) * (u3⁻¹ * ((2 : ZMod (p ^ l)) -
                  ((q : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l) * 3)) =
                  (2 : ZMod (p ^ l)) - ((q : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l) * 3 := by
                rw [← hu3_cast, ← mul_assoc, Units.mul_inv, one_mul]
              calc (3 : ZMod (p ^ l)) * ((q : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l +
                    u3⁻¹ * ((2 : ZMod (p ^ l)) -
                      ((q : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l) * 3)) - 2
                  = ((q : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l) * 3 +
                      (3 : ZMod (p ^ l)) * (u3⁻¹ * ((2 : ZMod (p ^ l)) -
                        ((q : ZMod (p ^ l)) * (p : ZMod (p ^ l)) ^ l) * 3)) - 2 := by ring
                _ = 0 := by rw [hmul]; ring
            · exact ⟨0, fun h ↦ absurd h hq_lt⟩
          choose f hf using hex0
          have hinj : Set.InjOn f (Finset.range ((2 * m + 1) / p ^ l) : Set ℕ) := by
            intro q1 hq1 q2 hq2 heq
            have hb1 := Finset.mem_Icc.mp (hf q1 (Finset.mem_range.mp hq1)).2
            have hb2 := Finset.mem_Icc.mp (hf q2 (Finset.mem_range.mp hq2)).2
            rw [heq] at hb1
            by_contra hne
            rcases lt_trichotomy q1 q2 with hlt | rfl | hgt
            · have : (q1 + 1) * p ^ l ≤ q2 * p ^ l := Nat.mul_le_mul_right _ hlt
              have : 1 ≤ (q1 + 1) * p ^ l := Nat.mul_pos (by omega) hpl_pos
              omega
            · exact hne rfl
            · have : (q2 + 1) * p ^ l ≤ q1 * p ^ l := Nat.mul_le_mul_right _ hgt
              have : 1 ≤ (q2 + 1) * p ^ l := Nat.mul_pos (by omega) hpl_pos
              omega
          calc (2 * m + 1) / p ^ l = (Finset.range ((2 * m + 1) / p ^ l)).card :=
                (Finset.card_range _).symm
            _ ≤ ((Finset.Icc 1 (2 * m)).filter (fun j ↦ p ^ l ∣ (3 * j - 2))).card :=
              Finset.card_le_card_of_injOn f
                (fun q hq ↦ (hf q (Finset.mem_range.mp hq)).1) hinj
        have hsum1 : ∑ l ∈ Finset.Ico 1 (K + 1), (2 * m + 1) / p ^ l ≤
            ∑ l ∈ Finset.Ico 1 (K + 1),
              ((Finset.Icc 1 (2 * m)).filter (fun j ↦ p ^ l ∣ (3 * j - 2))).card :=
          Finset.sum_le_sum hcnt
        have hsum2 : ∑ l ∈ Finset.Ico 1 (K + 1),
            ((Finset.Icc 1 (2 * m)).filter (fun j ↦ p ^ l ∣ (3 * j - 2))).card =
            ∑ j ∈ Finset.Icc 1 (2 * m),
              ((Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - 2))).card := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
        have hsum3 : ∀ j ∈ Finset.Icc 1 (2 * m),
            ((Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - 2))).card ≤
              (3 * j - 2).factorization p := by
          intro j hj
          have hj_pos : 0 < 3 * j - 2 := by
            have := (Finset.mem_Icc.mp hj).1; omega
          have hsub : (Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - 2)) ⊆
              Finset.Ico 1 ((3 * j - 2).factorization p + 1) := by
            intro l hl
            rcases Finset.mem_filter.mp hl with ⟨hl_ico, hdvd⟩
            rw [Finset.mem_Ico] at hl_ico ⊢
            refine ⟨hl_ico.1, Nat.lt_succ_of_le ?_⟩
            exact (hp.pow_dvd_iff_le_factorization hj_pos.ne').mp hdvd
          calc ((Finset.Ico 1 (K + 1)).filter (fun l ↦ p ^ l ∣ (3 * j - 2))).card
              ≤ (Finset.Ico 1 ((3 * j - 2).factorization p + 1)).card := Finset.card_le_card hsub
            _ = (3 * j - 2).factorization p := by simp
        exact (Eq.trans_le hsum2 (Finset.sum_le_sum hsum3) |> hsum1.trans).trans
          (Nat.le_add_left _ _)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end PadicDivisibility

end Papers.arxiv_2604_09723
