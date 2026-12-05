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

public import Papers.arxiv_2604_09723.ShiftOre

/-!
# Summation Decomposition of Printed Order-3 Recurrences

This module formalizes Section 3 of Alex Shvets, *Order-3
$\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix Fields*
(`arXiv:2604.09723`):

1. **Ore-algebraic summation-lift criterion**:
   `ore_factor_criterion_iff`, `ore_factor_criterion_unique`, and
   `summation_lift_annihilates`.
2. **Factorization of the three printed order-3 recurrences**:
   - First printed $\pi$-recurrence: `firstPiOrder3Op`, `firstPiKernelOp`,
     `first_pi_recurrence_factorization`, and the factorial/power
     inflation equivalence `first_pi_kernel_inflation`.
   - Second printed $\pi$-recurrence: `secondPiOrder3Op`, `secondPiKernelOp`, and
     `second_pi_recurrence_factorization`.
   - Printed order-3 Catalan recurrence: `catalanOrder3Op`, `catalanKernelOp`,
     `catalan_recurrence_factorization`, and
     `catalan_kernel_recurrence_iff`.

## Main declarations

- `order3OreOp`, `order2OreOp`, `ore_factor_criterion_iff`, `ore_factor_criterion_unique`,
  `summation_lift_annihilates`.
- `firstPiOrder3Op`, `firstPiKernelOp`, `first_pi_recurrence_factorization`,
  `first_pi_kernel_inflation`.
- `secondPiOrder3Op`, `secondPiKernelOp`, `second_pi_recurrence_factorization`.
- `catalanOrder3Op`, `catalanKernelOp`, `catalan_recurrence_factorization`,
  `catalan_kernel_recurrence_iff`.

## Source correspondence

- `\label{lem:factor-criterion}` and `\label{eq:BfromA}`: `order3OreOp`, `order2OreOp`,
  `ore_factor_criterion_iff`, `ore_factor_criterion_unique`.
- `\label{rem:summation-lift}`: `summation_lift_annihilates`.
- `\label{thm:three-printed-factor}`, `\label{eq:catalankernelrec}`:
  `first_pi_recurrence_factorization`, `first_pi_kernel_inflation`,
  `second_pi_recurrence_factorization`, `catalan_recurrence_factorization`,
  `catalan_kernel_recurrence_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial

/-! ### 1. Summation-lift factorization criterion in `ℚ[n]⟨S⟩` -/

/-- General order-$3$ recurrence operator $A_0(n) + A_1(n) S + A_2(n) S^2 + A_3(n) S^3$ in
$\mathbb{Q}[n]\langle S\rangle$. -/
def order3OreOp (A₀ A₁ A₂ A₃ : ℚ[X]) : RatShiftOre :=
  ratShiftC A₀ + ratShiftC A₁ * ratShiftS + ratShiftC A₂ * ratShiftS ^ 2 +
    ratShiftC A₃ * ratShiftS ^ 3

/-- Definitional expansion of `order3OreOp`. -/
theorem order3OreOp_def (A₀ A₁ A₂ A₃ : ℚ[X]) :
    order3OreOp A₀ A₁ A₂ A₃ = ratShiftC A₀ + ratShiftC A₁ * ratShiftS +
      ratShiftC A₂ * ratShiftS ^ 2 + ratShiftC A₃ * ratShiftS ^ 3 := rfl

/-- General order-$2$ recurrence operator $B_0(n) + B_1(n) S + B_2(n) S^2$ in
$\mathbb{Q}[n]\langle S\rangle$. -/
def order2OreOp (B₀ B₁ B₂ : ℚ[X]) : RatShiftOre :=
  ratShiftC B₀ + ratShiftC B₁ * ratShiftS + ratShiftC B₂ * ratShiftS ^ 2

/-- Definitional expansion of `order2OreOp`. -/
theorem order2OreOp_def (B₀ B₁ B₂ : ℚ[X]) :
    order2OreOp B₀ B₁ B₂ = ratShiftC B₀ + ratShiftC B₁ * ratShiftS +
      ratShiftC B₂ * ratShiftS ^ 2 := rfl

@[simp, grind =] theorem coeff_order3OreOp (A₀ A₁ A₂ A₃ : ℚ[X]) (k : ℕ) :
    TauCeti.OreExtension.coeff (order3OreOp A₀ A₁ A₂ A₃) k =
      if k = 0 then A₀ else if k = 1 then A₁ else if k = 2 then A₂ else if k = 3 then A₃
      else 0 := by
  simp only [order3OreOp_def, TauCeti.OreExtension.coeff_add, coeff_ratShiftC,
    coeff_ratShiftC_mul_S, coeff_ratShiftC_mul_S_pow]
  rcases k with _ | _ | _ | _ | k <;> simp

/-- Normal-form expansion of $c \cdot \sigma(L_2 (S - 1))$ in $\mathbb{Q}[n]\langle S\rangle$. -/
theorem smul_ratShiftAut_order2_mul_S_sub_one (c : ℚ) (B₀ B₁ B₂ : ℚ[X]) :
    c • ratShiftAut (order2OreOp B₀ B₁ B₂ * (ratShiftS - 1)) =
      order3OreOp
        (-c • Polynomial.shiftEquiv ℚ B₀)
        (c • (Polynomial.shiftEquiv ℚ B₀ - Polynomial.shiftEquiv ℚ B₁))
        (c • (Polynomial.shiftEquiv ℚ B₁ - Polynomial.shiftEquiv ℚ B₂))
        (c • Polynomial.shiftEquiv ℚ B₂) := by
  have hmul : order2OreOp B₀ B₁ B₂ * (ratShiftS - 1) =
      ratShiftC (-B₀) + ratShiftC (B₀ - B₁) * ratShiftS +
        ratShiftC (B₁ - B₂) * ratShiftS ^ 2 + ratShiftC B₂ * ratShiftS ^ 3 := by
    simp only [order2OreOp_def, ratShiftC_neg, ratShiftC_sub, sub_mul, mul_sub, add_mul,
      mul_one, pow_two, pow_three, mul_assoc]
    abel
  rw [hmul, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow,
    ratShiftAut_C, ratShiftAut_C, ratShiftAut_C, ratShiftAut_C, ratShiftAut_S,
    smul_add, smul_add, smul_add, ← ratShiftC_smul, ← smul_mul_assoc, ← ratShiftC_smul,
    ← smul_mul_assoc, ← ratShiftC_smul, ← smul_mul_assoc, ← ratShiftC_smul, order3OreOp_def]
  congr 1; simp [map_neg, map_sub, smul_sub, neg_smul]

/-- **Summation-lift criterion**: an order-$3$ operator
$L_3 = A_0(n) + A_1(n) S + A_2(n) S^2 + A_3(n) S^3$ factors as
$L_3 = c \, \sigma(L_2 (S - 1))$ for some nonzero $c \in \mathbb{Q}$ and order-$2$ operator $L_2$
if and only if $A_0(n) + A_1(n) + A_2(n) + A_3(n) = 0$. -/
theorem ore_factor_criterion_iff (A₀ A₁ A₂ A₃ : ℚ[X]) :
    (∃ (c : ℚ) (B₀ B₁ B₂ : ℚ[X]), c ≠ 0 ∧
      order3OreOp A₀ A₁ A₂ A₃ = c • ratShiftAut (order2OreOp B₀ B₁ B₂ * (ratShiftS - 1))) ↔
      A₀ + A₁ + A₂ + A₃ = 0 := by
  constructor
  · rintro ⟨c, B₀, B₁, B₂, _, hfac⟩
    rw [smul_ratShiftAut_order2_mul_S_sub_one] at hfac
    have h0 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 0) hfac
    have h1 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 1) hfac
    have h2 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 2) hfac
    have h3 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 3) hfac
    simp only [coeff_order3OreOp, ↓reduceIte, one_ne_zero, Nat.reduceEqDiff] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    module
  · intro hsum
    refine ⟨1, -(Polynomial.shiftEquiv ℚ).symm A₀,
      (Polynomial.shiftEquiv ℚ).symm (A₂ + A₃),
      (Polynomial.shiftEquiv ℚ).symm A₃, one_ne_zero, ?_⟩
    rw [smul_ratShiftAut_order2_mul_S_sub_one]
    have hA₁ : A₁ = -A₀ - A₂ - A₃ := by linear_combination hsum
    congr 1
    · simp
    · simp [map_neg, map_add, hA₁]; abel
    · simp [map_add]
    · simp

/-- **Uniqueness of the summation kernel**: whenever
$L_3 = c \, \sigma(L_2 (S - 1))$ with $c \ne 0$, the coefficients $B_0, B_1, B_2$ of $L_2$ are
uniquely determined by $B_0(n) = -A_0(n-1)/c$, $B_1(n) = (A_2(n-1) + A_3(n-1))/c$, and
$B_2(n) = A_3(n-1)/c$. -/
theorem ore_factor_criterion_unique {c : ℚ} (hc : c ≠ 0) (A₀ A₁ A₂ A₃ B₀ B₁ B₂ : ℚ[X])
    (hfac : order3OreOp A₀ A₁ A₂ A₃ =
      c • ratShiftAut (order2OreOp B₀ B₁ B₂ * (ratShiftS - 1))) :
    B₀ = -c⁻¹ • (Polynomial.shiftEquiv ℚ).symm A₀ ∧
      B₁ = c⁻¹ • (Polynomial.shiftEquiv ℚ).symm (A₂ + A₃) ∧
      B₂ = c⁻¹ • (Polynomial.shiftEquiv ℚ).symm A₃ := by
  rw [smul_ratShiftAut_order2_mul_S_sub_one] at hfac
  have h0 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 0) hfac
  have h2 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 2) hfac
  have h3 := congrArg (fun L ↦ TauCeti.OreExtension.coeff L 3) hfac
  simp only [coeff_order3OreOp, ↓reduceIte, Nat.reduceEqDiff] at h0 h2 h3
  have hB₂ : Polynomial.shiftEquiv ℚ B₂ = c⁻¹ • A₃ := by
    rw [h3, inv_smul_smul₀ hc]
  have hB₁ : Polynomial.shiftEquiv ℚ B₁ = c⁻¹ • (A₂ + A₃) := by
    have h23 : A₂ + A₃ = c • Polynomial.shiftEquiv ℚ B₁ := by
      rw [h2, h3]; simp [smul_sub]
    rw [h23, inv_smul_smul₀ hc]
  have hB₀ : Polynomial.shiftEquiv ℚ B₀ = -c⁻¹ • A₀ := by
    have h0' : -A₀ = c • Polynomial.shiftEquiv ℚ B₀ := by
      rw [h0, neg_smul, neg_neg]
    have hinv : c⁻¹ • (-A₀) = Polynomial.shiftEquiv ℚ B₀ := by
      rw [h0', inv_smul_smul₀ hc]
    rw [neg_smul, ← smul_neg, hinv]
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (Polynomial.shiftEquiv ℚ).symm hB₀
    simpa [Polynomial.smul_eq_C_mul] using this
  · have := congrArg (Polynomial.shiftEquiv ℚ).symm hB₁
    simpa [Polynomial.smul_eq_C_mul] using this
  · have := congrArg (Polynomial.shiftEquiv ℚ).symm hB₂
    simpa [Polynomial.smul_eq_C_mul] using this

/-- **Summation lift**: if $L_3 = c \, \sigma(L_2 (S - 1))$ and
$L_2(c) = 0$, then the partial-sum sequence $s_n = \sum_{k = 0}^n c_k$ is annihilated by $L_3$. -/
theorem summation_lift_annihilates {K : Type*} [CommRing K] [Algebra ℚ K]
    (c : ℚ) (L₂ L₃ : RatShiftOre) (hfac : L₃ = c • ratShiftAut (L₂ * (ratShiftS - 1)))
    (seq : ℕ → K) (hker : ratShiftAction L₂ seq = 0) :
    ratShiftAction L₃ (fun n ↦ ∑ k ∈ range (n + 1), seq k) = 0 := by
  have haut : ratShiftAut (ratShiftS - 1) = ratShiftS - 1 := by
    rw [map_sub, map_one, ratShiftAut_S]
  rw [hfac, ratShiftAction_def, map_smul, map_mul, map_mul, LinearMap.smul_apply, haut]
  change c • ratShiftAction (ratShiftAut L₂)
    (ratShiftAction (ratShiftS - 1) (fun n ↦ ∑ k ∈ range (n + 1), seq k)) = 0
  rw [ratShiftAction_S_sub_one_partialSum, ← ratShiftAction_mul, ratShiftAut_mul_S,
    ratShiftAction_mul, hker, ratShiftAction_seq_zero, smul_zero]

/-! ### 2. Factorization of the three printed order-3 recurrences -/

section FirstPi
/-- Polynomial coefficient $A_0(n) = -4 - 8n - 6n^2 - 2n^3 - \tfrac{1}{4} n^4$ of the first
printed order-$3$ $\pi$-recurrence. -/
def firstPiA0 : ℚ[X] :=
  C (-4) + C (-8) * X + C (-6) * X ^ 2 + C (-2) * X ^ 3 + C (-(1 / 4 : ℚ)) * X ^ 4
/-- Polynomial coefficient $A_1(n) = \tfrac{81}{4} + \tfrac{173}{4} n + \tfrac{65}{2} n^2 +
\tfrac{21}{2} n^3 + \tfrac{5}{4} n^4$ of the first printed order-$3$ $\pi$-recurrence. -/
def firstPiA1 : ℚ[X] :=
  C (81 / 4 : ℚ) + C (173 / 4 : ℚ) * X + C (65 / 2 : ℚ) * X ^ 2 +
    C (21 / 2 : ℚ) * X ^ 3 + C (5 / 4 : ℚ) * X ^ 4
/-- Polynomial coefficient $A_2(n) = -\tfrac{137}{4} - \tfrac{297}{4} n - \tfrac{111}{2} n^2 -
\tfrac{35}{2} n^3 - 2 n^4$ of the first printed order-$3$ $\pi$-recurrence. -/
def firstPiA2 : ℚ[X] :=
  C (-(137 / 4 : ℚ)) + C (-(297 / 4 : ℚ)) * X + C (-(111 / 2 : ℚ)) * X ^ 2 +
    C (-(35 / 2 : ℚ)) * X ^ 3 + C (-2 : ℚ) * X ^ 4
/-- Polynomial coefficient $A_3(n) = 18 + 39n + 29n^2 + 9n^3 + n^4$ of the first printed
order-$3$ $\pi$-recurrence. -/
def firstPiA3 : ℚ[X] :=
  C 18 + C 39 * X + C 29 * X ^ 2 + C 9 * X ^ 3 + X ^ 4

/-- First printed order-$3$ $\pi$-recurrence operator $L_3^{(\pi, 1)}$ in
$\mathbb{Q}[n]\langle S\rangle$. -/
def firstPiOrder3Op : RatShiftOre :=
  order3OreOp firstPiA0 firstPiA1 firstPiA2 firstPiA3

/-- Order-$2$ kernel operator $L_2^{(1)}$ of the first printed
$\pi$-recurrence. -/
def firstPiKernelOp : RatShiftOre :=
  order2OreOp ((X + 1) ^ 4) (-X * (2 * X + 3) * (2 * X ^ 2 + 6 * X + 5))
    (4 * X * (X + 1) * (X + 2) ^ 2)

/-- **Theorem 3.3(i), factorization**:
$L_3^{(\pi, 1)} = \tfrac{1}{4} \, \sigma(L_2^{(1)} (S - 1))$. -/
theorem first_pi_recurrence_factorization :
    firstPiOrder3Op = (1 / 4 : ℚ) • ratShiftAut (firstPiKernelOp * (ratShiftS - 1)) := by
  rw [firstPiOrder3Op, firstPiKernelOp, smul_ratShiftAut_order2_mul_S_sub_one]
  congr 1
  · apply Polynomial.funext; intro x
    simp [firstPiA0, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [firstPiA1, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [firstPiA2, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [firstPiA3, Polynomial.smul_eq_C_mul]; ring

/-- **Theorem 3.3(i), factorial/power inflation**:
for any sequence $(c_n)$ over a $\mathbb{Q}$-algebra field $K$ and the inflated sequence
$u_n = 4^n (n - 1)! (n!)^2 c_n$ ($n \ge 1$), the kernel recurrence $L_2^{(1)}(c)_{n - 1} = 0$ at
$n \ge 2$ is equivalent to $u_{n + 1} = (2n + 1)(2n^2 + 2n + 1) u_n - 4 n^6 u_{n - 1}$. -/
theorem first_pi_kernel_inflation {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (c : ℕ → K) (n : ℕ) (hn : 2 ≤ n) :
    let u : ℕ → K := fun m ↦
      (4 : K) ^ m * ((m - 1).factorial : K) * ((m.factorial : K) ^ 2) * c m
    ratShiftAction firstPiKernelOp c (n - 1) = 0 ↔
      u (n + 1) = ((2 * n + 1 : K) * (2 * (n : K) ^ 2 + 2 * n + 1)) * u n -
        4 * (n : K) ^ 6 * u (n - 1) := by
  intro u
  have h1 : 1 ≤ n := by omega
  have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel h1
  have hsub2 : n - 1 + 2 = n + 1 := by omega
  have hfac_n : (n.factorial : K) = (n : K) * ((n - 1).factorial : K) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul, ← this]
  have hfac_nm1 : ((n - 1).factorial : K) = ((n - 1 : ℕ) : K) * ((n - 2).factorial : K) := by
    have : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ, Nat.cast_mul, ← this]
  have hfac_np1 : ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfac_nm1_ne : (((n - 1).factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_n_ne : ((n.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4_ne : (4 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hscale_ne : (4 : K) ^ n * ((n - 1).factorial : K) * ((n.factorial : K) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4_ne hfac_nm1_ne) (pow_ne_zero 2 hfac_n_ne)
  have hcast_nm1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have hnm1_ne : (n : K) - 1 ≠ 0 := by
    rw [← hcast_nm1]; exact Nat.cast_ne_zero.mpr (by omega)
  have hu_prev : u (n - 1) =
      (4 : K) ^ (n - 1) * ((n - 2).factorial : K) * (((n - 1).factorial : K) ^ 2) * c (n - 1) := by
    simp only [u, show n - 1 - 1 = n - 2 by omega]
  have hu_curr : u n =
      (4 : K) ^ n * ((n - 1).factorial : K) * ((n.factorial : K) ^ 2) * c n := rfl
  have hu_next : u (n + 1) =
      (4 : K) ^ (n + 1) * (n.factorial : K) * (((n + 1).factorial : K) ^ 2) * c (n + 1) := by
    simp only [u, Nat.add_sub_cancel]
  have h4pow : (4 : K) ^ n = 4 * (4 : K) ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h_identity :
      ((4 : K) ^ n * ((n - 1).factorial : K) * ((n.factorial : K) ^ 2)) *
          ratShiftAction firstPiKernelOp c (n - 1) =
        ((n : K) - 1) * (u (n + 1) - (((2 * n + 1 : K) * (2 * (n : K) ^ 2 + 2 * n + 1)) * u n -
          4 * (n : K) ^ 6 * u (n - 1))) := by
    simp only [firstPiKernelOp, order2OreOp_def, ratShiftAction_add, Pi.add_apply,
      ratShiftAction_mul, ratShiftAction_C, ratShiftAction_S, ratShiftAction_S_pow, hsub1, hsub2,
      map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, Polynomial.aeval_X]
    rw [hu_prev, hu_curr, hu_next, hfac_np1, hfac_n, hfac_nm1, pow_succ' (4 : K) n]
    simp only [h4pow, hcast_nm1]
    set c0 := c (n - 1); set c1 := c n; set c2 := c (n + 1)
    ring
  constructor
  · intro h
    have h0 : ((n : K) - 1) * (u (n + 1) -
        (((2 * n + 1 : K) * (2 * (n : K) ^ 2 + 2 * n + 1)) * u n -
          4 * (n : K) ^ 6 * u (n - 1))) = 0 := by
      rw [← h_identity, h, mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hnm1_ne)
  · intro h
    have h0 : ((4 : K) ^ n * ((n - 1).factorial : K) * ((n.factorial : K) ^ 2)) *
        ratShiftAction firstPiKernelOp c (n - 1) = 0 := by
      rw [h_identity, h, sub_self, mul_zero]
    exact (mul_eq_zero.mp h0).resolve_left hscale_ne

end FirstPi

section SecondPi
/-- Polynomial coefficient $A_0(n)$ of the second printed order-$3$ $\pi$-recurrence. -/
def secondPiA0 : ℚ[X] :=
  C (-(35 / 9 : ℚ)) + C (-(26 / 3 : ℚ)) * X + C (-(23 / 3 : ℚ)) * X ^ 2 +
    C (-(121 / 36 : ℚ)) * X ^ 3 + C (-(35 / 48 : ℚ)) * X ^ 4 + C (-(1 / 16 : ℚ)) * X ^ 5
/-- Polynomial coefficient $A_1(n)$ of the second printed order-$3$ $\pi$-recurrence. -/
def secondPiA1 : ℚ[X] :=
  C (-(365 / 9 : ℚ)) + C (-(181 / 2 : ℚ)) * X + C (-(1879 / 24 : ℚ)) * X ^ 2 +
    C (-(1589 / 48 : ℚ)) * X ^ 3 + C (-(55 / 8 : ℚ)) * X ^ 4 + C (-(9 / 16 : ℚ)) * X ^ 5
/-- Polynomial coefficient $A_2(n)$ of the second printed order-$3$ $\pi$-recurrence. -/
def secondPiA2 : ℚ[X] :=
  C (-(356 / 9 : ℚ)) + C (-(503 / 6 : ℚ)) * X + C (-(1633 / 24 : ℚ)) * X ^ 2 +
    C (-(1279 / 48 : ℚ)) * X ^ 3 + C (-(81 / 16 : ℚ)) * X ^ 4 + C (-(3 / 8 : ℚ)) * X ^ 5
/-- Polynomial coefficient $A_3(n)$ of the second printed order-$3$ $\pi$-recurrence. -/
def secondPiA3 : ℚ[X] :=
  C 84 + C 183 * X + C 154 * X ^ 2 + C (568 / 9 : ℚ) * X ^ 3 + C (38 / 3 : ℚ) * X ^ 4 + X ^ 5

/-- Second printed order-$3$ $\pi$-recurrence operator $L_3^{(\pi, 2)}$ in
$\mathbb{Q}[n]\langle S\rangle$. -/
def secondPiOrder3Op : RatShiftOre :=
  order3OreOp secondPiA0 secondPiA1 secondPiA2 secondPiA3

/-- Order-$2$ kernel operator $L_2^{(2)}$ of the second printed
$\pi$-recurrence. -/
def secondPiKernelOp : RatShiftOre :=
  order2OreOp ((X + 1) ^ 3 * (3 * X + 4) * (3 * X + 7))
    ((2 * X + 3) * (3 * X + 1) * (3 * X + 7) * (5 * X ^ 2 + 15 * X + 12))
    (16 * (X + 2) ^ 3 * (3 * X + 1) * (3 * X + 4))

/-- **Theorem 3.3(ii)**:
$L_3^{(\pi, 2)} = \tfrac{1}{144} \, \sigma(L_2^{(2)} (S - 1))$. -/
theorem second_pi_recurrence_factorization :
    secondPiOrder3Op = (1 / 144 : ℚ) • ratShiftAut (secondPiKernelOp * (ratShiftS - 1)) := by
  rw [secondPiOrder3Op, secondPiKernelOp, smul_ratShiftAut_order2_mul_S_sub_one]
  congr 1
  · apply Polynomial.funext; intro x
    simp [secondPiA0, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [secondPiA1, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [secondPiA2, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [secondPiA3, Polynomial.smul_eq_C_mul]; ring

end SecondPi

section Catalan
/-- Polynomial coefficient $A_0(n) = -\tfrac{3}{2} - \tfrac{5}{4} n - \tfrac{1}{4} n^2$ of the
printed order-$3$ Catalan recurrence. -/
def catalanA0 : ℚ[X] :=
  C (-(3 / 2 : ℚ)) + C (-(5 / 4 : ℚ)) * X + C (-(1 / 4 : ℚ)) * X ^ 2
/-- Polynomial coefficient $A_1(n) = \tfrac{21}{2} + \tfrac{29}{4} n + \tfrac{5}{4} n^2$ of the
printed order-$3$ Catalan recurrence. -/
def catalanA1 : ℚ[X] :=
  C (21 / 2 : ℚ) + C (29 / 4 : ℚ) * X + C (5 / 4 : ℚ) * X ^ 2
/-- Polynomial coefficient $A_2(n) = -\tfrac{85}{4} - 13 n - 2 n^2$ of the printed order-$3$
Catalan recurrence. -/
def catalanA2 : ℚ[X] :=
  C (-(85 / 4 : ℚ)) + C (-13 : ℚ) * X + C (-2 : ℚ) * X ^ 2
/-- Polynomial coefficient $A_3(n) = \tfrac{49}{4} + 7 n + n^2$ of the printed order-$3$ Catalan
recurrence. -/
def catalanA3 : ℚ[X] :=
  C (49 / 4 : ℚ) + C 7 * X + X ^ 2

/-- Printed order-$3$ Catalan recurrence operator $L_3^{(G)}$ in
$\mathbb{Q}[n]\langle S\rangle$. -/
def catalanOrder3Op : RatShiftOre :=
  order3OreOp catalanA0 catalanA1 catalanA2 catalanA3

/-- Order-$2$ Catalan kernel operator $L_2^{(G)}$. -/
def catalanKernelOp : RatShiftOre :=
  order2OreOp ((X + 1) * (X + 2)) (-4 * (X + 2) ^ 2) ((2 * X + 5) ^ 2)

/-- **Theorem 3.3(iii), factorization**:
$L_3^{(G)} = \tfrac{1}{4} \, \sigma(L_2^{(G)} (S - 1))$. -/
theorem catalan_recurrence_factorization :
    catalanOrder3Op = (1 / 4 : ℚ) • ratShiftAut (catalanKernelOp * (ratShiftS - 1)) := by
  rw [catalanOrder3Op, catalanKernelOp, smul_ratShiftAut_order2_mul_S_sub_one]
  congr 1
  · apply Polynomial.funext; intro x
    simp [catalanA0, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [catalanA1, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [catalanA2, Polynomial.smul_eq_C_mul]; ring
  · apply Polynomial.funext; intro x
    simp [catalanA3, Polynomial.smul_eq_C_mul]; ring

/-- **Theorem 3.3(iii), recurrence form**:
$L_2^{(G)}(g)_n = 0$ if and only if
$(2n + 5)^2 g_{n + 2} - 4(n + 2)^2 g_{n + 1} + (n + 1)(n + 2) g_n = 0$. -/
theorem catalan_kernel_recurrence_iff {K : Type*} [CommRing K] [Algebra ℚ K]
    (g : ℕ → K) (n : ℕ) :
    ratShiftAction catalanKernelOp g n = 0 ↔
      (2 * (n : K) + 5) ^ 2 * g (n + 2) - 4 * ((n : K) + 2) ^ 2 * g (n + 1) +
        ((n : K) + 1) * ((n : K) + 2) * g n = 0 := by
  simp only [catalanKernelOp, order2OreOp_def, ratShiftAction_add, Pi.add_apply,
    ratShiftAction_mul, ratShiftAction_C, ratShiftAction_S, ratShiftAction_S_pow,
    map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, Polynomial.aeval_X]
  constructor <;> intro h <;> linear_combination h

end Catalan

end
end Papers.arxiv_2604_09723
