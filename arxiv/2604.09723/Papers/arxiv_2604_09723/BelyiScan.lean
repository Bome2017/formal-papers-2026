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

public import Papers.arxiv_2604_09723.BelyiScanTable

/-!
# Integrality of All $11$ Belyi Pullback Sequences

This module formalizes Section 5.2 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`), proving that the generating function
$A_r(x) = {}_2F_1(a, b; c; \phi_r(\lambda_r x))^2$ has integer power-series coefficients for all
$11$ rows of Table 3:

- **Rows `#3, #4, #5, #13, #14`**: $p$-adic divisibility bounds from
  `BelyiScanTable` (`factorial_dvd_three_pow_mul_prodThreeSub` and
  `two_mul_add_one_factorial_dvd_row3`).
- **Rows `#2, #10, #12`**: closed-form binomial and Fuss–Catalan coefficient formulas.
- **Rows `#9, #11`**: quadratic Schwarz identities `schwarz_row9_sq` and `schwarz_row11_sq` proved
  via the Chaundy–Vidūnas recurrence `gauss_square_coeff_recurrence`.
- **Row `#15`**: Clausen reduction `belyiScanSeries_row15_eq_3F2` to
  ${}_3F_2(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}; 1, 1; 64x(1 - 4x)(1 - 8x)^2)$.

## Main declarations

- `IsIntPowerSeries`, `binomialNegSeries`, `schwarz_row9_sq`, `catalanNum`, `schwarz_row11_sq`,
  `belyiScanSeries_row15_eq_3F2`, `belyiScan_integrality`.

## Source correspondence

- `\label{thm:belyi-integrality}`: `belyiScan_integrality`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

open scoped PowerSeries

section BelyiScanIntegrality

private theorem invOneSubNatX_eq (ν : ℕ) :
    invOneSubNatX ν = PowerSeries.mk fun m ↦ (ν : ℚ) ^ m := rfl
private theorem prodThreeSub_eq (r N : ℕ) :
    prodThreeSub r N = ∏ j ∈ Finset.Icc 1 N, (3 * j - r) := rfl
private theorem chaundyVidunasPoly_eq {R : Type*} [CommRing R] (a b c : R) :
    chaundyVidunasPoly a b c =
      Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C (6 * (a + b + c - 1)) * Polynomial.X ^ 2 +
        Polynomial.C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) *
          Polynomial.X +
        Polynomial.C (4 * a * b * (2 * c - 1)) := rfl
private theorem belyiScanParams_eq (r : BelyiScanRowId) :
    belyiScanParams r = match r with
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
      | .row15 => (1 / 2, 1 / 2, 1) := by cases r <;> rfl
private theorem belyiScanPullback_eq (r : BelyiScanRowId) :
    belyiScanPullback r = match r with
      | .row2 => 16 * PowerSeries.X * invOneSubNatX 4 ^ 2
      | .row3 | .row4 | .row5 | .row10 | .row12 | .row13 | .row14 =>
          27 * PowerSeries.X * invOneSubNatX 4 ^ 3
      | .row9 => 4 * PowerSeries.X * invOneSubNatX 1 ^ 2
      | .row11 => 108 * PowerSeries.X * invOneSubNatX 16 ^ 3
      | .row15 => 16 * PowerSeries.X - 64 * PowerSeries.X ^ 2 := by cases r <;> rfl
private theorem belyiScanSeries_eq (r : BelyiScanRowId) :
    belyiScanSeries r =
      let (a, b, c) := belyiScanParams r
      (PowerSeries.subst (belyiScanPullback r) (formalHypergeometric2F1 a b c)) ^ 2 := rfl
private theorem computableHypergeomCoeff_zero_eq (a b c : ℚ) :
    computableHypergeomCoeff a b c 0 = 1 := rfl
private theorem truncMul_eq (N : ℕ) (p q : List ℚ) :
    truncMul N p q = (List.range (N + 1)).map fun i ↦
      ((List.range (i + 1)).map fun k ↦ (p.getD k 0) * (q.getD (i - k) 0)).sum := rfl
private theorem truncSubst_eq (N : ℕ) (F u : List ℚ) :
    truncSubst N F u = ((List.range (N + 1)).foldl
      (fun (acc : List ℚ × List ℚ) (m : ℕ) ↦
        let c := F.getD m 0
        let nextAcc := (List.range (N + 1)).map fun i ↦ acc.1.getD i 0 + c * acc.2.getD i 0
        let nextPow := truncMul N acc.2 u
        (nextAcc, nextPow))
      (List.replicate (N + 1) 0, 1 :: List.replicate N 0)).1 := rfl
private theorem belyiScanPullbackList_eq (N : ℕ) (r : BelyiScanRowId) :
    belyiScanPullbackList N r = match r with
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
        (List.range (N + 1)).map fun m ↦ if m = 1 then 16 else if m = 2 then -64 else 0 := by
  cases r <;> rfl
private theorem belyiScanCoeffList_eq (N : ℕ) (r : BelyiScanRowId) :
    belyiScanCoeffList N r =
      let (a, b, c) := belyiScanParams r
      let fList := (List.range (N + 1)).map fun m ↦ computableHypergeomCoeff a b c m
      let fuList := truncSubst N fList (belyiScanPullbackList N r)
      truncMul N fuList fuList := rfl
private theorem belyiScanCoeff_eq (r : BelyiScanRowId) (n : ℕ) :
    belyiScanCoeff r n = (belyiScanCoeffList n r).getD n 0 := rfl

/-- Predicate asserting that $F \in \mathbb{Q}\llbracket X\rrbracket$ lies in the image of
$\mathbb{Z}\llbracket X\rrbracket$. -/
def IsIntPowerSeries (F : PowerSeries ℚ) : Prop :=
  ∃ A : PowerSeries ℤ, F = PowerSeries.map (Int.castRingHom ℚ) A

private theorem coeff_pow_eq_zero_of_coeff_zero' {R : Type*} [CommRing R]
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
      rw [coeff_pow_eq_zero_of_coeff_zero' hu0 hb, mul_zero]

private theorem isIntPowerSeries_iff_coeff (F : PowerSeries ℚ) :
    IsIntPowerSeries F ↔ ∀ n : ℕ, ∃ m : ℤ, PowerSeries.coeff n F = (m : ℚ) := by
  constructor
  · rintro ⟨A, rfl⟩ n
    exact ⟨PowerSeries.coeff n A, by simp⟩
  · intro h
    choose c hc using h
    refine ⟨PowerSeries.mk c, ?_⟩
    ext n
    simp [hc n]

private theorem IsIntPowerSeries.one : IsIntPowerSeries 1 :=
  ⟨1, by simp⟩

private theorem IsIntPowerSeries.X : IsIntPowerSeries PowerSeries.X :=
  ⟨PowerSeries.X, by simp⟩

private theorem IsIntPowerSeries.C_int (c : ℤ) : IsIntPowerSeries (PowerSeries.C (c : ℚ)) :=
  ⟨PowerSeries.C c, by ext n; cases n <;> simp⟩

private theorem IsIntPowerSeries.sub {F G : PowerSeries ℚ}
    (hF : IsIntPowerSeries F) (hG : IsIntPowerSeries G) : IsIntPowerSeries (F - G) := by
  rcases hF with ⟨A, rfl⟩
  rcases hG with ⟨B, rfl⟩
  exact ⟨A - B, by simp⟩

private theorem IsIntPowerSeries.mul {F G : PowerSeries ℚ}
    (hF : IsIntPowerSeries F) (hG : IsIntPowerSeries G) : IsIntPowerSeries (F * G) := by
  rcases hF with ⟨A, rfl⟩
  rcases hG with ⟨B, rfl⟩
  exact ⟨A * B, by simp⟩

private theorem IsIntPowerSeries.pow {F : PowerSeries ℚ}
    (hF : IsIntPowerSeries F) (k : ℕ) : IsIntPowerSeries (F ^ k) := by
  rcases hF with ⟨A, rfl⟩
  exact ⟨A ^ k, by simp⟩

private theorem IsIntPowerSeries.invOneSubNatX (ν : ℕ) :
    IsIntPowerSeries (Papers.arxiv_2604_09723.invOneSubNatX ν) := by
  refine ⟨PowerSeries.mk fun m ↦ (ν : ℤ) ^ m, ?_⟩
  ext n
  simp [invOneSubNatX_eq]

/-- Master substitution lemma for Theorem 5.1: if $u(0) = 0$ with
$u \in \mathbb{Z}\llbracket X\rrbracket$, $\mu \in \mathbb{Z}$, and $\mu^m [z^m]F(z) \in \mathbb{Z}$
for all $m \ge 0$, then $F(\mu u(x)) \in \mathbb{Z}\llbracket X\rrbracket$. -/
private theorem IsIntPowerSeries.subst_scaled {F u : PowerSeries ℚ} {μ : ℤ}
    (hu : IsIntPowerSeries u) (hu0 : PowerSeries.coeff 0 u = 0)
    (hF : ∀ m : ℕ, ∃ c : ℤ, PowerSeries.coeff m F * (μ : ℚ) ^ m = (c : ℚ)) :
    IsIntPowerSeries (PowerSeries.subst (PowerSeries.C (μ : ℚ) * u) F) := by
  rcases hu with ⟨uInt, rfl⟩
  choose c hc using hF
  have huInt0 : PowerSeries.coeff 0 uInt = 0 := by
    have h0 : ((PowerSeries.coeff 0 uInt : ℤ) : ℚ) = 0 := by
      simpa using hu0
    exact Int.cast_eq_zero.mp h0
  have hsubQ :
      PowerSeries.HasSubst (PowerSeries.C (μ : ℚ) * PowerSeries.map (Int.castRingHom ℚ) uInt) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul, hu0, mul_zero])
  have hsubZ : PowerSeries.HasSubst uInt :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact huInt0)
  refine ⟨PowerSeries.subst uInt (PowerSeries.mk c), ?_⟩
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' hsubQ, PowerSeries.coeff_subst' hsubZ,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · rw [map_sum (Int.castRingHom ℚ)]
    apply Finset.sum_congr rfl
    intro m _
    simp only [smul_eq_mul, PowerSeries.coeff_mk, mul_pow, eq_intCast, Int.cast_mul]
    have hpow : (PowerSeries.C (μ : ℚ)) ^ m * PowerSeries.map (Int.castRingHom ℚ) uInt ^ m =
        PowerSeries.C ((μ : ℚ) ^ m) * PowerSeries.map (Int.castRingHom ℚ) (uInt ^ m) := by
      rw [← RingHom.map_pow PowerSeries.C (μ : ℚ) m,
        ← RingHom.map_pow (PowerSeries.map (Int.castRingHom ℚ)) uInt m]
    rw [hpow]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, eq_intCast]
    calc PowerSeries.coeff m F * ((μ : ℚ) ^ m * ((PowerSeries.coeff n (uInt ^ m) : ℤ) : ℚ))
        = (PowerSeries.coeff m F * (μ : ℚ) ^ m) *
            ((PowerSeries.coeff n (uInt ^ m) : ℤ) : ℚ) := by ring
      _ = (c m : ℚ) * ((PowerSeries.coeff n (uInt ^ m) : ℤ) : ℚ) := by rw [hc m]
  · intro m hm
    rw [Function.mem_support, smul_eq_mul] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    push Not at hlt
    rw [coeff_pow_eq_zero_of_coeff_zero' huInt0 (by omega : n < m), mul_zero] at hm
    exact hm rfl
  · intro m hm
    rw [Function.mem_support, smul_eq_mul] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hlt
    push Not at hlt
    have h0 : PowerSeries.coeff 0 (PowerSeries.C (μ : ℚ) *
        PowerSeries.map (Int.castRingHom ℚ) uInt) = 0 := by
      rw [PowerSeries.coeff_C_mul, hu0, mul_zero]
    rw [coeff_pow_eq_zero_of_coeff_zero' h0 (by omega : n < m), mul_zero] at hm
    exact hm rfl

private theorem ordinaryHypergeometricCoefficient_succ (a b c : ℚ)
    (hc : ∀ n : ℕ, c + (n : ℚ) ≠ 0) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) =
      ((a + (n : ℚ)) * (b + (n : ℚ)) / ((c + (n : ℚ)) * ((n : ℚ) + 1))) *
        ordinaryHypergeometricCoefficient a b c n := by
  have h := mul_ordinaryHypergeometricCoefficient_succ a b c n (fun k _ ↦ hc k)
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hcn : c + (n : ℚ) ≠ 0 := hc n
  apply mul_left_cancel₀ (mul_ne_zero hn1 hcn)
  calc ((n : ℚ) + 1) * (c + (n : ℚ)) * ordinaryHypergeometricCoefficient a b c (n + 1)
      = (a + (n : ℚ)) * (b + (n : ℚ)) * ordinaryHypergeometricCoefficient a b c n := h
    _ = ((n : ℚ) + 1) * (c + (n : ℚ)) *
          (((a + (n : ℚ)) * (b + (n : ℚ)) / ((c + (n : ℚ)) * ((n : ℚ) + 1))) *
            ordinaryHypergeometricCoefficient a b c n) := by
        field_simp [hn1, hcn]

private theorem succ_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  rw [mul_comm]
  exact (Nat.add_one_mul_choose_eq n k).symm

private theorem choose_succ_right_mul (n k : ℕ) (hk : k ≤ n) :
    (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
  have h1 : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k :=
    succ_mul_choose_succ n k
  rw [Nat.choose_succ_succ, Nat.add_mul, one_mul] at h1
  have h2 : (n - k) * Nat.choose n k + k * Nat.choose n k = n * Nat.choose n k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  linarith

private theorem centralBinom_succ_mul_local (m : ℕ) :
    (Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1) =
      2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
  have h1 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m :=
    succ_mul_choose_succ (2 * m) m
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
    congr 1; omega
  have h4 : Nat.centralBinom (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
    have hcb : Nat.centralBinom (m + 1) = Nat.choose (2 * m + 1 + 1) (m + 1) := by
      dsimp only [Nat.centralBinom]; congr 1
    rw [hcb, Nat.choose_succ_succ, hsymm]
    ring
  have hnat : Nat.centralBinom (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m := by
    dsimp only [Nat.centralBinom] at h4 ⊢
    rw [hsymm] at h1
    rw [h4]
    linarith
  exact_mod_cast hnat

private theorem row2_coeff_formula (m : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 2 m * (16 : ℚ) ^ m =
      (((Nat.choose (2 * m) m - Nat.choose (2 * m) (m + 1)) * Nat.centralBinom m : ℕ) : ℚ) := by
  induction m with
  | zero =>
    simp [ordinaryHypergeometricCoefficient, Nat.centralBinom]
  | succ m ih =>
    rw [ordinaryHypergeometricCoefficient_succ (1 / 2) (1 / 2) 2 (fun _ ↦ by positivity)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hstep : ((1 / 2 : ℚ) + (m : ℚ)) * ((1 / 2 : ℚ) + (m : ℚ)) /
        (((2 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) *
        (ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 2 m * (16 : ℚ) ^ m) * 16 =
        (4 * (2 * (m : ℚ) + 1) ^ 2 / (((m : ℚ) + 2) * ((m : ℚ) + 1))) *
          (ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 2 m * (16 : ℚ) ^ m) := by
      field_simp [hm1, hm2]
      ring
    calc ((1 / 2 : ℚ) + (m : ℚ)) * ((1 / 2 : ℚ) + (m : ℚ)) /
          (((2 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) *
          ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 2 m * (16 : ℚ) ^ (m + 1)
        = ((1 / 2 : ℚ) + (m : ℚ)) * ((1 / 2 : ℚ) + (m : ℚ)) /
            (((2 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) *
            (ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 2 m * (16 : ℚ) ^ m) * 16 := by
          rw [pow_succ]; ring
      _ = (4 * (2 * (m : ℚ) + 1) ^ 2 / (((m : ℚ) + 2) * ((m : ℚ) + 1))) *
            (((Nat.choose (2 * m) m - Nat.choose (2 * m) (m + 1)) *
              Nat.centralBinom m : ℕ) : ℚ) := by
          rw [hstep, ih]
      _ = (((Nat.choose (2 * (m + 1)) (m + 1) - Nat.choose (2 * (m + 1)) (m + 1 + 1)) *
            Nat.centralBinom (m + 1) : ℕ) : ℚ) := by
          have hle1 : Nat.choose (2 * m) (m + 1) ≤ Nat.choose (2 * m) m := by
            have h1 := choose_succ_right_mul (2 * m) m (by omega)
            rw [show 2 * m - m = m by omega] at h1
            nlinarith
          have hle2 : Nat.choose (2 * (m + 1)) (m + 1 + 1) ≤ Nat.choose (2 * (m + 1)) (m + 1) := by
            have h1 := choose_succ_right_mul (2 * (m + 1)) (m + 1) (by omega)
            rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h1
            nlinarith
          rw [Nat.cast_mul, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_sub hle2]
          have hcat1 : ((Nat.choose (2 * m) m : ℚ) - (Nat.choose (2 * m) (m + 1) : ℚ)) *
              ((m : ℚ) + 1) = (Nat.centralBinom m : ℚ) := by
            have h1 : ((m : ℚ) + 1) * (Nat.choose (2 * m) (m + 1) : ℚ) =
                (m : ℚ) * (Nat.choose (2 * m) m : ℚ) := by
              have h := choose_succ_right_mul (2 * m) m (by omega)
              rw [show 2 * m - m = m by omega] at h
              exact_mod_cast h
            dsimp only [Nat.centralBinom]
            linear_combination -h1
          have hcat2 : ((Nat.choose (2 * (m + 1)) (m + 1) : ℚ) -
              (Nat.choose (2 * (m + 1)) (m + 1 + 1) : ℚ)) * ((m : ℚ) + 2) =
              (Nat.centralBinom (m + 1) : ℚ) := by
            have h1 : ((m : ℚ) + 2) * (Nat.choose (2 * (m + 1)) (m + 1 + 1) : ℚ) =
                ((m : ℚ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) := by
              have h := choose_succ_right_mul (2 * (m + 1)) (m + 1) (by omega)
              rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at h
              exact_mod_cast h
            dsimp only [Nat.centralBinom]
            linear_combination -h1
          have hcb := centralBinom_succ_mul_local m
          apply mul_left_cancel₀ hm1
          calc ((m : ℚ) + 1) *
                (4 * (2 * (m : ℚ) + 1) ^ 2 / (((m : ℚ) + 2) * ((m : ℚ) + 1)) *
                  (((Nat.choose (2 * m) m : ℚ) - (Nat.choose (2 * m) (m + 1) : ℚ)) *
                    (Nat.centralBinom m : ℚ)))
              = (4 * (2 * (m : ℚ) + 1) ^ 2 *
                  ((((Nat.choose (2 * m) m : ℚ) - (Nat.choose (2 * m) (m + 1) : ℚ)) *
                    ((m : ℚ) + 1)) * (Nat.centralBinom m : ℚ))) /
                  (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
                field_simp [hm1, hm2]
            _ = ((2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ)) ^ 2) /
                  (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
                rw [hcat1]; ring
            _ = (((Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1)) ^ 2) /
                  (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by rw [hcb]
            _ = ((Nat.centralBinom (m + 1) : ℚ) *
                  (((Nat.choose (2 * (m + 1)) (m + 1) : ℚ) -
                    (Nat.choose (2 * (m + 1)) (m + 1 + 1) : ℚ)) * ((m : ℚ) + 2)) *
                  ((m : ℚ) + 1) ^ 2) /
                  (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
                rw [sq, ← hcat2]; ring
            _ = ((m : ℚ) + 1) *
                  (((Nat.choose (2 * (m + 1)) (m + 1) : ℚ) -
                    (Nat.choose (2 * (m + 1)) (m + 1 + 1) : ℚ)) *
                    (Nat.centralBinom (m + 1) : ℚ)) := by
                field_simp [hm1, hm2]

private theorem row3_coeff_formula (m : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 6) (2 / 3) (3 / 2) m * (27 : ℚ) ^ m =
      (3 : ℚ) ^ m * (prodThreeSub 2 (2 * m) : ℚ) / ((2 * m + 1).factorial : ℚ) := by
  induction m with
  | zero =>
    simp [ordinaryHypergeometricCoefficient, prodThreeSub_eq]
  | succ m ih =>
    rw [ordinaryHypergeometricCoefficient_succ (1 / 6) (2 / 3) (3 / 2) (fun _ ↦ by positivity)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m3 : (2 : ℚ) * (m : ℚ) + 3 ≠ 0 := by positivity
    have h2m2 : (2 : ℚ) * (m : ℚ) + 2 ≠ 0 := by positivity
    have hfac : (((2 * (m + 1) + 1).factorial : ℕ) : ℚ) =
        (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2) * ((2 * m + 1).factorial : ℚ) := by
      have h1 : (2 * (m + 1) + 1).factorial = (2 * m + 3) * (2 * m + 2).factorial := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ]
      have h2 : (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1).factorial :=
        Nat.factorial_succ _
      rw [h1, h2]
      push_cast
      ring
    have hprod : (prodThreeSub 2 (2 * (m + 1)) : ℚ) =
        (prodThreeSub 2 (2 * m) : ℚ) * (6 * (m : ℚ) + 1) * (6 * (m : ℚ) + 4) := by
      have h1 : prodThreeSub 2 (2 * (m + 1)) =
          prodThreeSub 2 (2 * m) * (3 * (2 * m + 1) - 2) * (3 * (2 * m + 2) - 2) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, prodThreeSub_succ, prodThreeSub_succ]
      rw [h1]
      have hs1 : ((3 * (2 * m + 1) - 2 : ℕ) : ℚ) = 6 * (m : ℚ) + 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hs2 : ((3 * (2 * m + 2) - 2 : ℕ) : ℚ) = 6 * (m : ℚ) + 4 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_mul, hs1, hs2]
    calc ((1 / 6 : ℚ) + (m : ℚ)) * ((2 / 3 : ℚ) + (m : ℚ)) /
          (((3 / 2 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) *
          ordinaryHypergeometricCoefficient (1 / 6) (2 / 3) (3 / 2) m * (27 : ℚ) ^ (m + 1)
        = (3 * (6 * (m : ℚ) + 1) * (6 * (m : ℚ) + 4) /
            ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2))) *
            (ordinaryHypergeometricCoefficient (1 / 6) (2 / 3) (3 / 2) m * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1, h2m3, h2m2]; ring
      _ = (3 * (6 * (m : ℚ) + 1) * (6 * (m : ℚ) + 4) /
            ((2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2))) *
            ((3 : ℚ) ^ m * (prodThreeSub 2 (2 * m) : ℚ) / ((2 * m + 1).factorial : ℚ)) := by
          rw [ih]
      _ = (3 : ℚ) ^ (m + 1) * (prodThreeSub 2 (2 * (m + 1)) : ℚ) /
            (((2 * (m + 1) + 1).factorial : ℕ) : ℚ) := by
          rw [hfac, hprod, pow_succ]
          have hfac_ne : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [h2m3, h2m2, hfac_ne]

private theorem row4_coeff_formula (m : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 3) (1 / 3) 1 m * (27 : ℚ) ^ m =
      (3 : ℚ) ^ m * ((prodThreeSub 2 m : ℚ) ^ 2) / ((m.factorial : ℚ) ^ 2) := by
  induction m with
  | zero =>
    simp [ordinaryHypergeometricCoefficient, prodThreeSub_eq]
  | succ m ih =>
    rw [ordinaryHypergeometricCoefficient_succ (1 / 3) (1 / 3) 1 (fun _ ↦ by positivity)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hprod : (prodThreeSub 2 (m + 1) : ℚ) = (prodThreeSub 2 m : ℚ) * (3 * (m : ℚ) + 1) := by
      rw [prodThreeSub_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    calc ((1 / 3 : ℚ) + (m : ℚ)) * ((1 / 3 : ℚ) + (m : ℚ)) /
          (((1 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) *
          ordinaryHypergeometricCoefficient (1 / 3) (1 / 3) 1 m * (27 : ℚ) ^ (m + 1)
        = (3 * (3 * (m : ℚ) + 1) ^ 2 / ((m : ℚ) + 1) ^ 2) *
            (ordinaryHypergeometricCoefficient (1 / 3) (1 / 3) 1 m * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1]; ring
      _ = (3 * (3 * (m : ℚ) + 1) ^ 2 / ((m : ℚ) + 1) ^ 2) *
            ((3 : ℚ) ^ m * ((prodThreeSub 2 m : ℚ) ^ 2) / ((m.factorial : ℚ) ^ 2)) := by
          rw [ih]
      _ = (3 : ℚ) ^ (m + 1) * ((prodThreeSub 2 (m + 1) : ℚ) ^ 2) /
            (((m + 1).factorial : ℚ) ^ 2) := by
          rw [hfac, hprod, pow_succ]
          have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm1, hfac_ne]
          ring

private theorem row14_coeff_formula (m : ℕ) :
    ordinaryHypergeometricCoefficient (2 / 3) (2 / 3) 1 m * (27 : ℚ) ^ m =
      (3 : ℚ) ^ m * ((prodThreeSub 1 m : ℚ) ^ 2) / ((m.factorial : ℚ) ^ 2) := by
  induction m with
  | zero =>
    simp [ordinaryHypergeometricCoefficient, prodThreeSub_eq]
  | succ m ih =>
    rw [ordinaryHypergeometricCoefficient_succ (2 / 3) (2 / 3) 1 (fun _ ↦ by positivity)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hprod : (prodThreeSub 1 (m + 1) : ℚ) = (prodThreeSub 1 m : ℚ) * (3 * (m : ℚ) + 2) := by
      rw [prodThreeSub_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    calc ((2 / 3 : ℚ) + (m : ℚ)) * ((2 / 3 : ℚ) + (m : ℚ)) /
          (((1 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) *
          ordinaryHypergeometricCoefficient (2 / 3) (2 / 3) 1 m * (27 : ℚ) ^ (m + 1)
        = (3 * (3 * (m : ℚ) + 2) ^ 2 / ((m : ℚ) + 1) ^ 2) *
            (ordinaryHypergeometricCoefficient (2 / 3) (2 / 3) 1 m * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1]; ring
      _ = (3 * (3 * (m : ℚ) + 2) ^ 2 / ((m : ℚ) + 1) ^ 2) *
            ((3 : ℚ) ^ m * ((prodThreeSub 1 m : ℚ) ^ 2) / ((m.factorial : ℚ) ^ 2)) := by
          rw [ih]
      _ = (3 : ℚ) ^ (m + 1) * ((prodThreeSub 1 (m + 1) : ℚ) ^ 2) /
            (((m + 1).factorial : ℚ) ^ 2) := by
          rw [hfac, hprod, pow_succ]
          have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm1, hfac_ne]
          ring

private theorem row10_coeff_formula (m : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 3) (2 / 3) (3 / 2) m * (27 : ℚ) ^ m =
      (4 : ℚ) ^ m *
        ((3 * Nat.choose (3 * m) m - 2 * Nat.choose (3 * m + 1) m : ℕ) : ℚ) := by
  have hfc_eq : ∀ k : ℕ,
      ((2 * k + 1 : ℕ) : ℚ) *
        ((3 * Nat.choose (3 * k) k - 2 * Nat.choose (3 * k + 1) k : ℕ) : ℚ) =
        (Nat.choose (3 * k) k : ℚ) := by
    intro k
    have hstep : (2 * k + 1) * Nat.choose (3 * k + 1) k = (3 * k + 1) * Nat.choose (3 * k) k := by
      have h1 := succ_mul_choose_succ (3 * k) k
      have h2 := choose_succ_right_mul (3 * k + 1) k (by omega)
      rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at h2
      omega
    have hle : 2 * Nat.choose (3 * k + 1) k ≤ 3 * Nat.choose (3 * k) k := by nlinarith
    rw [Nat.cast_sub hle]
    have hstepQ : (2 * (k : ℚ) + 1) * (Nat.choose (3 * k + 1) k : ℚ) =
        (3 * (k : ℚ) + 1) * (Nat.choose (3 * k) k : ℚ) := by exact_mod_cast hstep
    push_cast
    linear_combination -2 * hstepQ
  have hchoose_step : ∀ k : ℕ,
      ((2 * k + 2 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) *
        (Nat.choose (3 * (k + 1)) (k + 1) : ℚ) =
        ((3 * k + 3 : ℕ) : ℚ) * ((3 * k + 2 : ℕ) : ℚ) * ((3 * k + 1 : ℕ) : ℚ) *
          (Nat.choose (3 * k) k : ℚ) := by
    intro k
    have h1 := succ_mul_choose_succ (3 * k) k
    have h2 : (2 * k + 1) * Nat.choose (3 * k + 2) (k + 1) =
        (3 * k + 2) * Nat.choose (3 * k + 1) (k + 1) := by
      have ha := succ_mul_choose_succ (3 * k + 1) (k + 1)
      have hb := choose_succ_right_mul (3 * k + 2) (k + 1) (by omega)
      rw [show 3 * k + 2 - (k + 1) = 2 * k + 1 by omega] at hb
      nlinarith
    have h3 : (2 * k + 2) * Nat.choose (3 * (k + 1)) (k + 1) =
        (3 * k + 3) * Nat.choose (3 * k + 2) (k + 1) := by
      have ha := succ_mul_choose_succ (3 * k + 2) (k + 1)
      have hb := choose_succ_right_mul (3 * k + 3) (k + 1) (by omega)
      rw [show 3 * k + 3 - (k + 1) = 2 * k + 2 by omega] at hb
      rw [show 3 * (k + 1) = 3 * k + 3 by omega]
      nlinarith
    have hnat : (2 * k + 2) * (2 * k + 1) * (k + 1) * Nat.choose (3 * (k + 1)) (k + 1) =
        (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k := by
      calc (2 * k + 2) * (2 * k + 1) * (k + 1) * Nat.choose (3 * (k + 1)) (k + 1)
          = (2 * k + 1) * (k + 1) * ((2 * k + 2) * Nat.choose (3 * (k + 1)) (k + 1)) := by ring
        _ = (3 * k + 3) * (k + 1) * ((2 * k + 1) * Nat.choose (3 * k + 2) (k + 1)) := by
            rw [h3]; ring
        _ = (3 * k + 3) * (3 * k + 2) * ((k + 1) * Nat.choose (3 * k + 1) (k + 1)) := by
            rw [h2]; ring
        _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k := by
            rw [h1]; ring
    exact_mod_cast hnat
  induction m with
  | zero =>
    simp [ordinaryHypergeometricCoefficient]
  | succ m ih =>
    rw [ordinaryHypergeometricCoefficient_succ (1 / 3) (2 / 3) (3 / 2) (fun _ ↦ by positivity)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m1 : (2 : ℚ) * (m : ℚ) + 1 ≠ 0 := by positivity
    have h2m3 : (2 : ℚ) * (m : ℚ) + 3 ≠ 0 := by positivity
    set f0 : ℚ := ordinaryHypergeometricCoefficient (1 / 3) (2 / 3) (3 / 2) m
    apply mul_left_cancel₀ h2m3
    calc ((2 : ℚ) * (m : ℚ) + 3) *
          (((1 / 3 : ℚ) + (m : ℚ)) * ((2 / 3 : ℚ) + (m : ℚ)) /
            (((3 / 2 : ℚ) + (m : ℚ)) * ((m : ℚ) + 1)) * f0 * (27 : ℚ) ^ (m + 1))
        = (6 * (3 * (m : ℚ) + 1) * (3 * (m : ℚ) + 2) / ((m : ℚ) + 1)) * (f0 * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1, h2m3]; ring
      _ = (6 * (3 * (m : ℚ) + 1) * (3 * (m : ℚ) + 2) / ((m : ℚ) + 1)) *
            ((4 : ℚ) ^ m *
              ((3 * Nat.choose (3 * m) m - 2 * Nat.choose (3 * m + 1) m : ℕ) : ℚ)) := by
          rw [ih]
      _ = (4 : ℚ) ^ (m + 1) * (Nat.choose (3 * (m + 1)) (m + 1) : ℚ) := by
          have h0 := hfc_eq m
          have h1 := hchoose_step m
          push_cast at h0 h1
          have h2m2 : 2 * (m : ℚ) + 2 ≠ 0 := by positivity
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2m2 h2m1) hm1)
          calc (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((m : ℚ) + 1) *
                ((6 * (3 * (m : ℚ) + 1) * (3 * (m : ℚ) + 2) / ((m : ℚ) + 1)) *
                  ((4 : ℚ) ^ m *
                    ((3 * Nat.choose (3 * m) m - 2 * Nat.choose (3 * m + 1) m : ℕ) : ℚ)))
              = 4 * (4 : ℚ) ^ m *
                  ((3 * (m : ℚ) + 3) * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 1) *
                    (((2 * (m : ℚ) + 1) *
                      ((3 * Nat.choose (3 * m) m - 2 * Nat.choose (3 * m + 1) m : ℕ) : ℚ)))) := by
                field_simp [hm1]; ring
            _ = 4 * (4 : ℚ) ^ m *
                  ((3 * (m : ℚ) + 3) * (3 * (m : ℚ) + 2) * (3 * (m : ℚ) + 1) *
                    (Nat.choose (3 * m) m : ℚ)) := by rw [h0]
            _ = (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) * ((m : ℚ) + 1) *
                  ((4 : ℚ) ^ (m + 1) * (Nat.choose (3 * (m + 1)) (m + 1) : ℚ)) := by
                rw [← h1, pow_succ]; ring
      _ = ((2 : ℚ) * (m : ℚ) + 3) *
            ((4 : ℚ) ^ (m + 1) *
              ((3 * Nat.choose (3 * (m + 1)) (m + 1) -
                2 * Nat.choose (3 * (m + 1) + 1) (m + 1) : ℕ) : ℚ)) := by
          have h0 := hfc_eq (m + 1)
          push_cast at h0
          have h0' : (2 * (m : ℚ) + 3) *
              ((3 * Nat.choose (3 * (m + 1)) (m + 1) -
                2 * Nat.choose (3 * (m + 1) + 1) (m + 1) : ℕ) : ℚ) =
              (Nat.choose (3 * (m + 1)) (m + 1) : ℚ) := by linarith
          calc (4 : ℚ) ^ (m + 1) * (Nat.choose (3 * (m + 1)) (m + 1) : ℚ)
              = (4 : ℚ) ^ (m + 1) *
                  ((2 * (m : ℚ) + 3) *
                    ((3 * Nat.choose (3 * (m + 1)) (m + 1) -
                      2 * Nat.choose (3 * (m + 1) + 1) (m + 1) : ℕ) : ℚ)) := by
                rw [h0']
            _ = _ := by ring

private theorem row12_coeff_formula (m : ℕ) :
    ordinaryHypergeometricCoefficient (1 / 3) (2 / 3) 1 m * (27 : ℚ) ^ m =
      ((Nat.choose (3 * m) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) := by
  induction m with
  | zero =>
    simp [ordinaryHypergeometricCoefficient]
  | succ m ih =>
    rw [ordinaryHypergeometricCoefficient_succ (1 / 3) (2 / 3) 1 (fun _ ↦ by positivity)]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hstep : ((m : ℚ) + 1) ^ 2 *
        ((Nat.choose (3 * (m + 1)) (2 * (m + 1)) * Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℚ) =
        3 * (3 * (m : ℚ) + 1) * (3 * (m : ℚ) + 2) *
          ((Nat.choose (3 * m) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) := by
      have hcb : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
          2 * (2 * m + 1) * Nat.choose (2 * m) m := by
        have h := centralBinom_succ_mul_local m
        have hnat : Nat.centralBinom (m + 1) * (m + 1) =
            2 * (2 * m + 1) * Nat.centralBinom m := by exact_mod_cast h
        dsimp only [Nat.centralBinom] at hnat
        linarith
      have h1 := succ_mul_choose_succ (3 * m) (2 * m)
      have h2 := succ_mul_choose_succ (3 * m + 1) (2 * m + 1)
      have h3 : (m + 1) * Nat.choose (3 * (m + 1)) (2 * (m + 1)) =
          (3 * m + 3) * Nat.choose (3 * m + 2) (2 * m + 2) := by
        rw [show 3 * (m + 1) = 3 * m + 2 + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
        have ha := succ_mul_choose_succ (3 * m + 2) (2 * m + 2)
        have hb := choose_succ_right_mul (3 * m + 3) (2 * m + 2) (by omega)
        rw [show 3 * m + 3 - (2 * m + 2) = m + 1 by omega] at hb
        linarith
      have hnat : (m + 1) ^ 2 *
          (Nat.choose (3 * (m + 1)) (2 * (m + 1)) * Nat.choose (2 * (m + 1)) (m + 1)) =
          3 * (3 * m + 1) * (3 * m + 2) *
            (Nat.choose (3 * m) (2 * m) * Nat.choose (2 * m) m) := by
        calc (m + 1) ^ 2 *
              (Nat.choose (3 * (m + 1)) (2 * (m + 1)) * Nat.choose (2 * (m + 1)) (m + 1))
            = ((m + 1) * Nat.choose (3 * (m + 1)) (2 * (m + 1))) *
                ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) := by ring
          _ = ((3 * m + 3) * Nat.choose (3 * m + 2) (2 * m + 2)) *
                (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by rw [h3, hcb]
          _ = 3 * ((2 * m + 2) * Nat.choose (3 * m + 2) (2 * m + 2)) *
                (2 * m + 1) * Nat.choose (2 * m) m := by ring
          _ = 3 * ((3 * m + 2) * ((2 * m + 1) * Nat.choose (3 * m + 1) (2 * m + 1))) *
                Nat.choose (2 * m) m := by rw [h2]; ring
          _ = 3 * (3 * m + 1) * (3 * m + 2) *
                (Nat.choose (3 * m) (2 * m) * Nat.choose (2 * m) m) := by rw [h1]; ring
      exact_mod_cast hnat
    apply mul_left_cancel₀ (pow_ne_zero 2 hm1)
    have h1m : (1 : ℚ) + (m : ℚ) = (m : ℚ) + 1 := by ring
    rw [h1m]
    calc ((m : ℚ) + 1) ^ 2 *
          (((1 / 3 : ℚ) + (m : ℚ)) * ((2 / 3 : ℚ) + (m : ℚ)) /
            (((m : ℚ) + 1) * ((m : ℚ) + 1)) *
            ordinaryHypergeometricCoefficient (1 / 3) (2 / 3) 1 m * (27 : ℚ) ^ (m + 1))
        = 3 * (3 * (m : ℚ) + 1) * (3 * (m : ℚ) + 2) *
            (ordinaryHypergeometricCoefficient (1 / 3) (2 / 3) 1 m * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1]; ring
      _ = 3 * (3 * (m : ℚ) + 1) * (3 * (m : ℚ) + 2) *
            ((Nat.choose (3 * m) (2 * m) * Nat.choose (2 * m) m : ℕ) : ℚ) := by rw [ih]
      _ = ((m : ℚ) + 1) ^ 2 *
            ((Nat.choose (3 * (m + 1)) (2 * (m + 1)) *
              Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℚ) := hstep.symm

/-- Formal binomial series $(1 - X)^{-\alpha} = {}_2F_1(\alpha, \tfrac{1}{2}; \tfrac{1}{2}; X) \in
\mathbb{Q}\llbracket X\rrbracket$. -/
noncomputable def binomialNegSeries (α : ℚ) : PowerSeries ℚ :=
  formalHypergeometric2F1 α (1 / 2) (1 / 2)

private theorem binomialNegSeries_coeff_succ (α : ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (binomialNegSeries α) =
      ((α + (m : ℚ)) / ((m : ℚ) + 1)) * PowerSeries.coeff m (binomialNegSeries α) := by
  simp only [binomialNegSeries, formalHypergeometric2F1_def, PowerSeries.coeff_mk]
  rw [ordinaryHypergeometricCoefficient_succ α (1 / 2) (1 / 2) (fun _ ↦ by positivity)]
  have h12 : (1 / 2 : ℚ) + (m : ℚ) ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp [h12, hm1]

private theorem binomialNegSeries_ode (α : ℚ) :
    (1 - PowerSeries.X) * d⁄dX (binomialNegSeries α) = PowerSeries.C α * binomialNegSeries α := by
  ext n
  rw [sub_mul, one_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_derivative,
      Nat.cast_zero, zero_add, mul_one, binomialNegSeries_coeff_succ]
    ring
  | succ m =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, binomialNegSeries_coeff_succ]
    push_cast
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hm1, hm2]
    ring

private theorem binomialNegSeries_sq (α : ℚ) :
    binomialNegSeries α ^ 2 = binomialNegSeries (2 * α) := by
  have hode2 : (1 - PowerSeries.X) * d⁄dX (binomialNegSeries α ^ 2) =
      PowerSeries.C (2 * α) * (binomialNegSeries α ^ 2) := by
    have hd : d⁄dX (binomialNegSeries α ^ 2) =
        2 * binomialNegSeries α * d⁄dX (binomialNegSeries α) := by
      rw [sq, Derivation.leibniz, smul_eq_mul, two_mul]; ring
    rw [hd]
    calc (1 - PowerSeries.X) * (2 * binomialNegSeries α * d⁄dX (binomialNegSeries α))
        = 2 * binomialNegSeries α * ((1 - PowerSeries.X) * d⁄dX (binomialNegSeries α)) := by ring
      _ = 2 * binomialNegSeries α * (PowerSeries.C α * binomialNegSeries α) := by
          rw [binomialNegSeries_ode]
      _ = PowerSeries.C (2 * α) * (binomialNegSeries α ^ 2) := by
          have hc : PowerSeries.C (2 * α) = 2 * PowerSeries.C α := by
            rw [map_mul]; rfl
          rw [hc, sq]; ring
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp [sq, binomialNegSeries, formalHypergeometric2F1_def, ordinaryHypergeometricCoefficient,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff m) hode2
      have h2 := congrArg (PowerSeries.coeff m) (binomialNegSeries_ode (2 * α))
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul] at h1 h2
      cases m with
      | zero =>
        simp only [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_derivative,
          Nat.cast_zero, zero_add, mul_one] at h1 h2
        have h0 := ih 0 (by omega)
        rw [h0] at h1
        linarith
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative] at h1 h2
        have hk1 := ih (k + 1) (by omega)
        rw [hk1] at h1
        have hk2 : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hk2
        push_cast at h1 h2 ⊢
        linear_combination h1 - h2

private theorem row5_coeff_formula (m : ℕ) :
    PowerSeries.coeff m (binomialNegSeries (1 / 3)) * (27 : ℚ) ^ m =
      (9 : ℚ) ^ m * (prodThreeSub 2 m : ℚ) / (m.factorial : ℚ) := by
  induction m with
  | zero =>
    simp [binomialNegSeries, formalHypergeometric2F1_def, ordinaryHypergeometricCoefficient,
      prodThreeSub_eq]
  | succ m ih =>
    rw [binomialNegSeries_coeff_succ]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hprod : (prodThreeSub 2 (m + 1) : ℚ) = (prodThreeSub 2 m : ℚ) * (3 * (m : ℚ) + 1) := by
      rw [prodThreeSub_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    calc ((1 / 3 : ℚ) + (m : ℚ)) / ((m : ℚ) + 1) *
          PowerSeries.coeff m (binomialNegSeries (1 / 3)) * (27 : ℚ) ^ (m + 1)
        = (9 * (3 * (m : ℚ) + 1) / ((m : ℚ) + 1)) *
            (PowerSeries.coeff m (binomialNegSeries (1 / 3)) * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1]; ring
      _ = (9 * (3 * (m : ℚ) + 1) / ((m : ℚ) + 1)) *
            ((9 : ℚ) ^ m * (prodThreeSub 2 m : ℚ) / (m.factorial : ℚ)) := by rw [ih]
      _ = (9 : ℚ) ^ (m + 1) * (prodThreeSub 2 (m + 1) : ℚ) / ((m + 1).factorial : ℚ) := by
          rw [hfac, hprod, pow_succ]
          have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm1, hfac_ne]

private theorem row13_coeff_formula (m : ℕ) :
    PowerSeries.coeff m (binomialNegSeries (2 / 3)) * (27 : ℚ) ^ m =
      (9 : ℚ) ^ m * (prodThreeSub 1 m : ℚ) / (m.factorial : ℚ) := by
  induction m with
  | zero =>
    simp [binomialNegSeries, formalHypergeometric2F1_def, ordinaryHypergeometricCoefficient,
      prodThreeSub_eq]
  | succ m ih =>
    rw [binomialNegSeries_coeff_succ]
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hprod : (prodThreeSub 1 (m + 1) : ℚ) = (prodThreeSub 1 m : ℚ) * (3 * (m : ℚ) + 2) := by
      rw [prodThreeSub_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    calc ((2 / 3 : ℚ) + (m : ℚ)) / ((m : ℚ) + 1) *
          PowerSeries.coeff m (binomialNegSeries (2 / 3)) * (27 : ℚ) ^ (m + 1)
        = (9 * (3 * (m : ℚ) + 2) / ((m : ℚ) + 1)) *
            (PowerSeries.coeff m (binomialNegSeries (2 / 3)) * (27 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1]; ring
      _ = (9 * (3 * (m : ℚ) + 2) / ((m : ℚ) + 1)) *
            ((9 : ℚ) ^ m * (prodThreeSub 1 m : ℚ) / (m.factorial : ℚ)) := by rw [ih]
      _ = (9 : ℚ) ^ (m + 1) * (prodThreeSub 1 (m + 1) : ℚ) / ((m + 1).factorial : ℚ) := by
          rw [hfac, hprod, pow_succ]
          have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm1, hfac_ne]

/-- **Quadratic Schwarz identity for Row `#9` (Theorem 5.1)**:
$2\,{}_2F_1(\tfrac{1}{4}, \tfrac{3}{4}; \tfrac{1}{2}; z)^2 = (1 - z)^{-1} + (1 - z)^{-1/2}$. -/
theorem schwarz_row9_sq :
    2 * formalHypergeometric2F1 (1 / 4) (3 / 4) (1 / 2) ^ 2 =
      invOneSubNatX 1 +
        PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m := by
  let g : PowerSeries ℚ := formalHypergeometric2F1 (1 / 4) (3 / 4) (1 / 2) ^ 2
  let r : PowerSeries ℚ :=
    invOneSubNatX 1 + PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m
  have hg_rec := @gauss_square_coeff_recurrence ℚ _ _ (1 / 4) (3 / 4) (1 / 2)
    (fun _ ↦ by positivity)
  have hr_rec : ∀ n : ℕ, 2 ≤ n →
      2 * (n : ℚ) * ((n : ℚ) + (1 / 2 : ℚ) - 1) * ((n : ℚ) + 2 * (1 / 2 : ℚ) - 2) *
          PowerSeries.coeff n r -
        (chaundyVidunasPoly (1 / 4) (3 / 4) (1 / 2)).eval ((n : ℚ) - 1) *
          PowerSeries.coeff (n - 1) r +
        2 * ((n : ℚ) + (1 / 4 : ℚ) + (3 / 4 : ℚ) - 2) *
          ((n : ℚ) + 2 * (1 / 4 : ℚ) - 2) * ((n : ℚ) + 2 * (3 / 4 : ℚ) - 2) *
          PowerSeries.coeff (n - 2) r = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, show 2 + m = m + 2 by omega]
    simp only [r, map_add, invOneSubNatX_eq, PowerSeries.coeff_mk, Nat.cast_one, one_pow,
      chaundyVidunasPoly_eq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    have hcb1 := centralBinom_succ_mul_local m
    have hcb2 := centralBinom_succ_mul_local (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega] at hcb2
    push_cast at hcb1 hcb2 ⊢
    have hcb2' : (Nat.centralBinom (m + 2) : ℚ) * ((m : ℚ) + 2) =
        2 * (2 * (m : ℚ) + 3) * (Nat.centralBinom (m + 1) : ℚ) := by linear_combination hcb2
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4m1 : (4 : ℚ) ^ (m + 1) = 4 * (4 : ℚ) ^ m := by rw [pow_succ]; ring
    have h4m2 : (4 : ℚ) ^ (m + 2) = 16 * (4 : ℚ) ^ m := by rw [pow_succ, pow_succ]; ring
    have hc1_val : (Nat.centralBinom (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) / ((m : ℚ) + 1) := by
      rw [eq_div_iff hm1]; linarith [hcb1]
    have hc2_val : (Nat.centralBinom (m + 2) : ℚ) =
        4 * (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) /
          (((m : ℚ) + 1) * ((m : ℚ) + 2)) := by
      rw [eq_div_iff (mul_ne_zero hm1 hm2)]
      calc (Nat.centralBinom (m + 2) : ℚ) * (((m : ℚ) + 1) * ((m : ℚ) + 2))
          = ((m : ℚ) + 1) * ((Nat.centralBinom (m + 2) : ℚ) * ((m : ℚ) + 2)) := by ring
        _ = ((m : ℚ) + 1) * (2 * (2 * (m : ℚ) + 3) * (Nat.centralBinom (m + 1) : ℚ)) := by
            rw [hcb2']
        _ = 2 * (2 * (m : ℚ) + 3) * ((Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1)) := by ring
        _ = 4 * (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
            rw [hcb1]; ring
    rw [h4m2, h4m1, hc2_val, hc1_val]
    field_simp [hm1, hm2, h4m]
    ring
  ext n
  rw [PowerSeries.coeff_ofNat_mul]
  change 2 * PowerSeries.coeff n g = PowerSeries.coeff n r
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · dsimp only [g, r]
      simp only [sq, map_add, invOneSubNatX_eq, PowerSeries.coeff_mk, Nat.cast_one, one_pow,
        formalHypergeometric2F1_def, Nat.centralBinom,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      norm_num [ordinaryHypergeometricCoefficient, Nat.choose]
    · dsimp only [g, r]
      simp only [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        map_add, invOneSubNatX_eq, PowerSeries.coeff_mk,
        Nat.cast_one, one_pow, formalHypergeometric2F1_def, Nat.centralBinom]
      norm_num [ordinaryHypergeometricCoefficient, Nat.choose]
    · have h1 := hg_rec (m + 2) (by omega)
      have h2 := hr_rec (m + 2) (by omega)
      dsimp only at h1
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h1 h2
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hlead : 2 * ((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) + (1 / 2 : ℚ) - 1) *
          (((m + 2 : ℕ) : ℚ) + 2 * (1 / 2 : ℚ) - 2) ≠ 0 := by
        push_cast; ring_nf; positivity
      apply mul_left_cancel₀ hlead
      linear_combination 2 * h1 - h2 +
        (chaundyVidunasPoly (1 / 4) (3 / 4) (1 / 2)).eval (((m + 2 : ℕ) : ℚ) - 1) * ih1 -
        2 * (((m + 2 : ℕ) : ℚ) + (1 / 4 : ℚ) + (3 / 4 : ℚ) - 2) *
          (((m + 2 : ℕ) : ℚ) + 2 * (1 / 4 : ℚ) - 2) *
          (((m + 2 : ℕ) : ℚ) + 2 * (3 / 4 : ℚ) - 2) * ih0

/-- The $m$-th Catalan number $C_m = \frac{1}{m + 1}\binom{2m}{m} \in \mathbb{N}$. -/
def catalanNum (m : ℕ) : ℕ :=
  Nat.centralBinom m / (m + 1)

/-- **Quadratic Schwarz identity for Row `#11` (Theorem 5.1)**:
${}_2F_1(\tfrac{1}{4}, \tfrac{3}{4}; \tfrac{3}{2}; z)^2 =
\sum_{m \ge 0} C_m \left(\frac{z}{4}\right)^m$. -/
theorem schwarz_row11_sq :
    formalHypergeometric2F1 (1 / 4) (3 / 4) (3 / 2) ^ 2 =
      PowerSeries.mk fun m ↦ (catalanNum m : ℚ) / (4 : ℚ) ^ m := by
  let g : PowerSeries ℚ := formalHypergeometric2F1 (1 / 4) (3 / 4) (3 / 2) ^ 2
  let r : PowerSeries ℚ := PowerSeries.mk fun m ↦ (catalanNum m : ℚ) / (4 : ℚ) ^ m
  have hg_rec := @gauss_square_coeff_recurrence ℚ _ _ (1 / 4) (3 / 4) (3 / 2)
    (fun _ ↦ by positivity)
  have hcat_mul : ∀ k : ℕ,
      (catalanNum (k + 1) : ℚ) * ((k : ℚ) + 2) =
        2 * (2 * (k : ℚ) + 1) * (catalanNum k : ℚ) := by
    intro k
    have h1 : (catalanNum k : ℚ) * ((k : ℚ) + 1) = (Nat.centralBinom k : ℚ) := by
      have hd := Nat.succ_dvd_centralBinom k
      have heq : (k + 1) * catalanNum k = Nat.centralBinom k := Nat.mul_div_cancel' hd
      exact_mod_cast (by linarith : catalanNum k * (k + 1) = Nat.centralBinom k)
    have h2 : (catalanNum (k + 1) : ℚ) * ((k : ℚ) + 2) = (Nat.centralBinom (k + 1) : ℚ) := by
      have hd := Nat.succ_dvd_centralBinom (k + 1)
      have heq : (k + 2) * catalanNum (k + 1) = Nat.centralBinom (k + 1) := Nat.mul_div_cancel' hd
      exact_mod_cast (by linarith : catalanNum (k + 1) * (k + 2) = Nat.centralBinom (k + 1))
    have hcb := centralBinom_succ_mul_local k
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk1
    calc ((k : ℚ) + 1) * ((catalanNum (k + 1) : ℚ) * ((k : ℚ) + 2))
        = (Nat.centralBinom (k + 1) : ℚ) * ((k : ℚ) + 1) := by rw [h2]; ring
      _ = 2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := hcb
      _ = ((k : ℚ) + 1) * (2 * (2 * (k : ℚ) + 1) * (catalanNum k : ℚ)) := by
          rw [← h1]; ring
  have hr_rec : ∀ n : ℕ, 2 ≤ n →
      2 * (n : ℚ) * ((n : ℚ) + (3 / 2 : ℚ) - 1) * ((n : ℚ) + 2 * (3 / 2 : ℚ) - 2) *
          PowerSeries.coeff n r -
        (chaundyVidunasPoly (1 / 4) (3 / 4) (3 / 2)).eval ((n : ℚ) - 1) *
          PowerSeries.coeff (n - 1) r +
        2 * ((n : ℚ) + (1 / 4 : ℚ) + (3 / 4 : ℚ) - 2) *
          ((n : ℚ) + 2 * (1 / 4 : ℚ) - 2) * ((n : ℚ) + 2 * (3 / 4 : ℚ) - 2) *
          PowerSeries.coeff (n - 2) r = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, show 2 + m = m + 2 by omega]
    simp only [r, PowerSeries.coeff_mk, chaundyVidunasPoly_eq, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    have hc1 := hcat_mul m
    have hc2 := hcat_mul (m + 1)
    rw [show m + 1 + 1 = m + 2 by omega] at hc2
    push_cast at hc1 hc2 ⊢
    have hc2' : (catalanNum (m + 2) : ℚ) * ((m : ℚ) + 3) =
        2 * (2 * (m : ℚ) + 3) * (catalanNum (m + 1) : ℚ) := by linear_combination hc2
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℚ) + 3 ≠ 0 := by positivity
    have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4m1 : (4 : ℚ) ^ (m + 1) = 4 * (4 : ℚ) ^ m := by rw [pow_succ]; ring
    have h4m2 : (4 : ℚ) ^ (m + 2) = 16 * (4 : ℚ) ^ m := by rw [pow_succ, pow_succ]; ring
    have hcat1_val : (catalanNum (m + 1) : ℚ) =
        2 * (2 * (m : ℚ) + 1) * (catalanNum m : ℚ) / ((m : ℚ) + 2) := by
      rw [eq_div_iff hm2]; linarith [hc1]
    have hcat2_val : (catalanNum (m + 2) : ℚ) =
        4 * (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 1) * (catalanNum m : ℚ) /
          (((m : ℚ) + 2) * ((m : ℚ) + 3)) := by
      rw [eq_div_iff (mul_ne_zero hm2 hm3)]
      calc (catalanNum (m + 2) : ℚ) * (((m : ℚ) + 2) * ((m : ℚ) + 3))
          = ((m : ℚ) + 2) * ((catalanNum (m + 2) : ℚ) * ((m : ℚ) + 3)) := by ring
        _ = ((m : ℚ) + 2) * (2 * (2 * (m : ℚ) + 3) * (catalanNum (m + 1) : ℚ)) := by
            rw [hc2']
        _ = 2 * (2 * (m : ℚ) + 3) * ((catalanNum (m + 1) : ℚ) * ((m : ℚ) + 2)) := by ring
        _ = 4 * (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 1) * (catalanNum m : ℚ) := by
            rw [hc1]; ring
    rw [h4m2, h4m1, hcat2_val, hcat1_val]
    field_simp [hm2, hm3, h4m]
    ring
  ext n
  change PowerSeries.coeff n g = PowerSeries.coeff n r
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · dsimp only [g, r]
      simp only [sq, PowerSeries.coeff_mk, formalHypergeometric2F1_def,
        catalanNum, Nat.centralBinom,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      norm_num [ordinaryHypergeometricCoefficient, Nat.choose]
    · dsimp only [g, r]
      simp only [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        PowerSeries.coeff_mk, formalHypergeometric2F1_def,
        catalanNum, Nat.centralBinom]
      norm_num [ordinaryHypergeometricCoefficient, Nat.choose]
    · have h1 := hg_rec (m + 2) (by omega)
      have h2 := hr_rec (m + 2) (by omega)
      dsimp only at h1
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h1 h2
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hlead : 2 * ((m + 2 : ℕ) : ℚ) * (((m + 2 : ℕ) : ℚ) + (3 / 2 : ℚ) - 1) *
          (((m + 2 : ℕ) : ℚ) + 2 * (3 / 2 : ℚ) - 2) ≠ 0 := by
        push_cast; ring_nf; positivity
      apply mul_left_cancel₀ hlead
      linear_combination h1 - h2 +
        (chaundyVidunasPoly (1 / 4) (3 / 4) (3 / 2)).eval (((m + 2 : ℕ) : ℚ) - 1) * ih1 -
        2 * (((m + 2 : ℕ) : ℚ) + (1 / 4 : ℚ) + (3 / 4 : ℚ) - 2) *
          (((m + 2 : ℕ) : ℚ) + 2 * (1 / 4 : ℚ) - 2) *
          (((m + 2 : ℕ) : ℚ) + 2 * (3 / 4 : ℚ) - 2) * ih0

/-- **Clausen reduction for Row `#15` (Theorem 5.1)**:
$A_{15}(x) = {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; 16x(1 - 4x))^2 =
{}_3F_2(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}; 1, 1; 64x(1 - 4x)(1 - 8x)^2)$. -/
theorem belyiScanSeries_row15_eq_3F2 :
    belyiScanSeries .row15 =
      PowerSeries.subst (64 * PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X) ^ 2)
        (formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) (![1, 1] : Fin 2 → ℚ)) := by
  let u : PowerSeries ℚ := belyiScanPullback .row15
  let v : PowerSeries ℚ := 4 * PowerSeries.X * (1 - PowerSeries.X)
  have hu : PowerSeries.HasSubst u := belyiScanPullback_hasSubst .row15
  have hv : PowerSeries.HasSubst v :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [v])
  have hsq_subst :
      (PowerSeries.subst u (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1)) ^ 2 =
        PowerSeries.subst u ((formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2) := by
    rw [sq, sq, PowerSeries.subst_mul (ha := hu)]
  have hcomp : PowerSeries.subst u v =
      64 * PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X) ^ 2 := by
    have hc4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc4m : MvPowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    dsimp only [v]
    rw [hc4, PowerSeries.subst_mul (ha := hu), PowerSeries.subst_mul (ha := hu),
      PowerSeries.subst_C 4, PowerSeries.subst_X hu, PowerSeries.subst_sub hu,
      hc1, PowerSeries.subst_C 1, PowerSeries.subst_X hu]
    simp only [hc4m, hc1m, ← hc4, ← hc1]
    simp only [u, belyiScanPullback_eq]
    ring
  simp only [belyiScanSeries_eq, belyiScanParams_eq]
  rw [hsq_subst, ← clausen_formal_identity, PowerSeries.subst_comp_subst_apply hv hu, hcomp]

private theorem row15_3F2_coeff_formula (m : ℕ) :
    PowerSeries.coeff m
        (formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) (![1, 1] : Fin 2 → ℚ)) *
        (64 : ℚ) ^ m = ((Nat.centralBinom m : ℚ) ^ 3) := by
  let a : Fin 3 → ℚ := ![1 / 2, 1 / 2, 1 / 2]
  let b : Fin 2 → ℚ := ![1, 1]
  change PowerSeries.coeff m (formalHypergeometric3F2 a b) * (64 : ℚ) ^ m =
    ((Nat.centralBinom m : ℚ) ^ 3)
  induction m with
  | zero =>
    simp [formalHypergeometric3F2_def, Hypergeometric.generalizedCoeff_def, Nat.centralBinom]
  | succ m ih =>
    have hcoeff_succ : PowerSeries.coeff (m + 1) (formalHypergeometric3F2 a b) =
        Hypergeometric.generalizedCoeff a b 1 (m + 1) := by
      simp [formalHypergeometric3F2_def]
    have hcoeff_m : PowerSeries.coeff m (formalHypergeometric3F2 a b) =
        Hypergeometric.generalizedCoeff a b 1 m := by
      simp [formalHypergeometric3F2_def]
    have hstep : Hypergeometric.generalizedCoeff a b 1 (m + 1) =
        (((1 / 2 : ℚ) + (m : ℚ)) ^ 3 / ((m : ℚ) + 1) ^ 3) *
          Hypergeometric.generalizedCoeff a b 1 m := by
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpoch1 : ∀ x : ℚ, (ascPochhammer ℚ (m + 1)).eval x =
          (ascPochhammer ℚ m).eval x * (x + (m : ℚ)) := fun x ↦ ascPochhammer_succ_eval m x
      simp only [a, b, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one, hfac, hpoch1]
      field_simp [hm1, hfac_ne]
      ring
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hcb := centralBinom_succ_mul_local m
    rw [hcoeff_succ, hstep, ← hcoeff_m]
    calc (((1 / 2 : ℚ) + (m : ℚ)) ^ 3 / ((m : ℚ) + 1) ^ 3) *
          PowerSeries.coeff m (formalHypergeometric3F2 a b) * (64 : ℚ) ^ (m + 1)
        = (8 * (2 * (m : ℚ) + 1) ^ 3 / ((m : ℚ) + 1) ^ 3) *
            (PowerSeries.coeff m (formalHypergeometric3F2 a b) * (64 : ℚ) ^ m) := by
          rw [pow_succ]; field_simp [hm1]; ring
      _ = (8 * (2 * (m : ℚ) + 1) ^ 3 / ((m : ℚ) + 1) ^ 3) * ((Nat.centralBinom m : ℚ) ^ 3) := by
          rw [ih]
      _ = ((2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ)) ^ 3) / ((m : ℚ) + 1) ^ 3 := by
          ring
      _ = (((Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1)) ^ 3) / ((m : ℚ) + 1) ^ 3 := by
          rw [hcb]
      _ = (Nat.centralBinom (m + 1) : ℚ) ^ 3 := by
          field_simp [hm1]

/-- **Theorem 5.1**: for each of the $11$ rows of Table 3,
the generating function $A_r(x) = {}_2F_1(a, b; c; \phi_r(\lambda_r x))^2$ has integer power-series
coefficients ($A_r(x) \in \mathbb{Z}\llbracket x\rrbracket$). -/
theorem belyiScan_integrality (r : BelyiScanRowId) :
    IsIntPowerSeries (belyiScanSeries r) := by
  have hu4_int : IsIntPowerSeries (PowerSeries.X * invOneSubNatX 4 ^ 2) :=
    IsIntPowerSeries.X.mul ((IsIntPowerSeries.invOneSubNatX 4).pow 2)
  have hu4_0 : PowerSeries.coeff 0 (PowerSeries.X * invOneSubNatX 4 ^ 2) = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hu27_int : IsIntPowerSeries (PowerSeries.X * invOneSubNatX 4 ^ 3) :=
    IsIntPowerSeries.X.mul ((IsIntPowerSeries.invOneSubNatX 4).pow 3)
  have hu27_0 : PowerSeries.coeff 0 (PowerSeries.X * invOneSubNatX 4 ^ 3) = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hc16 : (16 : PowerSeries ℚ) = PowerSeries.C 16 := rfl
  have hc27 : (27 : PowerSeries ℚ) = PowerSeries.C 27 := rfl
  have hc4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
  have hc108 : (108 : PowerSeries ℚ) = PowerSeries.C 108 := rfl
  have hc64 : (64 : PowerSeries ℚ) = PowerSeries.C 64 := rfl
  cases r with
  | row2 =>
    have h1 : IsIntPowerSeries
        (PowerSeries.subst (belyiScanPullback .row2)
          (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2) 2)) := by
      have hpb : belyiScanPullback .row2 =
          PowerSeries.C (16 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 2) := by
        rw [belyiScanPullback_eq, hc16]; ring
      rw [hpb]
      refine IsIntPowerSeries.subst_scaled hu4_int hu4_0 (fun m ↦ ?_)
      refine ⟨((Nat.choose (2 * m) m - Nat.choose (2 * m) (m + 1)) * Nat.centralBinom m : ℕ), ?_⟩
      simpa [formalHypergeometric2F1_def] using row2_coeff_formula m
    have hsq : belyiScanSeries .row2 =
        (PowerSeries.subst (belyiScanPullback .row2)
          (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2) 2)) ^ 2 := rfl
    rw [hsq, sq]
    exact IsIntPowerSeries.mul h1 h1
  | row3 =>
    have h1 : IsIntPowerSeries
        (PowerSeries.subst (belyiScanPullback .row3)
          (formalHypergeometric2F1 (1 / 6 : ℚ) (2 / 3) (3 / 2))) := by
      have hpb : belyiScanPullback .row3 =
          PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
        rw [belyiScanPullback_eq, hc27]; ring
      rw [hpb]
      refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
      rcases two_mul_add_one_factorial_dvd_row3 m with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      have h27 : (((27 : ℕ) : ℤ) : ℚ) = (27 : ℚ) := by norm_num
      rw [formalHypergeometric2F1_def]
      rw [PowerSeries.coeff_mk, h27, row3_coeff_formula m]
      have hkQ : (3 : ℚ) ^ m * (prodThreeSub 2 (2 * m) : ℚ) =
          ((2 * m + 1).factorial : ℚ) * (k : ℚ) := by exact_mod_cast hk
      have hfac_ne : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hkQ, mul_div_cancel_left₀ _ hfac_ne, Int.cast_natCast]
    have hsq : belyiScanSeries .row3 =
        (PowerSeries.subst (belyiScanPullback .row3)
          (formalHypergeometric2F1 (1 / 6 : ℚ) (2 / 3) (3 / 2))) ^ 2 := rfl
    rw [hsq, sq]
    exact IsIntPowerSeries.mul h1 h1
  | row4 =>
    have h1 : IsIntPowerSeries
        (PowerSeries.subst (belyiScanPullback .row4)
          (formalHypergeometric2F1 (1 / 3 : ℚ) (1 / 3) 1)) := by
      have hpb : belyiScanPullback .row4 =
          PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
        rw [belyiScanPullback_eq, hc27]; ring
      rw [hpb]
      refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
      have hdvd1 := factorial_dvd_three_pow_mul_prodThreeSub (by decide : 2 ≤ 2) m
      have hdvd2 : (m.factorial) ^ 2 ∣ 3 ^ m * (prodThreeSub 2 m) ^ 2 := by
        calc (m.factorial) ^ 2
            ∣ (3 ^ (m / 2) * prodThreeSub 2 m) ^ 2 := pow_dvd_pow_of_dvd hdvd1 2
          _ = 3 ^ (2 * (m / 2)) * (prodThreeSub 2 m) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
          _ ∣ 3 ^ m * (prodThreeSub 2 m) ^ 2 :=
              Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega)) _
      rcases hdvd2 with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      have h27 : (((27 : ℕ) : ℤ) : ℚ) = (27 : ℚ) := by norm_num
      rw [formalHypergeometric2F1_def]
      rw [PowerSeries.coeff_mk, h27, row4_coeff_formula m]
      have hkQ : (3 : ℚ) ^ m * (prodThreeSub 2 m : ℚ) ^ 2 =
          ((m.factorial : ℚ) ^ 2) * (k : ℚ) := by exact_mod_cast hk
      have hfac_ne : ((m.factorial : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [hkQ, mul_div_cancel_left₀ _ hfac_ne, Int.cast_natCast]
    have hsq : belyiScanSeries .row4 =
        (PowerSeries.subst (belyiScanPullback .row4)
          (formalHypergeometric2F1 (1 / 3 : ℚ) (1 / 3) 1)) ^ 2 := rfl
    rw [hsq, sq]
    exact IsIntPowerSeries.mul h1 h1
  | row14 =>
    have h1 : IsIntPowerSeries
        (PowerSeries.subst (belyiScanPullback .row14)
          (formalHypergeometric2F1 (2 / 3 : ℚ) (2 / 3) 1)) := by
      have hpb : belyiScanPullback .row14 =
          PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
        rw [belyiScanPullback_eq, hc27]; ring
      rw [hpb]
      refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
      have hdvd1 := factorial_dvd_three_pow_mul_prodThreeSub (by decide : 1 ≤ 2) m
      have hdvd2 : (m.factorial) ^ 2 ∣ 3 ^ m * (prodThreeSub 1 m) ^ 2 := by
        calc (m.factorial) ^ 2
            ∣ (3 ^ (m / 2) * prodThreeSub 1 m) ^ 2 := pow_dvd_pow_of_dvd hdvd1 2
          _ = 3 ^ (2 * (m / 2)) * (prodThreeSub 1 m) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
          _ ∣ 3 ^ m * (prodThreeSub 1 m) ^ 2 :=
              Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega)) _
      rcases hdvd2 with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      have h27 : (((27 : ℕ) : ℤ) : ℚ) = (27 : ℚ) := by norm_num
      rw [formalHypergeometric2F1_def]
      rw [PowerSeries.coeff_mk, h27, row14_coeff_formula m]
      have hkQ : (3 : ℚ) ^ m * (prodThreeSub 1 m : ℚ) ^ 2 =
          ((m.factorial : ℚ) ^ 2) * (k : ℚ) := by exact_mod_cast hk
      have hfac_ne : ((m.factorial : ℚ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [hkQ, mul_div_cancel_left₀ _ hfac_ne, Int.cast_natCast]
    have hsq : belyiScanSeries .row14 =
        (PowerSeries.subst (belyiScanPullback .row14)
          (formalHypergeometric2F1 (2 / 3 : ℚ) (2 / 3) 1)) ^ 2 := rfl
    rw [hsq, sq]
    exact IsIntPowerSeries.mul h1 h1
  | row10 =>
    have h1 : IsIntPowerSeries
        (PowerSeries.subst (belyiScanPullback .row10)
          (formalHypergeometric2F1 (1 / 3 : ℚ) (2 / 3) (3 / 2))) := by
      have hpb : belyiScanPullback .row10 =
          PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
        rw [belyiScanPullback_eq, hc27]; ring
      rw [hpb]
      refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
      refine ⟨(4 ^ m * (3 * Nat.choose (3 * m) m - 2 * Nat.choose (3 * m + 1) m) : ℕ), ?_⟩
      simpa [formalHypergeometric2F1_def] using row10_coeff_formula m
    have hsq : belyiScanSeries .row10 =
        (PowerSeries.subst (belyiScanPullback .row10)
          (formalHypergeometric2F1 (1 / 3 : ℚ) (2 / 3) (3 / 2))) ^ 2 := rfl
    rw [hsq, sq]
    exact IsIntPowerSeries.mul h1 h1
  | row12 =>
    have h1 : IsIntPowerSeries
        (PowerSeries.subst (belyiScanPullback .row12)
          (formalHypergeometric2F1 (1 / 3 : ℚ) (2 / 3) 1)) := by
      have hpb : belyiScanPullback .row12 =
          PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
        rw [belyiScanPullback_eq, hc27]; ring
      rw [hpb]
      refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
      refine ⟨(Nat.choose (3 * m) (2 * m) * Nat.choose (2 * m) m : ℕ), ?_⟩
      simpa [formalHypergeometric2F1_def] using row12_coeff_formula m
    have hsq : belyiScanSeries .row12 =
        (PowerSeries.subst (belyiScanPullback .row12)
          (formalHypergeometric2F1 (1 / 3 : ℚ) (2 / 3) 1)) ^ 2 := rfl
    rw [hsq, sq]
    exact IsIntPowerSeries.mul h1 h1
  | row5 =>
    have hpb : belyiScanPullback .row5 =
        PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
      rw [belyiScanPullback_eq, hc27]; ring
    have hu5 : PowerSeries.HasSubst (belyiScanPullback .row5) := belyiScanPullback_hasSubst .row5
    have hsq5 : (PowerSeries.subst (belyiScanPullback .row5)
        (formalHypergeometric2F1 (1 / 6 : ℚ) (1 / 2) (1 / 2))) ^ 2 =
        PowerSeries.subst (belyiScanPullback .row5) (binomialNegSeries (1 / 3)) := by
      rw [sq, ← PowerSeries.subst_mul (ha := hu5), ← sq]
      change PowerSeries.subst (belyiScanPullback .row5) (binomialNegSeries (1 / 6) ^ 2) = _
      rw [binomialNegSeries_sq, show 2 * (1 / 6 : ℚ) = 1 / 3 by norm_num]
    simp only [belyiScanSeries_eq, belyiScanParams_eq]
    rw [hsq5, hpb]
    refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
    have hdvd1 := factorial_dvd_three_pow_mul_prodThreeSub (by decide : 2 ≤ 2) m
    have hdvd : m.factorial ∣ 9 ^ m * prodThreeSub 2 m := by
      calc m.factorial ∣ 3 ^ (m / 2) * prodThreeSub 2 m := hdvd1
        _ ∣ 3 ^ (2 * m) * prodThreeSub 2 m :=
            Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega)) _
        _ = 9 ^ m * prodThreeSub 2 m := by rw [pow_mul]; norm_num
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have h27 : (((27 : ℕ) : ℤ) : ℚ) = (27 : ℚ) := by norm_num
    rw [h27, row5_coeff_formula m]
    have hkQ : (9 : ℚ) ^ m * (prodThreeSub 2 m : ℚ) = (m.factorial : ℚ) * (k : ℚ) := by
      exact_mod_cast hk
    have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hkQ, mul_div_cancel_left₀ _ hfac_ne, Int.cast_natCast]
  | row13 =>
    have hpb : belyiScanPullback .row13 =
        PowerSeries.C (27 : ℚ) * (PowerSeries.X * invOneSubNatX 4 ^ 3) := by
      rw [belyiScanPullback_eq, hc27]; ring
    have hu13 : PowerSeries.HasSubst (belyiScanPullback .row13) := belyiScanPullback_hasSubst .row13
    have hsq13 : (PowerSeries.subst (belyiScanPullback .row13)
        (formalHypergeometric2F1 (1 / 3 : ℚ) (1 / 2) (1 / 2))) ^ 2 =
        PowerSeries.subst (belyiScanPullback .row13) (binomialNegSeries (2 / 3)) := by
      rw [sq, ← PowerSeries.subst_mul (ha := hu13), ← sq]
      change PowerSeries.subst (belyiScanPullback .row13) (binomialNegSeries (1 / 3) ^ 2) = _
      rw [binomialNegSeries_sq, show 2 * (1 / 3 : ℚ) = 2 / 3 by norm_num]
    simp only [belyiScanSeries_eq, belyiScanParams_eq]
    rw [hsq13, hpb]
    refine IsIntPowerSeries.subst_scaled hu27_int hu27_0 (fun m ↦ ?_)
    have hdvd1 := factorial_dvd_three_pow_mul_prodThreeSub (by decide : 1 ≤ 2) m
    have hdvd : m.factorial ∣ 9 ^ m * prodThreeSub 1 m := by
      calc m.factorial ∣ 3 ^ (m / 2) * prodThreeSub 1 m := hdvd1
        _ ∣ 3 ^ (2 * m) * prodThreeSub 1 m :=
            Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 3 (by omega)) _
        _ = 9 ^ m * prodThreeSub 1 m := by rw [pow_mul]; norm_num
    rcases hdvd with ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    have h27 : (((27 : ℕ) : ℤ) : ℚ) = (27 : ℚ) := by norm_num
    rw [h27, row13_coeff_formula m]
    have hkQ : (9 : ℚ) ^ m * (prodThreeSub 1 m : ℚ) = (m.factorial : ℚ) * (k : ℚ) := by
      exact_mod_cast hk
    have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hkQ, mul_div_cancel_left₀ _ hfac_ne, Int.cast_natCast]
  | row9 =>
    let u9 : PowerSeries ℚ := PowerSeries.X * invOneSubNatX 1 ^ 2
    have hu9_int : IsIntPowerSeries u9 :=
      IsIntPowerSeries.X.mul ((IsIntPowerSeries.invOneSubNatX 1).pow 2)
    have hu9_0 : PowerSeries.coeff 0 u9 = 0 := by
      simp [u9, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hpb : belyiScanPullback .row9 = PowerSeries.C (4 : ℚ) * u9 := by
      simp only [belyiScanPullback_eq, u9]; rw [hc4]; ring
    have hu9_sub : PowerSeries.HasSubst (belyiScanPullback .row9) :=
      belyiScanPullback_hasSubst .row9
    have hsq9 : 2 * belyiScanSeries .row9 =
        PowerSeries.subst (PowerSeries.C (4 : ℚ) * u9) (invOneSubNatX 1) +
          PowerSeries.subst (PowerSeries.C (4 : ℚ) * u9)
            (PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m) := by
      simp only [belyiScanSeries_eq, belyiScanParams_eq]
      rw [sq, ← PowerSeries.subst_mul (ha := hu9_sub), ← sq, two_mul,
        ← PowerSeries.subst_add hu9_sub, ← two_mul, schwarz_row9_sq,
        PowerSeries.subst_add hu9_sub, hpb]
    have hS1 : IsIntPowerSeries
        (PowerSeries.subst (PowerSeries.C (4 : ℚ) * u9) (invOneSubNatX 1)) := by
      refine IsIntPowerSeries.subst_scaled hu9_int hu9_0 (fun m ↦ ?_)
      refine ⟨(4 : ℤ) ^ m, ?_⟩
      simp [invOneSubNatX_eq]
    have hS2 : IsIntPowerSeries
        (PowerSeries.subst (PowerSeries.C (4 : ℚ) * u9)
          (PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m)) := by
      refine IsIntPowerSeries.subst_scaled hu9_int hu9_0 (fun m ↦ ?_)
      refine ⟨(Nat.centralBinom m : ℤ), ?_⟩
      simp only [PowerSeries.coeff_mk]
      have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h4m]
      norm_cast
      ring
    rcases hS1 with ⟨A1, hA1⟩
    rcases hS2 with ⟨A2, hA2⟩
    have hcoeff_even : ∀ n : ℕ, ∃ c : ℤ, PowerSeries.coeff n (belyiScanSeries .row9) = (c : ℚ) := by
      intro n
      have hn := congrArg (PowerSeries.coeff n) hsq9
      rw [PowerSeries.coeff_ofNat_mul, map_add, hA1, hA2, PowerSeries.coeff_map,
        PowerSeries.coeff_map] at hn
      cases n with
      | zero =>
        have h0 : PowerSeries.coeff 0 (belyiScanSeries .row9) = 1 := by
          rw [← belyiScanCoeff_eq_coeff]
          norm_num [belyiScanCoeff_eq, belyiScanCoeffList_eq, belyiScanParams_eq, truncMul_eq,
            truncSubst_eq, belyiScanPullbackList_eq, computableHypergeomCoeff_zero_eq]
        exact ⟨1, by simp [h0]⟩
      | succ k =>
        have hev1 : Even (PowerSeries.coeff (k + 1) A1) := by
          have hc1 := congrArg (PowerSeries.coeff (k + 1)) hA1
          rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' (by rw [← hpb]; exact hu9_sub),
            finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 2))] at hc1
          · rw [← Finset.add_sum_erase (Finset.range (k + 2)) _
              (Finset.mem_range.mpr (by omega : 0 < k + 2))] at hc1
            have h0term : PowerSeries.coeff 0 (invOneSubNatX 1) •
                PowerSeries.coeff (k + 1) ((PowerSeries.C (4 : ℚ) * u9) ^ 0) = 0 := by
              simp [PowerSeries.coeff_one]
            rw [h0term, zero_add] at hc1
            simp only [eq_intCast] at hc1
            rcases hu9_int with ⟨u9Z, hu9Z⟩
            have hsumZ : ((PowerSeries.coeff (k + 1) A1 : ℤ) : ℚ) =
                ((∑ m ∈ (Finset.range (k + 2)).erase 0,
                  2 * (2 * (4 : ℤ) ^ (m - 1) * PowerSeries.coeff (k + 1) (u9Z ^ m)) : ℤ) : ℚ) := by
              rw [← hc1, Int.cast_sum]
              apply Finset.sum_congr rfl
              intro m hm
              have hm_ne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
              obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
              rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
              simp only [smul_eq_mul, invOneSubNatX_eq, PowerSeries.coeff_mk, Nat.cast_one, one_pow,
                one_mul, mul_pow, hu9Z, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
              have hpow : (PowerSeries.C (4 : ℚ)) ^ (m' + 1) *
                  PowerSeries.map (Int.castRingHom ℚ) u9Z ^ (m' + 1) =
                  PowerSeries.C ((4 : ℚ) ^ (m' + 1)) *
                    PowerSeries.map (Int.castRingHom ℚ) (u9Z ^ (m' + 1)) := by
                rw [← RingHom.map_pow PowerSeries.C (4 : ℚ) (m' + 1),
                  ← RingHom.map_pow (PowerSeries.map (Int.castRingHom ℚ)) u9Z (m' + 1)]
              rw [hpow]
              simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, pow_succ', eq_intCast]
              ring
            have hZ := Int.cast_injective hsumZ
            rw [hZ, ← Finset.mul_sum]
            exact even_two_mul _
          · intro m hm
            rw [Function.mem_support, smul_eq_mul] at hm
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hlt
            push Not at hlt
            have h0 : PowerSeries.coeff 0 (PowerSeries.C (4 : ℚ) * u9) = 0 := by
              rw [PowerSeries.coeff_C_mul, hu9_0, mul_zero]
            rw [coeff_pow_eq_zero_of_coeff_zero' h0 (by omega : k + 1 < m), mul_zero] at hm
            exact hm rfl
        have hev2 : Even (PowerSeries.coeff (k + 1) A2) := by
          have hc2 := congrArg (PowerSeries.coeff (k + 1)) hA2
          rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' (by rw [← hpb]; exact hu9_sub),
            finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 2))] at hc2
          · rw [← Finset.add_sum_erase (Finset.range (k + 2)) _
              (Finset.mem_range.mpr (by omega : 0 < k + 2))] at hc2
            have h0term : PowerSeries.coeff 0
                (PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m) •
                PowerSeries.coeff (k + 1) ((PowerSeries.C (4 : ℚ) * u9) ^ 0) = 0 := by
              simp [PowerSeries.coeff_one]
            rw [h0term, zero_add] at hc2
            simp only [eq_intCast] at hc2
            rcases hu9_int with ⟨u9Z, hu9Z⟩
            have hsumZ : ((PowerSeries.coeff (k + 1) A2 : ℤ) : ℚ) =
                ((∑ m ∈ (Finset.range (k + 2)).erase 0,
                  2 * ((Nat.choose (2 * (m - 1) + 1) (m - 1) : ℤ) *
                    PowerSeries.coeff (k + 1) (u9Z ^ m)) : ℤ) : ℚ) := by
              rw [← hc2, Int.cast_sum]
              apply Finset.sum_congr rfl
              intro m hm
              have hm_ne0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
              obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
              rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
              simp only [smul_eq_mul, PowerSeries.coeff_mk, mul_pow, hu9Z,
                Int.cast_mul, Int.cast_ofNat]
              have hpow : (PowerSeries.C (4 : ℚ)) ^ (m' + 1) *
                  PowerSeries.map (Int.castRingHom ℚ) u9Z ^ (m' + 1) =
                  PowerSeries.C ((4 : ℚ) ^ (m' + 1)) *
                    PowerSeries.map (Int.castRingHom ℚ) (u9Z ^ (m' + 1)) := by
                rw [← RingHom.map_pow PowerSeries.C (4 : ℚ) (m' + 1),
                  ← RingHom.map_pow (PowerSeries.map (Int.castRingHom ℚ)) u9Z (m' + 1)]
              rw [hpow]
              simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, eq_intCast]
              have h4m : (4 : ℚ) ^ (m' + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
              have hcb_even : (Nat.centralBinom (m' + 1) : ℚ) =
                  2 * (Nat.choose (2 * m' + 1) m' : ℚ) := by
                have hcb : Nat.centralBinom (m' + 1) = Nat.choose (2 * m' + 1 + 1) (m' + 1) := by
                  dsimp only [Nat.centralBinom]; congr 1
                have hsymm : Nat.choose (2 * m' + 1) (m' + 1) = Nat.choose (2 * m' + 1) m' := by
                  rw [← Nat.choose_symm (by omega : m' + 1 ≤ 2 * m' + 1)]
                  congr 1; omega
                rw [hcb, Nat.choose_succ_succ, hsymm, Nat.cast_add]
                ring
              field_simp [h4m]
              rw [hcb_even]
              push_cast
              ring
            have hZ := Int.cast_injective hsumZ
            rw [hZ, ← Finset.mul_sum]
            exact even_two_mul _
          · intro m hm
            rw [Function.mem_support, smul_eq_mul] at hm
            rw [Finset.mem_coe, Finset.mem_range]
            by_contra hlt
            push Not at hlt
            have h0 : PowerSeries.coeff 0 (PowerSeries.C (4 : ℚ) * u9) = 0 := by
              rw [PowerSeries.coeff_C_mul, hu9_0, mul_zero]
            rw [coeff_pow_eq_zero_of_coeff_zero' h0 (by omega : k + 1 < m), mul_zero] at hm
            exact hm rfl
        rcases hev1 with ⟨c1, hc1⟩
        rcases hev2 with ⟨c2, hc2⟩
        refine ⟨c1 + c2, ?_⟩
        rw [hc1, hc2, ← two_mul, ← two_mul] at hn
        simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_add] at hn ⊢
        linarith
    exact (isIntPowerSeries_iff_coeff _).mpr hcoeff_even
  | row11 =>
    let u11 : PowerSeries ℚ := 27 * PowerSeries.X * invOneSubNatX 16 ^ 3
    have hu11_int : IsIntPowerSeries u11 :=
      (IsIntPowerSeries.C_int 27 |>.mul IsIntPowerSeries.X).mul
        ((IsIntPowerSeries.invOneSubNatX 16).pow 3)
    have hu11_0 : PowerSeries.coeff 0 u11 = 0 := by
      simp [u11, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hpb : belyiScanPullback .row11 = PowerSeries.C (4 : ℚ) * u11 := by
      have h108_eq : PowerSeries.C (108 : ℚ) = PowerSeries.C 4 * PowerSeries.C 27 := by
        rw [← map_mul]; norm_num
      simp only [belyiScanPullback_eq, u11]
      rw [hc27, hc108, h108_eq]
      ring
    have hu11_sub : PowerSeries.HasSubst (belyiScanPullback .row11) :=
      belyiScanPullback_hasSubst .row11
    simp only [belyiScanSeries_eq, belyiScanParams_eq]
    rw [sq, ← PowerSeries.subst_mul (ha := hu11_sub), ← sq, schwarz_row11_sq, hpb]
    refine IsIntPowerSeries.subst_scaled hu11_int hu11_0 (fun m ↦ ?_)
    refine ⟨(catalanNum m : ℤ), ?_⟩
    simp only [PowerSeries.coeff_mk]
    have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h4m]
    norm_cast
    ring
  | row15 =>
    rw [belyiScanSeries_row15_eq_3F2]
    let u15 : PowerSeries ℚ :=
      PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X) ^ 2
    have hu15_int : IsIntPowerSeries u15 :=
      (IsIntPowerSeries.X.mul
        (IsIntPowerSeries.one.sub (IsIntPowerSeries.C_int 4 |>.mul IsIntPowerSeries.X))).mul
        ((IsIntPowerSeries.one.sub (IsIntPowerSeries.C_int 8 |>.mul IsIntPowerSeries.X)).pow 2)
    have hu15_0 : PowerSeries.coeff 0 u15 = 0 := by
      simp [u15, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hpb : 64 * PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X) ^ 2 =
        PowerSeries.C (64 : ℚ) * u15 := by
      dsimp only [u15]; rw [hc64]; ring
    rw [hpb]
    refine IsIntPowerSeries.subst_scaled hu15_int hu15_0 (fun m ↦ ?_)
    refine ⟨(Nat.centralBinom m : ℤ) ^ 3, ?_⟩
    have h15 := row15_3F2_coeff_formula m
    push_cast
    exact h15

end BelyiScanIntegrality

end Papers.arxiv_2604_09723
