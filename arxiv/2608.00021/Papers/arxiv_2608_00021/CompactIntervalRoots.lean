module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2608_00021.CompactIntervalConv

/-!
# Operator $m$-th Roots and Uniqueness on $[0, 1]$ with Positivity

This module proves Facts 6–7 and the Cartwright–McMullen uniqueness theorem on $[0, 1]$
(`Thm:CMorig` and weak positivity `(iii*)`) from *Unique axiomatisation of fractional integral
operators on the real line* by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`, Sections 3
and 4) inside `Papers.«arxiv-2608.00021»` under standard Lean axioms:

1. **Roots of convolution and operator powers (Facts 6 and 7)**:
   - `mth_root_laplaceConvOpCont_of_pow_eq` and `mth_root_laplaceConvOpLp_of_pow_eq`: if
     $R_g^m = I_0^\alpha$ ($m \ge 1$, $\alpha > 0$) on $C([0, 1], \mathbb{C})$ or $L^p([0, 1])$
     ($1 \le p \le \infty$), then $R_g = \eta I_0^{\alpha / m}$ for some $m$-th root of unity
     $\eta \in \mathbb{C}$.
   - `mth_root_of_pow_eq_rlIntegralZeroOpCont_one` and
     `mth_root_of_pow_eq_rlIntegralZeroOpLp_one`: if $T \in \mathcal{L}(E)$ satisfies $T^m = I_0^1$,
     then $T = \eta I_0^{1 / m}$ for some $\eta \in \mathbb{C}$ with $\eta^m = 1$.
2. **Cartwright–McMullen uniqueness theorem on $[0, 1]$ (`\label{Thm:CMorig}` and `(iii*)`)**:
   - `unique_rlIntegralZeroOpCont_of_weakPos` and `unique_rlIntegralZeroOpLp_of_weakPos`:
     uniqueness of $\{I_0^\alpha\}_{\alpha > 0}$ on $C([0, 1], \mathbb{C})$ and $L^p([0, 1])$ for
     all $1 \le p \le \infty$ under semigroup, base value at $\alpha = 1$, weak positivity
     `(iii*)`, and Hausdorff continuity weaker than the operator norm topology, together with full
     positivity `(iii)` (`unique_rlIntegralZeroOpCont`, `unique_rlIntegralZeroOpLp`) and existence
     (`rlIntegralZeroOpCont_satisfies_axioms`, `rlIntegralZeroOpLp_satisfies_axioms`).

## Main declarations

- `Papers.«arxiv-2608.00021».mth_root_laplaceConvOpCont_of_pow_eq`,
  `Papers.«arxiv-2608.00021».mth_root_laplaceConvOpLp_of_pow_eq`
- `Papers.«arxiv-2608.00021».mth_root_of_pow_eq_rlIntegralZeroOpCont_one`,
  `Papers.«arxiv-2608.00021».mth_root_of_pow_eq_rlIntegralZeroOpLp_one`
- `Papers.«arxiv-2608.00021».unique_rlIntegralZeroOpCont_of_weakPos`,
  `Papers.«arxiv-2608.00021».unique_rlIntegralZeroOpLp_of_weakPos`,
  `Papers.«arxiv-2608.00021».unique_rlIntegralZeroOpCont`,
  `Papers.«arxiv-2608.00021».unique_rlIntegralZeroOpLp`,
  `Papers.«arxiv-2608.00021».rlIntegralZeroOpCont_satisfies_axioms`,
  `Papers.«arxiv-2608.00021».rlIntegralZeroOpLp_satisfies_axioms`

## Source correspondence

- `arXiv:2608.00021v1`, Section 3 (`\label{Sec:CMstructure}`, `\label{Thm:CMorig}`, Facts 6–7):
  `mth_root_laplaceConvOpCont_of_pow_eq`, `mth_root_laplaceConvOpLp_of_pow_eq`,
  `mth_root_of_pow_eq_rlIntegralZeroOpCont_one`, `mth_root_of_pow_eq_rlIntegralZeroOpLp_one`,
  `unique_rlIntegralZeroOpCont`, `unique_rlIntegralZeroOpLp`,
  `rlIntegralZeroOpCont_satisfies_axioms`, `rlIntegralZeroOpLp_satisfies_axioms`.
- `arXiv:2608.00021v1`, Section 4 (`\label{Sec:nopos}`, `(iii*)`):
  `unique_rlIntegralZeroOpCont_of_weakPos`, `unique_rlIntegralZeroOpLp_of_weakPos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ComplexOrder ENNReal NNReal Polynomial Topology

private lemma laplaceConv_eq_of_ae_eq_Icc {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : f₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f₂)
    (hg : g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g₂) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    laplaceConv f₁ g₁ x = laplaceConv f₂ g₂ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp
  · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
      laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le]
    have hf_ind := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hf
    have hg_ind := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).mp hg
    have hf_sub : (fun y ↦ (Icc (0 : ℝ) 1).indicator f₁ (x - y)) =ᵐ[volume]
        fun y ↦ (Icc (0 : ℝ) 1).indicator f₂ (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hf_ind
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hf_sub, hg_ind] with y hfy hgy hy
    have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans hx.2⟩
    have hxy_mem : x - y ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hy.2.le, (sub_le_self x hy.1.le).trans hx.2⟩
    calc f₁ (x - y) * g₁ y
        = (Icc (0 : ℝ) 1).indicator f₁ (x - y) * (Icc (0 : ℝ) 1).indicator g₁ y := by
          rw [indicator_of_mem hxy_mem, indicator_of_mem hy_mem]
      _ = (Icc (0 : ℝ) 1).indicator f₂ (x - y) * (Icc (0 : ℝ) 1).indicator g₂ y := by rw [hfy, hgy]
      _ = f₂ (x - y) * g₂ y := by rw [indicator_of_mem hxy_mem, indicator_of_mem hy_mem]

/-! ### Algebraic Convolution Factorization and $m$-th Roots (Fact 6) -/

private def convFinProd : ∀ {n : ℕ}, (Fin n → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) →
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))
  | 0, _ => 0
  | 1, v => v 0
  | _ + 2, v => convMulLp (v 0) (convFinProd (Fin.tail v))

private lemma convFinProd_one (v : Fin 1 → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convFinProd v = v 0 := rfl

private lemma convFinProd_succ_of_pos {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (n + 1) → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convFinProd v = convMulLp (v 0) (convFinProd (Fin.tail v)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); rfl

private lemma convFinProd_ae_eq_iteratedPosConvolutionComplex {n : ℕ} (hn : 1 ≤ n)
    (v : Fin n → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    (convFinProd v : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      iteratedPosConvolutionComplex (fun i ↦ (v i : ℝ → ℂ)) := by
  induction n, hn using Nat.le_induction with
  | base => rw [convFinProd_one, iteratedPosConvolutionComplex_one]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [convFinProd_succ_of_pos (by omega), iteratedPosConvolutionComplex_succ_succ]
    have hae := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (convMulLp_ae_eq (v 0) (convFinProd (Fin.tail v)))
    have ih_icc := ih (Fin.tail v)
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))] at ih_icc
    refine Filter.EventuallyEq.trans hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl ih_icc (Ioo_subset_Icc_self hx)

section

open Polynomial

private def rootPoly {n : ℕ} (c : Fin n → ℂ) : ℂ[X] := ∏ i : Fin n, (X - C (c i))

private lemma rootPoly_succ {n : ℕ} (c : Fin (n + 1) → ℂ) :
    rootPoly c = (X - C (c 0)) * rootPoly (Fin.tail c) := by
  dsimp only [rootPoly]; rw [Fin.prod_univ_succ]; rfl

private lemma rootPoly_coeff_succ_succ {n : ℕ} (c : Fin (n + 2) → ℂ) {k : ℕ}
    (hk1 : 1 ≤ k) (_hk2 : k < n + 2) :
    (rootPoly c).coeff k =
      (rootPoly (Fin.tail c)).coeff (k - 1) - c 0 * (rootPoly (Fin.tail c)).coeff k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [rootPoly_succ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]; simp

private lemma rootPoly_coeff_zero_succ {n : ℕ} (c : Fin (n + 1) → ℂ) :
    (rootPoly c).coeff 0 = -c 0 * (rootPoly (Fin.tail c)).coeff 0 := by
  rw [rootPoly_succ, sub_mul, coeff_sub, coeff_C_mul]; simp [coeff_zero_eq_eval_zero]

private lemma rootPoly_natDegree {n : ℕ} (c : Fin n → ℂ) : (rootPoly c).natDegree = n := by
  dsimp only [rootPoly]; rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (c i)]; simp

private lemma rootPoly_coeff_self {n : ℕ} (c : Fin n → ℂ) : (rootPoly c).coeff n = 1 := by
  have h := (monic_prod_of_monic Finset.univ (fun i : Fin n ↦ X - C (c i))
    fun i _ ↦ monic_X_sub_C (c i)).leadingCoeff
  have hd : (∏ i : Fin n, (X - C (c i))).natDegree = n := rootPoly_natDegree c
  change (∏ i : Fin n, (X - C (c i))).coeff
    (∏ i : Fin n, (X - C (c i))).natDegree = 1 at h
  rw [hd] at h; exact h

private def convTerm (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) (n k : ℕ) :
    Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) :=
  if k = 0 then convPowLp h n else if k = n then convPowLp g n
  else convMulLp (convPowLp g k) (convPowLp h (n - k))

private lemma convTerm_zero (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) (n : ℕ) :
    convTerm g h n 0 = convPowLp h n := by dsimp only [convTerm]; rw [ite_eq_left rfl]

private lemma convTerm_self (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {n : ℕ} (hn : 1 ≤ n) : convTerm g h n n = convPowLp g n := by
  dsimp only [convTerm]; rw [ite_eq_right (by omega), ite_eq_left rfl]

private lemma convTerm_mid (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {n k : ℕ} (hk0 : k ≠ 0) (hkn : k ≠ n) :
    convTerm g h n k = convMulLp (convPowLp g k) (convPowLp h (n - k)) := by
  dsimp only [convTerm]; rw [ite_eq_right hk0, ite_eq_right hkn]

private lemma convMulLp_left_convTerm (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    convMulLp g (convTerm g h m k) = convTerm g h (m + 1) (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [convTerm_zero, convTerm_mid g h (by omega) (by omega), convPowLp_one,
      show m + 1 - 1 = m by omega]
  · rcases eq_or_ne k m with rfl | hkm
    · rw [convTerm_self g h hm, convTerm_self g h (by omega), convPowLp_succ_of_pos g hm]
    · rw [convTerm_mid g h hk0 hkm, convTerm_mid g h (by omega) (by omega), ← convMulLp_assoc,
        ← convPowLp_succ_of_pos g (by omega), show m + 1 - (k + 1) = m - k by omega]

private lemma convMulLp_right_convTerm (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)))
    {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    convMulLp h (convTerm g h m k) = convTerm g h (m + 1) k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [convTerm_zero, convTerm_zero, convPowLp_succ_of_pos h hm]
  · rcases eq_or_ne k m with rfl | hkm
    · rw [convTerm_self g h hm, convTerm_mid g h hk0 (by omega), show k + 1 - k = 1 by omega,
        convPowLp_one, convMulLp_comm]
    · rw [convTerm_mid g h hk0 hkm, convTerm_mid g h hk0 (by omega), convMulLp_comm,
        convMulLp_assoc, convMulLp_comm (convPowLp h (m - k)) h,
        ← convPowLp_succ_of_pos h (by omega), show m + 1 - k = m - k + 1 by omega]

private lemma convMulLp_sum_range (u : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) (N : ℕ)
    (a : ℕ → ℂ) (f : ℕ → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    convMulLp u (∑ k ∈ Finset.range N, a k • f k) =
      ∑ k ∈ Finset.range N, a k • convMulLp u (f k) := by
  induction Finset.range N using Finset.induction with
  | empty => simp [convMulLp_zero_right]
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, convMulLp_add_right, convMulLp_smul_right, ih]

private lemma convFinProd_sub_smul_eq (g h : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ {n : ℕ} (_hn : 1 ≤ n) (c : Fin n → ℂ),
      convFinProd (fun i : Fin n ↦ g - c i • h) =
        ∑ k ∈ Finset.range (n + 1), ((rootPoly c).coeff k) • convTerm g h n k
  | 0, hn, _ => by omega
  | 1, _, c => by
    have hc0 : (rootPoly c).coeff 0 = -c 0 := by
      rw [rootPoly_coeff_zero_succ]; dsimp only [rootPoly]; simp
    rw [convFinProd_one, Finset.sum_range_succ, Finset.sum_range_one, hc0, rootPoly_coeff_self c,
      convTerm_zero, convTerm_self g h le_rfl, convPowLp_one, convPowLp_one, one_smul, neg_smul,
      sub_eq_add_neg, add_comm]
  | m + 2, _, c => by
    have ih := convFinProd_sub_smul_eq g h (n := m + 1) (by omega) (Fin.tail c)
    rw [convFinProd_succ_of_pos (by omega)]
    change convMulLp (g - c 0 • h) (convFinProd (fun i : Fin (m + 1) ↦ g - Fin.tail c i • h)) = _
    rw [ih, convMulLp_sub_left, convMulLp_smul_left, convMulLp_sum_range, convMulLp_sum_range]
    set P := rootPoly (Fin.tail c)
    have hsum_g : (∑ k ∈ Finset.range (m + 2), (P.coeff k) • convMulLp g (convTerm g h (m + 1) k)) =
        ∑ k ∈ Finset.range (m + 2), (P.coeff k) • convTerm g h (m + 2) (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [convMulLp_left_convTerm g h (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    have hsum_h : (∑ k ∈ Finset.range (m + 2), (P.coeff k) • convMulLp h (convTerm g h (m + 1) k)) =
        ∑ k ∈ Finset.range (m + 2), (P.coeff k) • convTerm g h (m + 2) k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [convMulLp_right_convTerm g h (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [hsum_g, hsum_h,
      Finset.sum_range_succ' (fun k ↦ (rootPoly c).coeff k • convTerm g h (m + 2) k) (m + 2),
      Finset.sum_range_succ (fun k ↦ (rootPoly c).coeff (k + 1) • convTerm g h (m + 2) (k + 1))
        (m + 1),
      Finset.sum_range_succ' (fun k ↦ (P.coeff k) • convTerm g h (m + 2) k) (m + 1),
      Finset.sum_range_succ (fun k ↦ (P.coeff k) • convTerm g h (m + 2) (k + 1)) (m + 1),
      rootPoly_coeff_self c, rootPoly_coeff_self (Fin.tail c), rootPoly_coeff_zero_succ c,
      smul_add]
    have hmid : (∑ k ∈ Finset.range (m + 1),
          ((rootPoly c).coeff (k + 1)) • convTerm g h (m + 2) (k + 1)) =
        (∑ k ∈ Finset.range (m + 1), (P.coeff k) • convTerm g h (m + 2) (k + 1)) -
          c 0 • ∑ k ∈ Finset.range (m + 1), (P.coeff (k + 1)) • convTerm g h (m + 2) (k + 1) := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      rw [rootPoly_coeff_succ_succ c (by omega) (by omega), Nat.add_sub_cancel, sub_smul, smul_smul]
    rw [hmid]; module

private lemma cexp_two_pi_div_pow_nat {m : ℕ} (hm : 1 ≤ m) :
    Complex.exp (2 * Real.pi * Complex.I / m) ^ m = 1 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * Real.pi * Complex.I / m) = 2 * Real.pi * Complex.I
    by field_simp [hm_ne], Complex.exp_two_pi_mul_I]

private lemma cexp_two_pi_div_pow_injective {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun i : Fin m ↦ Complex.exp (2 * Real.pi * Complex.I / m) ^ (i : ℕ)) := by
  intro i j hij
  wlog hle : (i : ℕ) ≤ (j : ℕ) generalizing i j
  · exact (this hij.symm (le_of_not_ge hle)).symm
  have hpow : Complex.exp (2 * Real.pi * Complex.I / m) ^ ((j : ℕ) - (i : ℕ)) = 1 :=
    mul_left_cancel₀ (pow_ne_zero (i : ℕ) (Complex.exp_ne_zero _))
      (by rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact hij.symm)
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow
  obtain ⟨k, hk⟩ := hpow
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hc : ((((j : ℕ) - (i : ℕ) : ℕ) : ℝ) : ℂ) = (((k : ℝ) * (m : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]; push_cast
    exact mul_right_cancel₀ h2pi (by
      calc (((j : ℕ) - (i : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I)
          = (((j : ℕ) - (i : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / m) * m := by
            field_simp [hm_ne]
        _ = (k : ℂ) * (m : ℂ) * (2 * Real.pi * Complex.I) := by rw [hk]; ring)
  have hreal : (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := Complex.ofReal_injective hc
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlt : (k : ℝ) * (m : ℝ) < (m : ℝ) := by
    rw [← hreal]; exact_mod_cast lt_of_le_of_lt (Nat.sub_le _ _) j.2
  have hnn : (0 : ℝ) ≤ (k : ℝ) * (m : ℝ) := by rw [← hreal]; positivity
  have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith)
  have hk0 : 0 ≤ k := by exact_mod_cast nonneg_of_mul_nonneg_left hnn hm_pos
  have hsub0 : (j : ℕ) - (i : ℕ) = 0 := by
    have : (((j : ℕ) - (i : ℕ) : ℕ) : ℝ) = 0 := by rw [hreal, show k = 0 by omega]; simp
    exact Nat.cast_eq_zero.mp this
  exact Fin.ext (by omega)

private lemma rootPoly_roots_of_unity {m : ℕ} (hm : 1 ≤ m) :
    rootPoly (fun i : Fin m ↦ Complex.exp (2 * Real.pi * Complex.I / m) ^ (i : ℕ)) =
      X ^ m - 1 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  set c : Fin m → ℂ := fun i ↦ ζ ^ (i : ℕ)
  set D : ℂ[X] := rootPoly c - (X ^ m - 1)
  by_contra hne
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hD_deg : D.natDegree < m := by
    suffices hle : D.natDegree ≤ m - 1 by omega
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro N hN
    rcases eq_or_lt_of_le (show m ≤ N by omega) with rfl | hgt
    · dsimp only [D]
      rw [coeff_sub, rootPoly_coeff_self c, coeff_sub, coeff_X_pow, ite_eq_left rfl,
        coeff_one, ite_eq_right (by omega)]; ring
    · dsimp only [D]
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rw [rootPoly_natDegree c]; exact hgt),
        coeff_sub, coeff_X_pow, ite_eq_right hgt.ne', coeff_one, ite_eq_right (by omega),
        sub_zero, sub_zero]
  have hroots : ∀ i : Fin m, c i ∈ D.roots := fun i ↦ by
    rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot, eval_sub, eval_sub, eval_pow, eval_X,
      eval_one]
    have hP0 : eval (c i) (rootPoly c) = 0 := by
      dsimp only [rootPoly]; rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hXm0 : (c i) ^ m - 1 = 0 := by
      dsimp only [c]
      rw [← pow_mul, mul_comm (i : ℕ) m, pow_mul, cexp_two_pi_div_pow_nat hm, one_pow, sub_self]
    rw [hP0, hXm0, sub_zero]
  have hcard := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ.image c)
    (fun z hz ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz); exact hroots i)
  rw [Finset.card_image_of_injective _ (cexp_two_pi_div_pow_injective hm),
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

private lemma exists_root_of_convPowLp_eq_rlKernelLp {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))} (hg : convPowLp g m = rlKernelLp α hα) :
    ∃ η : ℂ, η ^ m = 1 ∧ g = η • rlKernelLp (α / m) (div_pos hα (Nat.cast_pos.mpr hm)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hαm : 0 < α / m := div_pos hα hm_pos
  set h := rlKernelLp (α / m) hαm
  set c : Fin m → ℂ := fun i ↦ Complex.exp (2 * Real.pi * Complex.I / m) ^ (i : ℕ)
  set factors : Fin m → Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1)) := fun i ↦ g - c i • h
  have hprod_zero : convFinProd factors = 0 := by
    change convFinProd (fun i : Fin m ↦ g - c i • h) = 0
    rw [convFinProd_sub_smul_eq g h hm c, rootPoly_roots_of_unity hm, Finset.sum_range_succ]
    have htop : (X ^ m - 1 : ℂ[X]).coeff m = 1 := by
      rw [coeff_sub, coeff_X_pow, ite_eq_left rfl, coeff_one, ite_eq_right (by omega), sub_zero]
    have hmid : (∑ k ∈ Finset.range m, ((X ^ m - 1 : ℂ[X]).coeff k) • convTerm g h m k) =
        (-1 : ℂ) • convTerm g h m 0 := by
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      have hsum_eq : (∑ k ∈ Finset.range m, ((X ^ m - 1 : ℂ[X]).coeff k) • convTerm g h m k) =
          ∑ k ∈ Finset.range (m - 1 + 1), ((X ^ m - 1 : ℂ[X]).coeff k) • convTerm g h m k :=
        Finset.sum_congr (by rw [hm1]) fun _ _ ↦ rfl
      rw [hsum_eq, Finset.sum_range_succ'
        (fun k ↦ ((X ^ m - 1 : ℂ[X]).coeff k) • convTerm g h m k) (m - 1)]
      have hzero : (∑ k ∈ Finset.range (m - 1),
          ((X ^ m - 1 : ℂ[X]).coeff (k + 1)) • convTerm g h m (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' : k < m - 1 := Finset.mem_range.mp hk
          rw [coeff_sub, coeff_X_pow, ite_eq_right (by omega), coeff_one,
            ite_eq_right (by omega), sub_self, zero_smul]
      rw [hzero, coeff_sub, coeff_X_pow, ite_eq_right (by omega),
        coeff_one, ite_eq_left rfl, zero_sub, zero_add]
    have ht0 : convTerm g h m 0 = convPowLp h m := convTerm_zero g h m
    have htm : convTerm g h m m = convPowLp g m := convTerm_self g h hm
    have hhm : convPowLp h m = rlKernelLp α hα := by
      dsimp only [h]; rw [convPowLp_rlKernelLp hαm hm]; congr 1; exact mul_div_cancel₀ α hm_pos.ne'
    rw [htop, one_smul, hmid, ht0, htm, neg_one_smul, hg, hhm]; module
  have hae_iter : iteratedPosConvolutionComplex (fun i ↦ (factors i : ℝ → ℂ)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have h1 := convFinProd_ae_eq_iteratedPosConvolutionComplex hm factors; rw [hprod_zero] at h1
    exact Filter.EventuallyEq.trans h1.symm
      (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))))
  have hsum_len := le_sum_initialZeroLen_of_iteratedPosConvolutionComplex_ae_eq_zero zero_lt_one hm
    (fun i ↦ IntegrableOn.mono_set ((Lp.memLp (factors i)).integrable le_rfl) Ioo_subset_Icc_self)
    hae_iter
  obtain ⟨k, hk_pos⟩ : ∃ k : Fin m, 0 < initialZeroLen 1 (fun t ↦ ‖(factors k : ℝ → ℂ) t‖) := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i]
  have hk_ge_one : 1 ≤ initialZeroLen 1 (fun t ↦ ‖(factors k : ℝ → ℂ) t‖) := by
    by_contra hk_lt; push Not at hk_lt
    obtain ⟨j, hj_mem, hj_pos⟩ : ∃ j ∈ Finset.univ.erase k,
        0 < initialZeroLen 1 (fun t ↦ ‖(factors j : ℝ → ℂ) t‖) := by
      by_contra hall; push Not at hall
      have hdecomp := Finset.add_sum_erase Finset.univ
        (fun i : Fin m ↦ initialZeroLen 1 (fun t ↦ ‖(factors i : ℝ → ℂ) t‖)) (Finset.mem_univ k)
      linarith [Finset.sum_nonpos fun i hi ↦ hall i hi]
    have hjk : j ≠ k := (Finset.mem_erase.mp hj_mem).1
    set δ : ℝ := min (initialZeroLen 1 (fun t ↦ ‖(factors k : ℝ → ℂ) t‖))
      (initialZeroLen 1 (fun t ↦ ‖(factors j : ℝ → ℂ) t‖))
    have hδ_pos : 0 < δ := lt_min hk_pos hj_pos
    have hδ_le : δ ≤ 1 := (min_le_left _ _).trans hk_lt.le
    have hdiff_c : c j - c k ≠ 0 :=
      sub_ne_zero.mpr fun h_eq ↦ hjk (cexp_two_pi_div_pow_injective hm h_eq)
    have hh0 : (h : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 δ)] 0 := by
      have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_le)
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
          (Lp.coeFn_sub (factors k) (factors j)))
      rw [show factors k - factors j = (c j - c k) • h by dsimp only [factors]; module] at hsub_ae
      filter_upwards [(le_initialZeroLen_norm_iff hδ_le).mp (min_le_left _ _),
        (le_initialZeroLen_norm_iff hδ_le).mp (min_le_right _ _), hsub_ae,
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_le)
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
            (Lp.coeFn_smul (c j - c k) h))] with t htk htj htsub htsm
      have h0 : ((c j - c k) • (h : ℝ → ℂ)) t = 0 := by
        rw [← htsm, htsub, Pi.sub_apply, htk, htj]; simp
      rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at h0; exact h0.resolve_left hdiff_c
    have hrl0 : rlKernel (α / m) =ᵐ[volume.restrict (Ioo 0 δ)] 0 := by
      have hrl_h : (h : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 δ)] rlKernel (α / m) :=
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_le)
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (rlKernelLp_ae_eq (α / m) hαm))
      exact hrl_h.symm.trans hh0
    have : NeBot (ae (volume.restrict (Ioo 0 δ))) := ae_neBot.mpr (by simp [hδ_pos])
    obtain ⟨t, ht, h0⟩ := ((ae_restrict_mem measurableSet_Ioo).and hrl0).exists
    change rlKernel (α / m) t = 0 at h0
    rw [rlKernel_of_pos ht.1] at h0
    have hne_real : t ^ (α / (m : ℝ) - 1) / Real.Gamma (α / (m : ℝ)) ≠ 0 :=
      div_ne_zero (Real.rpow_pos_of_pos ht.1 _).ne' (Real.Gamma_pos_of_pos hαm).ne'
    exact hne_real (Complex.ofReal_eq_zero.mp h0)
  have hfk_ae := (le_initialZeroLen_norm_iff le_rfl).mp hk_ge_one
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (α := ℝ) (μ := volume))] at hfk_ae
  refine ⟨c k, ?_, sub_eq_zero.mp (by
    ext1; exact hfk_ae.trans (Lp.coeFn_zero ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))).symm)⟩
  dsimp only [c]
  rw [← pow_mul, mul_comm (k : ℕ) m, pow_mul, cexp_two_pi_div_pow_nat hm, one_pow]

end

/-- **Fact 6 on $C([0, 1], \mathbb{C})$**: if $R_g^m = I_0^\alpha$ with $m \ge 1$ and $\alpha > 0$,
then $R_g = \eta I_0^{\alpha / m}$ for some $m$-th root of unity $\eta \in \mathbb{C}$. -/
theorem mth_root_laplaceConvOpCont_of_pow_eq {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hg : (laplaceConvOpCont g) ^ m = rlIntegralZeroOpCont α hα) :
    ∃ η : ℂ, η ^ m = 1 ∧
      laplaceConvOpCont g =
        η • rlIntegralZeroOpCont (α / m) (div_pos hα (Nat.cast_pos.mpr hm)) := by
  obtain ⟨η, hηm, hg_eq⟩ := exists_root_of_convPowLp_eq_rlKernelLp hm hα
    (injective_laplaceConvOpCont
      (by rw [laplaceConvOpCont_convPowLp g hm, hg, rlIntegralZeroOpCont_def]))
  refine ⟨η, hηm, ?_⟩
  rw [hg_eq, rlIntegralZeroOpCont_def]
  ext f x
  rw [smul_apply, ContinuousMap.smul_apply, smul_eq_mul, laplaceConvOpCont_apply,
    laplaceConvOpCont_apply, laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (Lp.coeFn_smul η _) x.2]
  rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
  · simp [← hx0]
  · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
      laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_; simp [smul_eq_mul, mul_left_comm]

/-- **Fact 6 on $L^p([0, 1])$ ($1 \le p \le \infty$)**: if $R_g^m = I_0^\alpha$ with $m \ge 1$
and $\alpha > 0$, then $R_g = \eta I_0^{\alpha / m}$ for some $m$-th root of unity
$\eta \in \mathbb{C}$. -/
theorem mth_root_laplaceConvOpLp_of_pow_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (hm : 1 ≤ m)
    {α : ℝ} (hα : 0 < α) {g : Lp ℂ 1 (volume.restrict (Icc (0 : ℝ) 1))}
    (hg : (laplaceConvOpLp p g) ^ m = rlIntegralZeroOpLp p α hα) :
    ∃ η : ℂ, η ^ m = 1 ∧
      laplaceConvOpLp p g =
        η • rlIntegralZeroOpLp p (α / m) (div_pos hα (Nat.cast_pos.mpr hm)) := by
  obtain ⟨η, hηm, hg_eq⟩ := exists_root_of_convPowLp_eq_rlKernelLp hm hα
    (injective_laplaceConvOpLp p
      (by rw [laplaceConvOpLp_convPowLp p g hm, hg, rlIntegralZeroOpLp_def]))
  refine ⟨η, hηm, ?_⟩
  rw [hg_eq, rlIntegralZeroOpLp_def]
  ext f : 2
  filter_upwards [laplaceConvOpLp_coeFn_ae p (η • rlKernelLp (α / m) _) f,
    Lp.coeFn_smul η (laplaceConvOpLp p (rlKernelLp (α / m) _) f),
    laplaceConvOpLp_coeFn_ae p (rlKernelLp (α / m) _) f,
    ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
  rw [smul_apply, h1, h2, Pi.smul_apply, h3,
    laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (Lp.coeFn_smul η _) hx]
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp
  · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le,
      laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le, smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_; simp [smul_eq_mul, mul_left_comm]

/-! ### $m$-th Roots of $I_0^1$ Without Assuming Convolution Structure (Fact 7) -/

private lemma laplaceConvOpCont_toLpOneUnitOfCont_constOneCont (f : C(Icc (0 : ℝ) 1, ℂ)) :
    laplaceConvOpCont (toLpOneUnitOfCont f) constOneCont =
      rlIntegralZeroOpCont 1 zero_lt_one f := by
  ext x
  rw [laplaceConvOpCont_apply, rlIntegralZeroOpCont_one_apply,
    laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (toLpOneUnitOfCont_ae_eq f) x.2]
  rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
  · simp [← hx0]
  · rw [laplaceConv_eq_intervalIntegral_of_nonneg _ _ hpos.le]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hpos.le] at hy
    have hxy : x.1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, (sub_le_self x.1 hy.1).trans x.2.2⟩
    simp [extendZeroCont_apply_mem _ hxy]

private lemma laplaceConvOpLp_toLpOneUnitOfLp_constOneLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :
    laplaceConvOpLp p (toLpOneUnitOfLp p f) (constOneLp p) =
      rlIntegralZeroOpLp p 1 zero_lt_one f := by
  ext1
  filter_upwards [laplaceConvOpLp_coeFn_ae p (toLpOneUnitOfLp p f) (constOneLp p),
    rlIntegralZeroOpLp_one_coeFn_ae p f, ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
  rw [h1, h2, laplaceConv_eq_of_ae_eq_Icc (constOneLp_ae_eq p) (toLpOneUnitOfLp_ae_eq p f) hx,
    laplaceConv_comm, laplaceConv_eq_intervalIntegral_of_nonneg _ _ hx.1]; simp

private lemma clm_pow_succ_eq_comp_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (m : ℕ) : (T ^ (m + 1) : E →L[ℂ] E) = T ∘L (T ^ m : E →L[ℂ] E) := by
  rw [pow_succ', ContinuousLinearMap.mul_def]

private lemma clm_pow_succ_eq_pow_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (m : ℕ) : (T ^ (m + 1) : E →L[ℂ] E) = (T ^ m : E →L[ℂ] E) ∘L T := by
  rw [pow_succ, ContinuousLinearMap.mul_def]

private lemma clm_comp_pow_of_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E →L[ℂ] E} (hAB : A ∘L B = B ∘L A) (m : ℕ) :
    ((A ∘L B) ^ m : E →L[ℂ] E) = (A ^ m : E →L[ℂ] E) ∘L (B ^ m : E →L[ℂ] E) :=
  Commute.mul_pow (show A * B = B * A from hAB) m

/-- **Fact 7 on $C([0, 1], \mathbb{C})$**: any bounded linear operator $T$ on
$C([0, 1], \mathbb{C})$ satisfying $T^m = I_0^1$ ($m \ge 1$) has the form $T = \eta I_0^{1 / m}$
with $\eta^m = 1$. -/
theorem mth_root_of_pow_eq_rlIntegralZeroOpCont_one {m : ℕ} (hm : 1 ≤ m)
    {T : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)}
    (hTm : (T ^ m : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) =
      rlIntegralZeroOpCont 1 zero_lt_one) :
    ∃ η : ℂ, η ^ m = 1 ∧
      T = η • rlIntegralZeroOpCont (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)) := by
  have hcomm_one : T ∘L rlIntegralZeroOpCont 1 zero_lt_one =
      rlIntegralZeroOpCont 1 zero_lt_one ∘L T := by
    rw [← hTm, ← clm_pow_succ_eq_comp_pow, ← clm_pow_succ_eq_pow_comp]
  have hcomm_all := commute_laplaceConvOpCont_of_commute_rlIntegralZeroOpCont_one hcomm_one
  set g₀ := toLpOneUnitOfCont (T constOneCont)
  have hcomp_eq : rlIntegralZeroOpCont 1 zero_lt_one ∘L T = laplaceConvOpCont g₀ := by
    ext f x
    have hcomm_f := congr_arg (fun L : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) ↦
      L constOneCont x) (hcomm_all (toLpOneUnitOfCont f)).symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      laplaceConvOpCont_toLpOneUnitOfCont_constOneCont] at hcomm_f
    rw [ContinuousLinearMap.comp_apply, rlIntegralZeroOpCont_apply, rlIntegralZero_def]
    have hrl_g : laplaceConv (extendZeroCont (T f)) (rlKernel 1) x.1 =
        (T (rlIntegralZeroOpCont 1 zero_lt_one f)) x := by
      have hcomm1 : rlIntegralZeroOpCont 1 zero_lt_one (T f) =
          T (rlIntegralZeroOpCont 1 zero_lt_one f) :=
        congr_arg (fun L ↦ L f) hcomm_one.symm
      rw [← hcomm1, rlIntegralZeroOpCont_apply, rlIntegralZero_def]
    rw [hrl_g, ← hcomm_f, laplaceConvOpCont_apply, laplaceConvOpCont_apply]
    calc laplaceConv (extendZeroCont (T constOneCont)) (toLpOneUnitOfCont f : ℝ → ℂ) x.1
        = laplaceConv (extendZeroCont (T constOneCont)) (extendZeroCont f) x.1 :=
          laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (toLpOneUnitOfCont_ae_eq f) x.2
      _ = laplaceConv (extendZeroCont f) (extendZeroCont (T constOneCont)) x.1 :=
          congr_fun (laplaceConv_comm _ _) x.1
      _ = laplaceConv (extendZeroCont f) (g₀ : ℝ → ℂ) x.1 :=
          (laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl
            (toLpOneUnitOfCont_ae_eq (T constOneCont)) x.2).symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_pos : 0 < (m : ℝ) + 1 := by positivity
  have hpow_g₀ : (laplaceConvOpCont g₀) ^ m = rlIntegralZeroOpCont ((m : ℝ) + 1) hα_pos := by
    rw [← hcomp_eq, clm_comp_pow_of_commute hcomm_one.symm m, hTm,
      rlIntegralZeroOpCont_pow zero_lt_one hm, rlIntegralZeroOpCont_comp]; congr 1; ring
  obtain ⟨η, hηm, hg₀_eq⟩ := mth_root_laplaceConvOpCont_of_pow_eq hm hα_pos hpow_g₀
  have hrl_split :
      rlIntegralZeroOpCont (((m : ℝ) + 1) / (m : ℝ)) (div_pos hα_pos hm_pos) =
        rlIntegralZeroOpCont 1 zero_lt_one ∘L
          rlIntegralZeroOpCont (1 / (m : ℝ)) (one_div_pos.mpr hm_pos) := by
    rw [rlIntegralZeroOpCont_comp]; congr 1; field_simp [hm_pos.ne']
  rw [← hcomp_eq, hrl_split, ← ContinuousLinearMap.comp_smul] at hg₀_eq
  refine ⟨η, hηm, ?_⟩; ext f : 1
  exact injective_rlIntegralZeroOpCont zero_lt_one (congr_arg (fun L ↦ L f) hg₀_eq)

/-- **Fact 7 on $L^p([0, 1])$ ($1 \le p \le \infty$)**: any bounded linear operator $T$ on
$L^p([0, 1])$ satisfying $T^m = I_0^1$ ($m \ge 1$) has the form $T = \eta I_0^{1 / m}$ with
$\eta^m = 1$. -/
theorem mth_root_of_pow_eq_rlIntegralZeroOpLp_one (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {m : ℕ} (hm : 1 ≤ m)
    {T : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))}
    (hTm : (T ^ m : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) =
      rlIntegralZeroOpLp p 1 zero_lt_one) :
    ∃ η : ℂ, η ^ m = 1 ∧
      T = η • rlIntegralZeroOpLp p (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)) := by
  have hcomm_one : T ∘L rlIntegralZeroOpLp p 1 zero_lt_one =
      rlIntegralZeroOpLp p 1 zero_lt_one ∘L T := by
    rw [← hTm, ← clm_pow_succ_eq_comp_pow, ← clm_pow_succ_eq_pow_comp]
  have hcomm_all := commute_laplaceConvOpLp_of_commute_rlIntegralZeroOpLp_one p hcomm_one
  set g₀ := toLpOneUnitOfLp p (T (constOneLp p))
  have hcomp_eq : rlIntegralZeroOpLp p 1 zero_lt_one ∘L T = laplaceConvOpLp p g₀ := by
    ext f : 2
    have hcomm_f := congr_arg (fun L : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ L (constOneLp p))
      (hcomm_all (toLpOneUnitOfLp p f)).symm
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      laplaceConvOpLp_toLpOneUnitOfLp_constOneLp p] at hcomm_f
    rw [← hcomm_one, ContinuousLinearMap.comp_apply, ← hcomm_f]
    filter_upwards [laplaceConvOpLp_coeFn_ae p (toLpOneUnitOfLp p f) (T (constOneLp p)),
      laplaceConvOpLp_coeFn_ae p g₀ f, ae_restrict_mem measurableSet_Icc] with x h1 h2 hx
    rw [h1, h2, laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (toLpOneUnitOfLp_ae_eq p f) hx,
      laplaceConv_eq_of_ae_eq_Icc EventuallyEq.rfl (toLpOneUnitOfLp_ae_eq p (T (constOneLp p))) hx,
      laplaceConv_comm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_pos : 0 < (m : ℝ) + 1 := by positivity
  have hpow_g₀ : (laplaceConvOpLp p g₀) ^ m = rlIntegralZeroOpLp p ((m : ℝ) + 1) hα_pos := by
    rw [← hcomp_eq, clm_comp_pow_of_commute hcomm_one.symm m, hTm,
      rlIntegralZeroOpLp_pow p zero_lt_one hm, rlIntegralZeroOpLp_comp]; congr 1; ring
  obtain ⟨η, hηm, hg₀_eq⟩ := mth_root_laplaceConvOpLp_of_pow_eq p hm hα_pos hpow_g₀
  have hrl_split :
      rlIntegralZeroOpLp p (((m : ℝ) + 1) / (m : ℝ)) (div_pos hα_pos hm_pos) =
        rlIntegralZeroOpLp p 1 zero_lt_one ∘L
          rlIntegralZeroOpLp p (1 / (m : ℝ)) (one_div_pos.mpr hm_pos) := by
    rw [rlIntegralZeroOpLp_comp]; congr 1; field_simp [hm_pos.ne']
  rw [← hcomp_eq, hrl_split, ← ContinuousLinearMap.comp_smul] at hg₀_eq
  refine ⟨η, hηm, ?_⟩; ext f : 1
  exact injective_rlIntegralZeroOpLp p zero_lt_one (congr_arg (fun L ↦ L f) hg₀_eq)

/-! ### Cartwright–McMullen Uniqueness Theorem on $[0, 1]$ (`Thm:CMorig` and `(iii*)`) -/

private lemma eq_one_of_norm_eq_one_of_pos_mul {η z w : ℂ} (hη : ‖η‖ = 1)
    (hz : (0 : ℂ) < z) (hw : (0 : ℂ) < w) (hzw : z = η * w) : η = 1 := by
  have hz' := Complex.lt_def.mp hz; have hw' := Complex.lt_def.mp hw
  have hw_ne : w ≠ 0 := by intro hw0; rw [hw0, Complex.zero_re] at hw'; linarith
  have hη_eq : η = z / w := eq_div_of_mul_eq hw_ne hzw.symm
  have hη_im : η.im = 0 := by rw [hη_eq, Complex.div_im, ← hz'.2, ← hw'.2]; simp
  have hη_re_pos : 0 < η.re := by
    rw [hη_eq, Complex.div_re, ← hz'.2, ← hw'.2]
    simp only [Complex.zero_im, mul_zero, zero_div]; rw [add_zero]
    exact div_pos (mul_pos hz'.1 hw'.1) (Complex.normSq_pos.mpr hw_ne)
  have habs : |η.re| = 1 := by
    rw [← show ‖η‖ = |η.re| by
      rw [Complex.norm_def, Complex.normSq_apply, hη_im]; simp [Real.sqrt_mul_self_eq_abs], hη]
  rw [abs_of_pos hη_re_pos] at habs; exact Complex.ext habs hη_im

lemma norm_eq_one_of_pow_eq_one {η : ℂ} {m : ℕ} (hm : 1 ≤ m) (hηm : η ^ m = 1) : ‖η‖ = 1 := by
  have h1 : ‖η‖ ^ m = 1 := by rw [← norm_pow, hηm, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖η‖ ^ m < 1 ^ m := pow_lt_pow_left₀ hlt (norm_nonneg η) (by omega); simp [h1] at this
  · have : 1 ^ m < ‖η‖ ^ m := pow_lt_pow_left₀ hgt zero_le_one (by omega); simp [h1] at this

lemma j_pow_nat_of_semigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {J : ℝ → (E →L[ℂ] E)} (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) : (J α ^ k : E →L[ℂ] E) = J ((k : ℝ) * α) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [clm_pow_succ_eq_comp_pow, ih, hsemi hα (mul_pos (Nat.cast_pos.mpr hm) hα)]
    congr 1; push_cast; ring

private lemma eq_on_pos_rat_of_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : ℝ → (E →L[ℂ] E)}
    (hF_semi : ∀ {α β : ℝ}, 0 < α → 0 < β → F α ∘L F β = F (α + β))
    (hG_semi : ∀ {α β : ℝ}, 0 < α → 0 < β → G α ∘L G β = G (α + β))
    (hunit : ∀ {m : ℕ}, 1 ≤ m → F (1 / (m : ℝ)) = G (1 / (m : ℝ)))
    {q : ℚ} (hq : 0 < q) : F (q : ℝ) = G (q : ℝ) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hk : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
  have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) * (1 / (q.den : ℝ)) := by
    rw [Rat.cast_def, div_eq_mul_one_div]; congr 1
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  rw [hq_eq, ← j_pow_nat_of_semigroup hF_semi (one_div_pos.mpr (Nat.cast_pos.mpr q.pos)) hk,
    ← j_pow_nat_of_semigroup hG_semi (one_div_pos.mpr (Nat.cast_pos.mpr q.pos)) hk, hunit q.pos]

lemma eq_on_Ioi_of_eq_on_pos_rat {X : Type*} {F G : ℝ → X} {τ : TopologicalSpace X}
    (ht2 : @T2Space X τ) (hF : @ContinuousOn ℝ X _ τ F (Ioi 0))
    (hG : @ContinuousOn ℝ X _ τ G (Ioi 0))
    (hrat : ∀ {q : ℚ}, 0 < q → F (q : ℝ) = G (q : ℝ)) {α : ℝ} (hα : 0 < α) : F α = G α := by
  let S : Set (Ioi (0 : ℝ)) := {x | F x.1 = G x.1}
  have hS_closed : @IsClosed (Ioi (0 : ℝ)) _ S :=
    @isClosed_eq X (Ioi (0 : ℝ)) τ _ ht2 _ _
      (continuousOn_iff_continuous_domRestrict.mp hF)
      (continuousOn_iff_continuous_domRestrict.mp hG)
  have hS_dense : Dense S := by
    rw [dense_iff_inter_open]; intro U hU ⟨⟨x₀, hx₀⟩, hx₀U⟩
    obtain ⟨q, hq_mem⟩ := Rat.denseRange_cast.exists_mem_open
      ((isOpen_Ioi.isOpenMap_subtype_val U hU).inter isOpen_Ioi)
      ⟨x₀, ⟨⟨⟨x₀, hx₀⟩, hx₀U, rfl⟩, hx₀⟩⟩
    obtain ⟨⟨y, hyU, hy_eq⟩, hq_pos⟩ := hq_mem
    have hy_cast : (y : ℝ) = (q : ℝ) := hy_eq
    exact ⟨y, hyU, by change F y.1 = G y.1; rw [hy_cast]; exact hrat (Rat.cast_pos.mp hq_pos)⟩
  have h1 : (⟨α, hα⟩ : Ioi (0 : ℝ)) ∈ closure S := by rw [hS_dense.closure_eq]; trivial
  rwa [hS_closed.closure_eq] at h1

lemma mth_root_of_semigroup_one_cont
    {J : ℝ → (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))}
    (hone : J 1 = rlIntegralZeroOpCont 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ η : ℂ, η ^ m = 1 ∧
      J (1 / (m : ℝ)) =
        η • rlIntegralZeroOpCont (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)) :=
  mth_root_of_pow_eq_rlIntegralZeroOpCont_one hm (by
    rw [j_pow_nat_of_semigroup hsemi (one_div_pos.mpr (Nat.cast_pos.mpr hm)) hm,
      mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', hone])

lemma mth_root_of_semigroup_one_lp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J : ℝ → (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))}
    (hone : J 1 = rlIntegralZeroOpLp p 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ η : ℂ, η ^ m = 1 ∧
      J (1 / (m : ℝ)) =
        η • rlIntegralZeroOpLp p (1 / (m : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hm)) :=
  mth_root_of_pow_eq_rlIntegralZeroOpLp_one p hm (by
    rw [j_pow_nat_of_semigroup hsemi (one_div_pos.mpr (Nat.cast_pos.mpr hm)) hm,
      mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', hone])

private lemma rlIntegralZeroOpCont_constOneCont_ae_pos {α : ℝ} (hα : 0 < α) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (0 : ℂ) < extendZeroCont (rlIntegralZeroOpCont α hα constOneCont) t := by
  have h1_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < extendZeroCont constOneCont t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [extendZeroCont_apply_mem _ (Ioo_subset_Icc_self ht), constOneCont_apply]; exact zero_lt_one
  filter_upwards [rlIntegralZero_ae_pos_of_ae_pos hα
      (integrableOn_extendZeroCont_Ioo constOneCont) h1_pos,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  rw [extendZeroCont_apply_mem _ (Ioo_subset_Icc_self ht_mem), rlIntegralZeroOpCont_apply]; exact ht

lemma rlIntegralZeroOpLp_constOneLp_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) :
    (rlIntegralZeroOpLp p α hα (constOneLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ ((t ^ α / Real.Gamma (α + 1) : ℝ) : ℂ) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (rlIntegralZeroOpLp_coeFn_ae p α hα (constOneLp p)),
    ae_restrict_mem measurableSet_Ioo] with t hrl ht
  rw [hrl, rlIntegralZero_eq_setIntegral_Ioo _ _ ht.1.le]
  have hcongr :
      (∫ y in Ioo 0 t, (((t - y) ^ (α - 1) : ℝ) : ℂ) * (constOneLp p : ℝ → ℂ) y) =
        ∫ y in Ioo 0 t, (((t - y) ^ (α - 1) : ℝ) : ℂ) * ((y ^ (0 : ℝ) : ℝ) : ℂ) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) (constOneLp_ae_eq p),
      ae_restrict_mem measurableSet_Ioo] with s hs _
    rw [hs]; simp
  rw [hcongr, ← rlIntegralZero_eq_setIntegral_Ioo _ _ ht.1.le,
    rlIntegralZero_rpow hα (by norm_num : (-1 : ℝ) < 0) ht.1]; simp [div_eq_inv_mul]

lemma rlIntegralZeroOpLp_constOneLp_ae_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ} (hα : 0 < α) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (0 : ℂ) < (rlIntegralZeroOpLp p α hα (constOneLp p) : ℝ → ℂ) t := by
  filter_upwards [rlIntegralZeroOpLp_constOneLp_ae_eq p hα,
    ae_restrict_mem measurableSet_Ioo] with t hrl ht
  rw [hrl]
  exact Complex.lt_def.mpr ⟨div_pos (Real.rpow_pos_of_pos ht.1 _)
    (Real.Gamma_pos_of_pos (by positivity)), rfl⟩

lemma continuousOn_dite_Ioi_of_continuousOn_univ {X : Type*} [TopologicalSpace X] [Zero X]
    {I : ∀ {α : ℝ}, 0 < α → X}
    (hI : ContinuousOn (fun p : {α : ℝ // 0 < α} ↦ I p.2) Set.univ) :
    ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then I hα else 0) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Ioi (0 : ℝ)).domRestrict (fun α : ℝ ↦ if hα : 0 < α then I hα else 0) =
      fun p : Ioi (0 : ℝ) ↦ I p.2 := funext fun p ↦ dite_eq_left p.2
  rw [heq]
  exact (continuousOn_univ.mp hI).comp
    ((continuous_subtype_val : Continuous fun p : Ioi (0 : ℝ) ↦ (p : ℝ)).subtype_mk
      fun p : Ioi (0 : ℝ) ↦ p.2)

private lemma unique_scale_family_of_unit_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : ∀ {α : ℝ}, 0 < α → (E →L[ℂ] E)} {J : ℝ → (E →L[ℂ] E)}
    (hI_semi : ∀ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β), I hα ∘L I hβ = I (add_pos hα hβ))
    (hI_cont : ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then I hα else 0) (Ioi 0))
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hunit : ∀ {m : ℕ} (hm : 1 ≤ m),
      J (1 / (m : ℝ)) = I (one_div_pos.mpr (Nat.cast_pos.mpr hm)))
    (hcont : ∃ τ : TopologicalSpace (E →L[ℂ] E),
      @T2Space _ τ ∧ (ContinuousLinearMap.topologicalSpace : TopologicalSpace (E →L[ℂ] E)) ≤ τ ∧
        @ContinuousOn _ _ _ τ J (Ioi 0)) :
    ∀ {α : ℝ} (hα : 0 < α), J α = I hα := by
  let F : ℝ → (E →L[ℂ] E) := fun α ↦ if hα : 0 < α then I hα else 0
  have hF_apply : ∀ {α : ℝ} (hα : 0 < α), F α = I hα := fun hα ↦ dite_eq_left hα
  obtain ⟨τ, ht2, hle, hJ_cont⟩ := hcont
  have hF_tau : @ContinuousOn ℝ (E →L[ℂ] E) _ τ F (Ioi 0) :=
    (@continuousOn_iff ℝ (E →L[ℂ] E) _ τ).mpr (fun x hx U hU hxU ↦
      ((@continuousOn_iff ℝ (E →L[ℂ] E) _
          (ContinuousLinearMap.topologicalSpace : TopologicalSpace (E →L[ℂ] E))).mp hI_cont)
        x hx U (hle U hU) hxU)
  intro α hα; rw [← hF_apply hα]
  refine eq_on_Ioi_of_eq_on_pos_rat ht2 hJ_cont hF_tau (fun {q} hq ↦ ?_) hα
  exact eq_on_pos_rat_of_unit (G := F) hsemi
    (fun {a b} ha hb ↦ by rw [hF_apply ha, hF_apply hb, hF_apply (add_pos ha hb), hI_semi])
    (fun hm ↦ by rw [hF_apply (one_div_pos.mpr (Nat.cast_pos.mpr hm))]; exact hunit hm) hq

/-- **Cartwright–McMullen uniqueness theorem on $C([0, 1], \mathbb{C})$ with weak positivity
`(iii*)`** (`\label{Thm:CMorig}` and `\label{Sec:nopos}`). -/
theorem unique_rlIntegralZeroOpCont_of_weakPos
    {J : ℝ → (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))}
    (hone : J 1 = rlIntegralZeroOpCont 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hweakPos : ∀ {α : ℝ}, 0 < α →
      ∃ f : C(Icc (0 : ℝ) 1, ℂ),
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < extendZeroCont f t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < extendZeroCont (J α f) t))
    (hcont : ∃ τ : TopologicalSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)),
      @T2Space _ τ ∧
        (ContinuousLinearMap.topologicalSpace :
          TopologicalSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))) ≤ τ ∧
        @ContinuousOn _ _ _ τ J (Ioi 0)) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlIntegralZeroOpCont α hα := by
  refine unique_scale_family_of_unit_eq (fun ha hb ↦ rlIntegralZeroOpCont_comp ha hb)
    (continuousOn_dite_Ioi_of_continuousOn_univ continuousOn_rlIntegralZeroOpCont)
    hsemi (fun {m} hm ↦ ?_) hcont
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨η, hηm, hJ1m⟩ := mth_root_of_semigroup_one_cont hone hsemi hm
  obtain ⟨f, hf_pos, hJf_pos⟩ := hweakPos h1m
  have hrl_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (0 : ℂ) < extendZeroCont (rlIntegralZeroOpCont (1 / (m : ℝ)) h1m f) t := by
    filter_upwards [rlIntegralZero_ae_pos_of_ae_pos h1m (integrableOn_extendZeroCont_Ioo f) hf_pos,
      ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rw [extendZeroCont_apply_mem _ (Ioo_subset_Icc_self ht_mem), rlIntegralZeroOpCont_apply]
    exact ht
  have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.mpr (by simp)
  obtain ⟨t, ht_mem, htJ, htrl⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (hJf_pos.and hrl_pos)).exists
  have hpt : extendZeroCont (J (1 / (m : ℝ)) f) t =
      η * extendZeroCont (rlIntegralZeroOpCont (1 / (m : ℝ)) h1m f) t := by
    rw [extendZeroCont_apply_mem _ (Ioo_subset_Icc_self ht_mem),
      extendZeroCont_apply_mem _ (Ioo_subset_Icc_self ht_mem), hJ1m,
      smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [hJ1m, eq_one_of_norm_eq_one_of_pos_mul (norm_eq_one_of_pow_eq_one hm hηm) htJ htrl hpt,
    one_smul]

/-- **Cartwright–McMullen uniqueness theorem on $L^p([0, 1])$ ($1 \le p \le \infty$) with weak
positivity `(iii*)`** (`\label{Thm:CMorig}` and `\label{Sec:nopos}`). -/
theorem unique_rlIntegralZeroOpLp_of_weakPos (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J : ℝ → (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))}
    (hone : J 1 = rlIntegralZeroOpLp p 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hweakPos : ∀ {α : ℝ}, 0 < α →
      ∃ f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)),
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) < (f : ℝ → ℂ) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) < (J α f : ℝ → ℂ) t))
    (hcont : ∃ τ : TopologicalSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))),
      @T2Space _ τ ∧
        (ContinuousLinearMap.topologicalSpace :
          TopologicalSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
            Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))) ≤ τ ∧
        @ContinuousOn _ _ _ τ J (Ioi 0)) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlIntegralZeroOpLp p α hα := by
  refine unique_scale_family_of_unit_eq (fun ha hb ↦ rlIntegralZeroOpLp_comp p ha hb)
    (continuousOn_dite_Ioi_of_continuousOn_univ (continuousOn_rlIntegralZeroOpLp p))
    hsemi (fun {m} hm ↦ ?_) hcont
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨η, hηm, hJ1m⟩ := mth_root_of_semigroup_one_lp p hone hsemi hm
  obtain ⟨f, hf_pos, hJf_pos⟩ := hweakPos h1m
  have hf_int : IntegrableOn (f : ℝ → ℂ) (Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.mono_set (((Lp.memLp f).mono_exponent Fact.out).integrable le_rfl)
      Ioo_subset_Icc_self
  have hrl_pos : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (0 : ℂ) < (rlIntegralZeroOpLp p (1 / (m : ℝ)) h1m f : ℝ → ℂ) t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (rlIntegralZeroOpLp_coeFn_ae p (1 / (m : ℝ)) h1m f),
      rlIntegralZero_ae_pos_of_ae_pos h1m hf_int
        (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hf_pos)] with t h1 _
    rwa [h1]
  have hsm_ioo : (J (1 / (m : ℝ)) f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ η * (rlIntegralZeroOpLp p (1 / (m : ℝ)) h1m f : ℝ → ℂ) t := by
    rw [hJ1m, smul_apply]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (Lp.coeFn_smul η (rlIntegralZeroOpLp p (1 / (m : ℝ)) h1m f))] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
  have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.mpr (by simp)
  obtain ⟨t, htJ, htrl, ht_eq⟩ := ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
    hJf_pos).and (hrl_pos.and hsm_ioo)).exists
  rw [hJ1m, eq_one_of_norm_eq_one_of_pos_mul (norm_eq_one_of_pow_eq_one hm hηm) htJ htrl ht_eq,
    one_smul]

/-- **Cartwright–McMullen uniqueness theorem on $C([0, 1], \mathbb{C})$ with full positivity
`(iii)`** (`\label{Thm:CMorig}`). -/
theorem unique_rlIntegralZeroOpCont
    {J : ℝ → (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))}
    (hone : J 1 = rlIntegralZeroOpCont 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α → ∀ f : C(Icc (0 : ℝ) 1, ℂ),
      (∀ x : Icc (0 : ℝ) 1, (0 : ℂ) ≤ f x) → ∀ x : Icc (0 : ℝ) 1, (0 : ℂ) ≤ J α f x)
    (hcont : ∃ τ : TopologicalSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)),
      @T2Space _ τ ∧
        (ContinuousLinearMap.topologicalSpace :
          TopologicalSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))) ≤ τ ∧
        @ContinuousOn _ _ _ τ J (Ioi 0)) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlIntegralZeroOpCont α hα := by
  refine unique_scale_family_of_unit_eq (fun ha hb ↦ rlIntegralZeroOpCont_comp ha hb)
    (continuousOn_dite_Ioi_of_continuousOn_univ continuousOn_rlIntegralZeroOpCont)
    hsemi (fun {m} hm ↦ ?_) hcont
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨η, hηm, hJ1m⟩ := mth_root_of_semigroup_one_cont hone hsemi hm
  have hη_norm : ‖η‖ = 1 := norm_eq_one_of_pow_eq_one hm hηm
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, norm_zero] at hη_norm; norm_num at hη_norm
  have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.mpr (by simp)
  obtain ⟨t, ht_mem, htrl⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and (rlIntegralZeroOpCont_constOneCont_ae_pos h1m)).exists
  have ht_icc := Ioo_subset_Icc_self ht_mem
  have hpt : extendZeroCont (J (1 / (m : ℝ)) constOneCont) t =
      η * extendZeroCont (rlIntegralZeroOpCont (1 / (m : ℝ)) h1m constOneCont) t := by
    rw [extendZeroCont_apply_mem _ ht_icc, extendZeroCont_apply_mem _ ht_icc, hJ1m,
      smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have htJ : (0 : ℂ) < extendZeroCont (J (1 / (m : ℝ)) constOneCont) t := by
    refine lt_of_le_of_ne ?_ (by rw [hpt, ne_comm]; exact mul_ne_zero hη_ne (ne_of_gt htrl))
    rw [extendZeroCont_apply_mem _ ht_icc]
    exact hpos h1m constOneCont (fun _ ↦ by rw [constOneCont_apply]; exact zero_le_one) ⟨t, ht_icc⟩
  rw [hJ1m, eq_one_of_norm_eq_one_of_pos_mul hη_norm htJ htrl hpt, one_smul]

/-- **Cartwright–McMullen uniqueness theorem on $L^p([0, 1])$ ($1 \le p \le \infty$) with full
positivity `(iii)`** (`\label{Thm:CMorig}`). -/
theorem unique_rlIntegralZeroOpLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J : ℝ → (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))}
    (hone : J 1 = rlIntegralZeroOpLp p 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hpos : ∀ {α : ℝ}, 0 < α → ∀ f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)),
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) ≤ (f : ℝ → ℂ) t) →
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) ≤ (J α f : ℝ → ℂ) t)
    (hcont : ∃ τ : TopologicalSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))),
      @T2Space _ τ ∧
        (ContinuousLinearMap.topologicalSpace :
          TopologicalSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
            Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))) ≤ τ ∧
        @ContinuousOn _ _ _ τ J (Ioi 0)) :
    ∀ {α : ℝ} (hα : 0 < α), J α = rlIntegralZeroOpLp p α hα := by
  refine unique_scale_family_of_unit_eq (fun ha hb ↦ rlIntegralZeroOpLp_comp p ha hb)
    (continuousOn_dite_Ioi_of_continuousOn_univ (continuousOn_rlIntegralZeroOpLp p))
    hsemi (fun {m} hm ↦ ?_) hcont
  have h1m : 0 < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  obtain ⟨η, hηm, hJ1m⟩ := mth_root_of_semigroup_one_lp p hone hsemi hm
  have hη_norm : ‖η‖ = 1 := norm_eq_one_of_pow_eq_one hm hηm
  have hη_ne : η ≠ 0 := by intro h0; rw [h0, norm_zero] at hη_norm; norm_num at hη_norm
  have hJ_nonneg : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      (0 : ℂ) ≤ (J (1 / (m : ℝ)) (constOneLp p) : ℝ → ℂ) t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (hpos h1m (constOneLp p) (by
        filter_upwards [constOneLp_ae_eq p] with t ht; rw [ht]; exact zero_le_one))
  have hsm_ioo : (J (1 / (m : ℝ)) (constOneLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ η * (rlIntegralZeroOpLp p (1 / (m : ℝ)) h1m (constOneLp p) : ℝ → ℂ) t := by
    rw [hJ1m, smul_apply]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
      (Lp.coeFn_smul η (rlIntegralZeroOpLp p (1 / (m : ℝ)) h1m (constOneLp p)))] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]
  have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.mpr (by simp)
  obtain ⟨t, htrl, hnonneg, ht_eq⟩ :=
    ((rlIntegralZeroOpLp_constOneLp_ae_pos p h1m).and (hJ_nonneg.and hsm_ioo)).exists
  have htJ : (0 : ℂ) < (J (1 / (m : ℝ)) (constOneLp p) : ℝ → ℂ) t :=
    lt_of_le_of_ne hnonneg (by rw [ht_eq, ne_comm]; exact mul_ne_zero hη_ne (ne_of_gt htrl))
  rw [hJ1m, eq_one_of_norm_eq_one_of_pos_mul hη_norm htJ htrl ht_eq, one_smul]

private lemma setIntegral_mul_rlKernel_nonneg {α x : ℝ} (hα : 0 < α) {F : ℝ → ℂ}
    (hint : IntegrableOn (fun y ↦ F y * rlKernel α y) (Ioo 0 x) volume)
    (hF : ∀ᵐ y ∂volume.restrict (Ioo 0 x), (0 : ℂ) ≤ F y) :
    (0 : ℂ) ≤ ∫ y in Ioo 0 x, F y * rlKernel α y := by
  have him : (∫ y in Ioo 0 x, F y * rlKernel α y).im = 0 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with y hFy hy
    simp [rlKernel_of_pos hy.1, Complex.mul_im, (Complex.le_def.mp hFy).2.symm]
  have hre : 0 ≤ (∫ y in Ioo 0 x, F y * rlKernel α y).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    refine setIntegral_nonneg_ae measurableSet_Ioo ?_
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with y hFy hy
    simp only [Complex.reCLM_apply, rlKernel_of_pos hy.1, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (Complex.le_def.mp hFy).1
      (div_nonneg (Real.rpow_nonneg hy.1.le _) (Real.Gamma_nonneg_of_nonneg hα.le))
  exact Complex.le_def.mpr ⟨hre, him.symm⟩

/-- **Existence / non-vacuity for `Thm:CMorig` on $C([0, 1], \mathbb{C})$**: the Riemann–Liouville
family $\{I_0^\alpha\}_{\alpha > 0}$ satisfies `(i)`, `(ii)`, `(iii)`, `(iii*)`, and `(iv)`. -/
theorem rlIntegralZeroOpCont_satisfies_axioms :
    let J : ℝ → (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) :=
      fun α ↦ if hα : 0 < α then rlIntegralZeroOpCont α hα else 0
    J 1 = rlIntegralZeroOpCont 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∀ {α : ℝ}, 0 < α → ∀ f : C(Icc (0 : ℝ) 1, ℂ),
        (∀ x : Icc (0 : ℝ) 1, (0 : ℂ) ≤ f x) → ∀ x : Icc (0 : ℝ) 1, (0 : ℂ) ≤ J α f x) ∧
      (∀ {α : ℝ}, 0 < α →
        ∃ f : C(Icc (0 : ℝ) 1, ℂ),
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < extendZeroCont f t) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) < extendZeroCont (J α f) t)) ∧
      (∃ τ : TopologicalSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)),
        @T2Space _ τ ∧ (inferInstance : TopologicalSpace _) ≤ τ ∧
          @ContinuousOn _ _ _ τ J (Ioi 0)) := by
  dsimp only; refine ⟨dite_eq_left zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro α β hα hβ
    rw [dite_eq_left hα, dite_eq_left hβ, dite_eq_left (add_pos hα hβ), rlIntegralZeroOpCont_comp]
  · intro α hα f hf x
    rw [dite_eq_left hα, rlIntegralZeroOpCont_apply, rlIntegralZero_def]
    rcases eq_or_lt_of_le x.2.1 with hx0 | hpos
    · simp [← hx0]
    · rw [laplaceConv_eq_setIntegral_Ioo_of_nonneg _ _ hpos.le]
      refine setIntegral_mul_rlKernel_nonneg hα (IntegrableOn.mono_set
        ((IntegrableOn.mono_set (integrableOn_rlKernel_Icc hα zero_le_one)
            (Icc_subset_Icc_right x.2.2)).continuousOn_mul
          ((continuousOn_extendZeroCont f).comp (continuous_const.sub continuous_id).continuousOn
            fun y (hy : y ∈ Icc 0 x.1) ↦ ⟨sub_nonneg.mpr hy.2, (sub_le_self x.1 hy.1).trans x.2.2⟩)
          isCompact_Icc) Ioo_subset_Icc_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hxy : x.1 - y ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr hy.2.le, (sub_le_self x.1 hy.1.le).trans x.2.2⟩
      rw [extendZeroCont_apply_mem _ hxy]; exact hf ⟨x.1 - y, hxy⟩
  · intro α hα
    refine ⟨constOneCont, ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [extendZeroCont_apply_mem _ (Ioo_subset_Icc_self ht), constOneCont_apply]
      exact zero_lt_one
    · rw [dite_eq_left hα]; exact rlIntegralZeroOpCont_constOneCont_ae_pos hα
  · exact ⟨inferInstance, inferInstance, le_rfl,
      continuousOn_dite_Ioi_of_continuousOn_univ continuousOn_rlIntegralZeroOpCont⟩

/-- **Existence / non-vacuity for `Thm:CMorig` on $L^p([0, 1])$ ($1 \le p \le \infty$)**: the
Riemann–Liouville family $\{I_0^\alpha\}_{\alpha > 0}$ satisfies `(i)`, `(ii)`, `(iii)`, `(iii*)`,
and `(iv)`. -/
theorem rlIntegralZeroOpLp_satisfies_axioms (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let J : ℝ → (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :=
      fun α ↦ if hα : 0 < α then rlIntegralZeroOpLp p α hα else 0
    J 1 = rlIntegralZeroOpLp p 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∀ {α : ℝ}, 0 < α → ∀ f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)),
        (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) ≤ (f : ℝ → ℂ) t) →
          ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) ≤ (J α f : ℝ → ℂ) t) ∧
      (∀ {α : ℝ}, 0 < α →
        ∃ f : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)),
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) < (f : ℝ → ℂ) t) ∧
          (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), (0 : ℂ) < (J α f : ℝ → ℂ) t)) ∧
      (∃ τ : TopologicalSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
          Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))),
        @T2Space _ τ ∧ (inferInstance : TopologicalSpace _) ≤ τ ∧
          @ContinuousOn _ _ _ τ J (Ioi 0)) := by
  dsimp only; refine ⟨dite_eq_left zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro α β hα hβ
    rw [dite_eq_left hα, dite_eq_left hβ, dite_eq_left (add_pos hα hβ), rlIntegralZeroOpLp_comp]
  · intro α hα f hf
    rw [dite_eq_left hα]
    have hf_int : IntegrableOn (f : ℝ → ℂ) (Ioo (0 : ℝ) 1) volume :=
      IntegrableOn.mono_set (((Lp.memLp f).mono_exponent Fact.out).integrable le_rfl)
        Ioo_subset_Icc_self
    have hU : Integrable ((Ioo (0 : ℝ) 1).indicator (f : ℝ → ℂ)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hf_int
    have hV : Integrable ((Ioo (0 : ℝ) 1).indicator (rlKernel α)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_rlKernel_Ioo hα zero_le_one)
    have hprod_int : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        IntegrableOn (fun y ↦ (((x - y) ^ (α - 1) : ℝ) : ℂ) * (f : ℝ → ℂ) y)
          (Ioo 0 x) volume := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hU.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ) hV] with x hx hx_mem
      refine (hx.const_mul (Real.Gamma α : ℂ)).integrableOn.congr_fun
        (fun y (hy : y ∈ Ioo 0 x) ↦ ?_) measurableSet_Ioo
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_le hx_mem.2.le⟩
      have hxy1 : x - y ∈ Ioo (0 : ℝ) 1 :=
        ⟨sub_pos.mpr hy.2, (sub_lt_self x hy.1).trans_le hx_mem.2.le⟩
      dsimp only
      rw [indicator_of_mem hy1, indicator_of_mem hxy1, rlKernel_of_pos hxy1.1,
        ContinuousLinearMap.mul_apply', mul_left_comm, Complex.ofReal_div,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'), mul_comm]
    have hf_ioo : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), (0 : ℂ) ≤ (f : ℝ → ℂ) y :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hf
    have h_ioo : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        (0 : ℂ) ≤ (rlIntegralZeroOpLp p α hα f : ℝ → ℂ) x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
          (rlIntegralZeroOpLp_coeFn_ae p α hα f),
        hprod_int, ae_restrict_mem measurableSet_Ioo] with x hx hint hx_mem
      rw [hx, rlIntegralZero_eq_setIntegral_Ioo α (f : ℝ → ℂ) hx_mem.1.le]
      have him : (∫ y in Ioo 0 x, (((x - y) ^ (α - 1) : ℝ) : ℂ) * (f : ℝ → ℂ) y).im = 0 := by
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo_right hx_mem.2.le) hf_ioo,
          ae_restrict_mem measurableSet_Ioo] with y hfy _
        simp [Complex.mul_im, (Complex.le_def.mp hfy).2.symm]
      have hre : 0 ≤ (∫ y in Ioo 0 x, (((x - y) ^ (α - 1) : ℝ) : ℂ) * (f : ℝ → ℂ) y).re := by
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
        refine setIntegral_nonneg_ae measurableSet_Ioo ?_
        rw [← ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo_right hx_mem.2.le) hf_ioo,
          ae_restrict_mem measurableSet_Ioo] with y hfy hy
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy.2.le) _) (Complex.le_def.mp hfy).1
      rw [← Complex.ofReal_inv]
      exact mul_nonneg (Complex.le_def.mpr
        ⟨inv_nonneg.mpr (Real.Gamma_nonneg_of_nonneg hα.le), rfl⟩)
        (Complex.le_def.mpr ⟨hre, him.symm⟩)
    rw [ae_restrict_iff' measurableSet_Icc]
    rw [ae_restrict_iff' measurableSet_Ioo] at h_ioo
    filter_upwards [h_ioo, Ioo_ae_eq_Icc (α := ℝ) (μ := volume)] with x hx hset hx_icc
    exact hx (hset.mpr hx_icc)
  · intro α hα
    refine ⟨constOneLp p, ?_, ?_⟩
    · filter_upwards [constOneLp_ae_eq p] with t ht; rw [ht]; exact zero_lt_one
    · rw [dite_eq_left hα, ae_restrict_iff' measurableSet_Icc]
      have hpos := (ae_restrict_iff' measurableSet_Ioo).mp
        (rlIntegralZeroOpLp_constOneLp_ae_pos p hα)
      filter_upwards [hpos, Ioo_ae_eq_Icc (α := ℝ) (μ := volume)] with t ht hset ht_icc
      exact ht (hset.mpr ht_icc)
  · exact ⟨inferInstance, inferInstance, le_rfl,
      continuousOn_dite_Ioi_of_continuousOn_univ (continuousOn_rlIntegralZeroOpLp p)⟩

end Papers.arxiv_2608_00021

end
