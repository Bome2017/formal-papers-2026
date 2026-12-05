module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00135.Defs
public import Papers.arxiv_2601_00135.SemchankauWrapping
public import Papers.arxiv_2601_00135.FiniteFieldFourier

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Generalised Fermat Equations over Finite Fields

This module formalizes the finite-field main theorem and its two immediate corollaries from
Chow–Lim–Mudgal (`arXiv:2601.00135`, `DenseFermat.tex` Sections 1 and 4.3):

1. **Generalised Fermat equations in dense variables over finite fields**
   (`thm1_2_dense_fermat_finite_field`): for any partition `[s] = I_1 ∪ ... ∪ I_r` (`s ≥ 3`),
   strictly increasing positive exponents `i_1 < ... < i_r`, and `κ > 0`, any subset `A ⊆ F` of a
   finite field of sufficiently large prime characteristic `p` with density at least
   `∏_j (r k_j)⁻¹ + κ` admits `≫_{s, i_r, κ} |F|^{s - 1}` solutions in `A^s` to
   `∑_j ∑_{n ∈ I_j} c_n x_n^{i_j} = u`.
2. **Dense `x + y = z^2` in `𝔽_p`** (`cor1_1_dense_sum_eq_sq`): specialization to `r = 2`,
   `(i_1, i_2) = (1, 2)`, `I_1 = {1, 2}`, `I_2 = {3}`, `u = 0` over `ZMod p`.
3. **Dense Waring-type equations over finite fields** (`cor1_3_dense_waring_finite_field`):
   specialization to `r = 1`, `i_1 = k`.

## Main declarations

- `Papers.arxiv_2601_00135.thm1_2_dense_fermat_finite_field`
- `Papers.arxiv_2601_00135.cor1_1_dense_sum_eq_sq`
- `Papers.arxiv_2601_00135.cor1_3_dense_waring_finite_field`

## Source correspondence

- `DenseFermat.tex` Section 1: `cor1_1_dense_sum_eq_sq`.
- `DenseFermat.tex` Section 1 & Section 4.3: `thm1_2_dense_fermat_finite_field`.
- `DenseFermat.tex` Section 1: `cor1_3_dense_waring_finite_field`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2601_00135

universe u

/-! ### Private Algebraic, Analytic, and Combinatorial Helpers -/

private lemma card_filter_mul_pow_eq_le
    {F : Type*} [Field F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) (A : Finset F) (y : F) :
    #(A.filter fun a : F ↦ c * a ^ k = y) ≤ k := by
  let P : Polynomial F := Polynomial.C c * Polynomial.X ^ k - Polynomial.C y
  have hcoeff : P.coeff k = c := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
      Polynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero]
  have hP_ne : P ≠ 0 := fun h0 ↦ hc (by rw [← hcoeff, h0, Polynomial.coeff_zero])
  have hdeg : P.natDegree ≤ k := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le c (Polynomial.X ^ k)).trans
        (Polynomial.natDegree_X_pow_le k)
    · simp
  have hsub : (A.filter fun a : F ↦ c * a ^ k = y) ⊆ P.roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have ha' : c * a ^ k = y := (Finset.mem_filter.mp ha).2
    simp [P, ha']
  calc #(A.filter fun a : F ↦ c * a ^ k = y)
      ≤ #P.roots.toFinset := Finset.card_le_card hsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ k := hdeg

private lemma card_filter_mul_pow_mem_le
    {F : Type*} [Field F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) (A Y : Finset F) :
    #(A.filter fun a : F ↦ c * a ^ k ∈ Y) ≤ k * #Y := by
  calc #(A.filter fun a : F ↦ c * a ^ k ∈ Y)
      = ∑ y ∈ Y, #((A.filter fun a : F ↦ c * a ^ k ∈ Y).filter fun a ↦ c * a ^ k = y) :=
        Finset.card_eq_sum_card_fiberwise fun _ ha ↦ (Finset.mem_filter.mp ha).2
    _ ≤ ∑ _y ∈ Y, k := Finset.sum_le_sum fun y _ ↦ card_filter_mul_pow_eq_le hc hk _ y
    _ = #Y * k := by simp
    _ = k * #Y := mul_comm _ _

private lemma card_le_mul_card_image_mul_pow
    {F : Type*} [Field F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) {k : ℕ} (hk : 1 ≤ k) (A : Finset F) :
    #A ≤ k * #(A.image fun a : F ↦ c * a ^ k) := by
  have hfilt : A.filter (fun a : F ↦ c * a ^ k ∈ A.image fun b : F ↦ c * b ^ k) = A := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
    intro ha
    exact ⟨a, ha, rfl⟩
  simpa only [hfilt] using card_filter_mul_pow_mem_le hc hk A (A.image fun a : F ↦ c * a ^ k)

private lemma prime_le_card_finiteField (p : ℕ)
    {F : Type*} [Field F] [Fintype F] [CharP F p] :
    p ≤ Fintype.card F := by
  obtain ⟨m, _, hm⟩ := FiniteField.card F p
  rw [hm]
  exact Nat.le_self_pow m.2.ne' p

private lemma natCard_proper_addSubgroup_le_div_prime (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p]
    {H : AddSubgroup F} (hH : H ≠ ⊤) :
    (Nat.card H : ℝ) ≤ (Fintype.card F : ℝ) / (p : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨m, _, hm⟩ := FiniteField.card F p
  have hdvd : Nat.card H ∣ p ^ (m : ℕ) := by
    rw [← hm, ← Nat.card_eq_fintype_card]
    exact ⟨H.index, (AddSubgroup.card_mul_index H).symm⟩
  have hlt : Nat.card H < p ^ (m : ℕ) := by
    rw [← hm, ← Nat.card_eq_fintype_card]
    have hlt_fin : Fintype.card H < Fintype.card F := by
      have hne : (Finset.univ.filter fun x : F ↦ x ∈ H) ≠ Finset.univ := by
        intro heq
        apply hH
        rw [eq_top_iff]
        intro x _
        have hx : x ∈ Finset.univ.filter (fun x : F ↦ x ∈ H) := by
          rw [heq]; exact Finset.mem_univ x
        exact (Finset.mem_filter.mp hx).2
      have hssub : (Finset.univ.filter fun x : F ↦ x ∈ H) ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
      have hcardH : Fintype.card H = #(Finset.univ.filter fun x : F ↦ x ∈ H) := by
        rw [Fintype.card_of_subtype (Finset.univ.filter fun x : F ↦ x ∈ H)]
        intro x; simp
      rw [hcardH]
      exact Finset.card_lt_card hssub
    simpa only [Nat.card_eq_fintype_card] using hlt_fin
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk_lt : k < (m : ℕ) := by
    by_contra hge
    push Not at hge
    have hle : p ^ (m : ℕ) ≤ p ^ k := Nat.pow_le_pow_right hp.pos hge
    omega
  have hmul : p * Nat.card H ≤ Fintype.card F := by
    rw [hm, hk, ← pow_succ']
    exact Nat.pow_le_pow_right hp.pos hk_lt
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp.pos), mul_comm]
  exact_mod_cast hmul

private lemma one_add_pow_le_one_add_two_mul {x : ℝ} {r : ℕ}
    (hx0 : 0 ≤ x) (hrx : (r : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ r ≤ 1 + 2 * (r : ℝ) * x := by
  have hexp1 : (1 + x) ^ r ≤ Real.exp ((r : ℝ) * x) := by
    calc (1 + x) ^ r ≤ (Real.exp x) ^ r := by
          gcongr
          linarith [Real.add_one_le_exp x]
      _ = Real.exp ((r : ℝ) * x) := (Real.exp_nat_mul x r).symm
  have hy0 : 0 ≤ (r : ℝ) * x := mul_nonneg (Nat.cast_nonneg r) hx0
  have hneg : 1 - (r : ℝ) * x ≤ (Real.exp ((r : ℝ) * x))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-((r : ℝ) * x))]
  have hprod : (1 - (r : ℝ) * x) * Real.exp ((r : ℝ) * x) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos ((r : ℝ) * x)).le
    rwa [inv_mul_cancel₀ (Real.exp_pos ((r : ℝ) * x)).ne'] at hmul
  have hexp2 : Real.exp ((r : ℝ) * x) ≤ 1 + 2 * (r : ℝ) * x := by
    nlinarith
  exact hexp1.trans hexp2

private lemma exists_nat_mul_log_pow_div_sqrt_lt (K : ℝ) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → K * (Real.log n) ^ m / Real.sqrt n < η := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ K * (Real.log x) ^ m / Real.sqrt x)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (m : ℝ) / x ^ (1 / 2 : ℝ))
        Filter.atTop (nhds 0) :=
      (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h1 : Filter.Tendsto (fun x : ℝ ↦ K * ((Real.log x) ^ (m : ℝ) / x ^ (1 / 2 : ℝ)))
        Filter.atTop (nhds (K * 0)) := h0.const_mul K
    rw [mul_zero] at h1
    refine h1.congr fun x ↦ ?_
    rw [Real.rpow_natCast, Real.sqrt_eq_rpow, mul_div_assoc]
  have hev : ∀ᶠ x : ℝ in Filter.atTop, K * (Real.log x) ^ m / Real.sqrt x < η :=
    (tendsto_order.mp hlim).2 η hη
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨Nat.ceil X, fun n hn ↦ hX (n : ℝ) ?_⟩
  exact (Nat.le_ceil X).trans (Nat.cast_le.mpr hn)

private lemma rpow_nat_inv_cancel {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ ((n : ℝ)⁻¹) = x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx, mul_inv_cancel₀ hnR, Real.rpow_one]

private lemma prod_le_arith_mean_pow {r : ℕ} (hr : 1 ≤ r) (z : Fin r → ℝ)
    (hz : ∀ j : Fin r, 0 ≤ z j) :
    (∏ j : Fin r, z j) ≤ ((∑ j : Fin r, z j) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have ham := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin r))
    (fun _ ↦ (r : ℝ)⁻¹) z (fun _ _ ↦ by positivity)
    (by simp [mul_inv_cancel₀ hr_pos.ne']) (fun j _ ↦ hz j)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hz j) _) ham r
  have hlhs : (∏ j : Fin r, (z j) ^ ((r : ℝ)⁻¹)) ^ r = ∏ j : Fin r, z j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz j), inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
  have hrhs : ∑ j : Fin r, (r : ℝ)⁻¹ * z j = (∑ j : Fin r, z j) / (r : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hpow

private lemma sum_piFinset_prod_eq_prod_sum {r s : ℕ} (S : Fin r → Finset (Fin s))
    (f : Fin s → ℝ) :
    ∑ nv ∈ Fintype.piFinset S, ∏ j : Fin r, f (nv j) =
      ∏ j : Fin r, ∑ n ∈ S j, f n := by
  calc ∑ nv ∈ Fintype.piFinset S, ∏ j : Fin r, f (nv j)
      = ∑ g : (∀ j : Fin r, S j), ∏ j : Fin r, f (g j).1 :=
        (Finset.sum_bij (fun (g : ∀ j : Fin r, S j) _ (j : Fin r) ↦ (g j).1)
          (fun g _ ↦ Fintype.mem_piFinset.mpr fun j ↦ (g j).2)
          (fun g₁ _ g₂ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j))
          (fun nv hnv ↦ ⟨fun j ↦ ⟨nv j, Fintype.mem_piFinset.mp hnv j⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
    _ = ∏ j : Fin r, ∑ n : S j, f n.1 :=
        (Fintype.prod_sum (fun (j : Fin r) (n : S j) ↦ f n.1)).symm
    _ = ∏ j : Fin r, ∑ n ∈ S j, f n :=
        Finset.prod_congr rfl fun j _ ↦ Finset.sum_coe_sort (S j) f

private lemma one_le_four_mul_log_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    (1 : ℝ) ≤ 4 * Real.log p := by
  have hexp : Real.exp 1 ≤ (p : ℝ) := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hlog : (1 : ℝ) ≤ Real.log p := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  linarith

/-! ### Main Theorem and Corollaries over Finite Fields -/

/-- **Generalised Fermat equations in dense variables over finite fields**: given a partition `P`
of `Fin s` (`s ≥ 3`) into `r ≥ 1` discrete intervals of sizes `P.sizes j`, strictly increasing
positive exponents `exps`, and `κ > 0`, there exist `ε₀ > 0` and `P₀ : ℕ` such that for every
`0 < ε ≤ ε₀`, every prime `p ≥ P₀`, every finite field `F` of characteristic `p`, every `u : F`,
nonzero coefficients `c : Fin s → F`, and subset `A ⊆ F` with
`|A| ≥ (∏ j, (r * P.sizes j)⁻¹ + κ) * |F|`, the generalised Fermat equation has at least
`ε * |F| ^ (s - 1)` solutions in `A ^ s`. -/
theorem thm1_2_dense_fermat_finite_field
    {r s : ℕ} (hr : 1 ≤ r) (hs : 3 ≤ s)
    (P : IntervalPartition r s)
    (exps : Fin r → ℕ) (hexps_pos : 1 ≤ exps ⟨0, hr⟩) (hexps_mono : StrictMono exps)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (ε₀ : ℝ) (P₀ : ℕ), 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
          ∀ {F : Type u} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
            (u : F) (c : Fin s → F) (_hc : ∀ n : Fin s, c n ≠ 0) (A : Finset F),
            ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ) *
              (Fintype.card F : ℝ) ≤ (#A : ℝ) →
            ε * (Fintype.card F : ℝ) ^ (s - 1) ≤ (fermatSolCount P exps c u A : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let κ' : ℝ := min κ (1 / (r : ℝ))
  have hκ'_pos : 0 < κ' := lt_min hκ (by positivity)
  have hκ'_le : κ' ≤ κ := min_le_left _ _
  have hκ'_r : (r : ℝ) * (κ' / 10) ≤ 1 / 2 := by
    have h1 : κ' ≤ 1 / (r : ℝ) := min_le_right _ _
    have h2 : (r : ℝ) * κ' ≤ 1 := by
      calc (r : ℝ) * κ' ≤ (r : ℝ) * (1 / (r : ℝ)) := mul_le_mul_of_nonneg_left h1 hr_pos.le
        _ = 1 := mul_one_div_cancel hr_pos.ne'
    linarith
  let ir : ℕ := exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  have hexps_bounds : ∀ j : Fin r, 1 ≤ exps j ∧ exps j ≤ ir := fun j ↦ by
    refine ⟨?_, ?_⟩
    · exact hexps_pos.trans (hexps_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
    · exact hexps_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.2))
  have hir_pos_nat : 1 ≤ ir := (hexps_bounds ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩).1
  have hir_pos : (0 : ℝ) < (ir : ℝ) := Nat.cast_pos.mpr hir_pos_nat
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hwrap_all⟩ := thm3_1_semchankau_wrapping
  obtain ⟨C₄, hC₄, hwrap⟩ := hwrap_all s hs
  let δ : ℝ := min 1 (κ' / (ir : ℝ))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ κ' / (ir : ℝ) := min_le_right _ _
  obtain ⟨c_pcd, M_pcd, hc_pcd, hM_pcd, hpcd⟩ :=
    Finset.exists_dense_tupleAddConvolution_of_subgroup_le s (by omega)
      (half_pos hδ_pos) (by positivity : 0 < κ' / 10)
  let t₁ : ℝ := (δ / (4 * C₃)) ^ (2 * s)
  let t₂ : ℝ := (c_pcd / (2 * C₄ * δ⁻¹ ^ s)) ^ 2
  let t₃ : ℝ := (κ' / (10 * (r : ℝ) * (ir : ℝ) * C₃)) ^ (2 * s)
  let ε₀ : ℝ := min 1 (min t₁ (min t₂ t₃))
  have ht₁_pos : 0 < t₁ := by positivity
  have ht₂_pos : 0 < t₂ := by positivity
  have ht₃_pos : 0 < t₃ := by positivity
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (lt_min ht₁_pos (lt_min ht₂_pos ht₃_pos))
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_t₁ : ε₀ ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_t₂ : ε₀ ≤ t₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀_t₃ : ε₀ ≤ t₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2s_ne : 2 * s ≠ 0 := by omega
  have h2s_cast : ((2 * s : ℕ) : ℝ) = 2 * (s : ℝ) := by push_cast; ring
  have hC₃_lt_half : C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) < δ / 2 := by
    have hpow : ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ δ / (4 * C₃) := by
      calc ε₀ ^ ((2 * (s : ℝ))⁻¹)
          ≤ t₁ ^ ((2 * (s : ℝ))⁻¹) := Real.rpow_le_rpow hε₀_pos.le hε₀_t₁ (by positivity)
        _ = ((δ / (4 * C₃)) ^ (2 * s)) ^ (((2 * s : ℕ) : ℝ)⁻¹) := by rw [h2s_cast]
        _ = δ / (4 * C₃) := rpow_nat_inv_cancel (by positivity) h2s_ne
    have hmul : C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ δ / 4 := by
      calc C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ C₃ * (δ / (4 * C₃)) := by gcongr
        _ = δ / 4 := by field_simp [hC₃.ne']
    linarith
  have hC₄_lt_pcd : C₄ * δ⁻¹ ^ s * ε₀ ^ (1 / 2 : ℝ) < c_pcd := by
    have hpow : ε₀ ^ (1 / 2 : ℝ) ≤ c_pcd / (2 * C₄ * δ⁻¹ ^ s) := by
      calc ε₀ ^ (1 / 2 : ℝ)
          ≤ t₂ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hε₀_pos.le hε₀_t₂ (by norm_num)
        _ = ((c_pcd / (2 * C₄ * δ⁻¹ ^ s)) ^ 2) ^ (((2 : ℕ) : ℝ)⁻¹) := by
            dsimp [t₂]; rw [one_div]
        _ = c_pcd / (2 * C₄ * δ⁻¹ ^ s) := rpow_nat_inv_cancel (by positivity) two_ne_zero
    have hmul : C₄ * δ⁻¹ ^ s * ε₀ ^ (1 / 2 : ℝ) ≤ c_pcd / 2 := by
      calc C₄ * δ⁻¹ ^ s * ε₀ ^ (1 / 2 : ℝ)
          ≤ C₄ * δ⁻¹ ^ s * (c_pcd / (2 * C₄ * δ⁻¹ ^ s)) := by gcongr
        _ = c_pcd / 2 := by
            have hne : C₄ * δ⁻¹ ^ s ≠ 0 := by positivity
            field_simp [hne]
    linarith
  have hE₁_lt : (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) < κ' / 5 := by
    have hpow : ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ κ' / (10 * (r : ℝ) * (ir : ℝ) * C₃) := by
      calc ε₀ ^ ((2 * (s : ℝ))⁻¹)
          ≤ t₃ ^ ((2 * (s : ℝ))⁻¹) := Real.rpow_le_rpow hε₀_pos.le hε₀_t₃ (by positivity)
        _ = ((κ' / (10 * (r : ℝ) * (ir : ℝ) * C₃)) ^ (2 * s)) ^ (((2 * s : ℕ) : ℝ)⁻¹) := by
            rw [h2s_cast]
        _ = κ' / (10 * (r : ℝ) * (ir : ℝ) * C₃) := rpow_nat_inv_cancel (by positivity) h2s_ne
    have hmul : (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) ≤ κ' / 10 := by
      calc (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹)
          ≤ (r : ℝ) * (ir : ℝ) * C₃ * (κ' / (10 * (r : ℝ) * (ir : ℝ) * C₃)) := by gcongr
        _ = κ' / 10 := by
            have hne : (r : ℝ) * (ir : ℝ) * C₃ ≠ 0 := by positivity
            field_simp [hne]
    linarith
  let τ_min : ℝ := min (1 / 2)
    (C₁ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * δ ^ (1 / 2 : ℝ) * ε₀ ^ (Nat.ceil (ε₀⁻¹ ^ 2) : ℝ))
  have hτ_min_pos : 0 < τ_min := lt_min (by norm_num) (by positivity)
  have hτ_min_le_half : τ_min ≤ 1 / 2 := min_le_left _ _
  have hτ_min_le_lb :
      τ_min ≤ C₁ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * δ ^ (1 / 2 : ℝ) * ε₀ ^ (Nat.ceil (ε₀⁻¹ ^ 2) : ℝ) :=
    min_le_right _ _
  let D : ℕ := Nat.ceil (C₂ * τ_min⁻¹ ^ 2 * Real.log (10 / ε₀))
  let K_err : ℝ := (ir : ℝ) * ((Nat.ceil τ_min⁻¹ : ℝ) ^ D * (4 : ℝ) ^ D) ^ r
  obtain ⟨P_asymp, hP_asymp⟩ :=
    exists_nat_mul_log_pow_div_sqrt_lt K_err (D * r) (by positivity : 0 < κ' / 5)
  let P₀ : ℕ := max 3 (max (ir + 1) (max (Nat.ceil M_pcd) P_asymp))
  refine ⟨ε₀, P₀, hε₀_pos, fun ε hε0 hε_le p _ hp {F} _ _ _ _ u c hc A hA_dense ↦ ?_⟩
  suffices hmain : ε₀ * (Fintype.card F : ℝ) ^ (s - 1) ≤ (fermatSolCount P exps c u A : ℝ) by
    exact (mul_le_mul_of_nonneg_right hε_le (pow_nonneg (Nat.cast_nonneg _) _)).trans hmain
  by_contra hlt_sol
  push Not at hlt_sol
  let q : ℕ := Fintype.card F
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_three : 3 ≤ p := (le_max_left _ _).trans hp
  have hir_lt_p : ir < p := by
    have h1 : ir + 1 ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    omega
  have hM_le_p : M_pcd ≤ (p : ℝ) := by
    have h1 : Nat.ceil M_pcd ≤ p :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hp
    exact (Nat.le_ceil M_pcd).trans (Nat.cast_le.mpr h1)
  have hp_asymp : P_asymp ≤ p :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hp
  have hA_dense' : ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ') * (q : ℝ) ≤
      (#A : ℝ) := by
    have hstep : ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ') * (q : ℝ) ≤
        ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ) * (q : ℝ) := by gcongr
    exact hstep.trans hA_dense
  let An : Fin s → Finset F := fun n ↦ A.image fun a : F ↦ c n * a ^ exps (P.blockOf n)
  have hAn_dense : ∀ n : Fin s, δ * (q : ℝ) ≤ (#(An n) : ℝ) := fun n ↦ by
    have hfib := card_le_mul_card_image_mul_pow (hc n) (hexps_bounds (P.blockOf n)).1 A
    have hle_ir : (#A : ℝ) ≤ (ir : ℝ) * (#(An n) : ℝ) := by
      have h1 : (#A : ℝ) ≤ (exps (P.blockOf n) : ℝ) * (#(An n) : ℝ) := by exact_mod_cast hfib
      have h2 : (exps (P.blockOf n) : ℝ) ≤ (ir : ℝ) :=
        Nat.cast_le.mpr (hexps_bounds (P.blockOf n)).2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
    have hprod_nn : 0 ≤ ∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ)) :=
      Finset.prod_nonneg fun j _ ↦ by positivity
    have hA_ge : κ' * (q : ℝ) ≤ (#A : ℝ) := by
      have h1 : κ' * (q : ℝ) ≤
          ((∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ') * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hprod_nn) hq_pos.le
      exact h1.trans hA_dense'
    have hδ_mul : δ * (q : ℝ) ≤ κ' / (ir : ℝ) * (q : ℝ) := by gcongr
    have hdiv : κ' / (ir : ℝ) * (q : ℝ) ≤ (#(An n) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hir_pos]
      linarith only [hA_ge, hle_ir]
    exact hδ_mul.trans hdiv
  have hAn_conv : (Finset.tupleAddConvolution An u : ℝ) < ε₀ * (q : ℝ) ^ (s - 1) := by
    have hle : (Finset.tupleAddConvolution An u : ℝ) ≤ (fermatSolCount P exps c u A : ℝ) := by
      exact_mod_cast tupleAddConvolution_image_le_fermatSolCount P exps c u A
    exact hle.trans_lt hlt_sol
  obtain ⟨τ, d, W, Y, b, hτd, hW_wrap, hτ_lb, hd_le, hY_le, hAY, hW_conv⟩ :=
    hwrap hε₀_pos hε₀_le1 hδ_pos hδ_le1 An hAn_dense ⟨u, hAn_conv⟩
  have hW_sum_lt : ∑ n : Fin s, (#(W n) : ℝ) < (1 + κ' / 10) * (q : ℝ) := by
    by_contra hge
    push Not at hge
    have hsub : ∀ H : AddSubgroup F, H ≠ ⊤ → (Nat.card H : ℝ) ≤ (q : ℝ) / M_pcd := fun H hH ↦ by
      refine (natCard_proper_addSubgroup_le_div_prime p hH).trans ?_
      exact div_le_div_of_nonneg_left hq_pos.le hM_pcd hM_le_p
    let θ : Fin s → ℝ := fun n ↦ (#(W n) : ℝ) / (q : ℝ)
    have hθ_gt : ∀ n : Fin s, δ / 2 < θ n := fun n ↦ by
      have hsub_card : #(An n) ≤ #(W n) + #(Y n) := by
        calc #(An n) ≤ #(An n \ Y n) + #(Y n) := by
              have h1 : An n ⊆ (An n \ Y n) ∪ Y n := fun x hx ↦ by
                by_cases hxY : x ∈ Y n
                · exact Finset.mem_union_right _ hxY
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxY⟩)
              exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
          _ ≤ #(W n) + #(Y n) := Nat.add_le_add_right (Finset.card_le_card (hAY n)) _
      have hsub_R : (#(An n) : ℝ) ≤ (#(W n) : ℝ) + (#(Y n) : ℝ) := by exact_mod_cast hsub_card
      have hW_gt : (δ / 2) * (q : ℝ) < (#(W n) : ℝ) := by
        have hY_lt : (#(Y n) : ℝ) < (δ / 2) * (q : ℝ) :=
          (hY_le n).trans_lt (mul_lt_mul_of_pos_right hC₃_lt_half hq_pos)
        linarith only [hAn_dense n, hsub_R, hY_lt]
      dsimp [θ]
      rwa [lt_div_iff₀ hq_pos]
    have hθ_sum : 1 + κ' / 10 ≤ ∑ n : Fin s, θ n := by
      dsimp [θ]
      rw [← Finset.sum_div, le_div_iff₀ hq_pos]
      exact hge
    have hθ_card : ∀ n : Fin s, θ n * (q : ℝ) ≤ (#(W n) : ℝ) := fun n ↦ by
      dsimp [θ]
      rw [div_mul_cancel₀ _ hq_pos.ne']
    have hlb := hpcd hsub θ W hθ_gt hθ_sum hθ_card b
    have hub : (Finset.tupleAddConvolution W b : ℝ) < c_pcd * (q : ℝ) ^ (s - 1) :=
      hW_conv.trans_lt (mul_lt_mul_of_pos_right hC₄_lt_pcd (pow_pos hq_pos _))
    linarith only [hlb, hub]
  have hlog_ge1 : (1 : ℝ) ≤ 4 * Real.log p := one_le_four_mul_log_of_three_le hp_three
  have hceil_ge1 : (1 : ℝ) ≤ (Nat.ceil τ_min⁻¹ : ℝ) := by
    have h2 : (2 : ℝ) ≤ τ_min⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hτ_min_pos]
      simpa using hτ_min_le_half
    have h1 : (1 : ℝ) ≤ τ_min⁻¹ := by linarith only [h2]
    exact h1.trans (Nat.le_ceil _)
  have hlog10_nonneg : 0 ≤ Real.log (10 / ε₀) := by
    apply Real.log_nonneg
    rw [one_le_div hε₀_pos]
    linarith only [hε₀_le1]
  have hd_le_D : ∀ n : Fin s, d n ≤ D := fun n ↦ by
    have hτn : τ_min ≤ τ n := hτ_min_le_lb.trans (hτ_lb n)
    have hinv : (τ n)⁻¹ ≤ τ_min⁻¹ := inv_anti₀ hτ_min_pos hτn
    have hdn_R : (d n : ℝ) ≤ C₂ * τ_min⁻¹ ^ 2 * Real.log (10 / ε₀) := by
      refine (hd_le n).trans ?_
      have hsq : (τ n)⁻¹ ^ 2 ≤ τ_min⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (hτd n).1.le) hinv 2
      gcongr
    exact Nat.cast_le.mp (hdn_R.trans (Nat.le_ceil _))
  have hceil_le : ∀ n : Fin s, (Nat.ceil (τ n)⁻¹ : ℝ) ≤ (Nat.ceil τ_min⁻¹ : ℝ) := fun n ↦ by
    have hτn : τ_min ≤ τ n := hτ_min_le_lb.trans (hτ_lb n)
    have hinv : (τ n)⁻¹ ≤ τ_min⁻¹ := inv_anti₀ hτ_min_pos hτn
    exact Nat.cast_le.mpr (Nat.ceil_mono hinv)
  let M_f : ℝ := (Nat.ceil τ_min⁻¹ : ℝ) ^ D * (4 * Real.log p) ^ D
  have hM_f_nn : 0 ≤ M_f := by positivity
  have hM_f_pow : (ir : ℝ) * M_f ^ r = K_err * (Real.log p) ^ (D * r) := by
    dsimp [M_f, K_err]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc]
    ring
  have hE₂_lt : (ir : ℝ) * M_f ^ r / Real.sqrt q < κ' / 5 := by
    have hp_le_q : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (prime_le_card_finiteField p)
    have hsqrt_le : Real.sqrt p ≤ Real.sqrt q := Real.sqrt_le_sqrt hp_le_q
    have hsqrt_p_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    calc (ir : ℝ) * M_f ^ r / Real.sqrt q
        ≤ (ir : ℝ) * M_f ^ r / Real.sqrt p :=
          div_le_div_of_nonneg_left (by positivity) hsqrt_p_pos hsqrt_le
      _ = K_err * (Real.log p) ^ (D * r) / Real.sqrt p := by rw [hM_f_pow]
      _ < κ' / 5 := hP_asymp p hp_asymp
  have hnv_bound : ∀ nv ∈ Fintype.piFinset P.sets,
      (#A : ℝ) / (q : ℝ) ≤
        (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (q : ℝ) ^ r +
          (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) +
          (ir : ℝ) * M_f ^ r / Real.sqrt q := fun nv hnv ↦ by
    have hnv_mem : ∀ j : Fin r, nv j ∈ P.sets j := Fintype.mem_piFinset.mp hnv
    let W_sc : Fin r → Finset F := fun j ↦ (W (nv j)).image ((c (nv j))⁻¹ * ·)
    let X_nv : Finset F := Finset.univ.filter fun x : F ↦ ∀ j : Fin r, x ^ exps j ∈ W_sc j
    have hW_sc_card : ∀ j : Fin r, #(W_sc j) = #(W (nv j)) := fun j ↦
      Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero (hc (nv j))))
    have hA_sub : A ⊆ X_nv ∪ (Finset.univ : Finset (Fin r)).biUnion
        (fun j ↦ A.filter fun a : F ↦ c (nv j) * a ^ exps j ∈ Y (nv j)) := by
      intro a ha
      by_cases hax : a ∈ X_nv
      · exact Finset.mem_union_left _ hax
      · refine Finset.mem_union_right _ ?_
        have hnot : ¬ ∀ j : Fin r, a ^ exps j ∈ W_sc j := fun h ↦
          hax (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
        obtain ⟨j, hj⟩ := not_forall.mp hnot
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
        have hblock : P.blockOf (nv j) = j := P.blockOf_eq_iff.mpr (hnv_mem j)
        have hmem_An : c (nv j) * a ^ exps j ∈ An (nv j) :=
          Finset.mem_image.mpr ⟨a, ha, by rw [hblock]⟩
        have hnot_W : c (nv j) * a ^ exps j ∉ W (nv j) := fun hmemW ↦ by
          apply hj
          exact Finset.mem_image.mpr
            ⟨c (nv j) * a ^ exps j, hmemW, inv_mul_cancel_left₀ (hc (nv j)) _⟩
        by_contra hnot_Y
        exact hnot_W (hAY (nv j) (Finset.mem_sdiff.mpr ⟨hmem_An, hnot_Y⟩))
    have hA_le_X : (#A : ℝ) ≤
        (#X_nv : ℝ) + (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (q : ℝ) := by
      have hcard_nat : #A ≤ #X_nv +
          ∑ j : Fin r, #(A.filter fun a : F ↦ c (nv j) * a ^ exps j ∈ Y (nv j)) :=
        (Finset.card_le_card hA_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hcard_R : (#A : ℝ) ≤ (#X_nv : ℝ) +
          ∑ j : Fin r, (#(A.filter fun a : F ↦ c (nv j) * a ^ exps j ∈ Y (nv j)) : ℝ) := by
        exact_mod_cast hcard_nat
      have hsum_Y :
          ∑ j : Fin r, (#(A.filter fun a : F ↦ c (nv j) * a ^ exps j ∈ Y (nv j)) : ℝ) ≤
            (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (q : ℝ) := by
        calc ∑ j : Fin r, (#(A.filter fun a : F ↦ c (nv j) * a ^ exps j ∈ Y (nv j)) : ℝ)
            ≤ ∑ j : Fin r, (ir : ℝ) * (#(Y (nv j)) : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have h1 : (#(A.filter fun a : F ↦ c (nv j) * a ^ exps j ∈ Y (nv j)) : ℝ) ≤
                  (exps j : ℝ) * (#(Y (nv j)) : ℝ) := by
                exact_mod_cast card_filter_mul_pow_mem_le (hc (nv j)) (hexps_bounds j).1 A
                  (Y (nv j))
              have h2 : (exps j : ℝ) ≤ (ir : ℝ) := Nat.cast_le.mpr (hexps_bounds j).2
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
          _ ≤ ∑ _j : Fin r, (ir : ℝ) * (C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (q : ℝ)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hY_le (nv j)) hir_pos.le
          _ = (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (q : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      linarith only [hcard_R, hsum_Y]
    have heq := lem4_1_equidistribution_powers' p hr W_sc hexps_pos hexps_mono hir_lt_p
    have hX_le : (#X_nv : ℝ) ≤
        (∏ j : Fin r, (#(W (nv j)) : ℝ)) / (q : ℝ) ^ (r - 1) +
          (ir : ℝ) * M_f ^ r * Real.sqrt q := by
      have h1 : (#X_nv : ℝ) - (∏ j : Fin r, (#(W_sc j) : ℝ)) / (q : ℝ) ^ (r - 1) ≤
          (ir : ℝ) *
            (∏ j : Fin r,
              paperL1Norm (paperHat (fun x : F ↦ if x ∈ W_sc j then (1 : ℂ) else 0))) *
            Real.sqrt q :=
        (le_abs_self _).trans heq
      have hprod_f :
          ∏ j : Fin r,
            paperL1Norm (paperHat (fun x : F ↦ if x ∈ W_sc j then (1 : ℂ) else 0)) ≤ M_f ^ r := by
        calc ∏ j : Fin r,
              paperL1Norm (paperHat (fun x : F ↦ if x ∈ W_sc j then (1 : ℂ) else 0))
            ≤ ∏ _j : Fin r, M_f :=
              Finset.prod_le_prod₀ (fun _ _ ↦ paperL1Norm_nonneg _) fun j _ ↦ by
              have hdec := lem4_3_wrapper_image_mul_fourier_decay p (hW_wrap (nv j))
                (inv_ne_zero (hc (nv j)))
              refine hdec.trans ?_
              have h1' : (Nat.ceil (τ (nv j))⁻¹ : ℝ) ^ d (nv j) ≤ (Nat.ceil τ_min⁻¹ : ℝ) ^ D :=
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (hceil_le (nv j)) _).trans
                  (pow_le_pow_right₀ hceil_ge1 (hd_le_D (nv j)))
              have h2' : (4 * Real.log p) ^ d (nv j) ≤ (4 * Real.log p) ^ D :=
                pow_le_pow_right₀ hlog_ge1 (hd_le_D (nv j))
              exact mul_le_mul h1' h2' (by positivity) (by positivity)
          _ = M_f ^ r := by simp
      simp_rw [hW_sc_card] at h1
      have herr_le :
          (ir : ℝ) *
              (∏ j : Fin r,
                paperL1Norm (paperHat (fun x : F ↦ if x ∈ W_sc j then (1 : ℂ) else 0))) *
              Real.sqrt q ≤
            (ir : ℝ) * M_f ^ r * Real.sqrt q := by gcongr
      linarith only [h1, herr_le]
    have hdiv_q : (#A : ℝ) / (q : ℝ) ≤
        ((∏ j : Fin r, (#(W (nv j)) : ℝ)) / (q : ℝ) ^ (r - 1) +
          (ir : ℝ) * M_f ^ r * Real.sqrt q +
          (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) * (q : ℝ)) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hA_le_X, hX_le]) hq_pos.le
    have hpow_r : (q : ℝ) ^ (r - 1) * (q : ℝ) = (q : ℝ) ^ r := by
      conv_rhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one]
    have hsqrt_div : Real.sqrt q / (q : ℝ) = (Real.sqrt q)⁻¹ := by
      have hsq_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
      rw [div_eq_iff hq_pos.ne', inv_mul_eq_div, eq_div_iff hsq_ne, Real.mul_self_sqrt hq_pos.le]
    refine hdiv_q.trans_eq ?_
    rw [add_div, add_div, div_div, hpow_r, mul_div_assoc, hsqrt_div, ← div_eq_mul_inv,
      mul_div_cancel_right₀ _ hq_pos.ne']
    ring
  let K_prod : ℕ := ∏ j : Fin r, P.sizes j
  have hK_card : #(Fintype.piFinset P.sets) = K_prod := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun j _ ↦ P.card_eq j
  have hK_pos_nat : 1 ≤ K_prod :=
    Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have := P.one_le_sizes j; omega)
  have hK_pos : (0 : ℝ) < (K_prod : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have havg : (#A : ℝ) / (q : ℝ) ≤
      (∑ nv ∈ Fintype.piFinset P.sets, ∏ j : Fin r, (#(W (nv j)) : ℝ)) /
        ((K_prod : ℝ) * (q : ℝ) ^ r) +
        (r : ℝ) * (ir : ℝ) * C₃ * ε₀ ^ ((2 * (s : ℝ))⁻¹) +
        (ir : ℝ) * M_f ^ r / Real.sqrt q := by
    have hsum := Finset.sum_le_sum hnv_bound
    rw [Finset.sum_const, nsmul_eq_mul, hK_card] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hK_card,
      ← Finset.sum_div] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hK_pos.le
    rw [mul_div_cancel_left₀ _ hK_pos.ne', add_div, add_div, div_div, mul_comm ((q : ℝ) ^ r),
      mul_div_cancel_left₀ _ hK_pos.ne', mul_div_cancel_left₀ _ hK_pos.ne'] at hdiv
    exact hdiv
  have hmain_term :
      (∑ nv ∈ Fintype.piFinset P.sets, ∏ j : Fin r, (#(W (nv j)) : ℝ)) /
        ((K_prod : ℝ) * (q : ℝ) ^ r) ≤
      (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ' / 5 := by
    rw [sum_piFinset_prod_eq_prod_sum P.sets (fun n ↦ (#(W n) : ℝ))]
    have ham := prod_le_arith_mean_pow hr (fun j : Fin r ↦ ∑ n ∈ P.sets j, (#(W n) : ℝ))
      fun j ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsum_W : ∑ j : Fin r, ∑ n ∈ P.sets j, (#(W n) : ℝ) = ∑ n : Fin s, (#(W n) : ℝ) := by
      rw [← Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ P.pairwiseDisjoint hne, P.biUnion_eq]
    rw [hsum_W] at ham
    have hpow_ub : ((∑ n : Fin s, (#(W n) : ℝ)) / (r : ℝ)) ^ r ≤
        (1 + κ' / 10) ^ r * (q : ℝ) ^ r / (r : ℝ) ^ r := by
      have h1 : (∑ n : Fin s, (#(W n) : ℝ)) / (r : ℝ) ≤ (1 + κ' / 10) * (q : ℝ) / (r : ℝ) :=
        div_le_div_of_nonneg_right hW_sum_lt.le hr_pos.le
      calc ((∑ n : Fin s, (#(W n) : ℝ)) / (r : ℝ)) ^ r
          ≤ ((1 + κ' / 10) * (q : ℝ) / (r : ℝ)) ^ r :=
            pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hr_pos.le)
              h1 r
        _ = (1 + κ' / 10) ^ r * (q : ℝ) ^ r / (r : ℝ) ^ r := by rw [div_pow, mul_pow]
    have hbern : (1 + κ' / 10) ^ r ≤ 1 + (r : ℝ) * κ' / 5 := by
      have h := one_add_pow_le_one_add_two_mul (by positivity : 0 ≤ κ' / 10) hκ'_r
      linarith only [h]
    have hprod_eq : (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) =
        1 / ((K_prod : ℝ) * (r : ℝ) ^ r) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp [K_prod]
      rw [Nat.cast_prod, mul_comm]
    have hr_le_denom : (r : ℝ) ≤ (K_prod : ℝ) * (r : ℝ) ^ r := by
      have h1 : (r : ℝ) ≤ (r : ℝ) ^ r := by
        exact_mod_cast Nat.le_self_pow (by omega : r ≠ 0) r
      have h2 : (1 : ℝ) ≤ (K_prod : ℝ) := by exact_mod_cast hK_pos_nat
      calc (r : ℝ) = 1 * (r : ℝ) := (one_mul _).symm
        _ ≤ (K_prod : ℝ) * (r : ℝ) ^ r := mul_le_mul h2 h1 hr_pos.le hK_pos.le
    have hdiv_step :
        (∏ j : Fin r, ∑ n ∈ P.sets j, (#(W n) : ℝ)) / ((K_prod : ℝ) * (q : ℝ) ^ r) ≤
          (1 + κ' / 10) ^ r / ((K_prod : ℝ) * (r : ℝ) ^ r) := by
      have hnum := ham.trans hpow_ub
      have h1 := div_le_div_of_nonneg_right hnum (mul_pos hK_pos (pow_pos hq_pos r)).le
      refine h1.trans_eq ?_
      have hqr_ne : (q : ℝ) ^ r ≠ 0 := (pow_pos hq_pos r).ne'
      field_simp [hqr_ne, hK_pos.ne', (pow_pos hr_pos r).ne']
    calc (∏ j : Fin r, ∑ n ∈ P.sets j, (#(W n) : ℝ)) / ((K_prod : ℝ) * (q : ℝ) ^ r)
        ≤ (1 + κ' / 10) ^ r / ((K_prod : ℝ) * (r : ℝ) ^ r) := hdiv_step
      _ ≤ (1 + (r : ℝ) * κ' / 5) / ((K_prod : ℝ) * (r : ℝ) ^ r) :=
          div_le_div_of_nonneg_right hbern (by positivity)
      _ = 1 / ((K_prod : ℝ) * (r : ℝ) ^ r) +
            ((r : ℝ) * κ' / 5) / ((K_prod : ℝ) * (r : ℝ) ^ r) := add_div _ _ _
      _ ≤ (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ' / 5 := by
          rw [hprod_eq]
          refine add_le_add le_rfl ?_
          calc ((r : ℝ) * κ' / 5) / ((K_prod : ℝ) * (r : ℝ) ^ r)
              ≤ ((r : ℝ) * κ' / 5) / (r : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hr_pos hr_le_denom
            _ = κ' / 5 := by field_simp [hr_pos.ne']
  have hA_div_ge : (∏ j : Fin r, (1 : ℝ) / ((r : ℝ) * (P.sizes j : ℝ))) + κ' ≤ (#A : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hq_pos).mpr hA_dense'
  linarith only [hA_div_ge, havg, hmain_term, hE₁_lt, hE₂_lt, hκ'_pos]

/-- **Dense `x + y = z^2` over prime fields**: for every `κ > 0`, there exist `c > 0` and `P₀`
such that for every prime `p ≥ P₀` and every `A ⊆ ZMod p` with `|A| ≥ (1 / 8 + κ) * p`, there are
at least `c * p ^ 2` triples `(x, y, z) ∈ A^3` satisfying `x + y = z^2`. -/
theorem cor1_1_dense_sum_eq_sq {κ : ℝ} (hκ : 0 < κ) :
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧
      ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
        ∀ (A : Finset (ZMod p)),
          ((1 / 8 : ℝ) + κ) * (p : ℝ) ≤ (#A : ℝ) →
          c * (p : ℝ) ^ 2 ≤
            (#{xyz ∈ A ×ˢ A ×ˢ A | xyz.1 + xyz.2.1 = xyz.2.2 ^ 2} : ℝ) := by
  have hexps_mono : StrictMono (![1, 2] : Fin 2 → ℕ) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨ε₀, P₀, hε₀, hthm⟩ := thm1_2_dense_fermat_finite_field
    (r := 2) (s := 3) (by omega) (by omega) IntervalPartition.twoOne
    ![1, 2] (by decide) hexps_mono hκ
  refine ⟨ε₀, P₀, hε₀, fun p _ hp A hA ↦ ?_⟩
  have hcoeff : ∀ n : Fin 3, (![1, 1, -1] : Fin 3 → ZMod p) n ≠ 0 := fun n ↦ by
    fin_cases n
    · exact one_ne_zero
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have hprod :
      (∏ j : Fin 2, (1 : ℝ) / (((2 : ℕ) : ℝ) * (IntervalPartition.twoOne.sizes j : ℝ))) =
        (1 / 8 : ℝ) := by
    rw [Fin.prod_univ_two]
    norm_num
  have hA' :
      ((∏ j : Fin 2, (1 : ℝ) / (((2 : ℕ) : ℝ) * (IntervalPartition.twoOne.sizes j : ℝ))) + κ) *
        (Fintype.card (ZMod p) : ℝ) ≤ (#A : ℝ) := by
    rw [hprod, ZMod.card]
    exact hA
  have hres := hthm ε₀ hε₀ le_rfl p hp (0 : ZMod p) ![1, 1, -1] hcoeff A hA'
  rw [ZMod.card, fermatSolCount_twoOne_eq_sum_eq_sq] at hres
  simpa using hres

/-- **Dense Waring-type equations over finite fields**: for `s ≥ 3`, `k ≥ 1`, and `κ > 0`, there
exist `ε₀ > 0` and `P₀` such that for every `0 < ε ≤ ε₀`, prime `p ≥ P₀`, finite field `F` of
characteristic `p`, `u : F`, nonzero `c : Fin s → F`, and `A ⊆ F` with `|A| ≥ (1 / s + κ) * |F|`,
there are at least `ε * |F| ^ (s - 1)` solutions `x ∈ A ^ s` to `∑ n, c n * x n ^ k = u`. -/
theorem cor1_3_dense_waring_finite_field
    {s k : ℕ} (hs : 3 ≤ s) (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (ε₀ : ℝ) (P₀ : ℕ), 0 < ε₀ ∧
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p →
          ∀ {F : Type u} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
            (u : F) (c : Fin s → F) (_hc : ∀ n : Fin s, c n ≠ 0) (A : Finset F),
            ((1 / (s : ℝ)) + κ) * (Fintype.card F : ℝ) ≤ (#A : ℝ) →
            ε * (Fintype.card F : ℝ) ^ (s - 1) ≤
              (#((Fintype.piFinset fun _ : Fin s ↦ A).filter
                fun x : Fin s → F ↦ (∑ n : Fin s, c n * x n ^ k) = u) : ℝ) := by
  have hs1 : 1 ≤ s := by omega
  have hexps_mono : StrictMono (fun _ : Fin 1 ↦ k) := fun a b h ↦
    absurd (Subsingleton.elim a b) (ne_of_lt h)
  obtain ⟨ε₀, P₀, hε₀, hthm⟩ := thm1_2_dense_fermat_finite_field
    (r := 1) (s := s) le_rfl hs (IntervalPartition.single hs1)
    (fun _ ↦ k) hk hexps_mono hκ
  refine ⟨ε₀, P₀, hε₀, fun ε hε0 hε_le p _ hp {F} _ _ _ _ u c hc A hA ↦ ?_⟩
  have hprod :
      (∏ j : Fin 1, (1 : ℝ) / (((1 : ℕ) : ℝ) * ((IntervalPartition.single hs1).sizes j : ℝ))) =
        1 / (s : ℝ) := by
    simp
  have hA' :
      ((∏ j : Fin 1, (1 : ℝ) / (((1 : ℕ) : ℝ) * ((IntervalPartition.single hs1).sizes j : ℝ))) +
        κ) * (Fintype.card F : ℝ) ≤ (#A : ℝ) := by
    rwa [hprod]
  have hres := hthm ε hε0 hε_le p hp u c hc A hA'
  rwa [fermatSolCount_single_eq] at hres

end Papers.arxiv_2601_00135
