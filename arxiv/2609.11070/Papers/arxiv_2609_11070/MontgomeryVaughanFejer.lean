module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Effective estimates for
   exponential sums with multiplicative coefficients", arXiv:2609.11070v1,
   https://arxiv.org/abs/2609.11070v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Papers.arxiv_2609_11070.MontgomeryVaughanSieve

/-!
# Discrete Fejér Smoothing and Rational Totient-Weighted Sums

Discrete Fejér-kernel quadratic exponential sum smoothing and first-power totient-weighted rational
reciprocal sum bounds under standard Lean axioms for Nicolas Robles, *Effective estimates for
exponential sums with multiplicative coefficients* (`arXiv:2609.11070`):

- The guarded discrete Fejér cap `fejerCap` ($\min(Y, (Y \|\beta\|^2)^{-1})$), dominating mean
  squares of exponential sums over intervals of length at most $N$ (`sum_Ioc_fejer_quad_le`)
  without picking up a harmonic $\log q$ factor per period.
- Period-by-period rational reciprocal sum bound (`sum_Icc_fejerCap_rat_le`) and totient-weighted
  rational sum bound (`sum_totient_fejerCap_rat_le`) with logarithmic dependence restricted strictly
  to $\log(2 + X Y / q)$.

## Main declarations

- `Papers.«arxiv-2609.11070».fejerCap`, `Papers.«arxiv-2609.11070».fejerCap_def`,
  `Papers.«arxiv-2609.11070».fejerCap_nonneg`, `Papers.«arxiv-2609.11070».fejerCap_le_left`,
  `Papers.«arxiv-2609.11070».fejerCap_neg`, `Papers.«arxiv-2609.11070».fejerCap_zero`
- `Papers.«arxiv-2609.11070».sum_Ioc_fejer_quad_le`
- `Papers.«arxiv-2609.11070».sum_totient_fejerCap_rat_le`

## Source correspondence

`mv_bachman_exp_sum.tex`:
- `\label{prop:MV}`, `\label{eq:MV-input}` (Fejér smoothing and totient-weighted reciprocal sums):
  `fejerCap`, `sum_Ioc_fejer_quad_le`, `sum_totient_fejerCap_rat_le`.

-/

public section

namespace Papers.arxiv_2609_11070

open scoped Finset

/-- Guarded discrete Fejér cap $\min(Y, (Y \|\beta\|^2)^{-1})$ (taking value $Y$ when
$\|\beta\| = 0$). -/
noncomputable def fejerCap (Y β : ℝ) : ℝ :=
  if Real.distInt β = 0 then Y else min Y (1 / (Y * (Real.distInt β) ^ 2))

/-- Definitional equality for `fejerCap`. -/
theorem fejerCap_def (Y β : ℝ) :
    fejerCap Y β =
      if Real.distInt β = 0 then Y else min Y (1 / (Y * (Real.distInt β) ^ 2)) := by rfl

/-- Nonnegativity of `fejerCap Y β` for $Y \ge 0$. -/
theorem fejerCap_nonneg {Y : ℝ} (hY : 0 ≤ Y) (β : ℝ) : 0 ≤ fejerCap Y β := by
  rw [fejerCap_def]; split_ifs <;> positivity

/-- Pointwise upper bound $\mathrm{fejerCap}(Y, \beta) \le Y$. -/
theorem fejerCap_le_left {Y : ℝ} (β : ℝ) : fejerCap Y β ≤ Y := by
  rw [fejerCap_def]; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Evenness $\mathrm{fejerCap}(Y, -\beta) = \mathrm{fejerCap}(Y, \beta)$. -/
@[simp, grind =]
theorem fejerCap_neg (Y β : ℝ) : fejerCap Y (-β) = fejerCap Y β := by
  simp [fejerCap, Real.distInt_neg]

/-- Evaluation $\mathrm{fejerCap}(Y, 0) = Y$. -/
@[simp, grind =]
theorem fejerCap_zero (Y : ℝ) : fejerCap Y 0 = Y := by
  simp [fejerCap]

/-- Discrete Fejér quadratic smoothing bound: over any integer interval $(K_0, K_1]$ of length at
most $N \ge 1$, the mean square of an exponential polynomial is bounded by $4$ times the
`fejerCap`-weighted pair sum. -/
theorem sum_Ioc_fejer_quad_le {K₀ K₁ N : ℕ} (hN : 1 ≤ N) (hKL : K₁ - K₀ ≤ N)
    (T : Finset ℕ) (c : ℕ → ℂ) (φ : ℕ → ℝ) :
    ∑ k ∈ Finset.Ioc K₀ K₁,
      ‖∑ p ∈ T, c p * CircleMethod.stdExp ((k : ℝ) * φ p)‖ ^ 2 ≤
      4 * ∑ p₁ ∈ T, ∑ p₂ ∈ T, ‖c p₁‖ * ‖c p₂‖ * fejerCap (N : ℝ) (φ p₁ - φ p₂) := by
  classical
  rcases le_or_gt K₁ K₀ with hle | hgt
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (fejerCap_nonneg (Nat.cast_nonneg N) _))
  let M : ℕ := 2 * N
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let c' : ℕ → ℂ := fun p ↦ c p * CircleMethod.stdExp (((K₀ + 1 : ℕ) : ℝ) * φ p)
  have hc'_norm : ∀ p, ‖c' p‖ = ‖c p‖ := fun p ↦ by
    dsimp [c']; rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
  have hshift_k : ∑ k ∈ Finset.Ioc K₀ K₁,
        ‖∑ p ∈ T, c p * CircleMethod.stdExp ((k : ℝ) * φ p)‖ ^ 2 =
      ∑ u ∈ Finset.range (K₁ - K₀),
        ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((u : ℝ) * φ p)‖ ^ 2 :=
    Finset.sum_nbij' (fun k ↦ k - (K₀ + 1)) (fun u ↦ K₀ + 1 + u)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hk; omega))
      (fun u hu ↦ Finset.mem_Ioc.mpr (by have := Finset.mem_range.mp hu; omega))
      (fun k hk ↦ by have := Finset.mem_Ioc.mp hk; omega)
      (fun _ _ ↦ by omega)
      (fun k hk ↦ by
        congr 2; refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp [c']
        rw [mul_assoc, ← CircleMethod.stdExp_add]
        congr 2
        have hk1 : K₀ + 1 ≤ k := (Finset.mem_Ioc.mp hk).1
        rw [Nat.cast_sub hk1]; push_cast; ring)
  rw [hshift_k]
  let J : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hwt_card : ∀ u ∈ J, ((M - u.natAbs : ℕ) : ℝ) =
      (((Finset.range M ×ˢ Finset.range M).filter
        (fun ab : ℕ × ℕ ↦ (ab.1 : ℤ) - ab.2 = u)).card : ℝ) := fun u hu ↦ by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hu
    congr 1
    symm
    rcases le_or_gt 0 u with hu0 | hu0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu0
      simp only [Int.natAbs_natCast]
      have hkM : k ≤ M := by omega
      rw [← Finset.card_range (M - k)]
      refine Finset.card_nbij' Prod.snd (fun b ↦ (b + k, b))
        (fun ab hab ↦ Finset.mem_range.mpr (by
          obtain ⟨hpr, heq⟩ := Finset.mem_filter.mp hab
          have h1 := Finset.mem_range.mp (Finset.mem_product.mp hpr).1
          have h2 := Finset.mem_range.mp (Finset.mem_product.mp hpr).2
          omega))
        (fun b hb ↦ Finset.mem_filter.mpr (by
          have hb' := Finset.mem_range.mp hb
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩, by dsimp only; omega⟩))
        (fun ab hab ↦ by
          have heq := (Finset.mem_filter.mp hab).2
          exact Prod.ext (by dsimp only at heq ⊢; omega) rfl)
        (fun _ _ ↦ rfl)
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -u)
      have hu : u = -(k : ℤ) := by omega
      subst hu
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      have hkM : k ≤ M := by omega
      rw [← Finset.card_range (M - k)]
      refine Finset.card_nbij' Prod.fst (fun a ↦ (a, a + k))
        (fun ab hab ↦ Finset.mem_range.mpr (by
          obtain ⟨hpr, heq⟩ := Finset.mem_filter.mp hab
          have h1 := Finset.mem_range.mp (Finset.mem_product.mp hpr).1
          have h2 := Finset.mem_range.mp (Finset.mem_product.mp hpr).2
          omega))
        (fun a ha ↦ Finset.mem_filter.mpr (by
          have ha' := Finset.mem_range.mp ha
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
            Finset.mem_range.mpr (by dsimp only; omega)⟩, by dsimp only; omega⟩))
        (fun ab hab ↦ by
          have heq := (Finset.mem_filter.mp hab).2
          exact Prod.ext rfl (by dsimp only at heq ⊢; omega))
        (fun _ _ ↦ rfl)
  have hfejer_id : ∀ β : ℝ,
      ∑ u ∈ J, (((M - u.natAbs : ℕ) : ℝ) : ℂ) * CircleMethod.stdExp ((u : ℝ) * β) =
        ((‖∑ a ∈ Finset.range M, CircleMethod.stdExp ((a : ℝ) * β)‖ ^ 2 : ℝ) : ℂ) := fun β ↦ by
    have hmaps : ∀ ab ∈ Finset.range M ×ˢ Finset.range M, (ab.1 : ℤ) - ab.2 ∈ J :=
      fun ab hab ↦ by
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp hab).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp hab).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h1 : ∑ u ∈ J, (((M - u.natAbs : ℕ) : ℝ) : ℂ) * CircleMethod.stdExp ((u : ℝ) * β) =
        ∑ ab ∈ Finset.range M ×ˢ Finset.range M,
          CircleMethod.stdExp ((((ab.1 : ℤ) - ab.2 : ℤ) : ℝ) * β) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      let fib_u := (Finset.range M ×ˢ Finset.range M).filter (fun ab ↦ (ab.1 : ℤ) - ab.2 = u)
      have hc : ∑ ab ∈ fib_u, CircleMethod.stdExp ((((ab.1 : ℤ) - ab.2 : ℤ) : ℝ) * β) =
          ∑ _ab ∈ fib_u, CircleMethod.stdExp ((u : ℝ) * β) :=
        Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul, hwt_card u hu, Complex.ofReal_natCast]
    rw [h1, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
      ← Complex.star_def, star_sum, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
    congr 1; push_cast; ring
  have hfejer_bd : ∀ β : ℝ,
      (‖∑ a ∈ Finset.range M, CircleMethod.stdExp ((a : ℝ) * β)‖ ^ 2 : ℝ) / (M : ℝ) ≤
        2 * fejerCap (N : ℝ) β := fun β ↦ by
    have hrange_eq : ∑ a ∈ Finset.range M, CircleMethod.stdExp ((a : ℝ) * β) =
        ∑ z ∈ Finset.Ioc (-1 : ℤ) ((M : ℤ) - 1), CircleMethod.stdExp ((z : ℝ) * β) :=
      Finset.sum_nbij' (fun a : ℕ ↦ (a : ℤ)) Int.toNat
        (fun a ha ↦ Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩)
        (fun z hz ↦ Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hz; omega))
        (fun a _ ↦ Int.toNat_natCast a)
        (fun z hz ↦ Int.toNat_of_nonneg (by have := Finset.mem_Ioc.mp hz; omega))
        (fun _ _ ↦ by simp)
    have hcap : ‖∑ a ∈ Finset.range M, CircleMethod.stdExp ((a : ℝ) * β)‖ ≤
        Real.expSumCap (M : ℝ) β := by
      rw [hrange_eq]
      refine (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (by omega) β).trans ?_
      refine Real.expSumCap_mono_left ?_ β
      push_cast; linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcap 2
    refine (div_le_div_of_nonneg_right hsq hM_pos.le).trans ?_
    by_cases hd0 : Real.distInt β = 0
    · simp only [fejerCap, hd0, ↓reduceIte, Real.expSumCap_of_distInt_eq_zero]
      exact le_of_eq (by dsimp [M]; push_cast; field_simp [hM_pos.ne'])
    · have hd_pos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm hd0)
      have hmul_min : 2 * min (N : ℝ) (1 / ((N : ℝ) * (Real.distInt β) ^ 2)) =
          min (2 * (N : ℝ)) (2 * (1 / ((N : ℝ) * (Real.distInt β) ^ 2))) := by
        simp only [min_def]; split_ifs <;> linarith
      simp only [fejerCap, hd0, ↓reduceIte, Real.expSumCap_of_distInt_pos hd_pos, hmul_min]
      refine le_min ?_ ?_
      · have hm1 : min (M : ℝ) (Real.distInt β)⁻¹ ≤ M := min_le_left _ _
        calc (min (M : ℝ) (Real.distInt β)⁻¹) ^ 2 / (M : ℝ)
            ≤ (M : ℝ) ^ 2 / (M : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm1 2) hM_pos.le
          _ = 2 * (N : ℝ) := by dsimp [M]; push_cast; field_simp [hM_pos.ne']
      · have hm2 : min (M : ℝ) (Real.distInt β)⁻¹ ≤ (Real.distInt β)⁻¹ := min_le_right _ _
        calc (min (M : ℝ) (Real.distInt β)⁻¹) ^ 2 / (M : ℝ)
            ≤ ((Real.distInt β)⁻¹) ^ 2 / (M : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm2 2) hM_pos.le
          _ = (1 / 2) * (1 / ((N : ℝ) * (Real.distInt β) ^ 2)) := by
              dsimp [M]; push_cast; ring
          _ ≤ 2 * (1 / ((N : ℝ) * (Real.distInt β) ^ 2)) := by
              have : 0 ≤ 1 / ((N : ℝ) * (Real.distInt β) ^ 2) := by positivity
              linarith
  have hsq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hdom : ∑ u ∈ Finset.range (K₁ - K₀),
        ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((u : ℝ) * φ p)‖ ^ 2 ≤
      2 * ∑ z ∈ J, (((M - z.natAbs : ℕ) : ℝ) / (M : ℝ)) *
        ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((z : ℝ) * φ p)‖ ^ 2 := by
    rw [Finset.mul_sum]
    have hsub_J : (Finset.range (K₁ - K₀)).image (fun u : ℕ ↦ (u : ℤ)) ⊆ J := fun z hz ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      have := Finset.mem_range.mp hu
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ u ∈ Finset.range (K₁ - K₀),
            ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((u : ℝ) * φ p)‖ ^ 2
        ≤ ∑ u ∈ Finset.range (K₁ - K₀),
            2 * ((((M - ((u : ℤ)).natAbs : ℕ) : ℝ) / (M : ℝ)) *
              ‖∑ p ∈ T, c' p * CircleMethod.stdExp (((u : ℤ) : ℝ) * φ p)‖ ^ 2) :=
          Finset.sum_le_sum fun u hu ↦ by
            have hu_lt := Finset.mem_range.mp hu
            have hhalf : (1 : ℝ) ≤ 2 * (((M - u : ℕ) : ℝ) / (M : ℝ)) := by
              rw [← mul_div_assoc, one_le_div hM_pos]
              exact_mod_cast (by omega : M ≤ 2 * (M - u))
            simp only [Int.natAbs_natCast, Int.cast_natCast, ← mul_assoc]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
      _ = ∑ z ∈ (Finset.range (K₁ - K₀)).image (fun u : ℕ ↦ (u : ℤ)),
            2 * ((((M - z.natAbs : ℕ) : ℝ) / (M : ℝ)) *
              ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((z : ℝ) * φ p)‖ ^ 2) :=
          (Finset.sum_image (f := fun z : ℤ ↦ 2 * ((((M - z.natAbs : ℕ) : ℝ) / (M : ℝ)) *
            ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((z : ℝ) * φ p)‖ ^ 2))
            fun _ _ _ _ h ↦ Int.ofNat.inj h).symm
      _ ≤ ∑ z ∈ J, 2 * ((((M - z.natAbs : ℕ) : ℝ) / (M : ℝ)) *
            ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((z : ℝ) * φ p)‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun _ _ _ ↦ by positivity
  refine hdom.trans ?_
  have hexpand : ∑ z ∈ J, (((M - z.natAbs : ℕ) : ℝ) / (M : ℝ)) *
        ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((z : ℝ) * φ p)‖ ^ 2 =
      ∑ p₁ ∈ T, ∑ p₂ ∈ T, ((c' p₁ * star (c' p₂)).re / (M : ℝ)) *
        (‖∑ a ∈ Finset.range M,
          CircleMethod.stdExp ((a : ℝ) * (φ p₁ - φ p₂))‖ ^ 2 : ℝ) := by
    have hz_term : ∀ z ∈ J, (((M - z.natAbs : ℕ) : ℝ) / (M : ℝ)) *
          ‖∑ p ∈ T, c' p * CircleMethod.stdExp ((z : ℝ) * φ p)‖ ^ 2 =
        ∑ p₁ ∈ T, ∑ p₂ ∈ T, (((c' p₁ * star (c' p₂)) *
          ((((M - z.natAbs : ℕ) : ℝ) : ℂ) *
            CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂)))).re / (M : ℝ)) := fun z _ ↦ by
      rw [hsq_re, star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      have hexp_mul : c' p₁ * CircleMethod.stdExp ((z : ℝ) * φ p₁) *
            (star (c' p₂) * CircleMethod.stdExp (-((z : ℝ) * φ p₂))) =
          (c' p₁ * star (c' p₂)) *
            CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂)) := by
        calc c' p₁ * CircleMethod.stdExp ((z : ℝ) * φ p₁) *
              (star (c' p₂) * CircleMethod.stdExp (-((z : ℝ) * φ p₂)))
            = (c' p₁ * star (c' p₂)) *
                (CircleMethod.stdExp ((z : ℝ) * φ p₁) *
                  CircleMethod.stdExp (-((z : ℝ) * φ p₂))) := by ring
          _ = (c' p₁ * star (c' p₂)) * CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂)) := by
              rw [← CircleMethod.stdExp_add]; congr 2; ring
      rw [star_mul', CircleMethod.star_stdExp, hexp_mul]
      have hre : (((c' p₁ * star (c' p₂)) * ((((M - z.natAbs : ℕ) : ℝ) : ℂ) *
          CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂)))).re) =
          ((M - z.natAbs : ℕ) : ℝ) *
            ((c' p₁ * star (c' p₂)) * CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂))).re := by
        rw [show (c' p₁ * star (c' p₂)) * ((((M - z.natAbs : ℕ) : ℝ) : ℂ) *
              CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂))) =
            (((M - z.natAbs : ℕ) : ℝ) : ℂ) *
              ((c' p₁ * star (c' p₂)) * CircleMethod.stdExp ((z : ℝ) * (φ p₁ - φ p₂))) by ring,
          Complex.re_ofReal_mul]
      rw [hre]; ring
    rw [Finset.sum_congr rfl hz_term, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [← Finset.sum_div, ← Complex.re_sum, ← Finset.mul_sum, hfejer_id (φ p₁ - φ p₂),
      mul_comm, Complex.re_ofReal_mul]
    ring
  rw [hexpand, show (4 : ℝ) * ∑ p₁ ∈ T, ∑ p₂ ∈ T, ‖c p₁‖ * ‖c p₂‖ *
        fejerCap (N : ℝ) (φ p₁ - φ p₂) =
      2 * ∑ p₁ ∈ T, ∑ p₂ ∈ T, ‖c p₁‖ * ‖c p₂‖ * (2 * fejerCap (N : ℝ) (φ p₁ - φ p₂)) by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p₁ _ ↦ Finset.sum_le_sum fun p₂ _ ↦ ?_) two_pos.le
  have hre_le : (c' p₁ * star (c' p₂)).re ≤ ‖c p₁‖ * ‖c p₂‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_star, hc'_norm, hc'_norm])
  set E_sq : ℝ :=
    (‖∑ a ∈ Finset.range M, CircleMethod.stdExp ((a : ℝ) * (φ p₁ - φ p₂))‖ ^ 2 : ℝ)
  calc ((c' p₁ * star (c' p₂)).re / (M : ℝ)) * E_sq
      = (c' p₁ * star (c' p₂)).re * (E_sq / (M : ℝ)) := by ring
    _ ≤ (‖c p₁‖ * ‖c p₂‖) * (E_sq / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hre_le (by dsimp [E_sq]; positivity)
    _ ≤ ‖c p₁‖ * ‖c p₂‖ * (2 * fejerCap (N : ℝ) (φ p₁ - φ p₂)) :=
        mul_le_mul_of_nonneg_left (hfejer_bd (φ p₁ - φ p₂)) (by positivity)

private lemma sum_Ico_fejerCap_period_le {r : ℕ} {Y : ℝ} (hr : 1 ≤ r) (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Ico 1 r, fejerCap Y ((k : ℝ) / (r : ℝ)) ≤ 6 * (r : ℝ) := by
  classical
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdist_lb : ∀ k ∈ Finset.Ico 1 r,
      ((min k (r - k) : ℕ) : ℝ) / (r : ℝ) ≤ Real.distInt ((k : ℝ) / (r : ℝ)) := fun k hk ↦ by
    obtain ⟨hk1, hkr⟩ := Finset.mem_Ico.mp hk
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((k : ℝ) / (r : ℝ))
    rw [hm, show (k : ℝ) / (r : ℝ) - m = (((k : ℤ) - m * (r : ℤ) : ℤ) : ℝ) / (r : ℝ) by
      field_simp [hr_pos.ne']; push_cast; ring, abs_div, abs_of_pos hr_pos]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    have hmin1 : ((min k (r - k) : ℕ) : ℤ) ≤ (k : ℤ) :=
      Int.ofNat_le.mpr (min_le_left k (r - k))
    have hmin2 : ((min k (r - k) : ℕ) : ℤ) ≤ (r : ℤ) - (k : ℤ) := by
      have := Int.ofNat_le.mpr (min_le_right k (r - k))
      omega
    have habs : ((min k (r - k) : ℕ) : ℤ) ≤ |(k : ℤ) - m * (r : ℤ)| := by
      rcases le_or_gt m 0 with hm0 | hm1
      · have hnonpos : m * (r : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 (by omega)
        exact le_abs.mpr (Or.inl (by omega))
      · have hge : (r : ℤ) ≤ m * (r : ℤ) := by
          simpa only [one_mul] using Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ m) (by omega)
        exact le_abs.mpr (Or.inr (by omega))
    exact_mod_cast habs
  have hmaps_t : ∀ k ∈ Finset.Ico 1 r, min k (r - k) ∈ Finset.Icc 1 (r / 2) := fun k hk ↦ by
    obtain ⟨hk1, hkr⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfib_le2 : ∀ t ∈ Finset.Icc 1 (r / 2),
      ((Finset.Ico 1 r).filter (fun k ↦ min k (r - k) = t)).card ≤ 2 := fun t _ ↦ by
    refine (Finset.card_le_card (s := (Finset.Ico 1 r).filter (fun k ↦ min k (r - k) = t))
      (t := ({t, r - t} : Finset ℕ)) fun k hk ↦ ?_).trans Finset.card_le_two
    obtain ⟨hkI, hkt⟩ := Finset.mem_filter.mp hk
    have hkr := (Finset.mem_Ico.mp hkI).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum_t : ∑ k ∈ Finset.Ico 1 r, fejerCap Y ((k : ℝ) / (r : ℝ)) ≤
      2 * ∑ t ∈ Finset.Icc 1 (r / 2), min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_t, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    let fib_t := (Finset.Ico 1 r).filter (fun k ↦ min k (r - k) = t)
    calc ∑ k ∈ fib_t, fejerCap Y ((k : ℝ) / (r : ℝ))
        ≤ ∑ _k ∈ fib_t, min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun k hk ↦ by
            obtain ⟨hkI, hkt⟩ := Finset.mem_filter.mp hk
            have hlb := hdist_lb k hkI
            rw [hkt] at hlb
            have hd_pos : 0 < Real.distInt ((k : ℝ) / (r : ℝ)) :=
              (div_pos ht_pos hr_pos).trans_le hlb
            simp only [fejerCap, hd_pos.ne', ↓reduceIte]
            refine min_le_min_left Y ?_
            have hsq := pow_le_pow_left₀ (by positivity) hlb 2
            calc 1 / (Y * (Real.distInt ((k : ℝ) / (r : ℝ))) ^ 2)
                ≤ 1 / (Y * ((t : ℝ) / (r : ℝ)) ^ 2) :=
                  one_div_le_one_div_of_le (by positivity)
                    (mul_le_mul_of_nonneg_left hsq (by positivity))
              _ = (r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2) := by
                  field_simp [hr_pos.ne', ht_pos.ne', (zero_lt_one.trans_le hY).ne']
      _ = ((fib_t).card : ℝ) * min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le2 t ht) (by positivity)
  refine hsum_t.trans ?_
  set T₀ : ℕ := ⌊(r : ℝ) / Y⌋₊
  have hpart : Finset.Icc 1 (r / 2) ⊆
      Finset.Icc 1 T₀ ∪ ({T₀ + 1} ∪ Finset.Ioc (T₀ + 1) (r / 2)) := fun t ht ↦ by
    obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton, Finset.mem_Ioc]
    omega
  have hb1 : ∑ t ∈ Finset.Icc 1 T₀, min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) ≤ (r : ℝ) := by
    calc ∑ t ∈ Finset.Icc 1 T₀, min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2))
        ≤ ∑ _t ∈ Finset.Icc 1 T₀, Y := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = (T₀ : ℝ) * Y := by simp [Nat.card_Icc]
      _ ≤ ((r : ℝ) / Y) * Y :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = (r : ℝ) := div_mul_cancel₀ (r : ℝ) (by positivity)
  have hb2 : min Y ((r : ℝ) ^ 2 / (Y * ((T₀ + 1 : ℕ) : ℝ) ^ 2)) ≤ (r : ℝ) := by
    rcases lt_or_ge (r : ℝ) Y with hlt | hge
    · refine (min_le_right _ _).trans ?_
      have h1 : (1 : ℝ) ≤ ((T₀ + 1 : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 T₀)
      calc (r : ℝ) ^ 2 / (Y * ((T₀ + 1 : ℕ) : ℝ) ^ 2)
          ≤ (r : ℝ) ^ 2 / (Y * 1) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ ≤ (r : ℝ) := by rw [mul_one, div_le_iff₀ (by positivity)]; nlinarith
    · exact (min_le_left _ _).trans hge
  have hb3 : ∑ t ∈ Finset.Ioc (T₀ + 1) (r / 2),
      min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) ≤ (r : ℝ) := by
    rcases le_or_gt (r / 2) (T₀ + 1) with hle | hgt
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    · have hgt_T : (r : ℝ) / Y < ((T₀ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      calc ∑ t ∈ Finset.Ioc (T₀ + 1) (r / 2), min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2))
          ≤ ((r : ℝ) ^ 2 / Y) * ∑ t ∈ Finset.Ioc (T₀ + 1) (r / 2), ((t : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun t _ ↦ (min_le_right _ _).trans_eq (by ring)
        _ ≤ ((r : ℝ) ^ 2 / Y) * (((T₀ + 1 : ℕ) : ℝ)⁻¹ - ((r / 2 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (by omega) hgt.le) (by positivity)
        _ ≤ ((r : ℝ) ^ 2 / Y) * (Y / (r : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinv_le : (((T₀ + 1 : ℕ) : ℝ))⁻¹ ≤ Y / (r : ℝ) := by
              have hT_pos : (0 : ℝ) < ((T₀ + 1 : ℕ) : ℝ) := by positivity
              have hY_pos : 0 < Y := zero_lt_one.trans_le hY
              rw [inv_eq_one_div, div_le_div_iff₀ hT_pos hr_pos, one_mul]
              nlinarith [(div_lt_iff₀ hY_pos).mp hgt_T]
            have : (0 : ℝ) ≤ ((r / 2 : ℕ) : ℝ)⁻¹ := by positivity
            linarith
        _ = (r : ℝ) := by field_simp [hr_pos.ne', (zero_lt_one.trans_le hY).ne']
  have hunion : ∑ t ∈ Finset.Icc 1 (r / 2), min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) ≤
      (∑ t ∈ Finset.Icc 1 T₀, min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2))) +
        min Y ((r : ℝ) ^ 2 / (Y * ((T₀ + 1 : ℕ) : ℝ) ^ 2)) +
        ∑ t ∈ Finset.Ioc (T₀ + 1) (r / 2), min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦ by positivity).trans ?_
    have u1 := Finset.sum_union_inter (s₁ := Finset.Icc 1 T₀)
      (s₂ := {T₀ + 1} ∪ Finset.Ioc (T₀ + 1) (r / 2))
      (f := fun t : ℕ ↦ min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)))
    have u2 := Finset.sum_union_inter (s₁ := ({T₀ + 1} : Finset ℕ))
      (s₂ := Finset.Ioc (T₀ + 1) (r / 2))
      (f := fun t : ℕ ↦ min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)))
    rw [Finset.sum_singleton] at u2
    have i1 : 0 ≤ ∑ t ∈ Finset.Icc 1 T₀ ∩ ({T₀ + 1} ∪ Finset.Ioc (T₀ + 1) (r / 2)),
        min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) := Finset.sum_nonneg fun _ _ ↦ by positivity
    have i2 : 0 ≤ ∑ t ∈ ({T₀ + 1} : Finset ℕ) ∩ Finset.Ioc (T₀ + 1) (r / 2),
        min Y ((r : ℝ) ^ 2 / (Y * (t : ℝ) ^ 2)) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  linarith

private lemma sum_Icc_fejerCap_rat_le {r M : ℕ} {b : ℤ} {Y : ℝ}
    (hr : 1 ≤ r) (hY : 1 ≤ Y) (hcop : IsCoprime b (r : ℤ)) :
    ∑ m ∈ Finset.Icc 1 M, fejerCap Y ((m : ℝ) * (b : ℝ) / (r : ℝ)) ≤
      12 * ((M : ℝ) * Y / (r : ℝ) + (M : ℝ) + (r : ℝ)) := by
  classical
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let rem : ℕ → ℕ := fun m ↦ (((m : ℤ) * b) % (r : ℤ)).toNat
  have hrem_mem : ∀ m : ℕ, rem m ∈ Finset.range r := fun m ↦ by
    have h0 := Int.emod_nonneg ((m : ℤ) * b) (by omega : (r : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos ((m : ℤ) * b) (by omega : (0 : ℤ) < r)
    have hlt' : (rem m : ℤ) < (r : ℤ) := by
      dsimp [rem]; rw [Int.toNat_of_nonneg h0]; exact hlt
    exact Finset.mem_range.mpr (Int.ofNat_lt.mp hlt')
  have hrem_cast : ∀ m : ℕ, (rem m : ℤ) = ((m : ℤ) * b) % (r : ℤ) := fun m ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hrem_eq_cap : ∀ m : ℕ,
      fejerCap Y ((m : ℝ) * (b : ℝ) / (r : ℝ)) =
        fejerCap Y ((rem m : ℝ) / (r : ℝ)) := fun m ↦ by
    have hmod : (rem m : ℤ) ≡ (m : ℤ) * b [ZMOD (r : ℤ)] := by
      rw [hrem_cast]; exact Int.mod_modEq _ _
    obtain ⟨qz, hqz⟩ := Int.ModEq.dvd hmod
    have hreal : (m : ℝ) * (b : ℝ) / (r : ℝ) = (rem m : ℝ) / (r : ℝ) + (qz : ℝ) := by
      field_simp [hr_pos.ne']
      exact_mod_cast (by linarith : (m : ℤ) * b = (rem m : ℤ) + (r : ℤ) * qz)
    have hd : Real.distInt ((m : ℝ) * (b : ℝ) / (r : ℝ)) =
        Real.distInt ((rem m : ℝ) / (r : ℝ)) := by
      rw [hreal, Real.distInt_add_intCast]
    simp only [fejerCap, hd]
  have hinj_block : ∀ A₀ : ℕ, Set.InjOn rem (Finset.Ioc A₀ (A₀ + r)) :=
    fun A₀ m₁ hm₁ m₂ hm₂ heq ↦ by
      obtain ⟨h1a, h1b⟩ := Finset.mem_Ioc.mp hm₁
      obtain ⟨h2a, h2b⟩ := Finset.mem_Ioc.mp hm₂
      have hmod1 : (rem m₁ : ℤ) ≡ (m₁ : ℤ) * b [ZMOD (r : ℤ)] := by
        rw [hrem_cast]; exact Int.mod_modEq _ _
      have hmod2 : (rem m₂ : ℤ) ≡ (m₂ : ℤ) * b [ZMOD (r : ℤ)] := by
        rw [hrem_cast]; exact Int.mod_modEq _ _
      have hmid : (rem m₁ : ℤ) ≡ (rem m₂ : ℤ) [ZMOD (r : ℤ)] := by rw [heq]
      have hdvd_prod : (r : ℤ) ∣ ((m₂ : ℤ) - m₁) * b := by
        rw [sub_mul]
        exact Int.ModEq.dvd (hmod1.symm.trans (hmid.trans hmod2))
      obtain ⟨k, hk⟩ := hcop.symm.dvd_of_dvd_mul_right hdvd_prod
      rcases eq_or_ne k 0 with rfl | hk0
      · omega
      · exfalso
        rcases lt_or_gt_of_ne hk0 with hkn | hkp
        · have : (r : ℤ) * k ≤ (r : ℤ) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -1) (by omega)
          omega
        · have : (r : ℤ) * 1 ≤ (r : ℤ) * k :=
            Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) (by omega)
          omega
  rcases lt_or_ge M r with hMr | hrM
  · have hsub : (Finset.Icc 1 M).image rem ⊆ Finset.Ico 1 r := fun k hk ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      have hk_lt := Finset.mem_range.mp (hrem_mem m)
      have hk_ne0 : rem m ≠ 0 := fun h0 ↦ by
        have hdvd_mb : (r : ℤ) ∣ (m : ℤ) * b := by
          refine Int.dvd_of_emod_eq_zero ?_
          rw [← hrem_cast, h0, Int.ofNat_zero]
        have hdvd_m : r ∣ m := Int.ofNat_dvd.mp (hcop.symm.dvd_of_dvd_mul_right hdvd_mb)
        have := Nat.le_of_dvd hm1 hdvd_m
        omega
      exact Finset.mem_Ico.mpr ⟨by omega, hk_lt⟩
    have hinj_M : Set.InjOn rem (Finset.Icc 1 M) :=
      (hinj_block 0).mono fun m hm ↦ by
        obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    calc ∑ m ∈ Finset.Icc 1 M, fejerCap Y ((m : ℝ) * (b : ℝ) / (r : ℝ))
        = ∑ k ∈ (Finset.Icc 1 M).image rem, fejerCap Y ((k : ℝ) / (r : ℝ)) :=
          (Finset.sum_congr rfl fun m _ ↦ hrem_eq_cap m).trans
            (Finset.sum_image (f := fun k : ℕ ↦ fejerCap Y ((k : ℝ) / (r : ℝ))) hinj_M).symm
      _ ≤ ∑ k ∈ Finset.Ico 1 r, fejerCap Y ((k : ℝ) / (r : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            fejerCap_nonneg (by positivity) _
      _ ≤ 6 * (r : ℝ) := sum_Ico_fejerCap_period_le hr hY
      _ ≤ 12 * ((M : ℝ) * Y / (r : ℝ) + (M : ℝ) + (r : ℝ)) := by
          have : 0 ≤ (M : ℝ) * Y / (r : ℝ) := by positivity
          linarith
  · let Q : ℕ := M / r + 1
    have hcov : Finset.Icc 1 M ⊆ (Finset.range Q).biUnion
        (fun j ↦ Finset.Ioc (j * r) (j * r + r)) := fun m hm ↦ by
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_biUnion.mpr
        ⟨(m - 1) / r, Finset.mem_range.mpr ?_, Finset.mem_Ioc.mpr ?_⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      · have h1 := Nat.div_add_mod (m - 1) r
        have h2 := Nat.mod_lt (m - 1) hr
        rw [mul_comm _ r]; omega
    have hper : ∑ k ∈ Finset.range r, fejerCap Y ((k : ℝ) / (r : ℝ)) ≤ Y + 6 * (r : ℝ) := by
      have hsplit : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_div, fejerCap_zero]
      linarith [sum_Ico_fejerCap_period_le hr hY]
    have hQ_le : (Q : ℝ) ≤ 2 * (M : ℝ) / (r : ℝ) := by
      have h1 : ((M / r : ℕ) : ℝ) ≤ (M : ℝ) / (r : ℝ) := Nat.cast_div_le
      have h2 : (1 : ℝ) ≤ (M : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (by exact_mod_cast hrM)
      dsimp [Q]; push_cast; rw [mul_div_assoc]; linarith
    calc ∑ m ∈ Finset.Icc 1 M, fejerCap Y ((m : ℝ) * (b : ℝ) / (r : ℝ))
        ≤ ∑ j ∈ Finset.range Q, ∑ m ∈ Finset.Ioc (j * r) (j * r + r),
            fejerCap Y ((m : ℝ) * (b : ℝ) / (r : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov
            fun _ _ _ ↦ fejerCap_nonneg (by positivity) _).trans
            (sum_biUnion_le_of_nonneg _ _ _ fun _ ↦ fejerCap_nonneg (by positivity) _)
      _ ≤ ∑ _j ∈ Finset.range Q, (Y + 6 * (r : ℝ)) := Finset.sum_le_sum fun j _ ↦ by
          calc ∑ m ∈ Finset.Ioc (j * r) (j * r + r),
                fejerCap Y ((m : ℝ) * (b : ℝ) / (r : ℝ))
              = ∑ k ∈ (Finset.Ioc (j * r) (j * r + r)).image rem,
                  fejerCap Y ((k : ℝ) / (r : ℝ)) :=
                (Finset.sum_congr rfl fun m _ ↦ hrem_eq_cap m).trans
                  (Finset.sum_image (f := fun k : ℕ ↦ fejerCap Y ((k : ℝ) / (r : ℝ)))
                    (hinj_block (j * r))).symm
            _ ≤ ∑ k ∈ Finset.range r, fejerCap Y ((k : ℝ) / (r : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk ↦ by
                    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk; exact hrem_mem m)
                  (fun _ _ _ ↦ fejerCap_nonneg (by positivity) _)
            _ ≤ Y + 6 * (r : ℝ) := hper
      _ = (Q : ℝ) * (Y + 6 * (r : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (M : ℝ) / (r : ℝ)) * (Y + 6 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ_le (by positivity)
      _ = 2 * ((M : ℝ) * Y / (r : ℝ)) + 12 * (M : ℝ) := by field_simp [hr_pos.ne']; ring
      _ ≤ 12 * ((M : ℝ) * Y / (r : ℝ) + (M : ℝ) + (r : ℝ)) := by
          have : 0 ≤ (M : ℝ) * Y / (r : ℝ) := by positivity
          linarith

/-- First-power totient-weighted rational `fejerCap` sum bound: for coprime $a \in \mathbb{Z}$,
$q \ge 1$, $X \ge 1$, and $Y \ge 1$,
$$\sum_{h=1}^X \frac{2h}{\varphi(2h)} \,\mathrm{fejerCap}\!\left(Y, \frac{ha}{q}\right) \le
512 \left(\frac{XY}{\varphi(q)} + X + q \log\!\left(2 + \frac{XY}{q}\right)\right).$$ -/
theorem sum_totient_fejerCap_rat_le {X q : ℕ} {a : ℤ} {Y : ℝ}
    (hX : 1 ≤ X) (hq : 1 ≤ q) (hY : 1 ≤ Y) (hcop : IsCoprime a (q : ℤ)) :
    ∑ h ∈ Finset.Icc 1 X,
      (((2 * h : ℕ) : ℝ) / (2 * h).totient) * fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) ≤
      512 * ((X : ℝ) * Y / (q.totient : ℝ) + (X : ℝ) +
        (q : ℝ) * Real.log (2 + (X : ℝ) * Y / (q : ℝ))) := by
  classical
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set U : ℝ := (X : ℝ) * Y / (q : ℝ)
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hlog2U_lb : (1 / 2 : ℝ) ≤ Real.log (2 + U) := by
    have h1 : Real.log 2 ≤ Real.log (2 + U) := Real.log_le_log two_pos (by linarith)
    linarith [Real.log_two_gt_d9]
  have hstep0 : ∑ h ∈ Finset.Icc 1 X,
        (((2 * h : ℕ) : ℝ) / (2 * h).totient) * fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) ≤
      2 * ∑ d ∈ (Finset.Icc 1 X).filter Squarefree, (1 / (d.totient : ℝ)) *
        ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) := by
    calc ∑ h ∈ Finset.Icc 1 X,
            (((2 * h : ℕ) : ℝ) / (2 * h).totient) * fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ))
        ≤ 2 * ∑ h ∈ Finset.Icc 1 X, ∑ d ∈ h.divisors,
            (if Squarefree d then 1 / (d.totient : ℝ) else 0) *
              fejerCap Y (((d * (h / d) : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun h hh ↦ ?_
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          calc (((2 * h : ℕ) : ℝ) / (2 * h).totient) *
                fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ))
              ≤ (2 * ∑ d ∈ h.divisors.filter Squarefree, 1 / (d.totient : ℝ)) *
                  fejerCap Y ((h : ℝ) * (a : ℝ) / (q : ℝ)) :=
                mul_le_mul_of_nonneg_right
                  ((div_totient_two_mul_le hh1).trans_eq
                    (congrArg (2 * ·) (div_totient_eq_sum_sqfree_inv_totient hh1)))
                  (fejerCap_nonneg (by positivity) _)
            _ = 2 * ∑ d ∈ h.divisors,
                  (if Squarefree d then 1 / (d.totient : ℝ) else 0) *
                    fejerCap Y (((d * (h / d) : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) := by
                rw [mul_assoc, Finset.sum_filter, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
                rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      _ = 2 * ∑ d ∈ (Finset.Icc 1 X).filter Squarefree, (1 / (d.totient : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (X / d),
              fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) := by
          congr 1
          rw [Nat.sum_Icc_sum_divisors X (fun d m ↦
            (if Squarefree d then 1 / (d.totient : ℝ) else 0) *
              fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))), Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs with hsq
          · rw [Finset.mul_sum]
          · simp
  refine hstep0.trans ?_
  rcases le_or_gt U 2 with hU2 | hU2
  · calc 2 * ∑ d ∈ (Finset.Icc 1 X).filter Squarefree, (1 / (d.totient : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))
        ≤ 2 * ((X : ℝ) * Y * ∑ d ∈ Finset.Icc 1 X, 1 / ((d : ℝ) * d.totient)) := by
          have hmul_rhs : (X : ℝ) * Y * ∑ d ∈ Finset.Icc 1 X, 1 / ((d : ℝ) * d.totient) =
              ∑ d ∈ Finset.Icc 1 X, (X : ℝ) * Y * (1 / ((d : ℝ) * d.totient)) :=
            Finset.mul_sum _ _ _
          rw [hmul_rhs]
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset Squarefree _) fun _ _ _ ↦
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
                fejerCap_nonneg (by positivity) _)).trans
            (Finset.sum_le_sum fun d hd ↦ ?_)) two_pos.le
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          calc (1 / (d.totient : ℝ)) *
                ∑ m ∈ Finset.Icc 1 (X / d),
                  fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))
              ≤ (1 / (d.totient : ℝ)) * (((X / d : ℕ) : ℝ) * Y) :=
                mul_le_mul_of_nonneg_left
                  ((Finset.sum_le_sum fun _ _ ↦ fejerCap_le_left _).trans_eq (by simp))
                  (by positivity)
            _ ≤ (1 / (d.totient : ℝ)) * (((X : ℝ) / d) * Y) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)) (by positivity)
            _ = (X : ℝ) * Y * (1 / ((d : ℝ) * d.totient)) := by field_simp [hd_pos.ne']
      _ ≤ 12 * ((X : ℝ) * Y) := by
          have := sum_Icc_inv_mul_totient_le X
          nlinarith [show (0 : ℝ) ≤ (X : ℝ) * Y by positivity]
      _ ≤ 24 * (q : ℝ) := by
          have hXY : (X : ℝ) * Y ≤ 2 * (q : ℝ) := (div_le_iff₀ hq_pos).mp hU2
          linarith
      _ ≤ 512 * ((X : ℝ) * Y / (q.totient : ℝ) + (X : ℝ) +
            (q : ℝ) * Real.log (2 + U)) := by
          have h1 : 0 ≤ (X : ℝ) * Y / (q.totient : ℝ) := by positivity
          nlinarith [hlog2U_lb, hq_pos, h1]
  · let Z : ℕ := ⌊U ^ 2⌋₊
    have hU_sq4 : 4 < U ^ 2 := by nlinarith
    have hZ4 : 4 ≤ Z := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
    have hZ1 : 1 ≤ Z := by omega
    have hsqrtZ_lb : U / 2 ≤ Real.sqrt Z := by
      have h1 : (U / 2) ^ 2 ≤ Z := by
        have hlt := Nat.lt_floor_add_one (U ^ 2)
        change U ^ 2 < (Z : ℝ) + 1 at hlt
        linarith
      calc U / 2 = Real.sqrt ((U / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt Z := Real.sqrt_le_sqrt h1
    let D_head := (Finset.Icc 1 (min X Z)).filter Squarefree
    let D_tail := (Finset.Ioc Z X).filter Squarefree
    have hpart_d : (Finset.Icc 1 X).filter Squarefree = D_head ∪ D_tail := by
      ext d
      simp only [D_head, D_tail, Finset.mem_filter, Finset.mem_union, Finset.mem_Icc,
        Finset.mem_Ioc, le_min_iff]
      refine ⟨fun ⟨⟨h1, h2⟩, hsq⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hdZ : d ≤ Z
        · exact Or.inl ⟨⟨h1, h2, hdZ⟩, hsq⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hsq⟩
      · rcases h with ⟨⟨h1, h2, _⟩, hsq⟩ | ⟨⟨h1, h2⟩, hsq⟩
        · exact ⟨⟨h1, h2⟩, hsq⟩
        · exact ⟨⟨by omega, h2⟩, hsq⟩
    have hdisj_d : Disjoint D_head D_tail := Finset.disjoint_left.mpr fun d hd1 hd2 ↦ by
      have h1 := (le_min_iff.mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2).2
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hd2).1).1
      omega
    have htail_d : 2 * ∑ d ∈ D_tail, (1 / (d.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) ≤
        16 * (q : ℝ) := by
      calc 2 * ∑ d ∈ D_tail, (1 / (d.totient : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))
          ≤ 2 * ((X : ℝ) * Y * ∑ d ∈ Finset.Ioc Z X, 1 / ((d : ℝ) * d.totient)) := by
            have hmul_rhs : (X : ℝ) * Y * ∑ d ∈ Finset.Ioc Z X, 1 / ((d : ℝ) * d.totient) =
                ∑ d ∈ Finset.Ioc Z X, (X : ℝ) * Y * (1 / ((d : ℝ) * d.totient)) :=
              Finset.mul_sum _ _ _
            rw [hmul_rhs]
            refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset Squarefree _) fun _ _ _ ↦
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
                  fejerCap_nonneg (by positivity) _)).trans
              (Finset.sum_le_sum fun d hd ↦ ?_)) two_pos.le
            have hd_pos : (0 : ℝ) < d :=
              Nat.cast_pos.mpr (by have := (Finset.mem_Ioc.mp hd).1; omega)
            calc (1 / (d.totient : ℝ)) *
                  ∑ m ∈ Finset.Icc 1 (X / d),
                    fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))
                ≤ (1 / (d.totient : ℝ)) * (((X : ℝ) / d) * Y) :=
                  mul_le_mul_of_nonneg_left
                    (((Finset.sum_le_sum fun _ _ ↦ fejerCap_le_left _).trans_eq (by simp)).trans
                      (mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)))
                    (by positivity)
              _ = (X : ℝ) * Y * (1 / ((d : ℝ) * d.totient)) := by field_simp [hd_pos.ne']
        _ ≤ 2 * ((X : ℝ) * Y * (4 / Real.sqrt Z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (sum_Ioc_inv_mul_totient_le hZ1) (by positivity)) two_pos.le
        _ ≤ 2 * ((X : ℝ) * Y * (4 / (U / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrtZ_lb)
              (by positivity)) two_pos.le
        _ = 16 * (q : ℝ) := by dsimp [U]; field_simp [hq_pos.ne', hU_pos.ne']; ring
    have hhead_pt : ∀ d ∈ D_head,
        ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) ≤
          12 * ((X : ℝ) * Y * (d.gcd q : ℝ) / ((d : ℝ) * q) + (X : ℝ) / d + (q : ℝ)) :=
      fun d hd ↦ by
        set g : ℕ := d.gcd q
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right d hq
        let q' : ℕ := q / g
        let d' : ℕ := d / g
        have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right d q)) hg_pos
        have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
        have hq_eq : g * q' = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
        have hcop_dq : d'.Coprime q' := Nat.coprime_div_gcd_div_gcd hg_pos
        have hcop_ba : IsCoprime ((d' : ℤ) * a) (q' : ℤ) :=
          IsCoprime.mul_left (Nat.isCoprime_iff_coprime.mpr hcop_dq)
            (hcop.of_isCoprime_of_dvd_right
              (by rw [← hq_eq]; exact Int.ofNat_dvd.mpr (dvd_mul_left q' g)))
        have hrew : ∀ m : ℕ, ((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ) =
            (m : ℝ) * (((d' : ℤ) * a : ℤ) : ℝ) / (q' : ℝ) := fun m ↦ by
          have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hq'_ne : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← hd_eq, ← hq_eq]; push_cast; field_simp [hg_ne, hq'_ne]
        simp_rw [hrew]
        refine (sum_Icc_fejerCap_rat_le hq'_pos hY hcop_ba).trans ?_
        refine mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add ?_ Nat.cast_div_le) ?_) (by positivity)
        · have hxd : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
          calc ((X / d : ℕ) : ℝ) * Y / (q' : ℝ)
              ≤ ((X : ℝ) / d) * Y / (q' : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hxd (by positivity)) (by positivity)
            _ = (X : ℝ) * Y * (g : ℝ) / ((d : ℝ) * q) := by
                have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                rw [← hq_eq]; push_cast; field_simp [hg_ne]
        · exact_mod_cast Nat.div_le_self q g
    have hg_sum : ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree,
          (d.gcd q : ℝ) / ((d : ℝ) * d.totient) ≤ 6 * ((q : ℝ) / q.totient) := by
      let G_sq := q.divisors.filter Squarefree
      let U_Z := Finset.Icc 1 Z
      let Φ : ℕ → ℕ × ℕ := fun d ↦ (d.gcd q, d / d.gcd q)
      let f_gu : ℕ × ℕ → ℝ := fun gu ↦
        (1 / (gu.1.totient : ℝ)) * (1 / ((gu.2 : ℝ) * gu.2.totient))
      have hinj_Φ : Set.InjOn Φ ((Finset.Icc 1 Z).filter Squarefree) :=
        fun d₁ _ d₂ _ heq ↦ by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp [Φ] at h1 h2
          have hm1 : d₁.gcd q * (d₁ / d₁.gcd q) = d₁ :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ q)
          have hm2 : d₂.gcd q * (d₂ / d₂.gcd q) = d₂ :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ q)
          rw [← hm1, ← hm2, h2, h1]
      have hterm_Φ : ∀ d ∈ (Finset.Icc 1 Z).filter Squarefree,
          (d.gcd q : ℝ) / ((d : ℝ) * d.totient) = f_gu (Φ d) ∧ Φ d ∈ G_sq ×ˢ U_Z := by
        intro d hd
        obtain ⟨hdI, hd_sq⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdZ⟩ := Finset.mem_Icc.mp hdI
        set g := d.gcd q
        set u := d / g
        have hgu : g * u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
        obtain ⟨hcop_gu, hg_sq, _⟩ := Nat.squarefree_mul_iff.mp (hgu ▸ hd_sq)
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right d hq
        have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hgu; omega
        have htot_eq : d.totient = g.totient * u.totient := by
          rw [← hgu, Nat.totient_mul hcop_gu]
        refine ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q, by omega⟩, hg_sq⟩,
          Finset.mem_Icc.mpr ⟨hu_pos, (Nat.div_le_self d g).trans hdZ⟩⟩⟩
        have hd_eq : (d : ℝ) = (g : ℝ) * (u : ℝ) := by exact_mod_cast hgu.symm
        dsimp [f_gu, Φ]
        change (g : ℝ) / ((d : ℝ) * (d.totient : ℝ)) =
          (1 / (g.totient : ℝ)) * (1 / ((u : ℝ) * (u.totient : ℝ)))
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hd_eq, htot_eq]
        push_cast; field_simp [hg_ne]
      calc ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, (d.gcd q : ℝ) / ((d : ℝ) * d.totient)
          = ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, f_gu (Φ d) :=
            Finset.sum_congr rfl fun d hd ↦ (hterm_Φ d hd).1
        _ = ∑ gu ∈ ((Finset.Icc 1 Z).filter Squarefree).image Φ, f_gu gu :=
            (Finset.sum_image hinj_Φ).symm
        _ ≤ ∑ gu ∈ G_sq ×ˢ U_Z, f_gu gu :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun gu hgu ↦ by
                obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hgu; exact (hterm_Φ d hd).2)
              (fun _ _ _ ↦ by dsimp [f_gu]; positivity)
        _ = (∑ g ∈ G_sq, 1 / (g.totient : ℝ)) * (∑ u ∈ U_Z, 1 / ((u : ℝ) * u.totient)) := by
            dsimp [f_gu]
            rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun g _ ↦ by dsimp; rw [Finset.mul_sum]
        _ ≤ ((q : ℝ) / q.totient) * 6 := by
            rw [← div_totient_eq_sum_sqfree_inv_totient hq]
            exact mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_totient_le Z) (by positivity)
        _ = 6 * ((q : ℝ) / q.totient) := mul_comm _ _
    have hsub_Z : D_head ⊆ (Finset.Icc 1 Z).filter Squarefree :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (min_le_right X Z))
    have hhead_d : 2 * ∑ d ∈ D_head, (1 / (d.totient : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) ≤
        144 * ((X : ℝ) * Y / q.totient) + 144 * (X : ℝ) +
          144 * (q : ℝ) * (Real.log (Z : ℝ) + 1) := by
      have h1 : 2 * ∑ d ∈ D_head, (1 / (d.totient : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (X / d), fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)) ≤
          24 * (((X : ℝ) * Y / q) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree,
                (d.gcd q : ℝ) / ((d : ℝ) * d.totient) +
              (X : ℝ) * ∑ d ∈ Finset.Icc 1 Z, 1 / ((d : ℝ) * d.totient) +
              (q : ℝ) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, 1 / (d.totient : ℝ)) := by
        calc 2 * ∑ d ∈ D_head, (1 / (d.totient : ℝ)) *
                ∑ m ∈ Finset.Icc 1 (X / d),
                  fejerCap Y (((d * m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))
            ≤ 2 * ∑ d ∈ D_head, (1 / (d.totient : ℝ)) *
                (12 * ((X : ℝ) * Y * (d.gcd q : ℝ) / ((d : ℝ) * q) +
                  (X : ℝ) / d + (q : ℝ))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hhead_pt d hd) (by positivity)) two_pos.le
          _ ≤ 2 * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, (1 / (d.totient : ℝ)) *
                (12 * ((X : ℝ) * Y * (d.gcd q : ℝ) / ((d : ℝ) * q) +
                  (X : ℝ) / d + (q : ℝ))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_Z
                fun _ _ _ ↦ by positivity) two_pos.le
          _ = 24 * (((X : ℝ) * Y / q) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree,
                  (d.gcd q : ℝ) / ((d : ℝ) * d.totient) +
                (X : ℝ) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree,
                  1 / ((d : ℝ) * d.totient) +
                (q : ℝ) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, 1 / (d.totient : ℝ)) := by
              simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun d _ ↦ by ring
          _ ≤ 24 * (((X : ℝ) * Y / q) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree,
                  (d.gcd q : ℝ) / ((d : ℝ) * d.totient) +
                (X : ℝ) * ∑ d ∈ Finset.Icc 1 Z, 1 / ((d : ℝ) * d.totient) +
                (q : ℝ) * ∑ d ∈ (Finset.Icc 1 Z).filter Squarefree, 1 / (d.totient : ℝ)) := by
              gcongr
              exact Finset.filter_subset Squarefree _
      refine h1.trans ?_
      have hb_g := mul_le_mul_of_nonneg_left hg_sum (by positivity : 0 ≤ (X : ℝ) * Y / q)
      have hb_g' : ((X : ℝ) * Y / q) * (6 * ((q : ℝ) / q.totient)) =
          6 * ((X : ℝ) * Y / q.totient) := by field_simp [hq_pos.ne']
      have hb_x := mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_totient_le Z) (Nat.cast_nonneg X)
      have hb_z := mul_le_mul_of_nonneg_left (sum_sqfree_inv_totient_le hZ1) hq_pos.le
      linarith
    have hlog_Z_bd : Real.log (Z : ℝ) + 1 ≤ 3 * Real.log (2 + U) := by
      have hZ_lt : (Z : ℝ) ≤ (2 + U) ^ 2 :=
        (Nat.floor_le (by positivity)).trans (by nlinarith)
      have hlogZ : Real.log (Z : ℝ) ≤ 2 * Real.log (2 + U) :=
        (Real.log_le_log (Nat.cast_pos.mpr hZ1) hZ_lt).trans_eq
          (by rw [Real.log_pow]; push_cast; rfl)
      have hlog4 : 1 ≤ Real.log (2 + U) := by
        have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 + U) :=
          Real.log_le_log (by positivity) (by norm_num; linarith)
        rw [Real.log_pow] at h1; push_cast at h1
        linarith [Real.log_two_gt_d9]
      linarith
    rw [hpart_d, Finset.sum_union hdisj_d, mul_add]
    have hlog4 : 1 ≤ Real.log (2 + U) := by
      have h1 : Real.log ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.log (2 + U) :=
        Real.log_le_log (by positivity) (by norm_num; linarith)
      rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
    have hq_log : (q : ℝ) ≤ (q : ℝ) * Real.log (2 + U) :=
      le_mul_of_one_le_right hq_pos.le hlog4
    have hnn1 : 0 ≤ (X : ℝ) * Y / q.totient := by positivity
    have hnn2 : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
    have hnn3 : 0 ≤ (q : ℝ) * Real.log (2 + U) := by positivity
    nlinarith [htail_d, hhead_d,
      mul_le_mul_of_nonneg_left hlog_Z_bd (by positivity : 0 ≤ 144 * (q : ℝ))]

end Papers.arxiv_2609_11070
