module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michalis Kokkinos, Oliver Roche-Newton,
"Growth beyond exponent $3/2$ for convexity and iterated sum sets", arXiv:2609.15265 (v1),
https://arxiv.org/abs/2609.15265v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2609_15265/README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2609_15265.CoreSumset
import Papers.arxiv_2609_15265.NegativePowers
import Papers.arxiv_2609_15265.PolynomialGrowth
import Papers.arxiv_2609_15265.SpecialFunctions

/-!
# Further Convexity Growth Examples: Fractional Roots and Negative Powers

This module formalizes both Section 3 results from Michalis Kokkinos and Oliver Roche-Newton,
*Growth beyond exponent 3/2 for convexity and iterated sum sets* (`arXiv:2609.15265`), proved
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorem axioms:

1. **Positive `r`-th roots (`rpow_inv_sumset_growth`)**: for every integer `r ≥ 2`, there exists a
   constant `c > 0` depending only on `r` such that for every finite subset `X ⊂ (0, ∞)` of
   positive reals,
   $$c \, |X|^{3/2 + 1/162} \le \max \{|16 X|, |16 X^{1/r}|\}.$$
   The proof applies `poly_sumset_growth r hr` to `A = X^{1/r}` and the polynomial `X ^ r`, together
   with the square-root witness `rpow_inv_sumset_growth_sqrt_witness` at `r = 2`.
2. **Negative integer powers (`zpow_neg_sumset_growth`)**: for every positive integer `r ≥ 1`,
   there exists a constant `c > 0` depending only on `r` such that for every finite subset
   `A ⊂ ℝ \ {0}`,
   $$c \, |A|^{3/2 + 1/162} \le \max \{|16A|, |13 f(A)|\}, \qquad f(x) = x^{-r}.$$
   The proof splits `A` into its positive and negative parts, reflects the negative part across
   `0` when it holds at least half of `A` (using sign-reflection invariance of iterated sumsets
   under `x ↦ x^{-r}`), and applies `roche_newton_pure_sum_bound_of_isOpen` on `(0, ∞)` with the
   `6r + 6` derivative-zero bound from `NegativePowers`.
3. **Reciprocal witness (`zpow_neg_sumset_growth_inv_witness`)**: instantiates
   `zpow_neg_sumset_growth` at `r = 1` for `x ↦ x⁻¹`.

## Main declarations

* `Papers.arxiv_2609_15265.rpow_inv_sumset_growth`: Section 3 `r`-th root corollary
  (`X^{1/r}` for `r ≥ 2` and finite `X ⊂ (0, ∞)`).
* `Papers.arxiv_2609_15265.rpow_inv_sumset_growth_sqrt_witness`: non-vacuity specialization at
  `r = 2` (`Real.sqrt`).
* `Papers.arxiv_2609_15265.zpow_neg_sumset_growth`: Section 3 negative integer power theorem
  (`x ↦ x^{-r}` for `r ≥ 1` on `ℝ \ {0}`).
* `Papers.arxiv_2609_15265.zpow_neg_sumset_growth_inv_witness`: non-vacuity specialization at
  `r = 1` (`x ↦ x⁻¹`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.15265`), Section 3:

* Section 3 `Corollary` (lines 264–277): `rpow_inv_sumset_growth`.
* Section 3 `Theorem` (lines 279–305): `zpow_neg_sumset_growth`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2609_15265

/-! ### 1. Positive `r`-th Roots (`r ≥ 2`) -/

/-- Section 3 Corollary for positive `r`-th roots: for every integer `r ≥ 2`, there exists `c > 0`
depending only on `r` such that every finite set `X ⊂ (0, ∞)` of positive reals satisfies
`c * |X| ^ (3 / 2 + 1 / 162) ≤ max |16 • X| |16 • X^{1/r}|`. -/
theorem rpow_inv_sumset_growth (r : ℕ) (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {X : Finset ℝ}, (↑X : Set ℝ) ⊆ Set.Ioi 0 →
        c * (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • X)
            #((16 : ℕ) • X.image (fun x : ℝ ↦ x ^ ((1 : ℝ) / (r : ℝ)))) : ℝ) := by
  obtain ⟨c, hc, hpoly⟩ := poly_sumset_growth r hr
  refine ⟨c, hc, fun {X} hX ↦ ?_⟩
  set f : ℝ → ℝ := fun x : ℝ ↦ x ^ ((1 : ℝ) / (r : ℝ))
  set A : Finset ℝ := X.image f
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_rpow : ∀ x ∈ X, (f x) ^ r = x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := hX (Finset.mem_coe.mpr hx)
    dsimp [f]
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / (r : ℝ))) r, ← Real.rpow_mul hx_pos.le,
      one_div_mul_cancel hr_ne, Real.rpow_one]
  have hf_inj : Set.InjOn f X := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h1 := hpow_rpow x₁ (Finset.mem_coe.mp hx₁)
    have h2 := hpow_rpow x₂ (Finset.mem_coe.mp hx₂)
    calc x₁ = (f x₁) ^ r := h1.symm
      _ = (f x₂) ^ r := congrArg (fun y : ℝ ↦ y ^ r) heq
      _ = x₂ := h2
  have hcard : #A = #X := Finset.card_image_of_injOn hf_inj
  have hA_img : A.image (Polynomial.X ^ r : Polynomial ℝ).eval = X := by
    calc A.image (Polynomial.X ^ r : Polynomial ℝ).eval
      _ = X.image (fun x : ℝ ↦ (Polynomial.X ^ r : Polynomial ℝ).eval (f x)) :=
          Finset.image_image
      _ = X.image id := Finset.image_congr fun x hx ↦ by
          simp only [Polynomial.eval_pow, Polynomial.eval_X, id_eq]
          exact hpow_rpow x hx
      _ = X := Finset.image_id
  have hbound := hpoly (Polynomial.natDegree_X_pow r) A
  rw [hcard, hA_img, max_comm] at hbound
  exact hbound

/-- Non-vacuity specialization of `rpow_inv_sumset_growth` at `r = 2` (`x ↦ Real.sqrt x`). -/
theorem rpow_inv_sumset_growth_sqrt_witness :
    ∃ c : ℝ, 0 < c ∧
      ∀ {X : Finset ℝ}, (↑X : Set ℝ) ⊆ Set.Ioi 0 →
        c * (#X : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • X) #((16 : ℕ) • X.image Real.sqrt) : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := rpow_inv_sumset_growth 2 le_rfl
  refine ⟨c, hc, fun {X} hX ↦ ?_⟩
  have himg : X.image (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) = X.image Real.sqrt := by
    refine Finset.image_congr fun x _ ↦ ?_
    norm_num
    exact (Real.sqrt_eq_rpow x).symm
  have h := hbound hX
  rwa [himg] at h

/-! ### 2. Negative Integer Powers (`r ≥ 1`) -/

/-- Section 3 Theorem for negative integer powers: for every integer `r ≥ 1`, there exists `c > 0`
depending only on `r` such that every finite set `A ⊂ ℝ \ {0}` satisfies
`c * |A| ^ (3 / 2 + 1 / 162) ≤ max |16 • A| |13 • f(A)|` for `f(x) = x ^ (-r)`. -/
theorem zpow_neg_sumset_growth (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {A : Finset ℝ}, (0 : ℝ) ∉ A →
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A) #((13 : ℕ) • A.image (fun x : ℝ ↦ x ^ (-(r : ℤ)))) : ℝ) := by
  classical
  obtain ⟨c₀, hc₀, hcore⟩ := roche_newton_pure_sum_bound_of_isOpen (6 * r + 6)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ ((122 : ℝ) / 81) := Real.rpow_pos_of_pos two_pos _
  refine ⟨c₀ / (2 : ℝ) ^ ((122 : ℝ) / 81), div_pos hc₀ h2pow_pos, fun {A} h0 ↦ ?_⟩
  set f : ℝ → ℝ := fun x : ℝ ↦ x ^ (-(r : ℤ))
  have hfrom_pos : ∀ A' : Finset ℝ,
      (↑A' : Set ℝ) ⊆ Set.Ioi 0 →
      #A ≤ 2 * #A' →
      #((16 : ℕ) • A') ≤ #((16 : ℕ) • A) →
      #((13 : ℕ) • A'.image f) ≤ #((13 : ℕ) • A.image f) →
      c₀ / (2 : ℝ) ^ ((122 : ℝ) / 81) * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
        (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := by
    intro A' hA'Ioi hcard h16 h13
    have hA'bound :
        c₀ * (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A') #((13 : ℕ) • A'.image f) : ℝ) :=
      hcore isOpen_Ioi Set.ordConnected_Ioi (contDiffOn_four_Ioi_zpow_neg hr)
        (Or.inl (strictConvexOn_Ioi_zpow_neg hr))
        (fun d hd ↦ zpow_neg_shiftDiff_invFunOn_deriv_zero_encard_le hr hd) hA'Ioi
    have hA_rpow :
        (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (2 : ℝ) ^ ((122 : ℝ) / 81) * (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) := by
      have hexp : (3 : ℝ) / 2 + (1 : ℝ) / 162 = (122 : ℝ) / 81 := by norm_num
      have h2A' : (#A : ℝ) ≤ 2 * (#A' : ℝ) := by exact_mod_cast hcard
      rw [hexp, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2A' (by norm_num)
    have hmax_le :
        (max #((16 : ℕ) • A') #((13 : ℕ) • A'.image f) : ℝ) ≤
          (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) :=
      max_le_max (Nat.cast_le.mpr h16) (Nat.cast_le.mpr h13)
    calc c₀ / (2 : ℝ) ^ ((122 : ℝ) / 81) * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)
      _ ≤ c₀ / (2 : ℝ) ^ ((122 : ℝ) / 81) *
            ((2 : ℝ) ^ ((122 : ℝ) / 81) * (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162)) :=
          mul_le_mul_of_nonneg_left hA_rpow (div_pos hc₀ h2pow_pos).le
      _ = c₀ * (#A' : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) := by
          field_simp [h2pow_pos.ne']
      _ ≤ (max #((16 : ℕ) • A') #((13 : ℕ) • A'.image f) : ℝ) := hA'bound
      _ ≤ (max #((16 : ℕ) • A) #((13 : ℕ) • A.image f) : ℝ) := hmax_le
  set A_pos : Finset ℝ := A.filter (fun x : ℝ ↦ 0 < x)
  set A_neg : Finset ℝ := A.filter (fun x : ℝ ↦ x < 0)
  have hcover : A ⊆ A_pos ∪ A_neg := by
    intro x hx
    have hx0 : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · exact Or.inr ⟨hx, hlt⟩
    · exact Or.inl ⟨hx, hgt⟩
  have hcard_sum : #A ≤ #A_pos + #A_neg :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le A_pos A_neg)
  by_cases hpos : #A ≤ 2 * #A_pos
  · have hsub : A_pos ⊆ A := Finset.filter_subset _ _
    have hIoi : (↑A_pos : Set ℝ) ⊆ Set.Ioi 0 := by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have h16 : #((16 : ℕ) • A_pos) ≤ #((16 : ℕ) • A) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left hsub)
    have h13 : #((13 : ℕ) • A_pos.image f) ≤ #((13 : ℕ) • A.image f) :=
      Finset.card_le_card (Finset.nsmul_subset_nsmul_left (Finset.image_subset_image hsub))
    exact hfrom_pos A_pos hIoi hpos h16 h13
  · have hneg : #A ≤ 2 * #A_neg := by omega
    have hsub : A_neg ⊆ A := Finset.filter_subset _ _
    set A' : Finset ℝ := A_neg.image Neg.neg
    have hIoi : (↑A' : Set ℝ) ⊆ Set.Ioi 0 := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
      exact neg_pos.mpr (Finset.mem_filter.mp hx).2
    have hcard' : #A ≤ 2 * #A' := by
      rwa [Finset.card_image_of_injective _ neg_injective]
    have h16 : #((16 : ℕ) • A') ≤ #((16 : ℕ) • A) := by
      rw [card_nsmul_neg_finset]
      exact Finset.card_le_card (Finset.nsmul_subset_nsmul_left hsub)
    have h13 : #((13 : ℕ) • A'.image f) ≤ #((13 : ℕ) • A.image f) := by
      rw [card_nsmul_image_zpow_neg_neg]
      exact Finset.card_le_card (Finset.nsmul_subset_nsmul_left (Finset.image_subset_image hsub))
    exact hfrom_pos A' hIoi hcard' h16 h13

/-- Intended-domain non-vacuity witness for `zpow_neg_sumset_growth` at `r = 1` (`x ↦ x⁻¹`). -/
theorem zpow_neg_sumset_growth_inv_witness :
    ∃ c : ℝ, 0 < c ∧
      ∀ {A : Finset ℝ}, (0 : ℝ) ∉ A →
        c * (#A : ℝ) ^ ((3 : ℝ) / 2 + (1 : ℝ) / 162) ≤
          (max #((16 : ℕ) • A) #((13 : ℕ) • A.image (fun x : ℝ ↦ x⁻¹)) : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := zpow_neg_sumset_growth 1 le_rfl
  refine ⟨c, hc, fun {A} h0 ↦ ?_⟩
  have himg : A.image (fun x : ℝ ↦ x ^ (-((1 : ℕ) : ℤ))) = A.image (fun x : ℝ ↦ x⁻¹) := by
    refine Finset.image_congr fun x _ ↦ ?_
    simp
  have h := hbound h0
  rwa [himg] at h

end Papers.arxiv_2609_15265
