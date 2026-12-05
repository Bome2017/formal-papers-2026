module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, "Failure of
   Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II", arXiv:2610.06728v1,
   https://arxiv.org/abs/2610.06728v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06728.BohrAndNehari

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Monoid

/-!
# $H^1(\mathbb{T}^n)$ Fejér Approximation and Brevig–Perfekt Duality

This module extends the Brevig–Perfekt duality inequality `\eqref{eq2}` from `HardySpace (Fin n)`
($H^2(\mathbb{T}^n)$) to arbitrary $f \in H^1(\mathbb{T}^n)$ (`HardyLpSpace (Fin n) 1`) using
multidimensional Fejér trigonometric polynomials on $\mathbb{T}^n$.

## Main declarations

- `Papers.«arxiv-2610.06728».fejer1DCoeff`: 1D Fejér kernel Fourier multiplier coefficient.
- `Papers.«arxiv-2610.06728».fejerApprox`: analytic Fejér mean $\sigma_M f \in H^2(\mathbb{T}^n)$
  of $f \in H^1(\mathbb{T}^n)$.
- `Papers.«arxiv-2610.06728».tendsto_fejerApprox_L1`: $L^1(\mathbb{T}^n)$-convergence
  $\|\sigma_M f - f\|_{L^1} \to 0$ as $M \to \infty$.
- `Papers.«arxiv-2610.06728».brevigPerfekt_duality_H1`: full $H^1(\mathbb{T}^n)$ Brevig–Perfekt
  duality inequality `\eqref{eq2}` via the convergent Fejér pairing limit.

## Source correspondence

- `TorusSchatten.tex` (`arXiv:2610.06728`, Section 2,
  lines 157–160, equation `\eqref{eq2}`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2610_06728

/-- Fourier multiplier coefficient of the 1D Fejér kernel of order $M$ at frequency
$k \in \mathbb{Z}$. -/
def fejer1DCoeff (M : ℕ) (k : ℤ) : ℂ :=
  (M : ℂ)⁻¹ *
    (((Finset.range M ×ˢ Finset.range M).filter
      fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k).card : ℂ)

theorem fejer1DCoeff_def (M : ℕ) (k : ℤ) :
    fejer1DCoeff M k =
      (M : ℂ)⁻¹ *
        (((Finset.range M ×ˢ Finset.range M).filter
          fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k).card : ℂ) := by
  rw [fejer1DCoeff]

/-- Analytic Fejér mean $\sigma_M f \in H^2(\mathbb{T}^n)$ of a function $f \in H^1(\mathbb{T}^n)$,
obtained by convolving $f$ against the $n$-dimensional Fejér kernel of order $M$. -/
def fejerApprox (n M : ℕ) (f : HardyLpSpace (Fin n) 1) : HardySpace (Fin n) :=
  ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range M),
    ((∏ i : Fin n, fejer1DCoeff M (α i : ℤ)) *
        lpFourierCoeff f.val (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α))) •
      hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α)

theorem fejerApprox_def (n M : ℕ) (f : HardyLpSpace (Fin n) 1) :
    fejerApprox n M f =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range M),
        ((∏ i : Fin n, fejer1DCoeff M (α i : ℤ)) *
            lpFourierCoeff f.val (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α))) •
          hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α) := by
  rw [fejerApprox]

private noncomputable def fejer1D (M : ℕ) (ζ : Circle) : ℝ :=
  (M : ℝ)⁻¹ * ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ^ 2

private noncomputable def fejerND (n M : ℕ) (z : Fin n → Circle) : ℝ :=
  ∏ i : Fin n, fejer1D M (z i)

private noncomputable def fejerConvND (n M : ℕ) (g : (Fin n → Circle) → ℂ)
    (z : Fin n → Circle) : ℂ :=
  ∫ y : Fin n → Circle, fejerND n M y • g (z * y⁻¹) ∂torusHaar (Fin n)

private lemma fejer1D_nonneg (M : ℕ) (ζ : Circle) : 0 ≤ fejer1D M ζ := by
  rw [fejer1D]; positivity

private lemma continuous_fejer1D (M : ℕ) : Continuous (fejer1D M) := by
  rw [show fejer1D M = fun ζ : Circle ↦
      (M : ℝ)⁻¹ * ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ^ 2 from rfl]
  fun_prop

private lemma fejer1D_le_cast (M : ℕ) (ζ : Circle) : fejer1D M ζ ≤ (M : ℝ) := by
  rw [fejer1D]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hnorm : ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ≤ (M : ℝ) :=
      (norm_sum_le _ _).trans (by simp)
    calc (M : ℝ)⁻¹ * ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ^ 2
        ≤ (M : ℝ)⁻¹ * (M : ℝ) ^ 2 := by
          gcongr
      _ = (M : ℝ) := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]

private lemma fejerND_nonneg (n M : ℕ) (z : Fin n → Circle) : 0 ≤ fejerND n M z :=
  Finset.prod_nonneg fun i _ ↦ fejer1D_nonneg M (z i)

private lemma fejerND_le_pow (n M : ℕ) (z : Fin n → Circle) : fejerND n M z ≤ (M : ℝ) ^ n := by
  rw [fejerND]
  calc ∏ i : Fin n, fejer1D M (z i)
      ≤ ∏ _ : Fin n, (M : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ ↦ fejer1D_nonneg M (z i)) (fun i _ ↦ fejer1D_le_cast M (z i))
    _ = (M : ℝ) ^ n := by simp

private lemma continuous_fejerND (n M : ℕ) : Continuous (fejerND n M) := by
  rw [show fejerND n M = fun z : Fin n → Circle ↦ ∏ i : Fin n, fejer1D M (z i) from rfl]
  exact continuous_finsetProd _ fun i _ ↦ (continuous_fejer1D M).comp (continuous_apply i)

private lemma fejer1D_eq_sum (M : ℕ) (ζ : Circle) :
    (fejer1D M ζ : ℂ) = ∑ k ∈ Finset.Ico (-(M : ℤ)) M, fejer1DCoeff M k * (ζ : ℂ) ^ k := by
  classical
  have h1 : star (ζ : ℂ) = (ζ : ℂ)⁻¹ := (Circle.coe_inv_eq_conj ζ).symm.trans (Circle.coe_inv ζ)
  have hstar_pow : ∀ j : ℕ, star ((ζ : ℂ) ^ j) = (ζ : ℂ) ^ (-(j : ℤ)) := fun j ↦ by
    rw [star_pow, h1, inv_pow, ← zpow_natCast (ζ : ℂ) j, ← zpow_neg]
  have hzpow : ∀ j l : ℕ, (ζ : ℂ) ^ (-(j : ℤ)) * (ζ : ℂ) ^ l = (ζ : ℂ) ^ ((l : ℤ) - j) :=
    fun j l ↦ by
      rw [← zpow_natCast (ζ : ℂ) l, ← zpow_add₀ ζ.coe_ne_zero]; congr 1; ring
  have hsq : ((‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M, (ζ : ℂ) ^ ((p.2 : ℤ) - p.1) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum,
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hstar_pow p.1, hzpow p.1 p.2]
  rw [fejer1D, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, hsq]
  have hmap : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
      (p.2 : ℤ) - p.1 ∈ Finset.Ico (-(M : ℤ)) M := fun p hp ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Ico]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun p : ℕ × ℕ ↦ (ζ : ℂ) ^ ((p.2 : ℤ) - p.1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fejer1DCoeff_def, mul_assoc]
  congr 1
  have hconst : (∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter
        (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k), (ζ : ℂ) ^ ((p.2 : ℤ) - p.1)) =
      ∑ _ ∈ (Finset.range M ×ˢ Finset.range M).filter
        (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = k), (ζ : ℂ) ^ k :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private lemma integral_fejer1D {M : ℕ} (hM : 1 ≤ M) :
    ∫ ζ : Circle, fejer1D M ζ ∂TauCeti.haarProb Circle = 1 := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Complex.ofReal_injective ?_
  have hcoe : ((∫ ζ : Circle, fejer1D M ζ ∂TauCeti.haarProb Circle : ℝ) : ℂ) =
      ∫ ζ : Circle, (fejer1D M ζ : ℂ) ∂TauCeti.haarProb Circle :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hcoe, Complex.ofReal_one]
  simp_rw [fejer1D_eq_sum M]
  rw [integral_finsetSum _ fun k _ ↦ by
    have hc_k : Continuous (fun ζ : Circle ↦ fejer1DCoeff M k * (ζ : ℂ) ^ k) :=
      continuous_const.mul ((continuous_subtype_val : Continuous fun ζ : Circle ↦ (ζ : ℂ)).zpow₀ k
        fun (ζ : Circle) ↦ Or.inl ζ.coe_ne_zero)
    exact hc_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace (α := Circle) _)]
  have hterm : ∀ k ∈ Finset.Ico (-(M : ℤ)) M,
      ∫ ζ : Circle, fejer1DCoeff M k * (ζ : ℂ) ^ k ∂TauCeti.haarProb Circle =
        if k = 0 then fejer1DCoeff M 0 else 0 := fun k _ ↦ by
    rw [integral_const_mul]
    have hchr : (fun ζ : Circle ↦ (ζ : ℂ) ^ k) =
        fun ζ ↦ (PontryaginDual.zpowHom k ζ : ℂ) :=
      funext fun ζ ↦ by simp [PontryaginDual.zpowHom_apply]
    rw [hchr]
    classical
    rw [PontryaginDual.integral_eq_ite]
    have h1 : PontryaginDual.zpowHom k = 1 ↔ k = 0 := by
      rw [← PontryaginDual.zpowHom_zero, PontryaginDual.zpowHom_injective.eq_iff]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), fejer1DCoeff_def]
  have hcard : ((Finset.range M ×ˢ Finset.range M).filter
      fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = 0).card = M := by
    have heq : (Finset.range M ×ˢ Finset.range M).filter
        (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - p.1 = 0) =
        (Finset.range M).image fun j : ℕ ↦ (j, j) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨p.1, h1, Prod.ext rfl (by omega)⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨⟨hj, hj⟩, sub_self _⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_range]
  rw [hcard, inv_mul_cancel₀ hMne]

private lemma integral_fejerND {n M : ℕ} (hM : 1 ≤ M) :
    ∫ z : Fin n → Circle, fejerND n M z ∂torusHaar (Fin n) = 1 := by
  rw [torusHaar_fin_eq_pi]
  simp_rw [fejerND]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n ↦ fejer1D M)]
  exact Finset.prod_eq_one fun _ _ ↦ integral_fejer1D hM

private lemma fejer1D_le_of_ne_one {M : ℕ} (hM : 1 ≤ M) {ζ : Circle} (hζ : ζ ≠ 1) :
    fejer1D M ζ ≤ 4 / ((M : ℝ) * ‖(ζ : ℂ) - 1‖ ^ 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hne : (ζ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hζ (Subtype.ext h)
  have hgeom : (∑ k ∈ Finset.range M, (ζ : ℂ) ^ k) * ((ζ : ℂ) - 1) = (ζ : ℂ) ^ M - 1 :=
    geom_sum_mul _ M
  have hnorm_prod : ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ * ‖(ζ : ℂ) - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖(ζ : ℂ) ^ M - 1‖
        ≤ ‖(ζ : ℂ) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, Circle.norm_coe, one_pow, norm_one]; norm_num
  have hsq : ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ^ 2 ≤ 4 / ‖(ζ : ℂ) - 1‖ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hne)), ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hnorm_prod 2).trans_eq (by norm_num)
  rw [fejer1D]
  calc (M : ℝ)⁻¹ * ‖∑ k ∈ Finset.range M, (ζ : ℂ) ^ k‖ ^ 2
      ≤ (M : ℝ)⁻¹ * (4 / ‖(ζ : ℂ) - 1‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4 / ((M : ℝ) * ‖(ζ : ℂ) - 1‖ ^ 2) := by ring

private lemma circle_coe_finset_prod' {ι : Type*} (s : Finset ι) (g : ι → Circle) :
    ((∏ i ∈ s, g i : Circle) : ℂ) = ∏ i ∈ s, (g i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Circle.coe_mul, ih, Finset.prod_insert ha]

private lemma fejerND_eq_sum {n M : ℕ} (z : Fin n → Circle) :
    (fejerND n M z : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (-(M : ℤ)) M),
        (∏ i : Fin n, fejer1DCoeff M (k i)) *
          (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ) := by
  classical
  let s : Finset ℤ := Finset.Ico (-(M : ℤ)) M
  simp_rw [fejerND, Complex.ofReal_prod, fejer1D_eq_sum M,
    ← Finset.sum_coe_sort (Finset.Ico (-(M : ℤ)) M)]
  rw [Fintype.prod_sum (fun i (k : ↥s) ↦ fejer1DCoeff M k.1 * (z i : ℂ) ^ k.1)]
  refine Finset.sum_bij' (fun k _ i ↦ (k i).1)
    (fun k hk i ↦ ⟨k i, Fintype.mem_piFinset.mp hk i⟩) ?_ ?_ ?_ ?_ ?_
  · intro k _; exact Fintype.mem_piFinset.mpr fun i ↦ (k i).2
  · intro k _; exact Finset.mem_univ _
  · intro k _; ext i; rfl
  · intro k hk; ext i; rfl
  · intro k _
    rw [Finset.prod_mul_distrib, torusChar_apply,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ zpow_zero _),
      circle_coe_finset_prod']
    rfl

private lemma measurePreserving_inv_torusFin (n : ℕ) :
    MeasurePreserving (Inv.inv : (Fin n → Circle) → (Fin n → Circle))
      (torusHaar (Fin n)) (torusHaar (Fin n)) :=
  ⟨measurable_inv, (Measure.inv_def (torusHaar (Fin n))).symm.trans
    (Measure.inv_eq_self (torusHaar (Fin n)))⟩

private lemma fejerConvND_eq_sum {n M : ℕ} {g : (Fin n → Circle) → ℂ}
    (hg : Integrable g (torusHaar (Fin n))) (z : Fin n → Circle) :
    fejerConvND n M g z =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (-(M : ℤ)) M),
        ((∏ i : Fin n, fejer1DCoeff M (k i)) *
            torusFourierCoeff g (Finsupp.equivFunOnFinite.symm k)) *
          (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ) := by
  classical
  let Tbox := Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (-(M : ℤ)) M)
  let φe : (Fin n → Circle) ≃ᵐ (Fin n → Circle) :=
    { toEquiv :=
        { toFun := fun y ↦ z * y⁻¹
          invFun := fun w ↦ w⁻¹ * z
          left_inv := fun y ↦ by ext i; simp [mul_comm]
          right_inv := fun w ↦ by ext i; simp [mul_comm] }
      measurable_toFun := measurable_const.mul measurable_inv
      measurable_invFun := measurable_inv.mul measurable_const }
  have hmp_e : MeasurePreserving φe (torusHaar (Fin n)) (torusHaar (Fin n)) :=
    (measurePreserving_mul_left (torusHaar (Fin n)) z).comp (measurePreserving_inv_torusFin n)
  rw [fejerConvND]
  have hstep1 : ∫ y : Fin n → Circle, fejerND n M y • g (z * y⁻¹) ∂torusHaar (Fin n) =
      ∫ w : Fin n → Circle, fejerND n M (w⁻¹ * z) • g w ∂torusHaar (Fin n) := by
    have hc := hmp_e.integral_comp φe.measurableEmbedding (fun w ↦ fejerND n M (w⁻¹ * z) • g w)
    refine Eq.trans ?_ hc
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [φe, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    congr 2; ext i; simp [mul_comm]
  rw [hstep1]
  have hexpand : ∀ w : Fin n → Circle, fejerND n M (w⁻¹ * z) • g w =
      ∑ k ∈ Tbox,
        ((∏ i : Fin n, fejer1DCoeff M (k i)) *
            (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ)) *
          (star (torusChar (Finsupp.equivFunOnFinite.symm k) w : ℂ) * g w) := fun w ↦ by
    rw [Complex.real_smul, fejerND_eq_sum (w⁻¹ * z), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hchar : (torusChar (Finsupp.equivFunOnFinite.symm k) (w⁻¹ * z) : ℂ) =
        (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ) *
          star (torusChar (Finsupp.equivFunOnFinite.symm k) w : ℂ) := by
      rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def, mul_comm]
    rw [hchar]; ring
  simp_rw [hexpand]
  have hint_k : ∀ k ∈ Tbox, Integrable (fun w : Fin n → Circle ↦
      ((∏ i : Fin n, fejer1DCoeff M (k i)) *
          (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ)) *
        (star (torusChar (Finsupp.equivFunOnFinite.symm k) w : ℂ) * g w))
      (torusHaar (Fin n)) := fun k _ ↦ by
    refine (hg.bdd_mul (c := 1) ?_ ?_).const_mul _
    · exact (continuous_star.comp (continuous_subtype_val.comp
        (map_continuous (torusChar (Finsupp.equivFunOnFinite.symm k))))).aestronglyMeasurable
    · exact Eventually.of_forall fun w ↦ by rw [norm_star, Circle.norm_coe]
  rw [integral_finsetSum _ hint_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← torusFourierCoeff_def]
  ring

private lemma continuous_fejerConvND {n M : ℕ} {g : (Fin n → Circle) → ℂ}
    (hg : Integrable g (torusHaar (Fin n))) : Continuous (fejerConvND n M g) := by
  rw [show fejerConvND n M g = fun z ↦
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (-(M : ℤ)) M),
        ((∏ i : Fin n, fejer1DCoeff M (k i)) *
            torusFourierCoeff g (Finsupp.equivFunOnFinite.symm k)) *
          (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ) from
    funext (fejerConvND_eq_sum hg)]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_subtype_val.comp
      (map_continuous (torusChar (Finsupp.equivFunOnFinite.symm k))))

private lemma lp_coeFn_sum {ι E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) (g : ι → Lp E p μ) :
    ((∑ i ∈ s, g i : Lp E p μ) : α → E) =ᵐ[μ] ∑ i ∈ s, (g i : α → E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply, Finset.sum_apply]

private lemma coeFn_fejerApprox_eq_fejerConvND {n M : ℕ} (f : HardyLpSpace (Fin n) 1) :
    ((fejerApprox n M f).val : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)]
      fejerConvND n M (f.val : (Fin n → Circle) → ℂ) := by
  classical
  let S := Fintype.piFinset (fun _ : Fin n ↦ Finset.range M)
  let Tbox := Fintype.piFinset (fun _ : Fin n ↦ Finset.Ico (-(M : ℤ)) M)
  have hf_int : Integrable (f.val : (Fin n → Circle) → ℂ) (torusHaar (Fin n)) :=
    (Lp.memLp f.val).integrable le_rfl
  have hcoe_sum : ((fejerApprox n M f).val : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)]
      fun z ↦ ∑ α ∈ S,
        ((∏ i : Fin n, fejer1DCoeff M (α i : ℤ)) *
            lpFourierCoeff f.val (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α))) *
          (torusChar (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α)) z : ℂ) := by
    have hsum_fn : ((fejerApprox n M f).val : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)]
        ∑ α ∈ S,
          (((∏ i : Fin n, fejer1DCoeff M (α i : ℤ)) *
              lpFourierCoeff f.val
                (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α))) •
            ((hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α) :
              Lp ℂ 2 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ)) := by
      rw [fejerApprox_def, Submodule.coe_sum]
      let g : (Fin n → ℕ) → Lp ℂ 2 (torusHaar (Fin n)) := fun α ↦
        ((∏ i : Fin n, fejer1DCoeff M (α i : ℤ)) *
          lpFourierCoeff f.val (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α))) •
          (hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α) : Lp ℂ 2 (torusHaar (Fin n)))
      have hsum_lp :
          ((∑ α ∈ S, g α : Lp ℂ 2 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)]
            ∑ α ∈ S, (g α : (Fin n → Circle) → ℂ) :=
        lp_coeFn_sum S g
      have hsmul_ae : ∀ᵐ z ∂torusHaar (Fin n), ∀ α ∈ S, (g α : (Fin n → Circle) → ℂ) z =
          (((∏ i : Fin n, fejer1DCoeff M (α i : ℤ)) *
              lpFourierCoeff f.val (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α))) •
            ((hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α) :
              Lp ℂ 2 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ)) z :=
        (ae_ball_iff (Finset.countable_toSet S)).mpr fun α _ ↦ Lp.coeFn_smul _ _
      filter_upwards [hsum_lp, hsmul_ae] with z hz1 hz2
      change ((∑ α ∈ S, g α : Lp ℂ 2 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ) z = _
      rw [hz1, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun α hα ↦ hz2 α hα
    have hterm_ae (α : Fin n → ℕ) :
        ((hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α) :
          Lp ℂ 2 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)]
          fun z ↦
            (torusChar (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α)) z : ℂ) := by
      rw [coe_hardyBasis]
      exact PontryaginDual.coeFn_toLp _
    have hall : ∀ᵐ z ∂torusHaar (Fin n), ∀ α ∈ S,
        ((hardyBasis (Fin n) (Finsupp.equivFunOnFinite.symm α) :
          Lp ℂ 2 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ) z =
          (torusChar (natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α)) z : ℂ) :=
      (ae_ball_iff (Finset.countable_toSet S)).mpr fun α _ ↦ hterm_ae α
    filter_upwards [hsum_fn, hall] with z hz1 hz2
    rw [hz1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, hz2 α hα]
  filter_upwards [hcoe_sum] with z hz
  rw [hz, fejerConvND_eq_sum hf_int z]
  have hzero_neg : ∀ k ∈ Tbox, (∃ i, k i < 0) →
      ((∏ i : Fin n, fejer1DCoeff M (k i)) *
          torusFourierCoeff (f.val : (Fin n → Circle) → ℂ) (Finsupp.equivFunOnFinite.symm k)) *
        (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ) = 0 := by
    intro k _ hk
    have hnotin : Finsupp.equivFunOnFinite.symm k ∉ Set.range (natFinsuppToInt (Fin n)) := by
      rw [mem_range_natFinsuppToInt_iff]; push Not
      obtain ⟨i, hi⟩ := hk
      exact ⟨i, hi⟩
    rw [← lpFourierCoeff_def, (mem_hardyLpSubmodule_iff f.val).mp f.property _ hnotin,
      mul_zero, zero_mul]
  change ∑ α ∈ S, _ = ∑ k ∈ Tbox,
    ((∏ i : Fin n, fejer1DCoeff M (k i)) *
        torusFourierCoeff (f.val : (Fin n → Circle) → ℂ) (Finsupp.equivFunOnFinite.symm k)) *
      (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ)
  rw [← Finset.sum_filter_add_sum_filter_not Tbox (fun k : Fin n → ℤ ↦ ∀ i, 0 ≤ k i)]
  have hrest : (∑ k ∈ Tbox.filter (fun k : Fin n → ℤ ↦ ¬ ∀ i, 0 ≤ k i),
      ((∏ i : Fin n, fejer1DCoeff M (k i)) *
          torusFourierCoeff (f.val : (Fin n → Circle) → ℂ) (Finsupp.equivFunOnFinite.symm k)) *
        (torusChar (Finsupp.equivFunOnFinite.symm k) z : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hkT, hknot⟩ := Finset.mem_filter.mp hk
    push Not at hknot
    exact hzero_neg k hkT hknot
  rw [hrest, add_zero]
  refine Finset.sum_nbij' (fun α i ↦ (α i : ℤ)) (fun k i ↦ (k i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    dsimp only [Tbox, S] at hα ⊢
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    have hα' := Fintype.mem_piFinset.mp hα
    exact ⟨fun i ↦ Finset.mem_Ico.mpr
        ⟨(Int.neg_nonpos_of_nonneg (Int.natCast_nonneg M)).trans (Int.natCast_nonneg (α i)),
         by exact_mod_cast Finset.mem_range.mp (hα' i)⟩,
      fun i ↦ Int.natCast_nonneg (α i)⟩
  · intro k hk
    obtain ⟨hkT, hk0⟩ := Finset.mem_filter.mp hk
    dsimp only [Tbox, S] at hkT ⊢
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hkT i)
    omega
  · intro α _; ext i; simp
  · intro k hk; ext i; exact Int.toNat_of_nonneg ((Finset.mem_filter.mp hk).2 i)
  · intro α _
    have hnat : natFinsuppToInt (Fin n) (Finsupp.equivFunOnFinite.symm α) =
        Finsupp.equivFunOnFinite.symm (fun i ↦ (α i : ℤ)) := by
      ext i; simp [natFinsuppToInt_apply]
    rw [hnat, lpFourierCoeff_def]

private lemma isHaarMeasure_prod_torusHaar' (n : ℕ) :
    ((torusHaar (Fin n)).prod (torusHaar (Fin n))).IsHaarMeasure := by
  have hmul : ((torusHaar (Fin n)).prod (torusHaar (Fin n))).IsMulLeftInvariant :=
    ⟨fun p ↦ ((measurePreserving_mul_left (torusHaar (Fin n)) p.1).prod
      (measurePreserving_mul_left (torusHaar (Fin n)) p.2)).map_eq⟩
  have hopen : ((torusHaar (Fin n)).prod (torusHaar (Fin n))).IsOpenPosMeasure := by
    refine ⟨fun W hW ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW x y hxy
    have hpos : 0 < (torusHaar (Fin n)) U * (torusHaar (Fin n)) V :=
      ENNReal.mul_pos (hUo.measure_pos _ ⟨x, hxU⟩).ne' (hVo.measure_pos _ ⟨y, hyV⟩).ne'
    rw [← Measure.prod_prod] at hpos
    exact (hpos.trans_le (measure_mono hUV)).ne'
  exact ⟨⟩

private lemma measurePreserving_div_snd_prod (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → Circle) × (Fin n → Circle) ↦ (p.1 * p.2⁻¹, p.2))
      ((torusHaar (Fin n)).prod (torusHaar (Fin n)))
      ((torusHaar (Fin n)).prod (torusHaar (Fin n))) := by
  have := isHaarMeasure_prod_torusHaar' n
  let φ : (Fin n → Circle) × (Fin n → Circle) →* (Fin n → Circle) × (Fin n → Circle) :=
    { toFun := fun p ↦ (p.1 * p.2⁻¹, p.2)
      map_one' := by simp
      map_mul' := fun p q ↦
        Prod.ext (funext fun i ↦ by simp [mul_assoc, mul_left_comm, mul_comm]) rfl }
  refine φ.measurePreserving
    (((continuous_fst.mul continuous_snd.inv).prodMk continuous_snd)) ?_ (by simp)
  exact fun q ↦ ⟨(q.1 * q.2, q.2), Prod.ext (mul_inv_cancel_right q.1 q.2) rfl⟩

private lemma norm_fejerConvND_le {n M : ℕ} (hM : 1 ≤ M) {g : (Fin n → Circle) → ℂ}
    (hg : Integrable g (torusHaar (Fin n))) :
    ∫ z : Fin n → Circle, ‖fejerConvND n M g z‖ ∂torusHaar (Fin n) ≤
      ∫ z : Fin n → Circle, ‖g z‖ ∂torusHaar (Fin n) := by
  let H : (Fin n → Circle) × (Fin n → Circle) → ℝ := fun p ↦ fejerND n M p.2 * ‖g (p.1 * p.2⁻¹)‖
  have h1 : AEStronglyMeasurable (fun q : (Fin n → Circle) × (Fin n → Circle) ↦
      fejerND n M q.2 * ‖g q.1‖) ((torusHaar (Fin n)).prod (torusHaar (Fin n))) :=
    ((continuous_fejerND n M).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).mul
      (hg.norm.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hH_meas : AEStronglyMeasurable H ((torusHaar (Fin n)).prod (torusHaar (Fin n))) :=
    h1.comp_quasiMeasurePreserving (measurePreserving_div_snd_prod n).quasiMeasurePreserving
  have hH_int : Integrable H ((torusHaar (Fin n)).prod (torusHaar (Fin n))) := by
    refine (integrable_prod_iff' hH_meas).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · exact ((measurePreserving_mul_right (torusHaar (Fin n)) y⁻¹).integrable_comp_of_integrable
        hg.norm).const_mul (fejerND n M y)
    · have hny : ∀ y, ∫ z : Fin n → Circle, ‖H (z, y)‖ ∂torusHaar (Fin n) =
          fejerND n M y * ∫ z : Fin n → Circle, ‖g z‖ ∂torusHaar (Fin n) := fun y ↦ by
        simp_rw [H, Real.norm_of_nonneg (mul_nonneg (fejerND_nonneg n M y) (norm_nonneg _)),
          integral_const_mul, integral_mul_right_eq_self (fun z ↦ ‖g z‖) y⁻¹]
      simp_rw [hny]
      exact ((continuous_fejerND n M).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _
  have hpt : ∀ z, ‖fejerConvND n M g z‖ ≤
      ∫ y : Fin n → Circle, fejerND n M y * ‖g (z * y⁻¹)‖ ∂torusHaar (Fin n) := fun z ↦ by
    rw [fejerConvND]
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (fejerND_nonneg n M y)]
  have hLHS_int : Integrable (fun z : Fin n → Circle ↦ ‖fejerConvND n M g z‖)
      (torusHaar (Fin n)) :=
    (continuous_fejerConvND hg).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ z : Fin n → Circle, ‖fejerConvND n M g z‖ ∂torusHaar (Fin n)
      ≤ ∫ z : Fin n → Circle, ∫ y : Fin n → Circle,
          fejerND n M y * ‖g (z * y⁻¹)‖ ∂torusHaar (Fin n) ∂torusHaar (Fin n) :=
        integral_mono hLHS_int hH_int.integral_prod_left hpt
    _ = ∫ y : Fin n → Circle, ∫ z : Fin n → Circle,
          fejerND n M y * ‖g (z * y⁻¹)‖ ∂torusHaar (Fin n) ∂torusHaar (Fin n) :=
        integral_integral_swap hH_int
    _ = ∫ y : Fin n → Circle,
          fejerND n M y * ∫ z : Fin n → Circle, ‖g z‖ ∂torusHaar (Fin n) ∂torusHaar (Fin n) := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [integral_const_mul, integral_mul_right_eq_self (fun z ↦ ‖g z‖) y⁻¹]
    _ = (∫ y : Fin n → Circle, fejerND n M y ∂torusHaar (Fin n)) *
          ∫ z : Fin n → Circle, ‖g z‖ ∂torusHaar (Fin n) := integral_mul_const _ _
    _ = ∫ z : Fin n → Circle, ‖g z‖ ∂torusHaar (Fin n) := by rw [integral_fejerND hM, one_mul]

private lemma fejerConvND_sub {n M : ℕ} {g₁ g₂ : (Fin n → Circle) → ℂ}
    (hg₁ : Integrable g₁ (torusHaar (Fin n))) (hg₂ : Integrable g₂ (torusHaar (Fin n)))
    (z : Fin n → Circle) :
    fejerConvND n M (g₁ - g₂) z = fejerConvND n M g₁ z - fejerConvND n M g₂ z := by
  have hint : ∀ g : (Fin n → Circle) → ℂ, Integrable g (torusHaar (Fin n)) →
      Integrable (fun y : Fin n → Circle ↦ fejerND n M y • g (z * y⁻¹)) (torusHaar (Fin n)) := by
    intro g hg
    have hmp : MeasurePreserving (fun y : Fin n → Circle ↦ z * y⁻¹)
        (torusHaar (Fin n)) (torusHaar (Fin n)) :=
      (measurePreserving_mul_left (torusHaar (Fin n)) z).comp (measurePreserving_inv_torusFin n)
    refine (hmp.integrable_comp_of_integrable hg).bdd_smul ((M : ℝ) ^ n)
      (continuous_fejerND n M).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (fejerND_nonneg n M y)]
    exact fejerND_le_pow n M y
  simp only [fejerConvND, Pi.sub_apply, smul_sub]
  exact integral_sub (hint g₁ hg₁) (hint g₂ hg₂)

private lemma fejerND_tail_component_le {n M : ℕ} (hM1 : 1 ≤ M) {δ : ℝ} (hδ_pos : 0 < δ)
    (i : Fin n) :
    ∫ y in {y : Fin n → Circle | δ ≤ ‖(y i : ℂ) - 1‖}, fejerND n M y ∂torusHaar (Fin n) ≤
      4 / ((M : ℝ) * δ ^ 2) := by
  let gi : Fin n → (Circle → ℝ) := fun j ζ ↦
    if j = i then if δ ≤ ‖(ζ : ℂ) - 1‖ then fejer1D M ζ else 0 else fejer1D M ζ
  have hsplit : (fun y : Fin n → Circle ↦
        ({y : Fin n → Circle | δ ≤ ‖(y i : ℂ) - 1‖}.indicator (fejerND n M)) y) =
      fun y ↦ ∏ j : Fin n, gi j (y j) := by
    ext y
    by_cases hyi : δ ≤ ‖(y i : ℂ) - 1‖
    · rw [Set.indicator_of_mem hyi, fejerND]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i <;> simp [gi, hji, hyi]
    · rw [Set.indicator_of_notMem hyi]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gi, hyi])
  have hs_meas : MeasurableSet {y : Fin n → Circle | δ ≤ ‖(y i : ℂ) - 1‖} :=
    measurableSet_le measurable_const
      ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).norm.measurable
  rw [← integral_indicator hs_meas]
  change ∫ y : Fin n → Circle,
      ({y : Fin n → Circle | δ ≤ ‖(y i : ℂ) - 1‖}.indicator (fejerND n M)) y
      ∂torusHaar (Fin n) ≤ _
  simp_rw [hsplit]
  rw [torusHaar_fin_eq_pi, integral_fintype_prod_eq_prod gi]
  have hfactor_ne : ∀ j : Fin n, j ≠ i →
      ∫ ζ : Circle, gi j ζ ∂TauCeti.haarProb Circle = 1 := fun j hji ↦ by
    have hgj : gi j = fejer1D M := funext fun ζ ↦ ite_eq_right (fun h ↦ absurd h hji)
    rw [hgj]
    exact integral_fejer1D hM1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_eq_one (fun j hj ↦ hfactor_ne j (Finset.ne_of_mem_erase hj)), mul_one]
  have hle_i : ∀ ζ : Circle, gi i ζ ≤ 4 / ((M : ℝ) * δ ^ 2) := fun ζ ↦ by
    simp only [gi, ↓reduceIte]
    split_ifs with hζ
    · have hne : ζ ≠ 1 := fun h1 ↦ by
        have : (‖(ζ : ℂ) - 1‖ : ℝ) = 0 := by simp [h1]
        linarith
      refine (fejer1D_le_of_ne_one hM1 hne).trans ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hζ 2) (Nat.cast_nonneg M))
    · positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ζ ↦ ?_)
    (integrable_const _) (Eventually.of_forall hle_i)).trans_eq (by simp)
  simp only [gi, ↓reduceIte]
  split_ifs <;> [exact fejer1D_nonneg M ζ; exact le_rfl]

private lemma setIntegral_iUnion_le_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {T : ι → Set α} (hT : ∀ i, MeasurableSet (T i))
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i, T i, f x ∂μ ≤ ∑ i : ι, ∫ x in T i, f x ∂μ := by
  rw [← integral_indicator (MeasurableSet.iUnion hT)]
  have hi_int : ∀ i ∈ (Finset.univ : Finset ι), Integrable ((T i).indicator f) μ := fun i _ ↦
    hf.indicator (hT i)
  calc ∫ x : α, ((⋃ i : ι, T i).indicator f) x ∂μ
      ≤ ∫ x : α, (∑ i : ι, (T i).indicator f x) ∂μ := by
        refine integral_mono (hf.indicator (MeasurableSet.iUnion hT))
          (integrable_finsetSum _ hi_int) fun x ↦ ?_
        by_cases hx : x ∈ ⋃ i : ι, T i
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hx
          rw [Set.indicator_of_mem hx]
          calc f x
              = (T i₀).indicator f x := (Set.indicator_of_mem hi₀ f).symm
            _ ≤ ∑ i : ι, (T i).indicator f x :=
                Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf0 _) _)
                  (Finset.mem_univ i₀)
        · rw [Set.indicator_of_notMem hx]
          exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf0 _) _
    _ = ∑ i : ι, ∫ x : α, ((T i).indicator f) x ∂μ := integral_finsetSum _ hi_int
    _ = ∑ i : ι, ∫ x in T i, f x ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ integral_indicator (hT i)

private lemma fejerND_tail_compl_le {n M : ℕ} (hM1 : 1 ≤ M) {δ : ℝ} (hδ_pos : 0 < δ) :
    ∫ y in ({y : Fin n → Circle | ∀ i : Fin n, ‖(y i : ℂ) - 1‖ < δ})ᶜ,
        fejerND n M y ∂torusHaar (Fin n) ≤
      (n : ℝ) * (4 / ((M : ℝ) * δ ^ 2)) := by
  let U : Set (Fin n → Circle) := {y | ∀ i : Fin n, ‖(y i : ℂ) - 1‖ < δ}
  let Ti : Fin n → Set (Fin n → Circle) := fun i ↦ {y : Fin n → Circle | δ ≤ ‖(y i : ℂ) - 1‖}
  have hTi_meas : ∀ i : Fin n, MeasurableSet (Ti i) := fun i ↦
    measurableSet_le measurable_const
      ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).norm.measurable
  have hint_fejer : Integrable (fejerND n M) (torusHaar (Fin n)) :=
    (continuous_fejerND n M).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : Uᶜ ⊆ ⋃ i : Fin n, Ti i := by
    intro y hy
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hy
    push Not at hy
    exact Set.mem_iUnion.mpr hy
  have hfin : (∫ y in Uᶜ, fejerND n M y ∂torusHaar (Fin n)) ≤
      ∫ y in ⋃ i : Fin n, Ti i, fejerND n M y ∂torusHaar (Fin n) :=
    setIntegral_mono_set hint_fejer.integrableOn
      (Eventually.of_forall fun y ↦ fejerND_nonneg n M y) (Eventually.of_forall fun _ h ↦ hsub h)
  have hiU : (∫ y in ⋃ i : Fin n, Ti i, fejerND n M y ∂torusHaar (Fin n)) ≤
      ∑ i : Fin n, ∫ y in Ti i, fejerND n M y ∂torusHaar (Fin n) :=
    setIntegral_iUnion_le_sum hTi_meas hint_fejer (fejerND_nonneg n M)
  calc ∫ y in Uᶜ, fejerND n M y ∂torusHaar (Fin n)
      ≤ ∑ i : Fin n, ∫ y in Ti i, fejerND n M y ∂torusHaar (Fin n) := hfin.trans hiU
    _ ≤ ∑ _ : Fin n, (4 / ((M : ℝ) * δ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ fejerND_tail_component_le hM1 hδ_pos i
    _ = (n : ℝ) * (4 / ((M : ℝ) * δ ^ 2)) := by simp

private lemma fejerConvND_continuous_bound {n M : ℕ} (hM1 : 1 ≤ M) (h : C(Fin n → Circle, ℂ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ)
    (hδ : ∀ ⦃a b : Fin n → Circle⦄, dist a b < δ → dist (h a) (h b) < ε / 6)
    (hM_ge : 48 * (n : ℝ) * (‖h‖ + 1) / (ε * δ ^ 2) ≤ M) (z : Fin n → Circle) :
    ‖fejerConvND n M h z - h z‖ ≤ ε / 3 := by
  have hconst : h z = ∫ y : Fin n → Circle, fejerND n M y • h z ∂torusHaar (Fin n) := by
    rw [integral_smul_const, integral_fejerND hM1, Complex.real_smul, Complex.ofReal_one, one_mul]
  have hint_l : Integrable (fun y : Fin n → Circle ↦ fejerND n M y • h (z * y⁻¹))
      (torusHaar (Fin n)) :=
    ((continuous_fejerND n M).smul
      (h.continuous.comp (continuous_const.mul continuous_inv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_r : Integrable (fun y : Fin n → Circle ↦ fejerND n M y • h z) (torusHaar (Fin n)) :=
    ((continuous_fejerND n M).smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_eq : fejerConvND n M h z - h z =
      ∫ y : Fin n → Circle, fejerND n M y • (h (z * y⁻¹) - h z) ∂torusHaar (Fin n) := by
    nth_rw 1 [hconst]
    rw [fejerConvND, ← integral_sub hint_l hint_r]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_sub]
  let U : Set (Fin n → Circle) := {y | ∀ i : Fin n, ‖(y i : ℂ) - 1‖ < δ}
  have hU_meas : MeasurableSet U := by
    rw [show U = ⋂ i : Fin n, {y : Fin n → Circle | ‖(y i : ℂ) - 1‖ < δ} from
      Set.ofPred_forall _]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      (((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).norm.measurable)
      measurable_const
  have hU_bd : ∀ y ∈ U, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ≤ fejerND n M y * (ε / 6) :=
    fun y hy ↦ by
      have hdist : dist (z * y⁻¹) z < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro i
        have hdi : dist ((z * y⁻¹) i) (z i) = ‖(y i : ℂ) - 1‖ := by
          rw [Pi.mul_apply, Pi.inv_apply]
          change dist ((z i : ℂ) * (y i : ℂ)⁻¹) (z i : ℂ) = _
          have hid : (z i : ℂ) * (y i : ℂ)⁻¹ - (z i : ℂ) =
              (z i : ℂ) * (y i : ℂ)⁻¹ * (1 - (y i : ℂ)) := by
            field_simp [(y i).coe_ne_zero]
          rw [dist_eq_norm, hid, norm_mul, norm_mul, Circle.norm_coe, norm_inv,
            Circle.norm_coe, inv_one, one_mul, one_mul, norm_sub_rev]
        rw [hdi]
        exact hy i
      rw [norm_smul, Real.norm_of_nonneg (fejerND_nonneg n M y)]
      have hbd_h : ‖h (z * y⁻¹) - h z‖ ≤ ε / 6 := by
        simpa only [dist_eq_norm] using (hδ hdist).le
      exact mul_le_mul_of_nonneg_left hbd_h (fejerND_nonneg n M y)
  have hint_diff : Integrable (fun y : Fin n → Circle ↦ ‖fejerND n M y • (h (z * y⁻¹) - h z)‖)
      (torusHaar (Fin n)) :=
    ((continuous_fejerND n M).smul ((h.continuous.comp
      (continuous_const.mul continuous_inv)).sub
        continuous_const)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun y : Fin n → Circle ↦ fejerND n M y * (ε / 6))
      (torusHaar (Fin n)) :=
    ((continuous_fejerND n M).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ‖fejerConvND n M h z - h z‖ ≤
      (∫ y in U, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ∂torusHaar (Fin n)) +
        ∫ y in Uᶜ, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ∂torusHaar (Fin n) := by
    rw [hdiff_eq]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_add_compl hU_meas hint_diff).symm
  have hpart1 : ∫ y in U, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ∂torusHaar (Fin n) ≤ ε / 6 := by
    calc ∫ y in U, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ∂torusHaar (Fin n)
        ≤ ∫ y in U, fejerND n M y * (ε / 6) ∂torusHaar (Fin n) :=
          setIntegral_mono_on hint_diff.integrableOn hint_rhs.integrableOn hU_meas hU_bd
      _ ≤ ∫ y : Fin n → Circle, fejerND n M y * (ε / 6) ∂torusHaar (Fin n) :=
          setIntegral_le_integral hint_rhs
            (Eventually.of_forall fun y ↦ mul_nonneg (fejerND_nonneg n M y) (by positivity))
      _ = ε / 6 := by rw [integral_mul_const, integral_fejerND hM1, one_mul]
  have hpart2 : ∫ y in Uᶜ, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ∂torusHaar (Fin n) ≤ ε / 6 := by
    have hbd2 : ∀ y ∈ Uᶜ, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ≤
        fejerND n M y * (2 * (‖h‖ + 1)) := fun y _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (fejerND_nonneg n M y)]
      refine mul_le_mul_of_nonneg_left ?_ (fejerND_nonneg n M y)
      calc ‖h (z * y⁻¹) - h z‖
          ≤ ‖h (z * y⁻¹)‖ + ‖h z‖ := norm_sub_le _ _
        _ ≤ ‖h‖ + ‖h‖ := add_le_add (h.norm_coe_le_norm _) (h.norm_coe_le_norm _)
        _ ≤ 2 * (‖h‖ + 1) := by linarith
    have hmul_le : 2 * (‖h‖ + 1) * ((n : ℝ) * (4 / ((M : ℝ) * δ ^ 2))) ≤ ε / 6 := by
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
      have h1 : 48 * (n : ℝ) * (‖h‖ + 1) ≤ (M : ℝ) * (ε * δ ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hM_ge
      have h1' : 8 * (n : ℝ) * (‖h‖ + 1) * 6 ≤ ε * ((M : ℝ) * δ ^ 2) := by
        linarith [show 8 * (n : ℝ) * (‖h‖ + 1) * 6 = 48 * (n : ℝ) * (‖h‖ + 1) by ring,
          show ε * ((M : ℝ) * δ ^ 2) = (M : ℝ) * (ε * δ ^ 2) by ring]
      rw [show 2 * (‖h‖ + 1) * ((n : ℝ) * (4 / ((M : ℝ) * δ ^ 2))) =
          8 * (n : ℝ) * (‖h‖ + 1) / ((M : ℝ) * δ ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      exact h1'
    have hint_bd : Integrable (fun y : Fin n → Circle ↦ fejerND n M y * (2 * (‖h‖ + 1)))
        (torusHaar (Fin n)) :=
      ((continuous_fejerND n M).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ y in Uᶜ, ‖fejerND n M y • (h (z * y⁻¹) - h z)‖ ∂torusHaar (Fin n)
        ≤ ∫ y in Uᶜ, fejerND n M y * (2 * (‖h‖ + 1)) ∂torusHaar (Fin n) :=
          setIntegral_mono_on hint_diff.integrableOn hint_bd.integrableOn hU_meas.compl hbd2
      _ = (2 * (‖h‖ + 1)) * ∫ y in Uᶜ, fejerND n M y ∂torusHaar (Fin n) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hU_meas.compl fun y _ ↦ mul_comm _ _
      _ ≤ (2 * (‖h‖ + 1)) * ((n : ℝ) * (4 / ((M : ℝ) * δ ^ 2))) :=
          mul_le_mul_of_nonneg_left (fejerND_tail_compl_le hM1 hδ_pos) (by positivity)
      _ ≤ ε / 6 := hmul_le
  linarith

/-- The Fejér means `fejerApprox n M f` converge to `f` in $L^1(\mathbb{T}^n)$ as $M \to \infty$
for every $f \in H^1(\mathbb{T}^n)$. -/
theorem tendsto_fejerApprox_L1 (n : ℕ) (f : HardyLpSpace (Fin n) 1) :
    Tendsto (fun M : ℕ ↦
      ∫ z : Fin n → Circle,
        ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z - (f.val : (Fin n → Circle) → ℂ) z‖
        ∂torusHaar (Fin n)) atTop (𝓝 0) := by
  have hf_int : Integrable (f.val : (Fin n → Circle) → ℂ) (torusHaar (Fin n)) :=
    (Lp.memLp f.val).integrable le_rfl
  have hf_norm_eq : ∀ h : C(Fin n → Circle, ℂ),
      ∫ z : Fin n → Circle, ‖(f.val : (Fin n → Circle) → ℂ) z - h z‖ ∂torusHaar (Fin n) =
        ‖f.val - ContinuousMap.toLp 1 (torusHaar (Fin n)) ℂ h‖ := fun h ↦ by
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hdiff : ((f.val - ContinuousMap.toLp 1 (torusHaar (Fin n)) ℂ h :
        Lp ℂ 1 (torusHaar (Fin n))) : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)]
        fun z ↦ (f.val : (Fin n → Circle) → ℂ) z - h z := by
      filter_upwards [Lp.coeFn_sub f.val (ContinuousMap.toLp 1 (torusHaar (Fin n)) ℂ h),
        ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) (torusHaar (Fin n)) h] with z h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    exact (integral_congr_ae (hdiff.mono fun _ hz ↦ congrArg norm hz)).symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h, hh⟩ := (ContinuousMap.toLp_denseRange (p := 1) ℂ
    (torusHaar (Fin n)) ℂ ENNReal.one_ne_top).exists_dist_lt f.val (by positivity : 0 < ε / 3)
  rw [dist_comm, dist_eq_norm] at hh
  have hh' : ‖f.val - ContinuousMap.toLp 1 (torusHaar (Fin n)) ℂ h‖ < ε / 3 := by
    rwa [norm_sub_rev]
  have hh_int : Integrable (fun z : Fin n → Circle ↦ h z) (torusHaar (Fin n)) :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have huc : UniformContinuous h := CompactSpace.uniformContinuous_of_continuous h.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 6) (by positivity)
  let N₀ : ℕ := Nat.ceil (48 * (n : ℝ) * (‖h‖ + 1) / (ε * δ ^ 2)) + 1
  refine ⟨max 1 N₀, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left 1 N₀).trans hM
  have hMN : N₀ ≤ M := (le_max_right 1 N₀).trans hM
  have hM_ge : 48 * (n : ℝ) * (‖h‖ + 1) / (ε * δ ^ 2) ≤ M :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hMN)
  have hMh : ∀ z : Fin n → Circle, ‖fejerConvND n M h z - h z‖ ≤ ε / 3 :=
    fejerConvND_continuous_bound hM1 h hε hδ_pos hδ hM_ge
  have h1 : ∫ z : Fin n → Circle,
      ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖
      ∂torusHaar (Fin n) < ε / 3 := by
    have hlin : (fun z : Fin n → Circle ↦
          ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖) =
        fun z ↦ ‖fejerConvND n M ((f.val : (Fin n → Circle) → ℂ) - h) z‖ := by
      ext z; exact congrArg norm (fejerConvND_sub hf_int hh_int z).symm
    rw [hlin]
    refine (norm_fejerConvND_le hM1 (hf_int.sub hh_int)).trans_lt ?_
    simpa only [Pi.sub_apply, hf_norm_eq h] using hh'
  have h2 : ∫ z : Fin n → Circle, ‖fejerConvND n M h z - h z‖ ∂torusHaar (Fin n) ≤ ε / 3 :=
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const (ε / 3)) (Eventually.of_forall hMh)).trans_eq (by simp)
  have h3 : ∫ z : Fin n → Circle, ‖h z - (f.val : (Fin n → Circle) → ℂ) z‖
      ∂torusHaar (Fin n) < ε / 3 := by
    simpa only [norm_sub_rev, hf_norm_eq h] using hh'
  have hae : (fun z : Fin n → Circle ↦
        ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z - (f.val : (Fin n → Circle) → ℂ) z‖)
      =ᵐ[torusHaar (Fin n)]
        fun z ↦ ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z -
          (f.val : (Fin n → Circle) → ℂ) z‖ :=
    (coeFn_fejerApprox_eq_fejerConvND f).mono fun z hz ↦ by dsimp only; rw [hz]
  have hint_a : Integrable (fun z : Fin n → Circle ↦
      ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖)
      (torusHaar (Fin n)) :=
    ((continuous_fejerConvND hf_int).sub
      (continuous_fejerConvND hh_int)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_b : Integrable (fun z : Fin n → Circle ↦ ‖fejerConvND n M h z - h z‖)
      (torusHaar (Fin n)) :=
    ((continuous_fejerConvND hh_int).sub h.continuous).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun z : Fin n → Circle ↦
      ‖h z - (f.val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
    (hh_int.sub hf_int).norm
  have htot : Integrable (fun z : Fin n → Circle ↦
      ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - (f.val : (Fin n → Circle) → ℂ) z‖)
      (torusHaar (Fin n)) :=
    (((continuous_fejerConvND hf_int).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).sub hf_int).norm
  have hmono := integral_mono htot ((hint_a.add hint_b).add hint_c) fun z ↦ by
    simp only [Pi.add_apply]
    calc ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - (f.val : (Fin n → Circle) → ℂ) z‖
        ≤ ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖ +
            ‖fejerConvND n M h z - (f.val : (Fin n → Circle) → ℂ) z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖ +
            (‖fejerConvND n M h z - h z‖ + ‖h z - (f.val : (Fin n → Circle) → ℂ) z‖) :=
            add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ = ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖ +
            ‖fejerConvND n M h z - h z‖ + ‖h z - (f.val : (Fin n → Circle) → ℂ) z‖ := by ring
  simp only [Pi.add_apply] at hmono
  have hint_ab : Integrable (fun z : Fin n → Circle ↦
      ‖fejerConvND n M (f.val : (Fin n → Circle) → ℂ) z - fejerConvND n M h z‖ +
        ‖fejerConvND n M h z - h z‖) (torusHaar (Fin n)) := hint_a.add hint_b
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
    integral_congr_ae hae]
  rw [integral_add hint_ab hint_c, integral_add hint_a hint_b] at hmono
  linarith

/-- Full $H^1(\mathbb{T}^n)$ **Brevig–Perfekt duality inequality** `\eqref{eq2}`: assuming every
Schatten $p$-class Hankel operator on $H^2(\mathbb{T}^\infty)$ admits a bounded symbol, for every
$f \in H^1(\mathbb{T}^n)$ and every symbol $\phi \in H^2(\mathbb{T}^n)$ with
$\Ha_\phi \in S^p(H^2(\mathbb{T}^n))$, the Fejér pairing limit
$\langle f, \phi \rangle = \lim_{M \to \infty} \langle \sigma_M f, \phi \rangle$ exists, agrees
with `⟪ϕ.val, f₂.val⟫_ℂ` whenever $f \in H^1(\mathbb{T}^n) \cap H^2(\mathbb{T}^n)$, and satisfies
$|\langle f, \phi \rangle| \le \|\Ha_\phi\|_{S^p} \|f\|_{L^1(\mathbb{T}^n)}$. -/
theorem brevigPerfekt_duality_H1 {p : ℝ} (hp : 1 ≤ p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T → AdmitsBoundedSymbol T)
    (n : ℕ) (f : HardyLpSpace (Fin n) 1) (ϕ : HardySpace (Fin n))
    (T : HardySpace (Fin n) →L[ℂ] HardySpace (Fin n))
    (hT : IsHankelOperator T ϕ.val) (hTs : TauCeti.IsSchatten p hp T) :
    ∃ L : ℂ,
      Tendsto (fun M : ℕ ↦ ⟪ϕ.val, (fejerApprox n M f).val⟫_ℂ) atTop (𝓝 L) ∧
      ‖L‖ ≤ ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal *
        ∫ z : Fin n → Circle, ‖(f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) ∧
      (∀ f₂ : HardySpace (Fin n),
        (f.val : (Fin n → Circle) → ℂ) =ᵐ[torusHaar (Fin n)] (f₂.val : (Fin n → Circle) → ℂ) →
          L = ⟪ϕ.val, f₂.val⟫_ℂ) := by
  let S : ℝ := ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have htend := tendsto_fejerApprox_L1 n f
  have hcauchy : CauchySeq (fun M : ℕ ↦ ⟪ϕ.val, (fejerApprox n M f).val⟫_ℂ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / (2 * (S + 1)) := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / (2 * (S + 1))) hε'
    refine ⟨N₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    have hbd := brevigPerfekt_duality hp hNehari n (fejerApprox n M₁ f - fejerApprox n M₂ f)
      ϕ T hT hTs
    have hdiff_inner : ⟪ϕ.val, (fejerApprox n M₁ f - fejerApprox n M₂ f).val⟫_ℂ =
        ⟪ϕ.val, (fejerApprox n M₁ f).val⟫_ℂ - ⟪ϕ.val, (fejerApprox n M₂ f).val⟫_ℂ := by
      simp [inner_sub_right]
    have hdiff_int :
        ∫ z : Fin n → Circle,
          ‖((fejerApprox n M₁ f - fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z‖
          ∂torusHaar (Fin n) ≤
        (∫ z : Fin n → Circle,
            ‖((fejerApprox n M₁ f).val : (Fin n → Circle) → ℂ) z -
              (f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n)) +
          (∫ z : Fin n → Circle,
            ‖((fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z -
              (f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n)) := by
      have hae : (fun z : Fin n → Circle ↦
            ‖((fejerApprox n M₁ f - fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z‖)
          =ᵐ[torusHaar (Fin n)]
            fun z ↦ ‖((fejerApprox n M₁ f).val : (Fin n → Circle) → ℂ) z -
              ((fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z‖ := by
        filter_upwards [Lp.coeFn_sub (fejerApprox n M₁ f).val (fejerApprox n M₂ f).val] with z hz
        rw [Submodule.coe_sub, hz, Pi.sub_apply]
      rw [integral_congr_ae hae]
      have hint1 : Integrable (fun z : Fin n → Circle ↦
          ‖((fejerApprox n M₁ f).val : (Fin n → Circle) → ℂ) z -
            (f.val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
        (((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp _).integrable le_rfl)).norm
      have hint2 : Integrable (fun z : Fin n → Circle ↦
          ‖((fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z -
            (f.val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
        (((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp _).integrable le_rfl)).norm
      have hint0 : Integrable (fun z : Fin n → Circle ↦
          ‖((fejerApprox n M₁ f).val : (Fin n → Circle) → ℂ) z -
            ((fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
        (((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp _).integrable one_le_two)).norm
      refine (integral_mono hint0 (hint1.add hint2) fun z ↦ ?_).trans_eq
        (by simp only [Pi.add_apply]; exact integral_add hint1 hint2)
      simp only [Pi.add_apply]
      exact (norm_sub_le_norm_sub_add_norm_sub _ ((f.val : (Fin n → Circle) → ℂ) z) _).trans
        (by rw [norm_sub_rev ((f.val : (Fin n → Circle) → ℂ) z)])
    have hm1 := hN₀ M₁ hM₁
    have hm2 := hN₀ M₂ hM₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hm1 hm2
    rw [dist_eq_norm, ← hdiff_inner]
    calc ‖⟪ϕ.val, (fejerApprox n M₁ f - fejerApprox n M₂ f).val⟫_ℂ‖
        ≤ S * ∫ z : Fin n → Circle,
            ‖((fejerApprox n M₁ f - fejerApprox n M₂ f).val : (Fin n → Circle) → ℂ) z‖
            ∂torusHaar (Fin n) := hbd
      _ ≤ S * (ε / (2 * (S + 1)) + ε / (2 * (S + 1))) :=
            mul_le_mul_of_nonneg_left (hdiff_int.trans (add_le_add hm1.le hm2.le)) hS0
      _ = (S / (S + 1)) * ε := by field_simp; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
      _ = ε := one_mul ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, ?_, ?_⟩
  · have hbound : ∀ M : ℕ, ‖⟪ϕ.val, (fejerApprox n M f).val⟫_ℂ‖ ≤
        S * ∫ z : Fin n → Circle, ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z‖
          ∂torusHaar (Fin n) :=
      fun M ↦ brevigPerfekt_duality hp hNehari n (fejerApprox n M f) ϕ T hT hTs
    have hint_lim : Tendsto (fun M : ℕ ↦ S * ∫ z : Fin n → Circle,
          ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n)) atTop
        (𝓝 (S * ∫ z : Fin n → Circle,
          ‖(f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n))) := by
      refine tendsto_const_nhds.mul ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ε hε
      refine ⟨N₀, fun M hM ↦ ?_⟩
      have hm := hN₀ M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hm
      have hintM : Integrable (fun z : Fin n → Circle ↦
          ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
        ((Lp.memLp _).integrable one_le_two).norm
      have hintf : Integrable (fun z : Fin n → Circle ↦
          ‖(f.val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
        ((Lp.memLp _).integrable le_rfl).norm
      have hintd : Integrable (fun z : Fin n → Circle ↦
          ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z -
            (f.val : (Fin n → Circle) → ℂ) z‖) (torusHaar (Fin n)) :=
        (((Lp.memLp _).integrable one_le_two).sub ((Lp.memLp _).integrable le_rfl)).norm
      have h1 : (∫ z, ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n)) -
          ∫ z, ‖(f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) ≤
          ∫ z, ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z -
            (f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) := by
        rw [← integral_sub hintM hintf]
        exact integral_mono (hintM.sub hintf) hintd fun z ↦ norm_sub_norm_le _ _
      have h2 : (∫ z, ‖(f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n)) -
          ∫ z, ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) ≤
          ∫ z, ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z -
            (f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) := by
        rw [← integral_sub hintf hintM]
        refine integral_mono (hintf.sub hintM) hintd fun z ↦ ?_
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact le_of_tendsto_of_tendsto hL.norm hint_lim (Eventually.of_forall hbound)
  · intro f₂ hf₂
    have htend2 : Tendsto (fun M : ℕ ↦ ⟪ϕ.val, (fejerApprox n M f).val⟫_ℂ) atTop
        (𝓝 ⟪ϕ.val, f₂.val⟫_ℂ) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / (S + 1)) (by positivity)
      refine ⟨N₀, fun M hM ↦ ?_⟩
      have hbd := brevigPerfekt_duality hp hNehari n (fejerApprox n M f - f₂) ϕ T hT hTs
      have hae : (fun z : Fin n → Circle ↦
            ‖((fejerApprox n M f - f₂).val : (Fin n → Circle) → ℂ) z‖)
          =ᵐ[torusHaar (Fin n)]
            fun z ↦ ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z -
              (f.val : (Fin n → Circle) → ℂ) z‖ := by
        filter_upwards [Lp.coeFn_sub (fejerApprox n M f).val f₂.val, hf₂] with z hz1 hz2
        rw [Submodule.coe_sub, hz1, Pi.sub_apply, hz2]
      have hm := hN₀ M hM
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hm
      rw [dist_eq_norm, ← show ⟪ϕ.val, (fejerApprox n M f - f₂).val⟫_ℂ =
          ⟪ϕ.val, (fejerApprox n M f).val⟫_ℂ - ⟪ϕ.val, f₂.val⟫_ℂ by
        simp [inner_sub_right]]
      calc ‖⟪ϕ.val, (fejerApprox n M f - f₂).val⟫_ℂ‖
          ≤ S * ∫ z : Fin n → Circle,
              ‖((fejerApprox n M f).val : (Fin n → Circle) → ℂ) z -
                (f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) := by
              rwa [integral_congr_ae hae] at hbd
        _ ≤ S * (ε / (S + 1)) := mul_le_mul_of_nonneg_left hm.le hS0
        _ = (S / (S + 1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
        _ = ε := one_mul ε
    exact tendsto_nhds_unique hL htend2

end Papers.arxiv_2610_06728
