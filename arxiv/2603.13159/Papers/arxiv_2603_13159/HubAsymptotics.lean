module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Catanzaro, Remco van der Hofstad,
   Diego Garlaschelli, "Clustering without geometry in sparse networks with independent edges",
   arXiv:2603.13159, https://arxiv.org/abs/2603.13159v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13159.ClusteringAsymptotics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-! # Hub-Regime Asymptotics of the Limiting Annealed Clustering Function

Formalizes the Pareto-product Laplace asymptotic (`pareto_prod_laplace_asymptotic`, Avena et al.
(4.6)) and the large-degree expansion (`lem-annealed-large-a`) from Supplementary Information
Section II (`app:asymptotics`, lines 627–733 of
`draft_short.tex`) for the limiting annealed clustering function
`barC(a)` of Catanzaro–van der Hofstad–Garlaschelli (`arXiv:2603.13159`).

## Main declarations

* `pareto_prod_laplace_asymptotic`: asymptotic expansion of `𝔼[1 - exp(-δ W_1 W_2)]` as `δ ↘ 0`
  (Avena et al. (4.6)).
* `annealedClusteringLimit_large_a_isBigO`: large-degree expansion
  `barC(a) = 2 Γ(1 - α) (log a / a^2) + O(a^{-2})` as `a → ∞` (`lem-annealed-large-a`).

## Source correspondence

* Supplementary Information Section II (`app:asymptotics`), equations (638)–(732) in
  `draft_short.tex`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped Topology Asymptotics ENNReal
open MeasureTheory Real Set Filter

namespace Papers.arxiv_2603_13159

/-! ### Elementary Helpers -/

private lemma one_sub_exp_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)]

private lemma one_sub_exp_le1 (t : ℝ) : 1 - Real.exp (-t) ≤ 1 := by
  linarith [Real.exp_pos (-t)]

private lemma one_sub_exp_le_id (t : ℝ) : 1 - Real.exp (-t) ≤ t := by
  linarith [Real.add_one_le_exp (-t)]

private lemma mul_one_sub_exp_le1 {x : ℝ} (y : ℝ) (hx : 0 ≤ x) :
    (1 - Real.exp (-x)) * (1 - Real.exp (-y)) ≤ 1 := by
  nlinarith [one_sub_exp_nn hx, one_sub_exp_le1 x, one_sub_exp_le1 y]

private lemma rpow_one_sub_add_neg {x α : ℝ} (hx : 0 < x) : x * x ^ (-(α + 1)) = x ^ (-α) := by
  calc x * x ^ (-(α + 1)) = x ^ (1 : ℝ) * x ^ (-(α + 1)) := by rw [Real.rpow_one]
    _ = x ^ (1 + -(α + 1)) := by rw [← Real.rpow_add hx]
    _ = x ^ (-α) := by congr 1; ring

private lemma rpow_alpha_add_neg {x α : ℝ} (hx : 0 < x) :
    x ^ α * x ^ (-(α + 1)) = x⁻¹ := by
  rw [← Real.rpow_add hx, show α + -(α + 1) = -1 by ring, Real.rpow_neg_one]

private lemma rpow_neg_two_eq {a : ℝ} (ha : 0 ≤ a) : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
  rw [Real.rpow_neg ha, ← Real.rpow_natCast a, Nat.cast_ofNat]

private lemma tau_mul_delta_rpow {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 < a) :
    tauConst α ^ (2 * α) * (a ^ (-(2 / α)) / tauConst α ^ 2) ^ α = a ^ (-2 : ℝ) := by
  have htau := tauConst_pos hα1
  rw [Real.div_rpow (Real.rpow_nonneg ha0.le _) (sq_nonneg _),
    ← Real.rpow_mul ha0.le, show -(2 / α) * α = -2 by field_simp [hα0.ne'],
    ← Real.rpow_natCast (tauConst α), ← Real.rpow_mul htau.le, Nat.cast_ofNat]
  field_simp [(Real.rpow_pos_of_pos htau (2 * α)).ne']

private lemma integrableOn_inv_Ioc_one {R : ℝ} :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc (1 : ℝ) R) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Icc (1 : ℝ) R) :=
    continuousOn_inv₀.mono fun x (hx : x ∈ Icc (1 : ℝ) R) ↦ (zero_lt_one.trans_le hx.1).ne'
  exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma integral_inv_Ioc_one {R : ℝ} (hR : 1 ≤ R) :
    ∫ x in Ioc (1 : ℝ) R, x⁻¹ = Real.log R := by
  rw [← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]

private lemma integrableOn_prod_left {f : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hf : IntegrableOn f (s ×ˢ t)) :
    IntegrableOn (fun x ↦ ∫ y in t, f (x, y)) s := by
  have hp : Integrable (Function.uncurry fun x y ↦ f (x, y))
      ((volume.restrict s).prod (volume.restrict t)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf
  exact hp.integral_prod_left

private lemma integrableOn_limitIntegrand_sub {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha : 0 < a)
    {S : Set (ℝ × ℝ)} (hS : S ⊆ (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) :
    IntegrableOn (limitIntegrand α a) S := by
  have h := (integrableOn_annealedClusteringLimit hα0 hα1 ha).mono_set hS
  rwa [← limitIntegrand_def] at h

/-! ### Pareto Product Laplace Asymptotic (Avena et al. (4.6)) -/

private noncomputable def paretoProdIntegrand (α δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - Real.exp (-(δ * p.1 * p.2))) * α ^ 2 * (p.1 * p.2) ^ (-(α + 1))

private lemma paretoProdIntegrand_eq {α δ x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    paretoProdIntegrand α δ (x, y) = α ^ 2 * x ^ (-(α + 1)) * singleFactor α (δ * x) y := by
  rw [singleFactor_apply]
  dsimp [paretoProdIntegrand]
  rw [Real.mul_rpow hx hy]
  ring

private lemma paretoProdIntegrand_nn {α δ x y : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ paretoProdIntegrand α δ (x, y) :=
  mul_nonneg (mul_nonneg (one_sub_exp_nn (mul_nonneg (mul_nonneg hδ hx) hy)) (sq_nonneg α))
    (Real.rpow_nonneg (mul_nonneg hx hy) _)

private lemma integrableOn_paretoProd_Ioi_one {α δ : ℝ} (hα0 : 0 < α) (hδ : 0 ≤ δ) :
    IntegrableOn (paretoProdIntegrand α δ) ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ))) := by
  have hrpow : IntegrableOn (fun x : ℝ ↦ α * x ^ (-(α + 1))) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul α
  refine (integrableOn_mul_prod hrpow hrpow).mono'
    (by unfold paretoProdIntegrand; fun_prop) ?_
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    (ae_of_all _ fun p hp ↦ ?_)
  have hx : 0 < p.1 := zero_lt_one.trans hp.1
  have hy : 0 < p.2 := zero_lt_one.trans hp.2
  rw [Real.norm_eq_abs, abs_of_nonneg (paretoProdIntegrand_nn hδ hx.le hy.le)]
  dsimp [paretoProdIntegrand]
  rw [Real.mul_rpow hx.le hy.le]
  calc (1 - Real.exp (-(δ * p.1 * p.2))) * α ^ 2 * (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1)))
      ≤ 1 * α ^ 2 * (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (one_sub_exp_le1 _) (sq_nonneg α))
          (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _))
    _ = (α * p.1 ^ (-(α + 1))) * (α * p.2 ^ (-(α + 1))) := by ring

private lemma inner_paretoProd_Ioi_one_eq {α δ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (hx : 0 < x) :
    (∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) =
      α * Real.Gamma (1 - α) * δ ^ α * x⁻¹ -
        α ^ 2 * x ^ (-(α + 1)) * ∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y := by
  have hcx : 0 < δ * x := mul_pos hδ hx
  have hint0 := integrableOn_singleFactor hα0 hα1 hcx
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi zero_le_one
  have hsplit : (∫ y in Ioi (0 : ℝ), singleFactor α (δ * x) y) =
      (∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y) +
        (∫ y in Ioi (1 : ℝ), singleFactor α (δ * x) y) := by
    rw [← hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set (hu ▸ Set.subset_union_left)) (hint0.mono_set (hu ▸ Set.subset_union_right))]
  have hinner_eq : (∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) =
      α ^ 2 * x ^ (-(α + 1)) * ∫ y in Ioi (1 : ℝ), singleFactor α (δ * x) y := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy ↦
      paretoProdIntegrand_eq hx.le (zero_lt_one.trans hy).le
  rw [hinner_eq, eq_sub_of_add_eq' hsplit.symm, integral_singleFactor hα0 hα1 hcx, mul_sub]
  congr 1
  calc α ^ 2 * x ^ (-(α + 1)) * ((δ * x) ^ α * Real.Gamma (1 - α) / α)
      = α * Real.Gamma (1 - α) * ((δ * x) ^ α * x ^ (-(α + 1))) := by field_simp [hα0.ne']
    _ = α * Real.Gamma (1 - α) * δ ^ α * (x ^ α * x ^ (-(α + 1))) := by
        rw [Real.mul_rpow hδ.le hx.le]; ring
    _ = α * Real.Gamma (1 - α) * δ ^ α * x⁻¹ := by rw [rpow_alpha_add_neg hx]

private lemma inner_pareto_Ioc_one_le {α δ x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hx0 : 0 < x) :
    (∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y) ≤ (δ * x) / (1 - α) := by
  have hint_sf : IntegrableOn (singleFactor α (δ * x)) (Ioc (0 : ℝ) 1) :=
    (integrableOn_singleFactor hα0 hα1 (mul_pos hδ0 hx0)).mono_set Ioc_subset_Ioi_self
  have hint_d : IntegrableOn (fun y : ℝ ↦ (δ * x) * y ^ (-α)) (Ioc (0 : ℝ) 1) :=
    (integrableOn_rpow_Ioc_zero 1 (by linarith)).const_mul _
  calc (∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y)
      ≤ ∫ y in Ioc (0 : ℝ) 1, (δ * x) * y ^ (-α) := by
        refine setIntegral_mono_on hint_sf hint_d measurableSet_Ioc fun y hy ↦ ?_
        rw [singleFactor_apply]
        calc (1 - Real.exp (-(δ * x * y))) * y ^ (-(α + 1))
            ≤ (δ * x * y) * y ^ (-(α + 1)) :=
              mul_le_mul_of_nonneg_right (one_sub_exp_le_id _) (Real.rpow_nonneg hy.1.le _)
          _ = (δ * x) * (y * y ^ (-(α + 1))) := by ring
          _ = (δ * x) * y ^ (-α) := by rw [rpow_one_sub_add_neg hy.1]
    _ = (δ * x) / (1 - α) := by
        rw [integral_const_mul, integral_rpow_Ioc_zero zero_lt_one (by linarith),
          show -α + 1 = 1 - α by ring, Real.one_rpow]
        ring

private lemma pareto_prod_laplace_error_bound {α δ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖(∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) -
      α * Real.Gamma (1 - α) * δ ^ α * Real.log (1 / δ)‖ ≤
      (1 + α ^ 2 / (1 - α) ^ 2) * ‖δ ^ α‖ := by
  have h1_inv : 1 < δ⁻¹ := (one_lt_inv₀ hδ0).mpr hδ1
  have h1α : 0 < 1 - α := by linarith
  have hint_outer := integrableOn_prod_left (integrableOn_paretoProd_Ioi_one hα0 hδ0.le)
  have hu : Ioc (1 : ℝ) δ⁻¹ ∪ Ioi δ⁻¹ = Ioi (1 : ℝ) := Ioc_union_Ioi_eq_Ioi h1_inv.le
  have houter_split :
      (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) =
      (∫ x in Ioc (1 : ℝ) δ⁻¹, ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) +
        (∫ x in Ioi δ⁻¹, ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) := by
    have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_outer.mono_set (hu ▸ Set.subset_union_left))
      (hint_outer.mono_set (hu ▸ Set.subset_union_right))
    rwa [hu] at hsplit
  let RA : ℝ := ∫ x in Ioc (1 : ℝ) δ⁻¹,
    α ^ 2 * x ^ (-(α + 1)) * ∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y
  let RB : ℝ := ∫ x in Ioi δ⁻¹, ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)
  have hint_inv : IntegrableOn (fun x : ℝ ↦ α * Real.Gamma (1 - α) * δ ^ α * x⁻¹)
      (Ioc (1 : ℝ) δ⁻¹) := integrableOn_inv_Ioc_one.const_mul _
  have hint_RA : IntegrableOn
      (fun x ↦ α ^ 2 * x ^ (-(α + 1)) * ∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y)
      (Ioc (1 : ℝ) δ⁻¹) := by
    refine (hint_inv.sub (hint_outer.mono_set (hu ▸ Set.subset_union_left))).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc
    change α * Real.Gamma (1 - α) * δ ^ α * x⁻¹ -
        ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y) = _
    rw [inner_paretoProd_Ioi_one_eq hα0 hα1 hδ0 (zero_lt_one.trans hx.1)]; ring
  have hfirst_piece :
      (∫ x in Ioc (1 : ℝ) δ⁻¹, ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) =
      α * Real.Gamma (1 - α) * δ ^ α * Real.log (1 / δ) - RA := by
    have hcongr :
        (∫ x in Ioc (1 : ℝ) δ⁻¹, ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) =
        ∫ x in Ioc (1 : ℝ) δ⁻¹, (α * Real.Gamma (1 - α) * δ ^ α * x⁻¹ -
          α ^ 2 * x ^ (-(α + 1)) * ∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        inner_paretoProd_Ioi_one_eq hα0 hα1 hδ0 (zero_lt_one.trans hx.1)
    rw [hcongr, integral_sub hint_inv hint_RA, integral_const_mul, integral_inv_Ioc_one h1_inv.le,
      one_div]
  have hRA_nn : 0 ≤ RA :=
    setIntegral_nonneg measurableSet_Ioc fun x hx ↦
      mul_nonneg (mul_nonneg (sq_nonneg α) (Real.rpow_nonneg (zero_lt_one.trans hx.1).le _))
        (setIntegral_nonneg measurableSet_Ioc fun y hy ↦
          singleFactor_nonneg (mul_nonneg hδ0.le (zero_lt_one.trans hx.1).le) hy.1.le)
  have hRA_le : RA ≤ (α ^ 2 / (1 - α) ^ 2) * δ ^ α := by
    have hint_dom : IntegrableOn (fun x : ℝ ↦ (α ^ 2 * δ / (1 - α)) * x ^ (-α))
        (Ioc (1 : ℝ) δ⁻¹) :=
      ((integrableOn_rpow_Ioc_zero δ⁻¹ (by linarith)).mono_set
        (Ioc_subset_Ioc_left zero_le_one)).const_mul _
    have hmono : RA ≤ (α ^ 2 * δ / (1 - α)) * ∫ x in Ioc (1 : ℝ) δ⁻¹, x ^ (-α) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_RA hint_dom measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := zero_lt_one.trans hx.1
      calc α ^ 2 * x ^ (-(α + 1)) * ∫ y in Ioc (0 : ℝ) 1, singleFactor α (δ * x) y
          ≤ α ^ 2 * x ^ (-(α + 1)) * ((δ * x) / (1 - α)) :=
            mul_le_mul_of_nonneg_left (inner_pareto_Ioc_one_le hα0 hα1 hδ0 hx0)
              (mul_nonneg (sq_nonneg α) (Real.rpow_nonneg hx0.le _))
        _ = (α ^ 2 * δ / (1 - α)) * (x * x ^ (-(α + 1))) := by ring
        _ = (α ^ 2 * δ / (1 - α)) * x ^ (-α) := by rw [rpow_one_sub_add_neg hx0]
    have hint_eval : (∫ x in Ioc (1 : ℝ) δ⁻¹, x ^ (-α)) ≤ δ⁻¹ ^ (1 - α) / (1 - α) := by
      have hsub := setIntegral_mono_set (integrableOn_rpow_Ioc_zero (p := -α) δ⁻¹ (by linarith))
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦
          Real.rpow_nonneg hx.1.le _))
        (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left zero_le_one hx)
      rwa [integral_rpow_Ioc_zero (inv_pos.mpr hδ0) (by linarith),
        show -α + 1 = 1 - α by ring] at hsub
    calc RA ≤ (α ^ 2 * δ / (1 - α)) * (δ⁻¹ ^ (1 - α) / (1 - α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hint_eval (by positivity))
      _ = (α ^ 2 / (1 - α) ^ 2) * (δ ^ (1 : ℝ) * δ⁻¹ ^ (1 - α)) := by
          rw [Real.rpow_one]; field_simp [h1α.ne']
      _ = (α ^ 2 / (1 - α) ^ 2) * δ ^ α := by
          rw [Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le, ← Real.rpow_add hδ0]
          congr 2; ring
  have hRB_nn : 0 ≤ RB :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      setIntegral_nonneg measurableSet_Ioi fun y hy ↦
        paretoProdIntegrand_nn hδ0.le (zero_lt_one.trans (h1_inv.trans hx)).le
          (zero_lt_one.trans hy).le
  have hRB_le : RB ≤ δ ^ α := by
    have hint_domB : IntegrableOn (fun x : ℝ ↦ α * x ^ (-(α + 1))) (Ioi δ⁻¹) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hδ0)).const_mul α
    calc RB ≤ ∫ x in Ioi δ⁻¹, α * x ^ (-(α + 1)) := by
          refine setIntegral_mono_on (hint_outer.mono_set (hu ▸ Set.subset_union_right))
            hint_domB measurableSet_Ioi fun x hx ↦ ?_
          have hx0 : 0 < x := lt_trans (inv_pos.mpr hδ0) hx
          have hsf_mul : IntegrableOn (fun y ↦ (α ^ 2 * x ^ (-(α + 1))) * singleFactor α (δ * x) y)
              (Ioi (1 : ℝ)) :=
            ((integrableOn_singleFactor hα0 hα1 (mul_pos hδ0 hx0)).mono_set
              (Ioi_subset_Ioi zero_le_one)).const_mul _
          have hint_y : IntegrableOn (fun y ↦ paretoProdIntegrand α δ (x, y)) (Ioi (1 : ℝ)) :=
            hsf_mul.congr_fun
              (fun y hy ↦ (paretoProdIntegrand_eq hx0.le (zero_lt_one.trans hy).le).symm)
              measurableSet_Ioi
          have hint_dy : IntegrableOn (fun y : ℝ ↦ α ^ 2 * x ^ (-(α + 1)) * y ^ (-(α + 1)))
              (Ioi (1 : ℝ)) := (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
          calc (∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y))
              ≤ ∫ y in Ioi (1 : ℝ), α ^ 2 * x ^ (-(α + 1)) * y ^ (-(α + 1)) := by
                refine setIntegral_mono_on hint_y hint_dy measurableSet_Ioi fun y hy ↦ ?_
                have hy0 : 0 < y := zero_lt_one.trans hy
                rw [paretoProdIntegrand_eq hx0.le hy0.le, singleFactor_apply]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_of_le_one_left (Real.rpow_nonneg hy0.le _) (one_sub_exp_le1 _))
                  (mul_nonneg (sq_nonneg α) (Real.rpow_nonneg hx0.le _))
            _ = α * x ^ (-(α + 1)) := by
                rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
                  show -(α + 1) + 1 = -α by ring, Real.one_rpow]; field_simp [hα0.ne']
      _ = δ ^ α := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hδ0),
            show -(α + 1) + 1 = -α by ring, Real.inv_rpow hδ0.le, ← Real.rpow_neg hδ0.le, neg_neg]
          field_simp [hα0.ne']
  have hdiff : (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α δ (x, y)) -
      α * Real.Gamma (1 - α) * δ ^ α * Real.log (1 / δ) = RB - RA := by
    rw [houter_split, hfirst_piece]; dsimp [RB]; ring
  rw [hdiff, Real.norm_eq_abs, abs_le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hδ0.le _)]
  constructor <;> nlinarith [Real.rpow_pos_of_pos hδ0 α]

/-- Asymptotic expansion of `𝔼[1 - exp(-δ W_1 W_2)]` as `δ ↘ 0` (Avena et al. (4.6)). -/
theorem pareto_prod_laplace_asymptotic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun δ ↦
      (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ),
        (1 - Real.exp (-(δ * x * y))) * α ^ 2 * (x * y) ^ (-(α + 1))) -
      α * Real.Gamma (1 - α) * δ ^ α * Real.log (1 / δ)) =O[𝓝[>] 0] (fun δ ↦ δ ^ α) := by
  refine Asymptotics.IsBigO.of_bound (1 + α ^ 2 / (1 - α) ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  exact pareto_prod_laplace_error_bound hα0 hα1 hδ.1 hδ.2

/-! ### Large-`a` Asymptotics (`lem-annealed-large-a`) -/

private lemma setIntegral_Ioi_mul_left {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi b, f x = b * ∫ u in Ioi (1 : ℝ), f (b * u) := by
  have h := Measure.integral_comp_mul_left (Set.indicator (Ioi b) f) b
  have hind : (fun u ↦ Set.indicator (Ioi b) f (b * u)) =
      Set.indicator (Ioi (1 : ℝ)) (fun u ↦ f (b * u)) := by
    ext u; simp only [Set.indicator_apply, Set.mem_Ioi, lt_mul_iff_one_lt_right hb]
  rw [hind, integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    abs_of_pos (inv_pos.mpr hb), smul_eq_mul] at h
  calc ∫ x in Ioi b, f x
      = b * (b⁻¹ * ∫ x in Ioi b, f x) := by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
    _ = b * ∫ u in Ioi (1 : ℝ), f (b * u) := by rw [← h]

private lemma setIntegral_partition_four {f : ℝ × ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)))) :
    (∫ p in (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)), f p) =
      (∫ p in (Ioi b) ×ˢ (Ioi b), f p) +
      (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), f p) +
      (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), f p) +
      (∫ p in (Ioi b) ×ˢ (Ioc (0 : ℝ) b), f p) := by
  let A := Ioc (0 : ℝ) b
  let B := Ioi b
  have hu : A ∪ B = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hb.le
  have hprod : (Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ)) = (B ×ˢ B ∪ A ×ˢ A) ∪ (A ×ˢ B ∪ B ×ˢ A) := by
    ext ⟨x, y⟩; simp only [← hu, Set.mem_prod, Set.mem_union]; tauto
  have hd : Disjoint A B := Ioc_disjoint_Ioi_same
  have hd12 : Disjoint (B ×ˢ B ∪ A ×ˢ A) (A ×ˢ B ∪ B ×ˢ A) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨Set.disjoint_prod.mpr (Or.inl hd.symm), Set.disjoint_prod.mpr (Or.inr hd.symm)⟩,
      ⟨Set.disjoint_prod.mpr (Or.inr hd), Set.disjoint_prod.mpr (Or.inl hd)⟩⟩
  have hi12 := hf.mono_set (hprod ▸ Set.subset_union_left)
  have hi34 := hf.mono_set (hprod ▸ Set.subset_union_right)
  rw [hprod, setIntegral_union hd12 ((measurableSet_Ioc.prod measurableSet_Ioi).union
      (measurableSet_Ioi.prod measurableSet_Ioc)) hi12 hi34,
    setIntegral_union (Set.disjoint_prod.mpr (Or.inl hd.symm))
      (measurableSet_Ioc.prod measurableSet_Ioc)
      (hi12.mono_set Set.subset_union_left) (hi12.mono_set Set.subset_union_right),
    setIntegral_union (Set.disjoint_prod.mpr (Or.inl hd)) (measurableSet_Ioi.prod measurableSet_Ioc)
      (hi34.mono_set Set.subset_union_left) (hi34.mono_set Set.subset_union_right)]
  ring

private lemma large_a_Q00_bound {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha1 : 1 ≤ a) :
    let b := a ^ (-(1 / α)) / tauConst α
    0 ≤ (α ^ 2 / a ^ 2) * ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p ∧
      (α ^ 2 / a ^ 2) * ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p ≤
        (α ^ 2 / ((1 - α) ^ 2 * tauConst α ^ (2 * (1 - α)))) * a ^ (-2 : ℝ) := by
  intro b
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  have htau := tauConst_pos hα1
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos ha0 _) htau
  have h1α : 0 < 1 - α := by linarith
  have hint_Q00 := integrableOn_limitIntegrand_sub hα0 hα1 ha0
    (Set.prod_mono (Ioc_subset_Ioi_self : Ioc (0 : ℝ) b ⊆ Ioi 0)
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) b ⊆ Ioi 0))
  have hint_dom : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α) * p.2 ^ (-α))
      ((Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b)) :=
    integrableOn_mul_prod (integrableOn_rpow_Ioc_zero b (by linarith))
      (integrableOn_rpow_Ioc_zero b (by linarith))
  refine ⟨mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
      limitIntegrand_nonneg ha0.le hα1 hp.1.1.le hp.2.1.le), ?_⟩
  have hle1 : (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p) ≤
      (b ^ (1 - α) / (1 - α)) ^ 2 := by
    calc (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p)
        ≤ ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), p.1 ^ (-α) * p.2 ^ (-α) := by
          refine setIntegral_mono_on hint_Q00 hint_dom (measurableSet_Ioc.prod measurableSet_Ioc)
            fun p hp ↦ ?_
          rw [limitIntegrand_apply, Real.mul_rpow hp.1.1.le hp.2.1.le]
          have h12 := mul_one_sub_exp_le1 (p.2 * a ^ (1 / α) * tauConst α)
            (mul_nonneg (mul_nonneg hp.1.1.le (Real.rpow_nonneg ha0.le (1 / α))) htau.le)
          calc (1 - Real.exp (-(p.1 * a ^ (1 / α) * tauConst α))) *
                (1 - Real.exp (-(p.2 * a ^ (1 / α) * tauConst α))) *
                (1 - Real.exp (-(p.1 * p.2))) *
                (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1)))
              ≤ 1 * (p.1 * p.2) * (p.1 ^ (-(α + 1)) * p.2 ^ (-(α + 1))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h12 (one_sub_exp_le_id _)
                    (one_sub_exp_nn (mul_nonneg hp.1.1.le hp.2.1.le)) zero_le_one)
                  (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg hp.2.1.le _))
            _ = (p.1 * p.1 ^ (-(α + 1))) * (p.2 * p.2 ^ (-(α + 1))) := by ring
            _ = p.1 ^ (-α) * p.2 ^ (-α) := by
                rw [rpow_one_sub_add_neg hp.1.1, rpow_one_sub_add_neg hp.2.1]
      _ = (b ^ (1 - α) / (1 - α)) ^ 2 := by
          rw [setIntegral_prod_volume hint_dom]
          simp_rw [integral_const_mul]
          rw [integral_mul_const, integral_rpow_Ioc_zero hb (by linarith),
            show -α + 1 = 1 - α by ring, sq]
  have hpow : (α ^ 2 / a ^ 2) * (b ^ (1 - α) / (1 - α)) ^ 2 =
      (α ^ 2 / ((1 - α) ^ 2 * tauConst α ^ (2 * (1 - α)))) * a ^ (-(2 / α)) := by
    have hnum : ((a ^ (-(1 / α))) ^ (1 - α)) ^ 2 = a ^ (-(2 / α) + 2) := by
      rw [← Real.rpow_mul ha0.le, ← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha0.le]
      congr 1; push_cast; field_simp [hα0.ne']; ring
    have hden : (tauConst α ^ (1 - α)) ^ 2 = tauConst α ^ (2 * (1 - α)) := by
      rw [← Real.rpow_natCast (tauConst α ^ _), ← Real.rpow_mul htau.le]
      congr 1; push_cast; ring
    have ha_add : a ^ (-(2 / α) + 2) = a ^ (-(2 / α)) * a ^ 2 := by
      rw [Real.rpow_add ha0, ← Real.rpow_natCast a, Nat.cast_ofNat]
    dsimp [b]
    rw [Real.div_rpow (Real.rpow_nonneg ha0.le _) htau.le, div_pow, div_pow, hnum, hden, ha_add]
    have htau_ne : tauConst α ^ (2 * (1 - α)) ≠ 0 := (Real.rpow_pos_of_pos htau _).ne'
    field_simp [h1α.ne', htau_ne, ha0.ne']
  have hexp_le : a ^ (-(2 / α)) ≤ a ^ (-2 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le ha1 ?_
    have : 2 ≤ 2 / α := (le_div_iff₀ hα0).mpr (by nlinarith)
    linarith
  calc (α ^ 2 / a ^ 2) * ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p
      ≤ (α ^ 2 / a ^ 2) * (b ^ (1 - α) / (1 - α)) ^ 2 :=
        mul_le_mul_of_nonneg_left hle1 (div_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (α ^ 2 / ((1 - α) ^ 2 * tauConst α ^ (2 * (1 - α)))) * a ^ (-(2 / α)) := hpow
    _ ≤ (α ^ 2 / ((1 - α) ^ 2 * tauConst α ^ (2 * (1 - α)))) * a ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma large_a_Q01_bound {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 < a) :
    let b := a ^ (-(1 / α)) / tauConst α
    0 ≤ (α ^ 2 / a ^ 2) * ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p ∧
      (α ^ 2 / a ^ 2) * ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p ≤
        (α * Real.Gamma (1 - α)) * a ^ (-2 : ℝ) := by
  intro b
  have htau := tauConst_pos hα1
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos ha0 _) htau
  have hb_inv : b⁻¹ = a ^ (1 / α) * tauConst α := by
    dsimp [b]; rw [inv_div, Real.rpow_neg ha0.le, div_inv_eq_mul, mul_comm]
  have hint_Q01 := integrableOn_limitIntegrand_sub hα0 hα1 ha0
    (Set.prod_mono (Ioc_subset_Ioi_self : Ioc (0 : ℝ) b ⊆ Ioi 0) (Ioi_subset_Ioi hb.le))
  refine ⟨mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
    (setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioi) fun p hp ↦
      limitIntegrand_nonneg ha0.le hα1 hp.1.1.le (hb.trans hp.2).le), ?_⟩
  have hinner_bound : ∀ x ∈ Ioc (0 : ℝ) b,
      (∫ y in Ioi b, limitIntegrand α a (x, y)) ≤ Real.Gamma (1 - α) / (b * α) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hc : 0 < a ^ (1 / α) * tauConst α := mul_pos (Real.rpow_pos_of_pos ha0 (1 / α)) htau
    have hsf_mul : IntegrableOn
        (fun y ↦ singleFactor α (a ^ (1 / α) * tauConst α) x *
          singleFactor α (a ^ (1 / α) * tauConst α) y) (Ioi b) :=
      ((integrableOn_singleFactor hα0 hα1 hc).mono_set (Ioi_subset_Ioi hb.le)).const_mul _
    have hint_y : IntegrableOn (fun y ↦ limitIntegrand α a (x, y)) (Ioi b) := by
      refine hsf_mul.mono' (by rw [limitIntegrand_def]; fun_prop)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦ ?_))
      have hy0 : 0 < y := hb.trans hy
      rw [Real.norm_eq_abs, abs_of_nonneg (limitIntegrand_nonneg ha0.le hα1 hx0.le hy0.le),
        limitIntegrand_apply, singleFactor_apply, singleFactor_apply, Real.mul_rpow hx0.le hy0.le]
      have hprod_nn : 0 ≤ ((1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) * x ^ (-(α + 1))) *
          ((1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) * y ^ (-(α + 1))) :=
        mul_nonneg
          (mul_nonneg (one_sub_exp_nn (by positivity)) (Real.rpow_nonneg hx0.le _))
          (mul_nonneg (one_sub_exp_nn (by positivity)) (Real.rpow_nonneg hy0.le _))
      calc (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) *
            (1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) *
            (1 - Real.exp (-(x * y))) * (x ^ (-(α + 1)) * y ^ (-(α + 1)))
          = ((1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) * x ^ (-(α + 1))) *
              ((1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) * y ^ (-(α + 1))) *
              (1 - Real.exp (-(x * y))) := by ring
        _ ≤ ((1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) * x ^ (-(α + 1))) *
              ((1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) * y ^ (-(α + 1))) * 1 :=
            mul_le_mul_of_nonneg_left (one_sub_exp_le1 _) hprod_nn
        _ = _ := by ring_nf
    have hsf_x := integrableOn_singleFactor hα0 hα1 hx0
    calc (∫ y in Ioi b, limitIntegrand α a (x, y))
        ≤ ∫ y in Ioi b, (x ^ (-α) / b) * singleFactor α x y := by
          refine setIntegral_mono_on hint_y ((hsf_x.mono_set (Ioi_subset_Ioi hb.le)).const_mul _)
            measurableSet_Ioi fun y hy ↦ ?_
          have hy0 : 0 < y := hb.trans hy
          rw [limitIntegrand_apply, singleFactor_apply, Real.mul_rpow hx0.le hy0.le]
          have h1 : 1 - Real.exp (-(x * a ^ (1 / α) * tauConst α)) ≤ x / b := by
            calc 1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))
                ≤ x * a ^ (1 / α) * tauConst α := one_sub_exp_le_id _
              _ = x * b⁻¹ := by rw [hb_inv]; ring
              _ = x / b := (div_eq_mul_inv x b).symm
          calc (1 - Real.exp (-(x * a ^ (1 / α) * tauConst α))) *
                (1 - Real.exp (-(y * a ^ (1 / α) * tauConst α))) *
                (1 - Real.exp (-(x * y))) * (x ^ (-(α + 1)) * y ^ (-(α + 1)))
              ≤ (x / b) * 1 * (1 - Real.exp (-(x * y))) * (x ^ (-(α + 1)) * y ^ (-(α + 1))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul h1 (one_sub_exp_le1 _)
                      (one_sub_exp_nn (mul_nonneg (mul_nonneg hy0.le
                        (Real.rpow_nonneg ha0.le (1 / α))) htau.le))
                      (div_nonneg hx0.le hb.le))
                    (one_sub_exp_nn (mul_nonneg hx0.le hy0.le)))
                  (mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hy0.le _))
            _ = ((x * x ^ (-(α + 1))) / b) * ((1 - Real.exp (-(x * y))) * y ^ (-(α + 1))) := by
                ring
            _ = (x ^ (-α) / b) * ((1 - Real.exp (-(x * y))) * y ^ (-(α + 1))) := by
                rw [rpow_one_sub_add_neg hx0]
      _ = (x ^ (-α) / b) * ∫ y in Ioi b, singleFactor α x y := integral_const_mul _ _
      _ ≤ (x ^ (-α) / b) * ∫ y in Ioi (0 : ℝ), singleFactor α x y :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hsf_x
              ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy ↦
                singleFactor_nonneg hx0.le hy.le))
              (ae_of_all _ fun _ hy ↦ Ioi_subset_Ioi hb.le hy))
            (div_nonneg (Real.rpow_nonneg hx0.le _) hb.le)
      _ = ((Real.Gamma (1 - α) / α) / b) * (x ^ (-α) * x ^ α) := by
          rw [integral_singleFactor hα0 hα1 hx0]; ring
      _ = Real.Gamma (1 - α) / (b * α) := by
          rw [← Real.rpow_add hx0, show -α + α = 0 by ring, Real.rpow_zero, mul_one]
          field_simp [hb.ne', hα0.ne']
  have houter_le : (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p) ≤
      Real.Gamma (1 - α) / α := by
    rw [setIntegral_prod_volume hint_Q01]
    calc (∫ x in Ioc (0 : ℝ) b, ∫ y in Ioi b, limitIntegrand α a (x, y))
        ≤ ∫ _x in Ioc (0 : ℝ) b, (Real.Gamma (1 - α) / (b * α)) :=
          setIntegral_mono_on (integrableOn_prod_left hint_Q01) (integrableOn_const (by simp))
            measurableSet_Ioc hinner_bound
      _ = b * (Real.Gamma (1 - α) / (b * α)) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hb.le, smul_eq_mul]
      _ = Real.Gamma (1 - α) / α := by field_simp [hb.ne', hα0.ne']
  calc (α ^ 2 / a ^ 2) * ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p
      ≤ (α ^ 2 / a ^ 2) * (Real.Gamma (1 - α) / α) :=
        mul_le_mul_of_nonneg_left houter_le (div_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (α * Real.Gamma (1 - α)) * a ^ (-2 : ℝ) := by
        rw [rpow_neg_two_eq ha0.le]; field_simp [hα0.ne', ha0.ne']

private lemma integrableOn_pareto_weighted {α δ : ℝ} {c : ℝ × ℝ → ℝ}
    (hα0 : 0 < α) (hδ : 0 ≤ δ)
    (hc_meas : AEStronglyMeasurable c (volume.restrict ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)))))
    (hc_bd : ∀ p : ℝ × ℝ, 1 < p.1 → 1 < p.2 → ‖c p‖ ≤ 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ c p * paretoProdIntegrand α δ p)
      ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ))) := by
  refine (integrableOn_paretoProd_Ioi_one hα0 hδ).mono'
    (hc_meas.mul (by unfold paretoProdIntegrand; fun_prop)) ?_
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).mpr
    (ae_of_all _ fun p hp ↦ ?_)
  have hp_nn : 0 ≤ paretoProdIntegrand α δ p :=
    paretoProdIntegrand_nn hδ (zero_lt_one.trans hp.1).le (zero_lt_one.trans hp.2).le
  rw [norm_mul, Real.norm_eq_abs (paretoProdIntegrand α δ p), abs_of_nonneg hp_nn]
  exact mul_le_of_le_one_left hp_nn (hc_bd p hp.1 hp.2)

private lemma large_a_Q11_eq_and_error {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ha0 : 0 < a) :
    let b := a ^ (-(1 / α)) / tauConst α
    let δ := a ^ (-(2 / α)) / tauConst α ^ 2
    ∃ e1 : ℝ,
      (α ^ 2 / a ^ 2) * ∫ p in (Ioi b) ×ˢ (Ioi b), limitIntegrand α a p =
        tauConst α ^ (2 * α) *
          (∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ), paretoProdIntegrand α δ (u, v)) - e1 ∧
      0 ≤ e1 ∧
      e1 ≤ (2 * α * Real.Gamma (1 - α) * Real.exp (-1)) * a ^ (-2 : ℝ) := by
  intro b δ
  have htau := tauConst_pos hα1
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos ha0 _) htau
  have hδ : 0 < δ := div_pos (Real.rpow_pos_of_pos ha0 _) (sq_pos_of_pos htau)
  have hb_scale : b * a ^ (1 / α) * tauConst α = 1 := by
    dsimp [b]; rw [Real.rpow_neg ha0.le]
    field_simp [(Real.rpow_pos_of_pos ha0 _).ne', htau.ne']
  have hb_sq : b * b = δ := by
    dsimp [b, δ]
    rw [div_mul_div_comm, ← sq, ← sq, ← Real.rpow_natCast (a ^ (-(1 / α))),
      ← Real.rpow_mul ha0.le, Nat.cast_ofNat]
    congr 2; ring
  have hconst_eq : (α ^ 2 / a ^ 2) * (b * b) * (b * b) ^ (-(α + 1)) =
      tauConst α ^ (2 * α) * α ^ 2 := by
    have hbb : (b * b) * (b * b) ^ (-(α + 1)) = b ^ (-(2 * α)) := by
      rw [rpow_one_sub_add_neg (mul_pos hb hb), ← sq, ← Real.rpow_natCast b, Nat.cast_ofNat,
        ← Real.rpow_mul hb.le, show (2 : ℝ) * -α = -(2 * α) by ring]
    rw [mul_assoc, hbb]
    dsimp [b]
    rw [Real.div_rpow (Real.rpow_nonneg ha0.le _) htau.le,
      ← Real.rpow_mul ha0.le, show -(1 / α) * -(2 * α) = 2 by field_simp [hα0.ne'],
      Real.rpow_neg htau.le, ← Real.rpow_natCast a, Nat.cast_ofNat]
    field_simp [(Real.rpow_pos_of_pos ha0 (2 : ℝ)).ne']
  have hint_Q11 := integrableOn_limitIntegrand_sub hα0 hα1 ha0
    (Set.prod_mono (Ioi_subset_Ioi hb.le) (Ioi_subset_Ioi hb.le))
  have hrescale : (α ^ 2 / a ^ 2) * ∫ p in (Ioi b) ×ˢ (Ioi b), limitIntegrand α a p =
      tauConst α ^ (2 * α) * ∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ),
        (1 - Real.exp (-u)) * (1 - Real.exp (-v)) * paretoProdIntegrand α δ (u, v) := by
    calc (α ^ 2 / a ^ 2) * ∫ p in (Ioi b) ×ˢ (Ioi b), limitIntegrand α a p
        = (α ^ 2 / a ^ 2) * ∫ x in Ioi b, ∫ y in Ioi b, limitIntegrand α a (x, y) := by
          rw [setIntegral_prod_volume hint_Q11]
      _ = ((α ^ 2 / a ^ 2) * (b * b)) *
            ∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ), limitIntegrand α a (b * u, b * v) := by
          rw [setIntegral_Ioi_mul_left hb]
          simp_rw [setIntegral_Ioi_mul_left hb, integral_const_mul]; ring
      _ = ∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ),
            ((α ^ 2 / a ^ 2) * (b * b) * limitIntegrand α a (b * u, b * v)) := by
          simp_rw [← integral_const_mul]
      _ = ∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ),
            tauConst α ^ (2 * α) * ((1 - Real.exp (-u)) * (1 - Real.exp (-v)) *
              paretoProdIntegrand α δ (u, v)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
            setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
          have hu0 : 0 < u := zero_lt_one.trans hu
          have hv0 : 0 < v := zero_lt_one.trans hv
          rw [limitIntegrand_apply]
          dsimp [paretoProdIntegrand]
          have hxu : b * u * a ^ (1 / α) * tauConst α = u := by linear_combination u * hb_scale
          have hyv : b * v * a ^ (1 / α) * tauConst α = v := by linear_combination v * hb_scale
          have hpow : (b * u * (b * v)) ^ (-(α + 1)) =
              (b * b) ^ (-(α + 1)) * (u * v) ^ (-(α + 1)) := by
            rw [show b * u * (b * v) = (b * b) * (u * v) by ring,
              Real.mul_rpow (mul_nonneg hb.le hb.le) (mul_nonneg hu0.le hv0.le)]
          rw [hxu, hyv, hpow, show b * u * (b * v) = δ * u * v by rw [← hb_sq]; ring]
          calc (α ^ 2 / a ^ 2) * (b * b) *
                ((1 - Real.exp (-u)) * (1 - Real.exp (-v)) * (1 - Real.exp (-(δ * u * v))) *
                  ((b * b) ^ (-(α + 1)) * (u * v) ^ (-(α + 1))))
              = ((α ^ 2 / a ^ 2) * (b * b) * (b * b) ^ (-(α + 1))) *
                  ((1 - Real.exp (-u)) * (1 - Real.exp (-v)) *
                    ((1 - Real.exp (-(δ * u * v))) * (u * v) ^ (-(α + 1)))) := by ring
            _ = tauConst α ^ (2 * α) *
                  ((1 - Real.exp (-u)) * (1 - Real.exp (-v)) *
                    ((1 - Real.exp (-(δ * u * v))) * α ^ 2 * (u * v) ^ (-(α + 1)))) := by
                rw [hconst_eq]; ring
      _ = tauConst α ^ (2 * α) * ∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ),
            (1 - Real.exp (-u)) * (1 - Real.exp (-v)) * paretoProdIntegrand α δ (u, v) := by
          simp_rw [integral_const_mul]
  let errInt : ℝ × ℝ → ℝ := fun p ↦
    (1 - (1 - Real.exp (-p.1)) * (1 - Real.exp (-p.2))) * paretoProdIntegrand α δ p
  have hint_pareto := integrableOn_paretoProd_Ioi_one hα0 hδ.le
  have hint_prod12 : IntegrableOn
      (fun p : ℝ × ℝ ↦ (1 - Real.exp (-p.1)) * (1 - Real.exp (-p.2)) * paretoProdIntegrand α δ p)
      ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ))) :=
    integrableOn_pareto_weighted hα0 hδ.le (by fun_prop) fun p hp1 hp2 ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (one_sub_exp_nn (zero_lt_one.trans hp1).le)
        (one_sub_exp_nn (zero_lt_one.trans hp2).le))]
      exact mul_one_sub_exp_le1 p.2 (zero_lt_one.trans hp1).le
  have hint_err : IntegrableOn errInt ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ))) :=
    integrableOn_pareto_weighted hα0 hδ.le (by fun_prop) fun p hp1 hp2 ↦ by
      have h12 := mul_one_sub_exp_le1 p.2 (zero_lt_one.trans hp1).le
      have h12_nn := mul_nonneg (one_sub_exp_nn (zero_lt_one.trans hp1).le)
        (one_sub_exp_nn (zero_lt_one.trans hp2).le)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  refine ⟨tauConst α ^ (2 * α) * ∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)), errInt p, ?_, ?_, ?_⟩
  · rw [hrescale, ← setIntegral_prod_volume hint_prod12, ← setIntegral_prod_volume hint_pareto,
      ← mul_sub, ← integral_sub hint_pareto hint_err]
    congr 1
    exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ by
      dsimp [errInt]; ring
  · refine mul_nonneg (Real.rpow_nonneg htau.le _)
      (setIntegral_nonneg (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦
        mul_nonneg ?_ (paretoProdIntegrand_nn hδ.le (zero_lt_one.trans hp.1).le
          (zero_lt_one.trans hp.2).le))
    have h12 := mul_one_sub_exp_le1 p.2 (zero_lt_one.trans hp.1).le; linarith
  · have hint_dom1 : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-p.1) * paretoProdIntegrand α δ p)
        ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ))) :=
      integrableOn_pareto_weighted hα0 hδ.le (by fun_prop) fun p hp1 _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_lt_one.trans hp1).le)
    have hint_dom2 : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-p.2) * paretoProdIntegrand α δ p)
        ((Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ))) :=
      integrableOn_pareto_weighted hα0 hδ.le (by fun_prop) fun p _ hp2 ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_lt_one.trans hp2).le)
    have hdom1_bound : (∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)),
        Real.exp (-p.1) * paretoProdIntegrand α δ p) ≤
        α * Real.Gamma (1 - α) * δ ^ α * Real.exp (-1) := by
      rw [setIntegral_prod_volume hint_dom1]
      have hint_rhs : IntegrableOn
          (fun u : ℝ ↦ (α * Real.Gamma (1 - α) * δ ^ α) * Real.exp (-u)) (Ioi (1 : ℝ)) :=
        (integrableOn_exp_neg_Ioi 1).const_mul _
      calc (∫ u in Ioi (1 : ℝ), ∫ v in Ioi (1 : ℝ), Real.exp (-u) * paretoProdIntegrand α δ (u, v))
          ≤ ∫ u in Ioi (1 : ℝ), (α * Real.Gamma (1 - α) * δ ^ α) * Real.exp (-u) := by
            refine setIntegral_mono_on (integrableOn_prod_left hint_dom1) hint_rhs
              measurableSet_Ioi fun u hu ↦ ?_
            have hu0 : 0 < u := zero_lt_one.trans hu
            have hinner_eq : (∫ v in Ioi (1 : ℝ), Real.exp (-u) * paretoProdIntegrand α δ (u, v)) =
                Real.exp (-u) * α ^ 2 * u ^ (-(α + 1)) *
                  ∫ v in Ioi (1 : ℝ), singleFactor α (δ * u) v := by
              rw [← integral_const_mul]
              exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
                rw [paretoProdIntegrand_eq hu0.le (zero_lt_one.trans hv).le]; ring
            have hinner_le : (∫ v in Ioi (1 : ℝ), singleFactor α (δ * u) v) ≤
                (δ * u) ^ α * Real.Gamma (1 - α) / α := by
              rw [← integral_singleFactor hα0 hα1 (mul_pos hδ hu0)]
              exact setIntegral_mono_set (integrableOn_singleFactor hα0 hα1 (mul_pos hδ hu0))
                ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun v hv ↦
                  singleFactor_nonneg (mul_nonneg hδ.le hu0.le) hv.le))
                (ae_of_all _ fun _ hv ↦ Ioi_subset_Ioi zero_le_one hv)
            calc (∫ v in Ioi (1 : ℝ), Real.exp (-u) * paretoProdIntegrand α δ (u, v))
                = Real.exp (-u) * α ^ 2 * u ^ (-(α + 1)) *
                    ∫ v in Ioi (1 : ℝ), singleFactor α (δ * u) v := hinner_eq
              _ ≤ Real.exp (-u) * α ^ 2 * u ^ (-(α + 1)) *
                    ((δ * u) ^ α * Real.Gamma (1 - α) / α) :=
                  mul_le_mul_of_nonneg_left hinner_le (by positivity)
              _ = (α * Real.Gamma (1 - α) * δ ^ α) * Real.exp (-u) *
                    (u ^ α * u ^ (-(α + 1))) := by
                  rw [Real.mul_rpow hδ.le hu0.le]; field_simp [hα0.ne']
              _ = (α * Real.Gamma (1 - α) * δ ^ α) * Real.exp (-u) * u⁻¹ := by
                  rw [rpow_alpha_add_neg hu0]
              _ ≤ (α * Real.Gamma (1 - α) * δ ^ α) * Real.exp (-u) * 1 :=
                  mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hu.le) (by positivity)
              _ = (α * Real.Gamma (1 - α) * δ ^ α) * Real.exp (-u) := mul_one _
        _ = α * Real.Gamma (1 - α) * δ ^ α * Real.exp (-1) := by
            rw [integral_const_mul, integral_exp_neg_Ioi 1]
    have hdom2_eq_dom1 : (∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)),
        Real.exp (-p.2) * paretoProdIntegrand α δ p) =
        ∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)),
          Real.exp (-p.1) * paretoProdIntegrand α δ p := by
      rw [setIntegral_prod_volume hint_dom2, setIntegral_prod_volume hint_dom1,
        integral_integral_swap (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp [paretoProdIntegrand]; ring_nf
    have herr_le : (∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)), errInt p) ≤
        2 * (α * Real.Gamma (1 - α) * δ ^ α * Real.exp (-1)) := by
      calc (∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)), errInt p)
          ≤ ∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)),
              (Real.exp (-p.1) * paretoProdIntegrand α δ p +
                Real.exp (-p.2) * paretoProdIntegrand α δ p) := by
            refine setIntegral_mono_on hint_err (hint_dom1.add hint_dom2)
              (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦ ?_
            have hp_nn : 0 ≤ paretoProdIntegrand α δ p := paretoProdIntegrand_nn hδ.le
              (zero_lt_one.trans hp.1).le (zero_lt_one.trans hp.2).le
            have hcoef : 1 - (1 - Real.exp (-p.1)) * (1 - Real.exp (-p.2)) ≤
                Real.exp (-p.1) + Real.exp (-p.2) := by
              nlinarith [Real.exp_pos (-p.1), Real.exp_pos (-p.2)]
            dsimp [errInt]; nlinarith
        _ = (∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)),
              Real.exp (-p.1) * paretoProdIntegrand α δ p) +
            (∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)),
              Real.exp (-p.2) * paretoProdIntegrand α δ p) :=
            integral_add hint_dom1 hint_dom2
        _ ≤ 2 * (α * Real.Gamma (1 - α) * δ ^ α * Real.exp (-1)) := by linarith
    calc tauConst α ^ (2 * α) * ∫ p in (Ioi (1 : ℝ)) ×ˢ (Ioi (1 : ℝ)), errInt p
        ≤ tauConst α ^ (2 * α) * (2 * (α * Real.Gamma (1 - α) * δ ^ α * Real.exp (-1))) :=
          mul_le_mul_of_nonneg_left herr_le (Real.rpow_nonneg htau.le _)
      _ = (2 * α * Real.Gamma (1 - α) * Real.exp (-1)) * (tauConst α ^ (2 * α) * δ ^ α) := by ring
      _ = (2 * α * Real.Gamma (1 - α) * Real.exp (-1)) * a ^ (-2 : ℝ) := by
          rw [tau_mul_delta_rpow hα0 hα1 ha0]

/-- Large-degree expansion `barC(a) = 2 Γ(1 - α) (log a / a^2) + O(a^{-2})` as `a → ∞`
(`lem-annealed-large-a`). -/
theorem annealedClusteringLimit_large_a_isBigO {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun a ↦ annealedClusteringLimit α a - 2 * Real.Gamma (1 - α) * (Real.log a / a ^ 2))
      =O[atTop] (fun a ↦ a ^ (-2 : ℝ)) := by
  have htau := tauConst_pos hα1
  let δ : ℝ → ℝ := fun a ↦ a ^ (-(2 / α)) / tauConst α ^ 2
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [δ, div_eq_mul_inv] using
        (tendsto_rpow_neg_atTop (by positivity : 0 < 2 / α)).mul_const (tauConst α ^ 2)⁻¹
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
      exact div_pos (Real.rpow_pos_of_pos ha _) (sq_pos_of_pos htau)
  have hcomp : (fun a ↦
      (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α (δ a) (x, y)) -
        α * Real.Gamma (1 - α) * δ a ^ α * Real.log (1 / δ a))
      =O[atTop] (fun a ↦ δ a ^ α) :=
    (pareto_prod_laplace_asymptotic hα0 hα1).comp_tendsto hδ_tendsto
  have hδ_rhs : (fun a ↦ δ a ^ α) =O[atTop] (fun a ↦ a ^ (-2 : ℝ)) := by
    refine (Asymptotics.isBigO_const_mul_self (tauConst α ^ (-(2 * α)))
      (fun a : ℝ ↦ a ^ (-2 : ℝ)) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    dsimp [δ]
    rw [Real.div_rpow (Real.rpow_nonneg ha.le _) (sq_nonneg _),
      ← Real.rpow_mul ha.le, show -(2 / α) * α = -2 by field_simp [hα0.ne'],
      ← Real.rpow_natCast (tauConst α), ← Real.rpow_mul htau.le, Nat.cast_ofNat,
      Real.rpow_neg htau.le, div_eq_inv_mul]
  have hcomp_scaled := (hcomp.const_mul_left (tauConst α ^ (2 * α))).trans hδ_rhs
  have hrem_pieces : (fun a ↦ annealedClusteringLimit α a -
      tauConst α ^ (2 * α) *
        ∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α (δ a) (x, y))
      =O[atTop] (fun a ↦ a ^ (-2 : ℝ)) := by
    let C0 := α ^ 2 / ((1 - α) ^ 2 * tauConst α ^ (2 * (1 - α))) +
      2 * (α * Real.Gamma (1 - α)) + 2 * α * Real.Gamma (1 - α) * Real.exp (-1)
    refine Asymptotics.IsBigO.of_bound C0 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha1
    have ha0 : 0 < a := zero_lt_one.trans_le ha1
    let b : ℝ := a ^ (-(1 / α)) / tauConst α
    have hb : 0 < b := div_pos (Real.rpow_pos_of_pos ha0 _) htau
    rcases large_a_Q00_bound hα0 hα1 ha1 with ⟨h00_nn, h00_le⟩
    rcases large_a_Q01_bound hα0 hα1 ha0 with ⟨h01_nn, h01_le⟩
    rcases large_a_Q11_eq_and_error hα0 hα1 ha0 with ⟨e1, h11_eq, he1_nn, he1_le⟩
    have hint_lim := integrableOn_limitIntegrand_sub hα0 hα1 ha0 Set.Subset.rfl
    have h10_eq_01 : (∫ p in (Ioi b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p) =
        ∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p := by
      have hint_Q10 := integrableOn_limitIntegrand_sub hα0 hα1 ha0
        (Set.prod_mono (Ioi_subset_Ioi hb.le) (Ioc_subset_Ioi_self : Ioc (0 : ℝ) b ⊆ Ioi 0))
      have hint_Q01 := integrableOn_limitIntegrand_sub hα0 hα1 ha0
        (Set.prod_mono (Ioc_subset_Ioi_self : Ioc (0 : ℝ) b ⊆ Ioi 0) (Ioi_subset_Ioi hb.le))
      rw [setIntegral_prod_volume hint_Q10, setIntegral_prod_volume hint_Q01,
        integral_integral_swap (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp only [limitIntegrand_apply]; ring_nf
    have hpart : annealedClusteringLimit α a =
        (α ^ 2 / a ^ 2) * (∫ p in (Ioi b) ×ˢ (Ioi b), limitIntegrand α a p) +
        (α ^ 2 / a ^ 2) * (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p) +
        2 * ((α ^ 2 / a ^ 2) * (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p)) := by
      rw [annealedClusteringLimit_def]
      change (α ^ 2 / a ^ 2) * ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        limitIntegrand α a (x, y) = _
      rw [← setIntegral_prod_volume hint_lim, setIntegral_partition_four hb hint_lim, h10_eq_01]
      ring
    have hdiff_eq : annealedClusteringLimit α a -
        tauConst α ^ (2 * α) *
          (∫ x in Ioi (1 : ℝ), ∫ y in Ioi (1 : ℝ), paretoProdIntegrand α (δ a) (x, y)) =
        (α ^ 2 / a ^ 2) * (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioc (0 : ℝ) b), limitIntegrand α a p) +
        2 * ((α ^ 2 / a ^ 2) * (∫ p in (Ioc (0 : ℝ) b) ×ˢ (Ioi b), limitIntegrand α a p)) - e1 := by
      rw [hpart, h11_eq]; ring
    rw [hdiff_eq, Real.norm_eq_abs, abs_le, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg ha0.le _)]
    have ha2_nn : 0 ≤ a ^ (-2 : ℝ) := Real.rpow_nonneg ha0.le _
    have hc1 : 0 ≤ α ^ 2 / ((1 - α) ^ 2 * tauConst α ^ (2 * (1 - α))) := by positivity
    have hc2 : 0 ≤ 2 * (α * Real.Gamma (1 - α)) := by positivity
    have hc3 : 0 ≤ 2 * α * Real.Gamma (1 - α) * Real.exp (-1) := by positivity
    constructor <;> nlinarith
  have hlog_rem : (fun a ↦ tauConst α ^ (2 * α) *
      (α * Real.Gamma (1 - α) * δ a ^ α * Real.log (1 / δ a)) -
      2 * Real.Gamma (1 - α) * (Real.log a / a ^ 2))
      =O[atTop] (fun a ↦ a ^ (-2 : ℝ)) := by
    refine (Asymptotics.isBigO_const_mul_self
      (2 * α * Real.Gamma (1 - α) * Real.log (tauConst α))
      (fun a : ℝ ↦ a ^ (-2 : ℝ)) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha0
    have hlog_eq : Real.log (1 / δ a) = 2 * Real.log (tauConst α) + (2 / α) * Real.log a := by
      have hinv : 1 / δ a = tauConst α ^ (2 : ℕ) * a ^ (2 / α) := by
        dsimp [δ]; rw [one_div, inv_div, Real.rpow_neg ha0.le, div_inv_eq_mul]
      rw [hinv, Real.log_mul (sq_pos_of_pos htau).ne' (Real.rpow_pos_of_pos ha0 _).ne',
        Real.log_pow, Real.log_rpow ha0]
      push_cast; ring
    symm
    calc tauConst α ^ (2 * α) * (α * Real.Gamma (1 - α) * δ a ^ α * Real.log (1 / δ a)) -
          2 * Real.Gamma (1 - α) * (Real.log a / a ^ 2)
        = (tauConst α ^ (2 * α) * δ a ^ α) * (α * Real.Gamma (1 - α) * Real.log (1 / δ a)) -
            2 * Real.Gamma (1 - α) * (Real.log a * (a ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = a ^ (-2 : ℝ) * (α * Real.Gamma (1 - α) * (2 * Real.log (tauConst α) +
            (2 / α) * Real.log a)) - 2 * Real.Gamma (1 - α) * (Real.log a * a ^ (-2 : ℝ)) := by
          rw [tau_mul_delta_rpow hα0 hα1 ha0, hlog_eq, rpow_neg_two_eq ha0.le]
      _ = (2 * α * Real.Gamma (1 - α) * Real.log (tauConst α)) * a ^ (-2 : ℝ) := by
          field_simp [hα0.ne']; ring
  refine ((hrem_pieces.add hcomp_scaled).add hlog_rem).congr' ?_ EventuallyEq.rfl
  filter_upwards with a
  ring

end Papers.arxiv_2603_13159
