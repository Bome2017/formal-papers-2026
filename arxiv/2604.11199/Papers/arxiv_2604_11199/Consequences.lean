module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Greaves, "Extended One-Liners for the
   Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One", arXiv:2604.11199
   (v1), https://arxiv.org/abs/2604.11199v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11199.BetaLaw
public import TauCeti.Probability.Distributions.Beta.Reflection
public import TauCeti.Probability.Distributions.Dirichlet.Factorization
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Section 3 Consequences: Extended One-Liners for Gamma, Beta, and Dirichlet Distributions

This module formalizes Section 3 (`consequences.tex`, lines 1–24) of Dylan Greaves, *Extended
One-Liners for the Beta, Gamma, and Dirichlet Distributions with Shape Parameters Below One*
(`arXiv:2604.11199v1`), together with concrete intended-domain instantiations:

1. **Gamma distribution with $0 < a < 1$ (`consequences.tex`, lines 3–10)**:
   - Exponential transform $E = -\log U \sim \mathrm{Exp}(1)$ for $U \sim \mathrm{Unif}(0, 1)$
     (`map_neg_log_uniformMeasure`).
   - Devroye Section IX.3.5 product factorization: for independent
     $B \sim \mathrm{Beta}(a, 1 - a)$ and $E \sim \mathrm{Exp}(1)$, $E B \sim \mathrm{Gamma}(a, 1)$
     (`map_mul_betaMeasure_expMeasure`).
   - Four-uniform extended one-liner `gammaOneLiner a` and its measure pushforward and random
     variable `HasLaw` theorems (`map_gammaOneLiner_pi_uniformMeasure`,
     `iIndepFun.hasLaw_gammaOneLiner`).
2. **Beta distribution with $\min(a, b) < 1$ (`consequences.tex`, lines 12–19)**:
   - Power transform $V = 1 - U^{1/b} \sim \mathrm{Beta}(1, b)$ for $U \sim \mathrm{Unif}(0, 1)$ and
     $b > 0$ (`map_one_sub_rpow_inv_uniformMeasure`).
   - Rational combination law: for $0 < a < 1$, $b > 0$, and independent
     $B \sim \mathrm{Beta}(a, 1 - a)$ and $V \sim \mathrm{Beta}(1, b)$,
     $\frac{B V}{1 - (1 - B) V} \sim \mathrm{Beta}(a, b)$ (`map_betaCombine_prod`).
   - Reflection symmetry $\mathrm{Beta}(a, b) \eqdist 1 - \mathrm{Beta}(b, a)$ and the unified
     four-uniform extended one-liner `betaMinLtOneGen a b` for all $a, b > 0$ with
     $\min(a, b) < 1$ (`map_betaSubOneGen_pi_uniformMeasure`,
     `map_betaMinLtOneGen_pi_uniformMeasure`, `iIndepFun.hasLaw_betaMinLtOneGen`).
3. **Dirichlet distribution with $0 < \alpha_i < 1$ (`consequences.tex`, lines 21–24)**:
   - Extended one-liner `dirichletOneLiner α` normalizing independent `gammaOneLiner (α i)` draws
     and its measure pushforward and random-variable `HasLaw` theorems
     (`map_dirichletOneLiner_pi_uniformMeasure`, `iIndepFun.hasLaw_dirichletOneLiner`).
4. **Concrete intended-domain witnesses**:
   - Non-degenerate concrete instantiations verifying joint hypothesis consistency for Theorem 1,
     Algorithm 2, Gamma ($a = 1/3$), Beta ($(a, b) = (1/3, 5/2)$ and $(5/2, 1/3)$), and Dirichlet
     ($d = 3$, $\alpha = (1/4, 1/2, 3/4)$).

## Source correspondence

- `consequences.tex`:
  - Lines 3–10 (Gamma): `map_neg_log_uniformMeasure`, `map_mul_betaMeasure_expMeasure`,
    `gammaOneLiner`, `map_gammaOneLiner_pi_uniformMeasure`, `iIndepFun.hasLaw_gammaOneLiner`.
  - Lines 12–19 (Beta): `map_one_sub_rpow_inv_uniformMeasure`, `betaCombine`,
    `map_betaCombine_prod`, `betaSubOneGen`, `map_betaSubOneGen_pi_uniformMeasure`,
    `betaMinLtOneGen`, `map_betaMinLtOneGen_pi_uniformMeasure`,
    `iIndepFun.hasLaw_betaMinLtOneGen`.
  - Lines 21–24 (Dirichlet): `dirichletOneLiner`, `map_dirichletOneLiner_pi_uniformMeasure`,
    `iIndepFun.hasLaw_dirichletOneLiner`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_11199

/-! ### 1. Extended One-Liner for $\mathrm{Gamma}(a)$ with $0 < a < 1$ (`consequences.tex`,
lines 3–10) -/

/-- For $U \sim \mathrm{Unif}(0, 1)$, $E = -\log U$ has distribution $\mathrm{Exp}(1)$
(`introduction.tex` line 31 and `consequences.tex` line 6). -/
theorem map_neg_log_uniformMeasure :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ -Real.log u) = expMeasure 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log u) := by fun_prop
  have _ : IsProbabilityMeasure ((uniformMeasure 0 1).map (fun u : ℝ ↦ -Real.log u)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic,
    cdf_expMeasure_eq one_pos x, one_mul, measureReal_def,
    uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
    ← Measure.restrict_apply' measurableSet_Ioc,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_apply' measurableSet_Ioo]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpre : (fun u : ℝ ↦ -Real.log u) ⁻¹' Iic x ∩ Ioo 0 1 = Ico (Real.exp (-x)) 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ico]
      constructor
      · rintro ⟨hle, hu0, hu1⟩
        have hlog : -x ≤ Real.log u := by linarith
        exact ⟨(Real.le_log_iff_exp_le hu0).mp hlog, hu1⟩
      · rintro ⟨hge, hu1⟩
        have hu0 : 0 < u := lt_of_lt_of_le hexp_pos hge
        have hlog : -x ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr hge
        exact ⟨by linarith, hu0, hu1⟩
    rw [hpre, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_le1)]
  · rw [ite_eq_right hx]
    have hxlt : x < 0 := not_le.mp hx
    have hpre : (fun u : ℝ ↦ -Real.log u) ⁻¹' Iic x ∩ Ioo 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false,
        not_and]
      intro hle hu0 hu1
      have hlog : Real.log u < 0 := Real.log_neg hu0 hu1
      linarith
    rw [hpre, measure_empty, ENNReal.toReal_zero]

/-- **Devroye Section IX.3.5 Gamma–Beta product factorization (`consequences.tex`, lines 4–9)**:
For $0 < a < 1$, if $B \sim \mathrm{Beta}(a, 1 - a)$ and $E \sim \mathrm{Exp}(1)$ are independent,
then $E B \sim \mathrm{Gamma}(a, 1)$. -/
theorem map_mul_betaMeasure_expMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ((betaMeasure a (1 - a)).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.2 * p.1) =
      gammaMeasure a 1 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha0 one_pos
  have _ : IsProbabilityMeasure (gammaMeasure (1 - a) 1) :=
    isProbabilityMeasure_gammaMeasure h1a one_pos
  have hgb := map_div_add_prod_gammaMeasure ha0 h1a one_pos
  rw [add_sub_cancel] at hgb
  change ((betaMeasure a (1 - a)).prod (gammaMeasure 1 1)).map (fun p : ℝ × ℝ ↦ p.2 * p.1) =
    gammaMeasure a 1
  rw [← hgb, Measure.map_map (by fun_prop) (by fun_prop)]
  have hae : ((fun p : ℝ × ℝ ↦ p.2 * p.1) ∘ fun z : ℝ × ℝ ↦ (z.1 / (z.1 + z.2), z.1 + z.2))
      =ᵐ[(gammaMeasure a 1).prod (gammaMeasure (1 - a) 1)] Prod.fst := by
    have hpos : ∀ᵐ z ∂(gammaMeasure a 1).prod (gammaMeasure (1 - a) 1),
        z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      filter_upwards [ae_pos_gammaMeasure a 1] with x hx
      filter_upwards [ae_pos_gammaMeasure (1 - a) 1] with y hy
      exact ⟨hx, hy⟩
    filter_upwards [hpos] with z hz
    dsimp only [Function.comp_apply]
    have hsum : z.1 + z.2 ≠ 0 := (add_pos hz.1 hz.2).ne'
    exact mul_div_cancel₀ z.1 hsum
  rw [Measure.map_congr hae, Measure.map_fst_prod, measure_univ, one_smul]

/-- The four-uniform extended one-liner for $\mathrm{Gamma}(a)$ ($0 < a < 1$), defined by
$E B = (-\log U_4) \cdot \mathrm{betaCoreGen}\;a\;U_1\;U_2\;U_3$ (`consequences.tex`, lines 4–10).
-/
def gammaOneLiner (a : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (-Real.log (u 3)) * betaCoreGen a (u 0) (u 1) (u 2)

/-- Measurability of `gammaOneLiner a`. -/
@[fun_prop]
theorem measurable_gammaOneLiner (a : ℝ) :
    Measurable (gammaOneLiner a) := by
  unfold gammaOneLiner
  have h1 : Measurable (fun u : Fin 4 → ℝ ↦ -Real.log (u 3)) := by fun_prop
  have h123 : Measurable (fun u : Fin 4 → ℝ ↦ ((u 0, u 1), u 2)) := by fun_prop
  have h2 : Measurable (fun u : Fin 4 → ℝ ↦ betaCoreGen a (u 0) (u 1) (u 2)) :=
    (measurable_betaCoreGen a).comp h123
  exact h1.mul h2

/-- Decomposition of `(Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1)` into the first three
coordinates and the fourth coordinate. -/
theorem map_pi_fin_four_split_uniformMeasure :
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map
        (fun u : Fin 4 → ℝ ↦ (((u 0, u 1), u 2), u 3)) =
      (((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1)).prod
        (uniformMeasure 0 1) := by
  have hind : iIndepFun (fun (i : Fin 4) (f : Fin 4 → ℝ) ↦ f i)
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw_i : ∀ i : Fin 4,
      HasLaw (fun f : Fin 4 → ℝ ↦ f i) (uniformMeasure 0 1)
        (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ uniformMeasure 0 1) i).map_eq⟩
  have h01 : HasLaw (fun f : Fin 4 → ℝ ↦ (f 0, f 1))
      ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) :=
    (hind.indepFun (by decide : (0 : Fin 4) ≠ 1)).hasLaw_prod (hlaw_i 0) (hlaw_i 1)
  have hind01_2 : IndepFun (fun f : Fin 4 → ℝ ↦ (f 0, f 1)) (fun f : Fin 4 → ℝ ↦ f 2)
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) := by
    have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) ({2} : Finset (Fin 4)) := by decide
    have hind_fin := hind.indepFun_finset ({0, 1} : Finset (Fin 4)) ({2} : Finset (Fin 4)) hdisj
      (fun i ↦ measurable_pi_apply i)
    let g1 : (({0, 1} : Finset (Fin 4)) → ℝ) → ℝ × ℝ :=
      fun h ↦ (h ⟨0, by decide⟩, h ⟨1, by decide⟩)
    let g2 : (({2} : Finset (Fin 4)) → ℝ) → ℝ :=
      fun h ↦ h ⟨2, by decide⟩
    exact hind_fin.comp (by fun_prop : Measurable g1) (by fun_prop : Measurable g2)
  have h012 : HasLaw (fun f : Fin 4 → ℝ ↦ ((f 0, f 1), f 2))
      (((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1))
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) :=
    hind01_2.hasLaw_prod h01 (hlaw_i 2)
  have hind012_3 : IndepFun (fun f : Fin 4 → ℝ ↦ ((f 0, f 1), f 2)) (fun f : Fin 4 → ℝ ↦ f 3)
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) := by
    have hdisj : Disjoint ({0, 1, 2} : Finset (Fin 4)) ({3} : Finset (Fin 4)) := by decide
    have hind_fin := hind.indepFun_finset ({0, 1, 2} : Finset (Fin 4)) ({3} : Finset (Fin 4)) hdisj
      (fun i ↦ measurable_pi_apply i)
    let g1 : (({0, 1, 2} : Finset (Fin 4)) → ℝ) → (ℝ × ℝ) × ℝ :=
      fun h ↦ ((h ⟨0, by decide⟩, h ⟨1, by decide⟩), h ⟨2, by decide⟩)
    let g2 : (({3} : Finset (Fin 4)) → ℝ) → ℝ :=
      fun h ↦ h ⟨3, by decide⟩
    exact hind_fin.comp (by fun_prop : Measurable g1) (by fun_prop : Measurable g2)
  exact (hind012_3.hasLaw_prod h012 (hlaw_i 3)).map_eq

/-- **Extended one-liner law for $\mathrm{Gamma}(a)$ (`consequences.tex`, lines 4–10)**:
For $0 < a < 1$, pushing `Measure.pi (fun _ : Fin 4 ↦ uniformMeasure 0 1)` forward by
`gammaOneLiner a` yields `gammaMeasure a 1`. -/
theorem map_gammaOneLiner_pi_uniformMeasure {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (gammaOneLiner a) =
      gammaMeasure a 1 := by
  let split4 : (Fin 4 → ℝ) → ((ℝ × ℝ) × ℝ) × ℝ := fun u ↦ (((u 0, u 1), u 2), u 3)
  have hsplit_meas : Measurable split4 := by fun_prop
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 * p.1) := by fun_prop
  have hcomp : gammaOneLiner a =
      ((fun p : ℝ × ℝ ↦ p.2 * p.1) ∘
        Prod.map (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2)
          (fun u4 : ℝ ↦ -Real.log u4)) ∘ split4 := rfl
  rw [hcomp, ← Measure.map_map
    (hmul_meas.comp ((measurable_betaCoreGen a).prodMap (by fun_prop))) hsplit_meas,
    map_pi_fin_four_split_uniformMeasure,
    ← Measure.map_map hmul_meas ((measurable_betaCoreGen a).prodMap (by fun_prop)),
    ← Measure.map_prod_map _ _ (measurable_betaCoreGen a) (by fun_prop),
    map_betaCoreGen_prod_uniformMeasure ha0 ha1, map_neg_log_uniformMeasure,
    map_mul_betaMeasure_expMeasure ha0 ha1]

/-- **Random-variable `HasLaw` theorem for the $\mathrm{Gamma}(a)$ extended one-liner
(`consequences.tex`, lines 4–10)**:
For $0 < a < 1$ and independent $U_0, U_1, U_2, U_3 \sim \mathrm{Unif}(0, 1)$,
`gammaOneLiner a (fun i ↦ U i ω)` has distribution $\mathrm{Gamma}(a, 1)$. -/
theorem iIndepFun.hasLaw_gammaOneLiner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin 4 → Ω → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hU : ∀ i : Fin 4, HasLaw (U i) (uniformMeasure 0 1) P)
    (hindep : iIndepFun U P) :
    HasLaw (fun ω ↦ gammaOneLiner a (fun i ↦ U i ω)) (gammaMeasure a 1) P := by
  have _ : IsProbabilityMeasure P := (hU 0).isProbabilityMeasure
  have hpi := hindep.hasLaw_pi hU
  refine ⟨(measurable_gammaOneLiner a).comp_aemeasurable hpi.aemeasurable, ?_⟩
  rw [show (fun ω ↦ gammaOneLiner a (fun i ↦ U i ω)) =
      gammaOneLiner a ∘ (fun ω i ↦ U i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_gammaOneLiner a).aemeasurable
      hpi.aemeasurable,
    hpi.map_eq, map_gammaOneLiner_pi_uniformMeasure ha0 ha1]

/-! ### 2. Extended One-Liner for $\mathrm{Beta}(a, b)$ with $\min(a, b) < 1$
(`consequences.tex`, lines 12–19) -/

/-- For $b > 0$ and $U \sim \mathrm{Unif}(0, 1)$, $V = 1 - U^{1/b}$ has distribution
$\mathrm{Beta}(1, b)$ (`consequences.tex`, line 15). -/
theorem map_one_sub_rpow_inv_uniformMeasure {b : ℝ} (hb : 0 < b) :
    (uniformMeasure 0 1).map (fun u : ℝ ↦ 1 - u ^ (1 / b)) = betaMeasure 1 b := by
  have hcomp : (fun u : ℝ ↦ 1 - u ^ (1 / b)) = (fun x : ℝ ↦ 1 - x) ∘ (fun u : ℝ ↦ u ^ (1 / b)) :=
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_rpow_inv_uniformMeasure hb, betaMeasure_map_one_sub]

/-- The rational combination $(B, V) \mapsto \frac{B V}{1 - (1 - B) V}$ (`consequences.tex`,
line 17). -/
def betaCombine (p : ℝ × ℝ) : ℝ :=
  p.1 * p.2 / (1 - (1 - p.1) * p.2)

/-- Measurability of `betaCombine`. -/
@[fun_prop]
theorem measurable_betaCombine : Measurable betaCombine := by
  unfold betaCombine; fun_prop

/-- **Rational Beta combination law (`consequences.tex`, lines 13–18)**:
For $0 < a < 1$ and $b > 0$, if $B \sim \mathrm{Beta}(a, 1 - a)$ and $V \sim \mathrm{Beta}(1, b)$
are independent, then $\frac{B V}{1 - (1 - B) V} \sim \mathrm{Beta}(a, b)$. -/
theorem map_betaCombine_prod {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    ((betaMeasure a (1 - a)).prod (betaMeasure 1 b)).map betaCombine =
      betaMeasure a b := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have _ : IsProbabilityMeasure (betaMeasure a (1 - a)) := isProbabilityMeasureBeta ha0 h1a
  have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have _ : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  have _ : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha0 one_pos
  have hv : ((gammaMeasure 1 1).prod (gammaMeasure b 1)).map
      (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) = betaMeasure 1 b :=
    map_div_add_gammaMeasure one_pos hb one_pos
  have hbe : ((betaMeasure a (1 - a)).prod (gammaMeasure 1 1)).map
      (fun p : ℝ × ℝ ↦ p.2 * p.1) = gammaMeasure a 1 :=
    map_mul_betaMeasure_expMeasure ha0 ha1
  have hab : ((gammaMeasure a 1).prod (gammaMeasure b 1)).map
      (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) = betaMeasure a b :=
    map_div_add_gammaMeasure ha0 hb one_pos
  have hmul_meas : Measurable (fun p : ℝ × ℝ ↦ p.2 * p.1) := by fun_prop
  have hdiv_meas : Measurable (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) := by fun_prop
  have lhs_eq : ((betaMeasure a (1 - a)).prod (betaMeasure 1 b)).map betaCombine =
      ((betaMeasure a (1 - a)).prod ((gammaMeasure 1 1).prod (gammaMeasure b 1))).map
        (betaCombine ∘ Prod.map id (fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2))) := by
    rw [← hv]
    nth_rw 1 [← Measure.map_id (μ := betaMeasure a (1 - a))]
    rw [Measure.map_prod_map _ _ measurable_id hdiv_meas,
      Measure.map_map measurable_betaCombine (measurable_id.prodMap hdiv_meas)]
  have rhs_eq : betaMeasure a b =
      ((betaMeasure a (1 - a)).prod ((gammaMeasure 1 1).prod (gammaMeasure b 1))).map
        (((fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) ∘
          Prod.map (fun p : ℝ × ℝ ↦ p.2 * p.1) id) ∘ MeasurableEquiv.prodAssoc.symm) := by
    rw [← Measure.prodAssoc_prod,
      Measure.map_map
        ((hdiv_meas.comp (hmul_meas.prodMap measurable_id)).comp
          MeasurableEquiv.prodAssoc.symm.measurable)
        MeasurableEquiv.prodAssoc.measurable]
    change betaMeasure a b =
      (((betaMeasure a (1 - a)).prod (gammaMeasure 1 1)).prod (gammaMeasure b 1)).map
        ((fun z : ℝ × ℝ ↦ z.1 / (z.1 + z.2)) ∘ Prod.map (fun p : ℝ × ℝ ↦ p.2 * p.1) id)
    rw [← Measure.map_map hdiv_meas (hmul_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hmul_meas measurable_id,
      Measure.map_id, hbe, hab]
  rw [lhs_eq, rhs_eq]
  refine Measure.map_congr ?_
  have hpos : ∀ᵐ w ∂(betaMeasure a (1 - a)).prod ((gammaMeasure 1 1).prod (gammaMeasure b 1)),
      w.2.1 > 0 ∧ w.2.2 > 0 := by
    have h2 : ∀ᵐ z ∂(gammaMeasure 1 1).prod (gammaMeasure b 1), z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
      filter_upwards [ae_pos_gammaMeasure 1 1] with e he
      filter_upwards [ae_pos_gammaMeasure b 1] with y hy
      exact ⟨he, hy⟩
    have h12 : ∀ᵐ w ∂(betaMeasure a (1 - a)).prod ((gammaMeasure 1 1).prod (gammaMeasure b 1)),
        w ∈ (univ : Set ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (MeasurableSet.univ.prod (measurableSet_Ioi.prod measurableSet_Ioi))]
      refine ae_of_all _ fun p ↦ ?_
      filter_upwards [h2] with z hz
      exact ⟨mem_univ p, hz⟩
    filter_upwards [h12] with w hw
    exact hw.2
  filter_upwards [hpos] with w ⟨he, hy⟩
  rcases w with ⟨p, e, y⟩
  change p * (e / (e + y)) / (1 - (1 - p) * (e / (e + y))) = e * p / (e * p + y)
  have hsum : e + y ≠ 0 := (add_pos he hy).ne'
  field_simp [hsum]
  ring

/-- The four-uniform extended one-liner for $\mathrm{Beta}(a, b)$ when $0 < a < 1$ and $b > 0$
(`consequences.tex`, lines 13–18). -/
def betaSubOneGen (a b : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  let B := betaCoreGen a (u 0) (u 1) (u 2)
  let V := 1 - (u 3) ^ (1 / b)
  B * V / (1 - (1 - B) * V)

/-- Measurability of `betaSubOneGen a b`. -/
@[fun_prop]
theorem measurable_betaSubOneGen (a b : ℝ) :
    Measurable (betaSubOneGen a b) := by
  unfold betaSubOneGen
  have h123 : Measurable (fun u : Fin 4 → ℝ ↦ ((u 0, u 1), u 2)) := by fun_prop
  have hB : Measurable (fun u : Fin 4 → ℝ ↦ betaCoreGen a (u 0) (u 1) (u 2)) :=
    (measurable_betaCoreGen a).comp h123
  have hV : Measurable (fun u : Fin 4 → ℝ ↦ 1 - (u 3) ^ (1 / b)) := by fun_prop
  exact measurable_betaCombine.comp (hB.prodMk hV)

/-- For $0 < a < 1$ and $b > 0$, pushing `Measure.pi (fun _ : Fin 4 ↦ uniformMeasure 0 1)` forward
by `betaSubOneGen a b` yields `betaMeasure a b` (`consequences.tex`, lines 13–18). -/
theorem map_betaSubOneGen_pi_uniformMeasure {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (betaSubOneGen a b) =
      betaMeasure a b := by
  let split4 : (Fin 4 → ℝ) → ((ℝ × ℝ) × ℝ) × ℝ := fun u ↦ (((u 0, u 1), u 2), u 3)
  have hsplit_meas : Measurable split4 := by fun_prop
  have hcomp : betaSubOneGen a b =
      (betaCombine ∘
        Prod.map (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen a u.1.1 u.1.2 u.2)
          (fun u4 : ℝ ↦ 1 - u4 ^ (1 / b))) ∘ split4 := rfl
  rw [hcomp, ← Measure.map_map
    (measurable_betaCombine.comp
      ((measurable_betaCoreGen a).prodMap (by fun_prop))) hsplit_meas,
    map_pi_fin_four_split_uniformMeasure,
    ← Measure.map_map measurable_betaCombine
      ((measurable_betaCoreGen a).prodMap (by fun_prop)),
    ← Measure.map_prod_map _ _ (measurable_betaCoreGen a) (by fun_prop),
    map_betaCoreGen_prod_uniformMeasure ha0 ha1, map_one_sub_rpow_inv_uniformMeasure hb,
    map_betaCombine_prod ha0 ha1 hb]

/-- The unified four-uniform extended one-liner for $\mathrm{Beta}(a, b)$ when $a, b > 0$ and
$\min(a, b) < 1$ (`consequences.tex`, lines 13–19): uses `betaSubOneGen a b` when $a < 1$, and uses
reflection $1 - \mathrm{betaSubOneGen}\;b\;a$ when $a \ge 1$ (so $b < 1$). -/
def betaMinLtOneGen (a b : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  if a < 1 then betaSubOneGen a b u else 1 - betaSubOneGen b a u

/-- Measurability of `betaMinLtOneGen a b`. -/
@[fun_prop]
theorem measurable_betaMinLtOneGen (a b : ℝ) :
    Measurable (betaMinLtOneGen a b) := by
  unfold betaMinLtOneGen
  by_cases h : a < 1
  · simp only [h, ↓reduceIte]; exact measurable_betaSubOneGen a b
  · simp only [h, ↓reduceIte]; exact measurable_const.sub (measurable_betaSubOneGen b a)

/-- **Extended one-liner law for $\mathrm{Beta}(a, b)$ with $\min(a, b) < 1$
(`consequences.tex`, lines 13–19)**:
For $a > 0$, $b > 0$, and $\min(a, b) < 1$, pushing
`Measure.pi (fun _ : Fin 4 ↦ uniformMeasure 0 1)` forward by `betaMinLtOneGen a b` yields
`betaMeasure a b`. -/
theorem map_betaMinLtOneGen_pi_uniformMeasure {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b)
    (hmin : min a b < 1) :
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (betaMinLtOneGen a b) =
      betaMeasure a b := by
  unfold betaMinLtOneGen
  by_cases ha1 : a < 1
  · simp only [ha1, ↓reduceIte]
    exact map_betaSubOneGen_pi_uniformMeasure ha0 ha1 hb0
  · simp only [ha1, ↓reduceIte]
    have hb1 : b < 1 := by
      rcases min_lt_iff.mp hmin with h | h
      · exact (ha1 h).elim
      · exact h
    have hcomp : (fun u : Fin 4 → ℝ ↦ 1 - betaSubOneGen b a u) =
        (fun x : ℝ ↦ 1 - x) ∘ betaSubOneGen b a := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_betaSubOneGen b a),
      map_betaSubOneGen_pi_uniformMeasure hb0 hb1 ha0, betaMeasure_map_one_sub]

/-- **Random-variable `HasLaw` theorem for the $\mathrm{Beta}(a, b)$ extended one-liner with
$\min(a, b) < 1$ (`consequences.tex`, lines 13–19)**:
For $a > 0$, $b > 0$, $\min(a, b) < 1$, and independent
$U_0, U_1, U_2, U_3 \sim \mathrm{Unif}(0, 1)$, `betaMinLtOneGen a b (fun i ↦ U i ω)` has
distribution $\mathrm{Beta}(a, b)$. -/
theorem iIndepFun.hasLaw_betaMinLtOneGen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Fin 4 → Ω → ℝ} {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hmin : min a b < 1)
    (hU : ∀ i : Fin 4, HasLaw (U i) (uniformMeasure 0 1) P)
    (hindep : iIndepFun U P) :
    HasLaw (fun ω ↦ betaMinLtOneGen a b (fun i ↦ U i ω)) (betaMeasure a b) P := by
  have _ : IsProbabilityMeasure P := (hU 0).isProbabilityMeasure
  have hpi := hindep.hasLaw_pi hU
  refine ⟨(measurable_betaMinLtOneGen a b).comp_aemeasurable hpi.aemeasurable, ?_⟩
  rw [show (fun ω ↦ betaMinLtOneGen a b (fun i ↦ U i ω)) =
      betaMinLtOneGen a b ∘ (fun ω i ↦ U i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_betaMinLtOneGen a b).aemeasurable
      hpi.aemeasurable,
    hpi.map_eq, map_betaMinLtOneGen_pi_uniformMeasure ha0 hb0 hmin]

/-! ### 3. Extended One-Liner for $\mathrm{Dirichlet}(\alpha_1, \dots, \alpha_d)$ with
$0 < \alpha_i < 1$ (`consequences.tex`, lines 21–24) -/

/-- The extended one-liner for $\mathrm{Dirichlet}(\alpha)$ with $0 < \alpha_i < 1$, obtained by
normalizing independent `gammaOneLiner (α i)` draws (`consequences.tex`, lines 21–24). -/
def dirichletOneLiner {ι : Type*} [Fintype ι] (α : ι → ℝ) (u : ι → Fin 4 → ℝ) :
    EuclideanSpace ℝ ι :=
  dirichletNormalize (fun i ↦ gammaOneLiner (α i) (u i))

/-- Measurability of `dirichletOneLiner α`. -/
@[fun_prop]
theorem measurable_dirichletOneLiner {ι : Type*} [Fintype ι] (α : ι → ℝ) :
    Measurable (dirichletOneLiner α) := by
  unfold dirichletOneLiner
  have hpi : Measurable (fun (u : ι → Fin 4 → ℝ) (i : ι) ↦ gammaOneLiner (α i) (u i)) := by
    fun_prop
  exact measurable_dirichletNormalize.comp hpi

/-- **Extended one-liner law for $\mathrm{Dirichlet}(\alpha_1, \dots, \alpha_d)$ with
$0 < \alpha_i < 1$ (`consequences.tex`, lines 21–24)**:
For a nonempty finite index type `ι` and shape parameters `α : ι → ℝ` satisfying
$0 < \alpha_i < 1$ for all $i$, pushing
`Measure.pi (fun _ : ι ↦ Measure.pi (fun _ : Fin 4 ↦ uniformMeasure 0 1))` forward by
`dirichletOneLiner α` yields `dirichletMeasure α`. -/
theorem map_dirichletOneLiner_pi_uniformMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1) :
    (Measure.pi fun _ : ι ↦ Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map
        (dirichletOneLiner α) =
      dirichletMeasure α := by
  have hcomp : dirichletOneLiner α =
      dirichletNormalize ∘ (fun (u : ι → Fin 4 → ℝ) (i : ι) ↦ gammaOneLiner (α i) (u i)) := rfl
  have hmeas_pi : Measurable (fun (u : ι → Fin 4 → ℝ) (i : ι) ↦ gammaOneLiner (α i) (u i)) := by
    fun_prop
  rw [hcomp, ← Measure.map_map measurable_dirichletNormalize hmeas_pi,
    Measure.pi_map_pi (fun i ↦ (measurable_gammaOneLiner (α i)).aemeasurable)]
  have hgamma : (fun i : ι ↦
      (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (gammaOneLiner (α i))) =
      fun i : ι ↦ gammaMeasure (α i) 1 := by
    funext i
    exact map_gammaOneLiner_pi_uniformMeasure (hα0 i) (hα1 i)
  rw [hgamma, map_dirichletNormalize_pi_gammaMeasure hα0 one_pos]

/-- **Random-variable `HasLaw` theorem for the $\mathrm{Dirichlet}(\alpha_1, \dots, \alpha_d)$
extended one-liner (`consequences.tex`, lines 21–24)**:
If $U : \iota \to \mathrm{Fin}\;4 \to \Omega \to \mathbb{R}$ is a family of independent 4-tuples of
independent $\mathrm{Unif}(0, 1)$ random variables and $0 < \alpha_i < 1$ for all $i \in \iota$,
then `dirichletOneLiner α (fun i j ↦ U i j ω)` has distribution `dirichletMeasure α`. -/
theorem iIndepFun.hasLaw_dirichletOneLiner {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {U : ι → Fin 4 → Ω → ℝ} {α : ι → ℝ}
    (hα0 : ∀ i, 0 < α i) (hα1 : ∀ i, α i < 1)
    (hU : ∀ i j, HasLaw (U i j) (uniformMeasure 0 1) P)
    (hindep_row : ∀ i, iIndepFun (U i) P)
    (hindep_block : iIndepFun (fun i ω j ↦ U i j ω) P) :
    HasLaw (fun ω ↦ dirichletOneLiner α (fun i j ↦ U i j ω)) (dirichletMeasure α) P := by
  let i₀ : ι := Classical.arbitrary ι
  have _ : IsProbabilityMeasure P := (hU i₀ 0).isProbabilityMeasure
  have hrow : ∀ i : ι,
      HasLaw (fun ω j ↦ U i j ω) (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1) P :=
    fun i ↦ (hindep_row i).hasLaw_pi (hU i)
  have hpi := hindep_block.hasLaw_pi hrow
  refine ⟨(measurable_dirichletOneLiner α).comp_aemeasurable hpi.aemeasurable, ?_⟩
  rw [show (fun ω ↦ dirichletOneLiner α (fun i j ↦ U i j ω)) =
      dirichletOneLiner α ∘ (fun ω i j ↦ U i j ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_dirichletOneLiner α).aemeasurable
      hpi.aemeasurable,
    hpi.map_eq, map_dirichletOneLiner_pi_uniformMeasure hα0 hα1]

/-! ### 4. Concrete Intended-Domain Witnesses (Joint Hypothesis Non-Vacuity) -/

/-- Concrete intended-domain witness for Lemma 2, Theorem 1, Algorithm 2, Section 4 moments, and
Section 3 Gamma one-liner at shape parameter $a = 1 / 3 \in (0, 1)$ and proposal value
$p = 1 / 4 \in (0, 1)$. -/
theorem witness_beta_gamma_one_third :
    alphaWeight (1 / 3) (1 / 4) ∈ Ioo (0 : ℝ) 1 ∧
    (((uniformMeasure 0 1).prod (uniformMeasure 0 1)).prod (uniformMeasure 0 1)).map
        (fun u : (ℝ × ℝ) × ℝ ↦ betaCoreGen (1 / 3) u.1.1 u.1.2 u.2) =
      betaMeasure (1 / 3) (2 / 3) ∧
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)).map
        (fun u : ℝ × ℝ ↦ betaCompactGen (1 / 3) u.1 u.2) =
      betaMeasure (1 / 3) (2 / 3) ∧
    (∫ x : ℝ, x ^ 3 ∂betaMeasure (1 / 3) (2 / 3)) = 14 / 81 ∧
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (gammaOneLiner (1 / 3)) =
      gammaMeasure (1 / 3) 1 := by
  have ha0 : (0 : ℝ) < 1 / 3 := by norm_num
  have ha1 : (1 / 3 : ℝ) < 1 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hp1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hsub : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  refine ⟨alphaWeight_mem_Ioo ha0 ha1 hp0 hp1, ?_, ?_, ?_,
    map_gammaOneLiner_pi_uniformMeasure ha0 ha1⟩
  · rw [← hsub]; exact map_betaCoreGen_prod_uniformMeasure ha0 ha1
  · rw [← hsub]; exact map_betaCompactGen_prod_uniformMeasure ha0 ha1
  · rw [← hsub, integral_pow_three_betaMeasure_one_sub ha0 ha1]; norm_num

/-- Concrete intended-domain witness for Section 3 Beta($a, b$) with $\min(a, b) < 1$ on both
branches $(a, b) = (1/3, 5/2)$ ($a < 1 < b$) and $(a, b) = (5/2, 1/3)$ ($b < 1 < a$). -/
theorem witness_beta_min_lt_one :
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (betaMinLtOneGen (1 / 3) (5 / 2)) =
      betaMeasure (1 / 3) (5 / 2) ∧
    (Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map (betaMinLtOneGen (5 / 2) (1 / 3)) =
      betaMeasure (5 / 2) (1 / 3) := by
  refine ⟨map_betaMinLtOneGen_pi_uniformMeasure (by norm_num) (by norm_num) (by norm_num),
    map_betaMinLtOneGen_pi_uniformMeasure (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete intended-domain witness for Section 3 Dirichlet($\alpha_1, \alpha_2, \alpha_3$) on
`Fin 3` with $\alpha = (1/4, 1/2, 3/4) \in (0, 1)^3$. -/
theorem witness_dirichlet_fin_three :
    let α : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    (Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 4 ↦ uniformMeasure 0 1).map
        (dirichletOneLiner α) =
      dirichletMeasure α := by
  intro α
  refine map_dirichletOneLiner_pi_uniformMeasure (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> norm_num [α]
  · fin_cases i <;> norm_num [α]

end Papers.arxiv_2604_11199
