module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dynamical symmetries of
   the Calogero-Coulomb model", arXiv:2603.21325 (v2), https://arxiv.org/abs/2603.21325, DOI:
   https://doi.org/10.1016/j.nuclphysb.2026.117522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21325.MeasureHermiticity
public import Papers.arxiv_2603_21325.WaveFunctions
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Gaussian Integrability and Dunkl-Polynomial Product Helpers

Formalizes `gaussFun`, `gaussJastrowPoly`, weighted Gaussian integrability (including singular
factors `|x_i - x_j|^\alpha` for `-1 < \alpha`), Dunkl action on Gaussian--Jastrow--polynomial
products, and integrability of `pderivOp`, `invDiffOp * swapOp`, and `dunklOp` integrands for
`2 ≤ N`, `0 ≤ g` from `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`).

## Main declarations

- `gaussFun`, `gaussJastrowPoly`: Gaussian factor `e^{-‖x‖^2 / 2}` and product
  `e^{-‖x‖^2 / 2} \phi(x) P(x)` on `regDomain N`.
- `integrable_pow_norm_mul_exp_neg_mul_norm_sq`, `integrable_rpow_abs_sub_mul_norm_pow_exp`:
  Weighted Gaussian integrability with polynomial weights and singular factors `|x_i - x_j|^\alpha`.
- `dunklOp_gaussJastrowPoly`: Explicit Dunkl action `∇_i(e^{-‖x‖^2/2} \phi P)`.
- `integrable_norm_pow_mul_gaussJastrowPoly`, `integrable_invDiff_swap_gaussJastrowPoly`,
  `integrable_pderiv_gaussJastrowPoly`: Integrability of Dunkl and coordinate-derivative
  pairings used for Gaussian integration by parts.

## Source correspondence

- `dynCoul-archiv-final.tex` (`arXiv:2603.21325v2`), Section 3 (`\eqref{measure}`),
  inner-product measure `\phi(x)^2 dx`, and Dunkl Hermiticity prerequisites on
  `e^{-r^2/2} \phi P`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2603_21325
public section

open scoped ContDiff RealInnerProductSpace Topology
open MeasureTheory

/-! ### Smooth Gaussian Factor and Weighted Integrability -/

theorem contDiffOn_gaussRaw :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ (Real.exp (-r ^ 2 / 2) : ℂ)) (Set.Ioi 0) :=
  Complex.ofRealCLM.contDiff.contDiffOn.comp
    (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)).contDiffOn
    (Set.mapsTo_univ _ _)

theorem contDiffOn_gaussDerivRaw :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((-r * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ)) (Set.Ioi 0) :=
  Complex.ofRealCLM.contDiff.contDiffOn.comp
    (contDiff_id.neg.mul (Real.contDiff_exp.comp
      (((contDiff_id.pow 2).neg).div_const 2))).contDiffOn
    (Set.mapsTo_univ _ _)

theorem contDiffOn_gaussSecondDerivRaw :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ (((r ^ 2 - 1) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ)) (Set.Ioi 0) :=
  Complex.ofRealCLM.contDiff.contDiffOn.comp
    (((contDiff_id.pow 2).sub contDiff_const).mul
      (Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2))).contDiffOn
    (Set.mapsTo_univ _ _)

/-- Smooth Gaussian radial factor `e^{-r^2 / 2}` on `regDomain N`. -/
noncomputable def gaussFun (N : ℕ) : RegFun N :=
  radFunOf N (fun r : ℝ ↦ (Real.exp (-r ^ 2 / 2) : ℂ)) contDiffOn_gaussRaw

theorem gaussFun_def (N : ℕ) :
    gaussFun N = radFunOf N (fun r : ℝ ↦ (Real.exp (-r ^ 2 / 2) : ℂ)) contDiffOn_gaussRaw := by
  rw [gaussFun]

theorem gaussFun_apply_of_mem {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ regDomain N) : (gaussFun N).extend x = (Real.exp (-‖x‖ ^ 2 / 2) : ℂ) := by
  rw [gaussFun_def, radFunOf_apply_of_mem _ _ _ hx]

theorem integrable_pow_norm_mul_exp_neg_mul_norm_sq {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : 0 < c) (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2)) := by
  rcases nonempty_regDomain hN with ⟨x₀, hx₀⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨x₀, 0, (mem_regDomain_iff.mp hx₀).1⟩⟩
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2)
  have hf_cont : Continuous f :=
    (continuous_norm.pow m).mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.pow 2)))
  refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal ‖f x‖) :=
    (ENNReal.continuous_ofReal.comp hf_cont.norm).measurable
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas]
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ ((N - 1 + m : ℕ) : ℝ) * Real.exp (-c * r ^ 2))
      (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hc
      (by exact_mod_cast (by omega : (-1 : ℤ) < (N - 1 + m : ℤ)))
  have hsph_eq (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ
          (EuclideanSpace ℝ (Fin N)) - 1)) * ENNReal.ofReal ‖f (r • (u : _))‖) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ ((N - 1 + m : ℕ) : ℝ) * Real.exp (-c * r ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin N))‖ = 1 := by simp
    have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin N))‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hu1, mul_one]
    have hfpos : 0 ≤ f (r • (u : EuclideanSpace ℝ (Fin N))) := by
      dsimp [f]; exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
    rw [finrank_euclideanSpace_fin, Real.norm_of_nonneg hfpos]
    dsimp [f]; rw [hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
    congr 1; rw [Real.rpow_natCast]; ring
  simp_rw [hsph_eq, lintegral_const]
  have hfin_rad : (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ ((N - 1 + m : ℕ) : ℝ) * Real.exp (-c * r ^ 2))) < ⊤ := by
    calc (∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ ((N - 1 + m : ℕ) : ℝ) * Real.exp (-c * r ^ 2)))
        = ∫⁻ r in Set.Ioi (0 : ℝ),
            ‖r ^ ((N - 1 + m : ℕ) : ℝ) * Real.exp (-c * r ^ 2)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.le _)
            (Real.exp_pos _).le)]
      _ < ⊤ := hrad_int.hasFiniteIntegral
  exact ENNReal.mul_lt_top hfin_rad (measure_lt_top _ _)

private lemma norm_pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → r ^ m * Real.exp (-c * r ^ 2) ≤ C := by
  have h1 : ∀ r : ℝ, 0 ≤ r → r ^ m ≤ 1 + r ^ (2 * m) := fun r hr ↦ by
    rcases le_total r 1 with hr1 | hr1
    · exact le_add_of_le_of_nonneg (pow_le_one₀ hr hr1) (pow_nonneg hr _)
    · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ hr1 (by omega))
  have h2 : ∀ r : ℝ, r ^ (2 * m) * Real.exp (-c * r ^ 2) ≤ (Nat.factorial m : ℝ) / c ^ m := by
    intro r
    have hpow := Real.pow_div_factorial_le_exp (c * r ^ 2) (by positivity) m
    rw [mul_pow, ← pow_mul, div_le_iff₀ (by positivity)] at hpow
    have heq : Real.exp (-c * r ^ 2) = (Real.exp (c * r ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [heq, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc r ^ (2 * m) = (c ^ m)⁻¹ * (c ^ m * r ^ (2 * m)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hc.ne'), one_mul]
      _ ≤ (c ^ m)⁻¹ * ((Nat.factorial m : ℝ) * Real.exp (c * r ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (by simpa [mul_comm (2 : ℕ) m, mul_comm (Real.exp _)] using hpow) (by positivity)
      _ = (Nat.factorial m : ℝ) / c ^ m * Real.exp (c * r ^ 2) := by ring
  refine ⟨1 + (Nat.factorial m : ℝ) / c ^ m, by positivity, fun r hr ↦ ?_⟩
  calc r ^ m * Real.exp (-c * r ^ 2)
      ≤ (1 + r ^ (2 * m)) * Real.exp (-c * r ^ 2) :=
        mul_le_mul_of_nonneg_right (h1 r hr) (Real.exp_pos _).le
    _ = Real.exp (-c * r ^ 2) + r ^ (2 * m) * Real.exp (-c * r ^ 2) := by ring
    _ ≤ 1 + (Nat.factorial m : ℝ) / c ^ m :=
        add_le_add (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])) (h2 r)

theorem integrable_rpow_abs_sub_mul_norm_pow_exp {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {α c : ℝ} (hα : -1 < α) (hc : 0 < c) (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      |x i - x j| ^ α * ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2)) := by
  have hN : 2 ≤ N := by
    by_contra hlt; have : N ≤ 1 := by omega
    exact hij (Fin.ext (by omega))
  let F : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ |x i - x j| ^ α * ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2)
  have hF_meas : Measurable F := by
    have hdiff_meas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ |x i - x j|) :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).abs.measurable
    exact ((hdiff_meas.pow measurable_const).mul (continuous_norm.pow m).measurable).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
  by_cases hα0 : 0 ≤ α
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
    let M : ℕ := Nat.ceil α
    have hαM : α ≤ (M : ℝ) := Nat.le_ceil α
    have hbd (x : EuclideanSpace ℝ (Fin (n + 1))) :
        ‖F x‖ ≤ 2 ^ M * (2 ^ M * (‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2) +
          ‖x‖ ^ (m + M) * Real.exp (-c * ‖x‖ ^ 2))) := by
      have hFnn : 0 ≤ F x := by dsimp [F]; positivity
      rw [Real.norm_of_nonneg hFnn]
      have hdiff : |x i - x j| ≤ 2 * (1 + ‖x‖) := by
        have hi : |x i| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)
        have hj : |x j| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x j)
        have : |x i - x j| ≤ |x i| + |x j| := abs_sub _ _
        linarith
      have h1 : |x i - x j| ^ α ≤ (2 * (1 + ‖x‖)) ^ α :=
        Real.rpow_le_rpow (abs_nonneg _) hdiff hα0
      have h2 : (2 * (1 + ‖x‖)) ^ α ≤ (2 * (1 + ‖x‖)) ^ (M : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg x]) hαM
      have h3 : (2 * (1 + ‖x‖)) ^ (M : ℝ) = 2 ^ M * (1 + ‖x‖) ^ M := by
        rw [Real.rpow_natCast, mul_pow]
      have h4 : (1 + ‖x‖) ^ M ≤ 2 ^ M * (1 + ‖x‖ ^ M) := by
        rcases le_total ‖x‖ 1 with hx1 | hx1
        · calc (1 + ‖x‖) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
            _ ≤ 2 ^ M * (1 + ‖x‖ ^ M) :=
                le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) M])
        · calc (1 + ‖x‖) ^ M ≤ (2 * ‖x‖) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
            _ = 2 ^ M * ‖x‖ ^ M := mul_pow _ _ _
            _ ≤ 2 ^ M * (1 + ‖x‖ ^ M) := by gcongr; linarith
      have hcomb : |x i - x j| ^ α ≤ 2 ^ M * (2 ^ M * (1 + ‖x‖ ^ M)) :=
        h1.trans (h2.trans (h3.trans_le (mul_le_mul_of_nonneg_left h4 (by positivity))))
      dsimp [F]
      calc |x i - x j| ^ α * ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2)
          ≤ 2 ^ M * (2 ^ M * (1 + ‖x‖ ^ M)) * ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2) := by
            gcongr
        _ = 2 ^ M * (2 ^ M * (‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2) +
              ‖x‖ ^ (m + M) * Real.exp (-c * ‖x‖ ^ 2))) := by
            rw [pow_add]; ring
    have hint := (((integrable_pow_norm_mul_exp_neg_mul_norm_sq (N := n + 1) (by omega) hc m).add
      (integrable_pow_norm_mul_exp_neg_mul_norm_sq (N := n + 1) (by omega) hc
        (m + M))).const_mul (2 ^ M)).const_mul (2 ^ M)
    exact hint.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall hbd)
  · push Not at hα0
    let F₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if 1 ≤ |x i - x j| then F x else 0
    let F₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
      if |x i - x j| < 1 then F x else 0
    have hF_eq : F = fun x ↦ F₁ x + F₂ x := funext fun x ↦ by
      dsimp [F₁, F₂]; by_cases h : 1 ≤ |x i - x j|
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have h1 : Integrable F₁ := by
      have h1_meas : Measurable F₁ := Measurable.ite (measurableSet_le measurable_const
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).abs.measurable) hF_meas measurable_const
      refine (integrable_pow_norm_mul_exp_neg_mul_norm_sq (by omega) hc m).mono'
        h1_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [F₁]; split_ifs with hx
      · have hFnn : 0 ≤ F x := by dsimp [F]; positivity
        rw [abs_of_nonneg hFnn]
        have hr1 : |x i - x j| ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hα0.le
        dsimp [F]
        calc |x i - x j| ^ α * ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2)
            ≤ 1 * ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2) := by gcongr
          _ = ‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2) := by rw [one_mul]
      · rw [abs_zero]; positivity
    have h2 : Integrable F₂ := by
      obtain ⟨n, hnN⟩ : ∃ n : ℕ, N = n + 1 := ⟨N - 1, by omega⟩
      subst hnN
      have hn : 1 ≤ n := by omega
      obtain ⟨C, hC0, hC⟩ := norm_pow_mul_exp_neg_le (c := c / 2) (half_pos hc) m
      let Φ : (ℝ × (Fin n → ℝ)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm.trans
          (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
      have hmp : MeasurePreserving Φ volume volume :=
        (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
          (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
      obtain ⟨k₀, hk₀⟩ := Fin.exists_succAbove_eq hij.symm
      have hF2_meas : Measurable F₂ := Measurable.ite (measurableSet_lt
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).sub
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).abs.measurable measurable_const)
        hF_meas measurable_const
      refine ⟨hF2_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm, ← hmp.lintegral_comp_emb Φ.measurableEmbedding
        (fun x ↦ ENNReal.ofReal ‖F₂ x‖), Measure.volume_eq_prod]
      have hΦ_apply (t : ℝ) (y : Fin n → ℝ) :
          Φ (t, y) i = t ∧ Φ (t, y) j = y k₀ ∧
            ‖Φ (t, y)‖ ^ 2 = t ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
        have hi_eq : Φ (t, y) i = t := by
          simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        have hj_eq : Φ (t, y) j = y k₀ := by
          rw [← hk₀]
          simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        have hnsq : ‖Φ (t, y)‖ ^ 2 = t ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_succAbove (fun k ↦ ‖(Φ (t, y)).ofLp k‖ ^ 2) i,
            hi_eq, Real.norm_eq_abs, sq_abs]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : (Φ (t, y)).ofLp (i.succAbove k) = y k := by
            simp [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
              Fin.insertNthEquiv]
          rw [hk]
        exact ⟨hi_eq, hj_eq, hnsq⟩
      let G : ℝ × (Fin n → ℝ) → ENNReal := fun z ↦
        ENNReal.ofReal (C * ((Set.Ioo (z.2 k₀ - 1) (z.2 k₀ + 1)).indicator
          (fun t : ℝ ↦ |t - z.2 k₀| ^ α) z.1 * Real.exp (-(c / 2) * ‖WithLp.toLp 2 z.2‖ ^ 2)))
      have hmono : (∫⁻ z : ℝ × (Fin n → ℝ), ENNReal.ofReal ‖F₂ (Φ z)‖
            ∂(volume.prod volume)) ≤ ∫⁻ z : ℝ × (Fin n → ℝ), G z ∂(volume.prod volume) := by
        refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal ?_
        have hF2nn : 0 ≤ F₂ (Φ z) := by
          dsimp [F₂]; split_ifs <;> [exact (by dsimp [F]; positivity); exact le_rfl]
        rw [Real.norm_of_nonneg hF2nn]
        dsimp [F₂]; split_ifs with hlt
        · obtain ⟨hi_eq, hj_eq, hnsq⟩ := hΦ_apply z.1 z.2
          rw [hi_eq, hj_eq] at hlt
          have hmem : z.1 ∈ Set.Ioo (z.2 k₀ - 1) (z.2 k₀ + 1) := by
            rw [Set.mem_Ioo]; rw [abs_lt] at hlt; constructor <;> linarith
          have hexp : Real.exp (-c * ‖Φ z‖ ^ 2) ≤
              Real.exp (-(c / 2) * ‖Φ z‖ ^ 2) * Real.exp (-(c / 2) * ‖WithLp.toLp 2 z.2‖ ^ 2) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [hnsq]; nlinarith [sq_nonneg z.1]
          dsimp [F]; rw [hi_eq, hj_eq, Set.indicator_of_mem hmem]
          calc |z.1 - z.2 k₀| ^ α * ‖Φ z‖ ^ m * Real.exp (-c * ‖Φ z‖ ^ 2)
              ≤ |z.1 - z.2 k₀| ^ α * (‖Φ z‖ ^ m * (Real.exp (-(c / 2) * ‖Φ z‖ ^ 2) *
                  Real.exp (-(c / 2) * ‖WithLp.toLp 2 z.2‖ ^ 2))) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
                  (pow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
            _ ≤ |z.1 - z.2 k₀| ^ α * (C * Real.exp (-(c / 2) * ‖WithLp.toLp 2 z.2‖ ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hC _ (norm_nonneg _)) (Real.exp_pos _).le
            _ = C * (|z.1 - z.2 k₀| ^ α * Real.exp (-(c / 2) * ‖WithLp.toLp 2 z.2‖ ^ 2)) := by
                ring
        · exact mul_nonneg hC0 (mul_nonneg (Set.indicator_nonneg
            (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) z.1) (Real.exp_pos _).le)
      have h_toLp : Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
        PiLp.continuous_toLp 2 (fun _ ↦ ℝ)
      have hG_meas : Measurable G := by
        refine ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul ?_)
        have h_sub_cont : Continuous (fun z : ℝ × (Fin n → ℝ) ↦ z.1 - z.2 k₀) :=
          continuous_fst.sub ((continuous_apply k₀).comp continuous_snd)
        have h_exp_cont : Continuous (fun z : ℝ × (Fin n → ℝ) ↦
            Real.exp (-(c / 2) * ‖WithLp.toLp 2 z.2‖ ^ 2)) :=
          Real.continuous_exp.comp (continuous_const.mul ((h_toLp.comp continuous_snd).norm.pow 2))
        have hind : Measurable (fun z : ℝ × (Fin n → ℝ) ↦
            (Set.Ioo (z.2 k₀ - 1) (z.2 k₀ + 1)).indicator (fun t ↦ |t - z.2 k₀| ^ α) z.1) := by
          have heq : (fun z : ℝ × (Fin n → ℝ) ↦ (Set.Ioo (z.2 k₀ - 1) (z.2 k₀ + 1)).indicator
              (fun t ↦ |t - z.2 k₀| ^ α) z.1) =
              fun z ↦ if z.1 - z.2 k₀ ∈ Set.Ioo (-1 : ℝ) 1 then |z.1 - z.2 k₀| ^ α else 0 := by
            ext z
            have hiff : z.1 ∈ Set.Ioo (z.2 k₀ - 1) (z.2 k₀ + 1) ↔
                z.1 - z.2 k₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
              simp only [Set.mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
            simp [Set.indicator_apply, hiff]
          rw [heq]
          exact Measurable.ite (measurableSet_Ioo.preimage h_sub_cont.measurable)
            (h_sub_cont.abs.measurable.pow measurable_const) measurable_const
        exact hind.mul h_exp_cont.measurable
      have hlt_top : ∫⁻ z : ℝ × (Fin n → ℝ), G z ∂(volume.prod volume) < ⊤ := by
        rw [lintegral_prod_symm _ hG_meas.aemeasurable]
        have hI : ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|s| ^ α) < ⊤ := by
          have hii : IntegrableOn (fun s : ℝ ↦ |s| ^ α) (Set.Ioo (-1) 1) volume := by
            have h1 : IntegrableOn (fun s : ℝ ↦ |s| ^ α) (Set.Ioo 0 1) :=
              ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα).congr_fun
                (fun s hs ↦ by rw [abs_of_pos hs.1]) measurableSet_Ioo
            have h2 : IntegrableOn (fun s : ℝ ↦ |s| ^ α) (Set.Ioo (-1) 0) := by
              rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
                (Homeomorph.neg ℝ).measurableEmbedding]
              have hpre : (Neg.neg ⁻¹' Set.Ioo (-1 : ℝ) 0) = Set.Ioo 0 1 := by
                ext s; simp only [Set.mem_preimage, Set.mem_Ioo]
                constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
              rw [hpre]
              exact h1.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo
            have hsplit : Set.Ioo (-1 : ℝ) 1 =ᵐ[volume]
                (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo (0 : ℝ) 1 : Set ℝ) := by
              have hdiff : (Set.Ioo (-1 : ℝ) 1 \ (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1)) = {0} := by
                ext s; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
                constructor
                · rintro ⟨⟨hs1, hs2⟩, hnot⟩
                  by_contra hs0
                  rcases lt_or_gt_of_ne hs0 with hs | hs
                  · exact hnot (Or.inl ⟨hs1, hs⟩)
                  · exact hnot (Or.inr ⟨hs, hs2⟩)
                · rintro rfl; norm_num
              refine ae_eq_set.2 ⟨by rw [hdiff]; simp, ?_⟩
              rw [Set.sdiff_eq_empty.mpr (Set.union_subset (Set.Ioo_subset_Ioo le_rfl (by norm_num))
                (Set.Ioo_subset_Ioo (by norm_num) le_rfl))]
              simp
            exact (h2.union h1).congr_set_ae hsplit
          calc (∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|s| ^ α))
              = ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ‖|s| ^ α‖ₑ := by
                refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
                rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            _ < ⊤ := hii.hasFiniteIntegral
        have hinner (y : Fin n → ℝ) :
            (∫⁻ t : ℝ, G (t, y)) = ENNReal.ofReal (C * Real.exp (-(c / 2) *
              ‖WithLp.toLp 2 y‖ ^ 2)) * ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|s| ^ α) := by
          have heq : (fun t : ℝ ↦ G (t, y)) = fun t : ℝ ↦
              ENNReal.ofReal (C * Real.exp (-(c / 2) * ‖WithLp.toLp 2 y‖ ^ 2)) *
                ENNReal.ofReal ((Set.Ioo (y k₀ - 1) (y k₀ + 1)).indicator
                  (fun s : ℝ ↦ |s - y k₀| ^ α) t) := by
            ext t; dsimp [G]
            rw [← ENNReal.ofReal_mul (mul_nonneg hC0 (Real.exp_pos _).le)]
            congr 1; ring
          have hind_meas : Measurable (fun t : ℝ ↦ ENNReal.ofReal
              ((Set.Ioo (y k₀ - 1) (y k₀ + 1)).indicator (fun s : ℝ ↦ |s - y k₀| ^ α) t)) :=
            (((continuous_id.sub continuous_const).abs.measurable.pow
              measurable_const).indicator measurableSet_Ioo).ennreal_ofReal
          rw [heq, lintegral_const_mul _ hind_meas]
          congr 1
          have htr : MeasurePreserving (fun t : ℝ ↦ t - y k₀) volume volume :=
            measurePreserving_sub_right volume (y k₀)
          calc (∫⁻ t : ℝ, ENNReal.ofReal ((Set.Ioo (y k₀ - 1) (y k₀ + 1)).indicator
                  (fun s : ℝ ↦ |s - y k₀| ^ α) t))
              = ∫⁻ t : ℝ, (Set.Ioo (-1 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (|u| ^ α))
                  (t - y k₀) := by
                refine lintegral_congr fun t ↦ ?_
                by_cases ht : t ∈ Set.Ioo (y k₀ - 1) (y k₀ + 1)
                · have hmem : t - y k₀ ∈ Set.Ioo (-1 : ℝ) 1 := by
                    rw [Set.mem_Ioo] at ht ⊢; constructor <;> linarith
                  simp [ht, hmem]
                · have hmem : t - y k₀ ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ ht (by
                    rw [Set.mem_Ioo] at h ⊢; constructor <;> linarith)
                  simp [ht, hmem]
            _ = ∫⁻ s : ℝ, (Set.Ioo (-1 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (|u| ^ α)) s :=
                htr.lintegral_comp_emb (Homeomorph.subRight (y k₀)).measurableEmbedding _
            _ = ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|s| ^ α) :=
                lintegral_indicator measurableSet_Ioo _
        have h_exp_y_meas : Measurable (fun y : Fin n → ℝ ↦
            ENNReal.ofReal (C * Real.exp (-(c / 2) * ‖WithLp.toLp 2 y‖ ^ 2))) :=
          ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
            (Real.continuous_exp.comp (continuous_const.mul (h_toLp.norm.pow 2))).measurable)
        simp_rw [hinner]
        rw [lintegral_mul_const _ h_exp_y_meas]
        have hy_int : (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (C * Real.exp (-(c / 2) *
            ‖WithLp.toLp 2 y‖ ^ 2))) < ⊤ := by
          have hg0 := (integrable_pow_norm_mul_exp_neg_mul_norm_sq (N := n) hn (half_pos hc)
            0).const_mul C
          have hmpLp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) →
              EuclideanSpace ℝ (Fin n)) volume volume := PiLp.volume_preserving_toLp (Fin n)
          have hg1 := hmpLp.integrable_comp_of_integrable hg0
          calc (∫⁻ y : Fin n → ℝ, ENNReal.ofReal (C * Real.exp (-(c / 2) *
                  ‖WithLp.toLp 2 y‖ ^ 2)))
              = ∫⁻ y : Fin n → ℝ, ‖C * ((‖WithLp.toLp 2 y‖ ^ 0) *
                  Real.exp (-(c / 2) * ‖WithLp.toLp 2 y‖ ^ 2))‖ₑ := by
                refine lintegral_congr fun y ↦ ?_
                simp only [pow_zero, one_mul, Real.eNorm_eq_ofReal_abs,
                  eNorm_mul, abs_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_mul hC0,
                  abs_of_nonneg hC0, neg_mul]
            _ < ⊤ := hg1.hasFiniteIntegral
        exact ENNReal.mul_lt_top hy_int hI
      exact hmono.trans_lt hlt_top
    change Integrable F volume
    rw [hF_eq]
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### Gaussian Dunkl-Polynomial Products and Integrability -/

/-- Gaussian Dunkl-polynomial product `e^{-‖x‖^2 / 2} \phi(x) P(x)` on `regDomain N`. -/
noncomputable def gaussJastrowPoly (N : ℕ) (g : ℝ) (P : MvPolynomial (Fin N) ℂ) : RegFun N :=
  gaussFun N * (calogeroJastrowFun N g * mvPolyRegFun N P)

theorem gaussJastrowPoly_def (N : ℕ) (g : ℝ) (P : MvPolynomial (Fin N) ℂ) :
    gaussJastrowPoly N g P = gaussFun N * (calogeroJastrowFun N g * mvPolyRegFun N P) := by
  rw [gaussJastrowPoly]

private lemma invDiffOp_gaussFun_mul {N : ℕ} (i j : Fin N) (f : RegFun N) :
    invDiffOp i j (gaussFun N * f) = gaussFun N * invDiffOp i j f := by
  apply RegFun.ext_mem; intro x hx
  by_cases hij : i = j
  · subst hij; simp
  · rw [invDiffOp_apply_of_mem hij _ hx, RegFun.extend_mul, RegFun.extend_mul,
      invDiffOp_apply_of_mem hij _ hx]
    ring

theorem dunklOp_gaussJastrowPoly {N : ℕ} (g : ℝ) (i : Fin N) (P : MvPolynomial (Fin N) ℂ) :
    dunklOp g i (gaussJastrowPoly N g P) =
      gaussJastrowPoly N g (MvPolynomial.dunklOp N (g : ℂ) i P - MvPolynomial.X i * P) := by
  rw [gaussJastrowPoly_def, gaussJastrowPoly_def]
  have hmul : gaussFun N * (calogeroJastrowFun N g * mvPolyRegFun N P) =
      calogeroJastrowFun N g * (gaussFun N * mvPolyRegFun N P) := by ring
  have hpd : pderivOp i (gaussFun N * mvPolyRegFun N P) =
      gaussFun N * (pderivOp i (mvPolyRegFun N P) - coordOp i (mvPolyRegFun N P)) := by
    have h0 := dunklOp_radFunOf_mul (N := N) 0 i
      (fun r ↦ (Real.exp (-r ^ 2 / 2) : ℂ))
      (fun r ↦ ((-r * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ))
      contDiffOn_gaussRaw contDiffOn_gaussDerivRaw (fun r _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
            (-r * Real.exp (-r ^ 2 / 2)) r := by
          simpa [mul_comm, div_eq_mul_inv] using ((hasDerivAt_pow 2 r).neg.div_const 2).exp
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd)
      (mvPolyRegFun N P)
    have hdk : dunklOp (N := N) 0 i = pderivOp i := by simp [dunklOp_def]
    rw [hdk, ← gaussFun_def] at h0
    have hcr : coordOp i (radInvOp N (radFunOf N
        (fun r ↦ ((-r * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ)) contDiffOn_gaussDerivRaw) *
        mvPolyRegFun N P) = -(gaussFun N * coordOp i (mvPolyRegFun N P)) := by
      apply RegFun.ext_mem; intro x hx
      have hrne : (‖x‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr (mem_regDomain_iff.mp hx).1).ne'
      simp only [coordOp_apply, RegFun.extend_neg, RegFun.extend_mul, radInvOp_apply_of_mem _ hx,
        radFunOf_apply_of_mem _ _ _ hx, gaussFun_apply_of_mem hx]
      push_cast; field_simp
    rw [h0, hcr, mul_sub]; abel
  have hdprime : dunklPrimeOp g i (gaussFun N * mvPolyRegFun N P) =
      gaussFun N * mvPolyRegFun N (MvPolynomial.dunklOp N (g : ℂ) i P - MvPolynomial.X i * P) := by
    rw [dunklPrimeOp_def, LinearMap.add_apply, hpd, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : (∑ j ∈ Finset.univ.erase i, (invDiffOp i j * (1 - swapOp i j))
        (gaussFun N * mvPolyRegFun N P)) =
        gaussFun N * ∑ j ∈ Finset.univ.erase i,
          (invDiffOp i j * (1 - swapOp i j)) (mvPolyRegFun N P) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, gaussFun_def,
        swapOp_radFunOf_mul, ← gaussFun_def, ← mul_sub, invDiffOp_gaussFun_mul,
        mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self]
    rw [hsum, ← mul_smul_comm, ← mul_add,
      show pderivOp i (mvPolyRegFun N P) - coordOp i (mvPolyRegFun N P) +
          (g : ℂ) • ∑ j ∈ Finset.univ.erase i,
            (invDiffOp i j * (1 - swapOp i j)) (mvPolyRegFun N P) =
          dunklPrimeOp g i (mvPolyRegFun N P) - coordOp i (mvPolyRegFun N P) by
        rw [dunklPrimeOp_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
        abel,
      dunklPrimeOp_mvPolyRegFun, coordOp_mvPolyRegFun, ← mvPolyRegFun_sub]
  rw [hmul, ← calogeroJastrowOp_apply, ← mul_apply_eq_comp, dunklOp_mul_calogeroJastrowOp,
    mul_apply_eq_comp, calogeroJastrowOp_apply, hdprime]
  ring

theorem mvPoly_norm_bound {N : ℕ} (P : MvPolynomial (Fin N) ℂ) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin N),
      ‖MvPolynomial.eval (fun i ↦ (x i : ℂ)) P‖ ≤ C * (1 + ‖x‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, 0, norm_nonneg c, fun _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨Cp, dp, hCp0, hCp⟩ := hp; obtain ⟨Cq, dq, hCq0, hCq⟩ := hq
    refine ⟨Cp + Cq, max dp dq, by positivity, fun x ↦ ?_⟩
    rw [map_add]
    calc ‖MvPolynomial.eval _ p + MvPolynomial.eval _ q‖
        ≤ ‖MvPolynomial.eval _ p‖ + ‖MvPolynomial.eval _ q‖ := norm_add_le _ _
      _ ≤ Cp * (1 + ‖x‖) ^ dp + Cq * (1 + ‖x‖) ^ dq := add_le_add (hCp x) (hCq x)
      _ ≤ Cp * (1 + ‖x‖) ^ max dp dq + Cq * (1 + ‖x‖) ^ max dp dq := by
          have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
          have h1 : (1 + ‖x‖) ^ dp ≤ (1 + ‖x‖) ^ max dp dq :=
            pow_le_pow_right₀ hx1 (le_max_left _ _)
          have h2 : (1 + ‖x‖) ^ dq ≤ (1 + ‖x‖) ^ max dp dq :=
            pow_le_pow_right₀ hx1 (le_max_right _ _)
          gcongr
      _ = (Cp + Cq) * (1 + ‖x‖) ^ max dp dq := by ring
  | mul_X p i hp =>
    obtain ⟨Cp, dp, hCp0, hCp⟩ := hp
    refine ⟨Cp, dp + 1, hCp0, fun x ↦ ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, Complex.norm_real]
    have hxi : ‖x i‖ ≤ 1 + ‖x‖ := by
      calc ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        _ ≤ 1 + ‖x‖ := by linarith
    calc ‖MvPolynomial.eval _ p‖ * ‖x i‖
        ≤ (Cp * (1 + ‖x‖) ^ dp) * (1 + ‖x‖) :=
          mul_le_mul (hCp x) hxi (norm_nonneg _) (by positivity)
      _ = Cp * (1 + ‖x‖) ^ (dp + 1) := by rw [pow_succ]; ring

theorem calogeroJastrowFun_norm_le {N : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖(calogeroJastrowFun N g).extend x‖ ≤ 2 ^ (N * N * Nat.ceil g) *
      (1 + ‖x‖) ^ (N * N * Nat.ceil g) := by
  by_cases hx : x ∈ regDomain N
  · rw [calogeroJastrowFun_apply_of_mem g hx, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)]
    let M := Nat.ceil g
    have hbd (i j : Fin N) : |x i - x j| ^ g ≤ (2 * (1 + ‖x‖)) ^ M := by
      have hdiff : |x i - x j| ≤ 2 * (1 + ‖x‖) := by
        have hi : |x i| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)
        have hj : |x j| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x j)
        have : |x i - x j| ≤ |x i| + |x j| := abs_sub _ _
        linarith
      exact (Real.rpow_le_rpow (abs_nonneg _) hdiff hg).trans
        ((Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg x]) (Nat.le_ceil g)).trans_eq
          (Real.rpow_natCast _ _))
    have hbase : 1 ≤ 2 * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
    have hprod : (∏ i : Fin N, ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
        |x i - x j| ^ g) ≤ ∏ _i : Fin N, ∏ _j ∈ (Finset.univ : Finset (Fin N)),
          (2 * (1 + ‖x‖)) ^ M := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
        fun i _ ↦ ?_
      calc ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), |x i - x j| ^ g
          ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (2 * (1 + ‖x‖)) ^ M :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hbd i j
        _ ≤ ∏ _j ∈ (Finset.univ : Finset (Fin N)), (2 * (1 + ‖x‖)) ^ M :=
            Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
              (fun _ _ ↦ by positivity) fun _ _ _ ↦ one_le_pow₀ hbase
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow,
      show M * N * N = N * N * Nat.ceil g by dsimp [M]; ring] using hprod
  · rw [(calogeroJastrowFun N g).extend_apply_of_notMem hx, norm_zero]; positivity

private lemma integrable_norm_pow_mul_exp_poly_bound {N : ℕ} (hN : 1 ≤ N) (c : ℝ) (hc : 0 < c)
    {C : ℝ} {d : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℂ} (hF_meas : AEStronglyMeasurable F volume)
    (hF_bd : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ d * Real.exp (-c * ‖x‖ ^ 2)) :
    Integrable F := by
  have hexp (m : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (2 ^ d * C) * (‖x‖ ^ m * Real.exp (-c * ‖x‖ ^ 2))) :=
    (integrable_pow_norm_mul_exp_neg_mul_norm_sq hN hc m).const_mul _
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (2 ^ d * C) * (Real.exp (-c * ‖x‖ ^ 2) + ‖x‖ ^ d * Real.exp (-c * ‖x‖ ^ 2))) :=
    ((hexp 0).add (hexp d)).congr (Filter.Eventually.of_forall fun x ↦ by
      simp [mul_add, pow_zero, one_mul])
  refine hint.mono' hF_meas (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1d : (1 + ‖x‖) ^ d ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by
    rcases le_total ‖x‖ 1 with hx1 | hx1
    · calc (1 + ‖x‖) ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ 2 ^ d * (1 + ‖x‖ ^ d) :=
            le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) d])
    · calc (1 + ‖x‖) ^ d ≤ (2 * ‖x‖) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = 2 ^ d * ‖x‖ ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by gcongr; linarith
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg (F 0)).trans (hF_bd 0)
    simp only [norm_zero, add_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, Real.exp_zero] at h0
    exact h0
  calc ‖F x‖ ≤ C * (1 + ‖x‖) ^ d * Real.exp (-c * ‖x‖ ^ 2) := hF_bd x
    _ ≤ C * (2 ^ d * (1 + ‖x‖ ^ d)) * Real.exp (-c * ‖x‖ ^ 2) := by gcongr
    _ = (2 ^ d * C) * (Real.exp (-c * ‖x‖ ^ 2) + ‖x‖ ^ d * Real.exp (-c * ‖x‖ ^ 2)) := by ring

theorem integrable_norm_pow_mul_gaussJastrowPoly {N : ℕ} (hN : 1 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (P Q : MvPolynomial (Fin N) ℂ) (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖ ^ m : ℝ) : ℂ) * star ((gaussJastrowPoly N g P).extend x) *
        (gaussJastrowPoly N g Q).extend x) := by
  obtain ⟨Cp, dp, hCp0, hCp⟩ := mvPoly_norm_bound P
  obtain ⟨Cq, dq, hCq0, hCq⟩ := mvPoly_norm_bound Q
  let M : ℕ := 2 * (N * N * Nat.ceil g)
  let K : ℝ := 2 ^ M * Cp * Cq
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
      ((‖x‖ ^ m : ℝ) : ℂ) * star ((gaussJastrowPoly N g P).extend x) *
        (gaussJastrowPoly N g Q).extend x) volume := by
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        ((‖x‖ ^ m : ℝ) : ℂ) * star ((gaussJastrowPoly N g P).extend x) *
          (gaussJastrowPoly N g Q).extend x)
        (regDomain N) :=
      ((Complex.continuous_ofReal.comp (continuous_norm.pow m)).continuousOn.mul
        ((continuous_star.comp_continuousOn
          ((gaussJastrowPoly N g P).contDiffOn_extend.continuousOn)))).mul
        ((gaussJastrowPoly N g Q).contDiffOn_extend.continuousOn)
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_regDomain hN)]
    exact hcont.aestronglyMeasurable (isOpen_regDomain N).measurableSet
  refine integrable_norm_pow_mul_exp_poly_bound hN 1 zero_lt_one (C := K) (d := m + M + dp + dq)
    hmeas fun x ↦ ?_
  by_cases hx : x ∈ regDomain N
  · have hP := hCp x; have hQ := hCq x
    have hJ := calogeroJastrowFun_norm_le hg x
    have hm1 : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m := pow_le_pow_left₀ (norm_nonneg x) (by linarith) m
    have hexp : ‖(gaussFun N).extend x‖ ^ 2 = Real.exp (-1 * ‖x‖ ^ 2) := by
      rw [gaussFun_apply_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        sq, ← Real.exp_add]; congr 1; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      norm_star, gaussJastrowPoly_def N g P, gaussJastrowPoly_def N g Q]
    simp only [RegFun.extend_mul, norm_mul, mvPolyRegFun_apply_of_mem _ hx]
    calc ‖x‖ ^ m * (‖(gaussFun N).extend x‖ *
            (‖(calogeroJastrowFun N g).extend x‖ * ‖MvPolynomial.eval _ P‖)) *
          (‖(gaussFun N).extend x‖ *
            (‖(calogeroJastrowFun N g).extend x‖ * ‖MvPolynomial.eval _ Q‖))
        = ‖x‖ ^ m * ‖(calogeroJastrowFun N g).extend x‖ ^ 2 * ‖MvPolynomial.eval _ P‖ *
            ‖MvPolynomial.eval _ Q‖ * ‖(gaussFun N).extend x‖ ^ 2 := by ring
      _ ≤ (1 + ‖x‖) ^ m * (2 ^ (N * N * Nat.ceil g) * (1 + ‖x‖) ^ (N * N * Nat.ceil g)) ^ 2 *
            (Cp * (1 + ‖x‖) ^ dp) * (Cq * (1 + ‖x‖) ^ dq) * Real.exp (-1 * ‖x‖ ^ 2) := by
          rw [hexp]; gcongr
      _ = K * (1 + ‖x‖) ^ (m + M + dp + dq) * Real.exp (-1 * ‖x‖ ^ 2) := by
          dsimp [K, M]; rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add, pow_add]; ring
  · rw [(gaussJastrowPoly N g Q).extend_apply_of_notMem hx, mul_zero, norm_zero]
    dsimp [K]; positivity

theorem integrable_invDiff_swap_gaussJastrowPoly {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 < g)
    {i j : Fin N} (hij : i ≠ j) (P Q : MvPolynomial (Fin N) ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((gaussJastrowPoly N g P).extend x) *
        (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x) := by
  obtain ⟨Cp, dp, hCp0, hCp⟩ := mvPoly_norm_bound P
  obtain ⟨Cq, dq, hCq0, hCq⟩ := mvPoly_norm_bound Q
  let M : ℕ := 2 * (N * N * Nat.ceil g)
  let K : ℝ := 2 ^ M * Cp * Cq
  let d : ℕ := M + dp + dq
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((gaussJastrowPoly N g P).extend x) *
        (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x) volume := by
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦
        star ((gaussJastrowPoly N g P).extend x) *
          (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x) (regDomain N) :=
      (continuous_star.comp_continuousOn
          (gaussJastrowPoly N g P).contDiffOn_extend.continuousOn).mul
        (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).contDiffOn_extend.continuousOn
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_regDomain (by omega))]
    exact hcont.aestronglyMeasurable (isOpen_regDomain N).measurableSet
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      (2 ^ d * K) * (|x i - x j| ^ (2 * g - 1) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) +
        |x i - x j| ^ (2 * g - 1) * ‖x‖ ^ d * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
    have hi0 := integrable_rpow_abs_sub_mul_norm_pow_exp hij (α := 2 * g - 1) (c := 1 / 2)
      (by linarith) (by norm_num) 0
    have hid := integrable_rpow_abs_sub_mul_norm_pow_exp hij (α := 2 * g - 1) (c := 1 / 2)
      (by linarith) (by norm_num) d
    simpa [pow_zero, mul_one] using (hi0.add hid).const_mul (2 ^ d * K)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ regDomain N
  · have hxs : swapVec i j x ∈ regDomain N := mem_regDomain_swapVec hx i j
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr ((mem_regDomain_iff.mp hx).2 i j hij)
    have hsw : (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x =
        (((x i - x j : ℝ)⁻¹ : ℝ) : ℂ) * (gaussJastrowPoly N g Q).extend (swapVec i j x) := by
      rw [invDiffOp_apply_of_mem hij _ hx, swapOp_apply]; push_cast; rfl
    let a := min i j; let b := max i j
    have hab : a < b := by
      rcases lt_or_gt_of_ne hij with h | h <;> simp [a, b, h, h.le]
    have hpart (y : EuclideanSpace ℝ (Fin N)) (hy : y ∈ regDomain N) :
        ‖(calogeroJastrowFun N g).extend y‖ ≤ |y i - y j| ^ g *
          (2 ^ (N * N * Nat.ceil g) * (1 + ‖y‖) ^ (N * N * Nat.ceil g)) := by
      rw [calogeroJastrowFun_apply_of_mem g hy, Complex.norm_real,
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          by positivity)]
      let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)
      have hsub : (∏ p ∈ S, |y p.1 - y p.2| ^ g) = |y a - y b| ^ g *
          ∏ p ∈ S.erase (a, b), |y p.1 - y p.2| ^ g := by
        rw [← Finset.mul_prod_erase S (fun p ↦ |y p.1 - y p.2| ^ g)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)]
      have hlin : (∏ i₁ : Fin N, ∏ j₁ ∈ Finset.univ.filter (fun j₁ : Fin N ↦ i₁ < j₁),
          |y i₁ - y j₁| ^ g) = ∏ p ∈ S, |y p.1 - y p.2| ^ g := by
        dsimp [S]
        rw [Finset.prod_filter, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun i₁ _ ↦ ?_; rw [Finset.prod_filter]
      rw [hlin, hsub]
      have hdiff_y : |y a - y b| = |y i - y j| := by
        rcases lt_or_gt_of_ne hij with h | h <;> simp [a, b, h.le, abs_sub_comm]
      rw [hdiff_y]; refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      let Mg := Nat.ceil g
      have hbd (p : Fin N × Fin N) : |y p.1 - y p.2| ^ g ≤ (2 * (1 + ‖y‖)) ^ Mg := by
        have hdiff : |y p.1 - y p.2| ≤ 2 * (1 + ‖y‖) := by
          have hp1 : |y p.1| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y p.1)
          have hp2 : |y p.2| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le y p.2)
          have : |y p.1 - y p.2| ≤ |y p.1| + |y p.2| := abs_sub _ _
          linarith
        exact (Real.rpow_le_rpow (abs_nonneg _) hdiff hg.le).trans
          ((Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg y])
            (Nat.le_ceil g)).trans_eq (Real.rpow_natCast _ _))
      have hbase : 1 ≤ 2 * (1 + ‖y‖) := by nlinarith [norm_nonneg y]
      calc ∏ p ∈ S.erase (a, b), |y p.1 - y p.2| ^ g
          ≤ ∏ _p ∈ S.erase (a, b), (2 * (1 + ‖y‖)) ^ Mg :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ hbd p
        _ ≤ ∏ _p : Fin N × Fin N, (2 * (1 + ‖y‖)) ^ Mg :=
            Finset.prod_le_prod_of_subset_of_one_le₀
              ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
              (fun _ _ ↦ by positivity)
              fun _ _ _ ↦ one_le_pow₀ hbase
        _ = 2 ^ (N * N * Mg) * (1 + ‖y‖) ^ (N * N * Mg) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              ← pow_mul, mul_pow]
            ring_nf
    have hP_bd : ‖(gaussJastrowPoly N g P).extend x‖ ≤ |x i - x j| ^ g *
        (2 ^ (N * N * Nat.ceil g) * Cp * (1 + ‖x‖) ^ (N * N * Nat.ceil g + dp) *
          Real.exp (-‖x‖ ^ 2 / 2)) := by
      rw [gaussJastrowPoly_def, RegFun.extend_mul, RegFun.extend_mul, norm_mul, norm_mul,
        gaussFun_apply_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mvPolyRegFun_apply_of_mem _ hx]
      calc Real.exp (-‖x‖ ^ 2 / 2) *
            (‖(calogeroJastrowFun N g).extend x‖ * ‖MvPolynomial.eval _ P‖)
          ≤ Real.exp (-‖x‖ ^ 2 / 2) * ((|x i - x j| ^ g * (2 ^ (N * N * Nat.ceil g) *
              (1 + ‖x‖) ^ (N * N * Nat.ceil g))) * (Cp * (1 + ‖x‖) ^ dp)) := by
            gcongr
            · exact hpart x hx
            · exact hCp x
        _ = _ := by rw [pow_add]; ring
    have hQ_bd : ‖(gaussJastrowPoly N g Q).extend (swapVec i j x)‖ ≤ |x i - x j| ^ g *
        (2 ^ (N * N * Nat.ceil g) * Cq * (1 + ‖x‖) ^ (N * N * Nat.ceil g + dq) *
          Real.exp (-‖x‖ ^ 2 / 2)) := by
      have hsw_abs : |swapVec i j x i - swapVec i j x j| = |x i - x j| := by
        simp [swapVec_apply, abs_sub_comm]
      have hsw_norm : ‖swapVec i j x‖ = ‖x‖ := norm_swapVec i j x
      rw [gaussJastrowPoly_def, RegFun.extend_mul, RegFun.extend_mul, norm_mul, norm_mul,
        gaussFun_apply_of_mem hxs, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        mvPolyRegFun_apply_of_mem _ hxs, hsw_norm]
      have hJsw : ‖(calogeroJastrowFun N g).extend (swapVec i j x)‖ ≤
          |x i - x j| ^ g * (2 ^ (N * N * Nat.ceil g) * (1 + ‖x‖) ^ (N * N * Nat.ceil g)) := by
        simpa only [hsw_abs, hsw_norm] using hpart (swapVec i j x) hxs
      have hQsw : ‖MvPolynomial.eval (fun k ↦ (swapVec i j x k : ℂ)) Q‖ ≤ Cq * (1 + ‖x‖) ^ dq := by
        simpa only [hsw_norm] using hCq (swapVec i j x)
      calc Real.exp (-‖x‖ ^ 2 / 2) * (‖(calogeroJastrowFun N g).extend (swapVec i j x)‖ *
              ‖MvPolynomial.eval _ Q‖)
          ≤ Real.exp (-‖x‖ ^ 2 / 2) * ((|x i - x j| ^ g * (2 ^ (N * N * Nat.ceil g) *
              (1 + ‖x‖) ^ (N * N * Nat.ceil g))) * (Cq * (1 + ‖x‖) ^ dq)) := by
            gcongr
        _ = _ := by rw [pow_add]; ring
    have h1d : (1 + ‖x‖) ^ d ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by
      rcases le_total ‖x‖ 1 with hx1 | hx1
      · calc (1 + ‖x‖) ^ d ≤ 2 ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ ≤ 2 ^ d * (1 + ‖x‖ ^ d) :=
              le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (norm_nonneg x) d])
      · calc (1 + ‖x‖) ^ d ≤ (2 * ‖x‖) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ = 2 ^ d * ‖x‖ ^ d := mul_pow _ _ _
          _ ≤ 2 ^ d * (1 + ‖x‖ ^ d) := by gcongr; linarith
    have hexp_le : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) ≤
        Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; nlinarith [sq_nonneg ‖x‖]
    have hrpow_id : |x i - x j|⁻¹ * |x i - x j| ^ g * |x i - x j| ^ g =
        |x i - x j| ^ (2 * g - 1) := by
      have hp : 0 < |x i - x j| := abs_pos.mpr hne
      rw [← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 1; ring
    change ‖star ((gaussJastrowPoly N g P).extend x) *
      (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x‖ ≤ _
    rw [hsw, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    calc ‖(gaussJastrowPoly N g P).extend x‖ *
          (|x i - x j|⁻¹ * ‖(gaussJastrowPoly N g Q).extend (swapVec i j x)‖)
        ≤ (|x i - x j| ^ g * (2 ^ (N * N * Nat.ceil g) * Cp *
            (1 + ‖x‖) ^ (N * N * Nat.ceil g + dp) * Real.exp (-‖x‖ ^ 2 / 2))) *
          (|x i - x j|⁻¹ * (|x i - x j| ^ g * (2 ^ (N * N * Nat.ceil g) * Cq *
            (1 + ‖x‖) ^ (N * N * Nat.ceil g + dq) * Real.exp (-‖x‖ ^ 2 / 2)))) := by
          gcongr
      _ = (|x i - x j|⁻¹ * |x i - x j| ^ g * |x i - x j| ^ g) *
            (K * (1 + ‖x‖) ^ d * (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
          dsimp [K, M, d]
          rw [show 2 * (N * N * Nat.ceil g) = N * N * Nat.ceil g + N * N * Nat.ceil g by ring,
            pow_add, pow_add, pow_add, pow_add]
          ring
      _ ≤ |x i - x j| ^ (2 * g - 1) * (K * (2 ^ d * (1 + ‖x‖ ^ d)) *
            Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
          rw [hrpow_id]; gcongr
      _ = (2 ^ d * K) * (|x i - x j| ^ (2 * g - 1) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) +
            |x i - x j| ^ (2 * g - 1) * ‖x‖ ^ d * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by
          ring
  · change ‖star ((gaussJastrowPoly N g P).extend x) *
      (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x‖ ≤ _
    rw [(invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend_apply_of_notMem hx,
      mul_zero, norm_zero]
    positivity

private lemma regFun_sum_extend_aux {M : ℕ} (s : Finset (Fin M)) (F : Fin M → RegFun M)
    (x : EuclideanSpace ℝ (Fin M)) : (∑ j ∈ s, F j).extend x = ∑ j ∈ s, (F j).extend x :=
  map_sum (⟨⟨fun f : RegFun M ↦ f.extend x, RegFun.extend_zero x⟩,
    fun f g ↦ RegFun.extend_add f g x⟩ : RegFun M →+ ℂ) F s

theorem integrable_pderiv_gaussJastrowPoly {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (hg : 0 ≤ g)
    (i : Fin N) (P Q : MvPolynomial (Fin N) ℂ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((gaussJastrowPoly N g P).extend x) *
        (pderivOp i (gaussJastrowPoly N g Q)).extend x) := by
  have hrel : pderivOp i (gaussJastrowPoly N g Q) =
      dunklOp g i (gaussJastrowPoly N g Q) +
        (g : ℂ) • ∑ j ∈ Finset.univ.erase i,
          invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q)) := by
    rw [dunklOp_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
    simp_rw [mul_apply_eq_comp]; abel
  have hd : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
      star ((gaussJastrowPoly N g P).extend x) *
        (dunklOp g i (gaussJastrowPoly N g Q)).extend x) := by
    rw [dunklOp_gaussJastrowPoly]
    exact integrable_norm_pow_mul_gaussJastrowPoly (by omega) hg P
      (MvPolynomial.dunklOp N (g : ℂ) i Q - MvPolynomial.X i * Q) 0 |>.congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  by_cases hg0 : g = 0
  · subst hg0
    refine hd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [hrel]; simp
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    have hsum_gen : ∀ s : Finset (Fin N), (∀ j ∈ s, j ≠ i) →
        Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
          ∑ j ∈ s, (g : ℂ) * (star ((gaussJastrowPoly N g P).extend x) *
            (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hjs ih =>
        have hterm := (integrable_invDiff_swap_gaussJastrowPoly hN hgpos
          (hs j (Finset.mem_insert_self j s)).symm P Q).const_mul (g : ℂ)
        have ih' := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
        exact (hterm.add ih').congr (Filter.Eventually.of_forall fun x ↦ by
          simp [Finset.sum_insert hjs])
    have hsum := hsum_gen (Finset.univ.erase i) fun j hj ↦ (Finset.mem_erase.mp hj).1
    refine (hd.add hsum).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change star ((gaussJastrowPoly N g P).extend x) *
          (dunklOp g i (gaussJastrowPoly N g Q)).extend x +
        ∑ j ∈ Finset.univ.erase i, (g : ℂ) * (star ((gaussJastrowPoly N g P).extend x) *
          (invDiffOp i j (swapOp i j (gaussJastrowPoly N g Q))).extend x) =
      star ((gaussJastrowPoly N g P).extend x) *
        (pderivOp i (gaussJastrowPoly N g Q)).extend x
    rw [hrel, RegFun.extend_add, RegFun.extend_smul, regFun_sum_extend_aux,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring

end
end Papers.arxiv_2603_21325
