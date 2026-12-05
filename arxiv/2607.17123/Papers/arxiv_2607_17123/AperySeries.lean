module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Papers.arxiv_2607_17123.AperyForms
public import Papers.arxiv_2607_17123.BeukersCriterion
public import Papers.arxiv_2607_17123.ModularParamT
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.LcmUpto
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal $t$-Series, Denominator Bounds, and Local Inverse for Apéry's Theorem

Formal inverse $q(t) \in t\mathbb{Z}[[t]]$ of `tSeriesZ`, formal $t$-series for Apéry's forms
$E$, $f$, and $H = E(f - \zeta(3))$ with rational denominator bounds, analytic-composition /
substitution bridge, local analytic inverse `qLocInv` of `tProdQ`, and $e^3 < (\sqrt{2} + 1)^4$.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Proof of Theorem 2.5 (lines 739, 743–748).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup Topology
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups NNReal PowerSeries

namespace Papers.arxiv_2607_17123

/-! ### 1. Formal Compositional Inverse `qSeriesZ` -/

/-- The integral formal compositional inverse `q(t) ∈ tℤ[[t]]` of `tSeriesZ`. -/
def qSeriesZ : PowerSeries ℤ := (tFormalCoordZ⁻¹).toPowerSeries

/-- Definitional equality for `qSeriesZ`. -/
theorem qSeriesZ_def : qSeriesZ = (tFormalCoordZ⁻¹).toPowerSeries := (rfl)

/-- The constant coefficient of `qSeriesZ` is `0`. -/
@[simp] theorem coeff_zero_qSeriesZ : qSeriesZ.coeff 0 = 0 := by
  rw [qSeriesZ_def, PowerSeries.coeff_zero_eq_constantCoeff,
    (tFormalCoordZ⁻¹).constantCoeff_toPowerSeries]

/-- The linear coefficient of `qSeriesZ` is `1`. -/
@[simp] theorem coeff_one_qSeriesZ : qSeriesZ.coeff 1 = 1 := by
  have h := (tFormalCoordZ⁻¹).val_linearCoeff
  rw [map_inv, show TauCeti.FormalCoordinate.linearCoeff tFormalCoordZ = 1 from by
    ext; simp [TauCeti.FormalCoordinate.val_linearCoeff], inv_one, Units.val_one] at h
  rw [qSeriesZ_def]; exact h.symm

/-- Right inverse identity `tSeriesZ.subst qSeriesZ = X`. -/
theorem tSeriesZ_subst_qSeriesZ : tSeriesZ.subst qSeriesZ = PowerSeries.X := by
  have h := tFormalCoordZ.toPowerSeries_mul_inv
  rwa [TauCeti.FormalCoordinate.toPowerSeries_mul, toPowerSeries_tFormalCoordZ] at h

/-- Left inverse identity `qSeriesZ.subst tSeriesZ = X`. -/
theorem qSeriesZ_subst_tSeriesZ : qSeriesZ.subst tSeriesZ = PowerSeries.X := by
  have h := tFormalCoordZ.toPowerSeries_inv_mul
  rwa [TauCeti.FormalCoordinate.toPowerSeries_mul, toPowerSeries_tFormalCoordZ] at h

/-! ### 2. Formal Power Series in $q$ and $t$, and Rational Denominator Bounds -/

/-- Formal `q`-series `∑_{n ≥ 1} (a_n / n^3) q^n ∈ ℚ[[q]]` of `aperyEichlerF`. -/
def aperyFSeriesQ : PowerSeries ℚ :=
  PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (aperyFCoeff n : ℚ) / (n : ℚ) ^ 3

/-- Definitional equality for `aperyFSeriesQ`. -/
theorem aperyFSeriesQ_def : aperyFSeriesQ =
    PowerSeries.mk fun n : ℕ ↦ if n = 0 then 0 else (aperyFCoeff n : ℚ) / (n : ℚ) ^ 3 := (rfl)

/-- Coefficient formula for `aperyFSeriesQ`. -/
@[simp] theorem coeff_aperyFSeriesQ (n : ℕ) :
    aperyFSeriesQ.coeff n = if n = 0 then 0 else (aperyFCoeff n : ℚ) / (n : ℚ) ^ 3 := by
  rw [aperyFSeriesQ_def, PowerSeries.coeff_mk]

/-- The constant coefficient of `aperyFSeriesQ` is `0`. -/
theorem coeff_zero_aperyFSeriesQ : aperyFSeriesQ.coeff 0 = 0 := by simp

/-- Formal `t`-series `E(q(t)) ∈ ℤ[[t]]`. -/
def aperyESeriesT : PowerSeries ℤ := aperyESeriesZ.subst qSeriesZ

/-- Definitional equality for `aperyESeriesT`. -/
theorem aperyESeriesT_def : aperyESeriesT = aperyESeriesZ.subst qSeriesZ := (rfl)

/-- Formal `t`-series `(E(q) * f(q))(q(t)) ∈ ℚ[[t]]`. -/
def aperyEfSeriesQ : PowerSeries ℚ :=
  (aperyESeriesZ.map (Int.castRingHom ℚ) * aperyFSeriesQ).subst (qSeriesZ.map (Int.castRingHom ℚ))

/-- Definitional equality for `aperyEfSeriesQ`. -/
theorem aperyEfSeriesQ_def : aperyEfSeriesQ =
    (aperyESeriesZ.map (Int.castRingHom ℚ) * aperyFSeriesQ).subst
      (qSeriesZ.map (Int.castRingHom ℚ)) := (rfl)

private lemma hasSubst_qSeriesZ : PowerSeries.HasSubst qSeriesZ :=
  .of_constantCoeff_zero' (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_qSeriesZ])

private lemma constantCoeff_qSeriesZ_map (S : Type*) [CommRing S] (φ : ℤ →+* S) :
    PowerSeries.constantCoeff (qSeriesZ.map φ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_qSeriesZ,
    map_zero]

private lemma hasSubst_qSeriesZ_map (S : Type*) [CommRing S] (φ : ℤ →+* S) :
    PowerSeries.HasSubst (qSeriesZ.map φ) :=
  .of_constantCoeff_zero' (constantCoeff_qSeriesZ_map S φ)

private lemma ps_map_subst {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : PowerSeries R} (ha : PowerSeries.HasSubst a) (f : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.subst a f) =
      PowerSeries.subst (PowerSeries.map φ a) (PowerSeries.map φ f) :=
  PowerSeries.map_subst ha f

private lemma ps_map_map {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    (f : R →+* S₁) (g : S₁ →+* S₂) (p : PowerSeries R) :
    PowerSeries.map g (PowerSeries.map f p) = PowerSeries.map (g.comp f) p :=
  MvPowerSeries.map_map f g p

/-- Factorization `aperyEfSeriesQ = (E(t) : ℚ[[t]]) * f(q(t))`. -/
theorem aperyEfSeriesQ_eq_mul :
    aperyEfSeriesQ =
      aperyESeriesT.map (Int.castRingHom ℚ) *
        aperyFSeriesQ.subst (qSeriesZ.map (Int.castRingHom ℚ)) := by
  rw [aperyEfSeriesQ_def, PowerSeries.subst_mul (hasSubst_qSeriesZ_map ℚ (Int.castRingHom ℚ)),
    aperyESeriesT_def, ps_map_subst _ hasSubst_qSeriesZ]

/-- Real power series `f₀(t) = (E * f)(q(t)) ∈ ℝ[[t]]` for Beukers' criterion. -/
def aperyF0SeriesR : PowerSeries ℝ := aperyEfSeriesQ.map (Rat.castHom ℝ)

/-- Definitional equality for `aperyF0SeriesR`. -/
theorem aperyF0SeriesR_def : aperyF0SeriesR = aperyEfSeriesQ.map (Rat.castHom ℝ) := (rfl)

/-- Real power series `f₁(t) = -E(t) ∈ ℝ[[t]]` for Beukers' criterion. -/
def aperyF1SeriesR : PowerSeries ℝ := -(aperyESeriesT.map (Int.castRingHom ℝ))

/-- Definitional equality for `aperyF1SeriesR`. -/
theorem aperyF1SeriesR_def : aperyF1SeriesR = -(aperyESeriesT.map (Int.castRingHom ℝ)) := (rfl)

/-- Complex power series `H(t) = (E * f)(q(t)) - ζ(3) * E(t) ∈ ℂ[[t]]`. -/
def aperyHSeriesC : PowerSeries ℂ :=
  aperyEfSeriesQ.map (Rat.castHom ℂ) -
    PowerSeries.C (riemannZeta 3) * aperyESeriesT.map (Int.castRingHom ℂ)

/-- Definitional equality for `aperyHSeriesC`. -/
theorem aperyHSeriesC_def : aperyHSeriesC = aperyEfSeriesQ.map (Rat.castHom ℂ) -
    PowerSeries.C (riemannZeta 3) * aperyESeriesT.map (Int.castRingHom ℂ) := (rfl)

/-- Real `tsum` representation `ζ(3) = ((∑' n : ℕ, (n : ℝ)⁻¹ ^ 3 : ℝ) : ℂ)`. -/
theorem riemannZeta_three_eq_ofReal_tsum :
    riemannZeta 3 = ((∑' n : ℕ, (n : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) := by
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)]
  have hr : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹ ^ 3) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).congr fun n ↦ by rw [one_div, inv_pow]
  rw [← Complex.ofRealHom_eq_coe,
    ← (hr.hasSum.map Complex.ofRealHom Complex.continuous_ofReal).tsum_eq]
  exact tsum_congr fun n ↦ by simp [one_div, inv_pow]

private lemma riemannZeta_three_im : (riemannZeta 3).im = 0 := by
  rw [riemannZeta_three_eq_ofReal_tsum, Complex.ofReal_im]

/-- `aperyHSeriesC` is the complexification of `aperyF0SeriesR + C (ζ(3).re) * aperyF1SeriesR`. -/
theorem aperyHSeriesC_eq_map :
    aperyHSeriesC =
      (aperyF0SeriesR + PowerSeries.C (riemannZeta 3).re * aperyF1SeriesR).map
        Complex.ofRealHom := by
  have hζ : ((riemannZeta 3).re : ℂ) = riemannZeta 3 := Complex.ext rfl riemannZeta_three_im.symm
  rw [aperyHSeriesC_def, aperyF0SeriesR_def, aperyF1SeriesR_def, map_add, map_mul, map_neg,
    PowerSeries.map_C, Complex.ofRealHom_eq_coe, hζ, ps_map_map,
    show Complex.ofRealHom.comp (Rat.castHom ℝ) = Rat.castHom ℂ from RingHom.ext fun q ↦ by simp,
    ps_map_map, show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
      RingHom.ext fun z ↦ by simp]
  ring

/-- Equality of radii of convergence between `aperyHSeriesC` and its real counterpart. -/
theorem aperyHSeriesC_radius_eq :
    aperyHSeriesC.radius =
      (aperyF0SeriesR + PowerSeries.C (riemannZeta 3).re * aperyF1SeriesR).radius := by
  rw [aperyHSeriesC_eq_map, PowerSeries.radius_map _ Complex.norm_real]

private lemma exists_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℚ)) : ∃ z : ℤ, ∑ i ∈ s, f i = (z : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z₁, hz₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨z₂, hz₂⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨z₁ + z₂, by rw [Finset.sum_insert ha, hz₁, hz₂]; push_cast; ring⟩

/-- For `n ≥ 1`, the `n`-th coefficient of `aperyF0SeriesR` is rational with denominator dividing
`1 ^ n * (Nat.lcmUpto n) ^ 3`. -/
theorem coeff_aperyF0SeriesR_den_dvd :
    ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, aperyF0SeriesR.coeff n = q ∧ q.den ∣ 1 ^ n * Nat.lcmUpto n ^ 3 := by
  intro n _
  refine ⟨aperyEfSeriesQ.coeff n, by simp [aperyF0SeriesR_def], ?_⟩
  rw [one_pow, one_mul]
  let L : ℕ := Nat.lcmUpto n
  have hF_int : ∀ m ≤ n, ∃ z : ℤ, (L : ℚ) ^ 3 * aperyFSeriesQ.coeff m = (z : ℚ) := fun m hmn ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨0, by simp⟩
    · obtain ⟨d, hd⟩ := Nat.dvd_lcmUpto (Nat.pos_of_ne_zero hm0) hmn
      refine ⟨aperyFCoeff m * (d : ℤ) ^ 3, ?_⟩
      rw [coeff_aperyFSeriesQ, ite_eq_right hm0, show (L : ℚ) = m * d by exact_mod_cast hd, mul_pow]
      push_cast; field_simp [Nat.cast_ne_zero.mpr hm0]
  let G : PowerSeries ℚ := aperyESeriesZ.map (Int.castRingHom ℚ) * aperyFSeriesQ
  have hG_int : ∀ k ≤ n, ∃ z : ℤ, (L : ℚ) ^ 3 * G.coeff k = (z : ℚ) := fun k hkn ↦ by
    rw [show (L : ℚ) ^ 3 * G.coeff k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (aperyECoeff p.1 : ℚ) * ((L : ℚ) ^ 3 * aperyFSeriesQ.coeff p.2) from by
      simp only [G, PowerSeries.coeff_mul, PowerSeries.coeff_map, Int.coe_castRingHom,
        aperyESeriesZ_def, PowerSeries.coeff_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring]
    refine exists_int_sum _ _ fun p hp ↦ ?_
    obtain ⟨z, hz⟩ := hF_int p.2
      (((Nat.le_add_left p.2 p.1).trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).le).trans
        hkn)
    exact ⟨aperyECoeff p.1 * z, by rw [hz]; push_cast; ring⟩
  have hsubst : aperyEfSeriesQ.coeff n * ((L ^ 3 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        ((L : ℚ) ^ 3 * G.coeff k) * (((qSeriesZ ^ k).coeff n : ℤ) : ℚ) := by
    rw [aperyEfSeriesQ_def, PowerSeries.coeff_subst_eq_sum_range _
      (constantCoeff_qSeriesZ_map ℚ (Int.castRingHom ℚ)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_eq_mul, ← map_pow, PowerSeries.coeff_map, Int.coe_castRingHom, Nat.cast_pow]; ring
  obtain ⟨m, hm⟩ := exists_int_sum (Finset.range (n + 1))
    (fun k ↦ ((L : ℚ) ^ 3 * G.coeff k) * (((qSeriesZ ^ k).coeff n : ℤ) : ℚ)) fun k hk ↦ by
      obtain ⟨z, hz⟩ := hG_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      exact ⟨z * (qSeriesZ ^ k).coeff n, by rw [hz]; push_cast; ring⟩
  rw [show aperyEfSeriesQ.coeff n = Rat.divInt m ((L ^ 3 : ℕ) : ℤ) from by
    rw [Rat.divInt_eq_div, Int.cast_natCast,
      eq_div_iff (Nat.cast_ne_zero.mpr (pow_ne_zero 3 (Nat.lcmUpto_ne_zero n))), hsubst.trans hm],
    ← Int.natCast_dvd_natCast]; exact Rat.den_dvd m ((L ^ 3 : ℕ) : ℤ)

/-- For `n ≥ 1`, the `n`-th coefficient of `aperyF1SeriesR` is an integer, so its denominator
divides `1 ^ n * (Nat.lcmUpto n) ^ 3`. -/
theorem coeff_aperyF1SeriesR_den_dvd :
    ∀ n : ℕ, 1 ≤ n →
      ∃ q : ℚ, aperyF1SeriesR.coeff n = q ∧ q.den ∣ 1 ^ n * Nat.lcmUpto n ^ 3 := fun n _ ↦
  ⟨((-(aperyESeriesT.coeff n) : ℤ) : ℚ), by simp [aperyF1SeriesR_def], by simp⟩

/-! ### 3. Analytic Composition Bridge and the Local Inverse `qLocInv` -/

private lemma mem_eball_ofReal_iff {z : ℂ} {r : ℝ} (hr : 0 < r) :
    z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) ↔ z ∈ Metric.ball (0 : ℂ) r := by
  rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]

private lemma iteratedDeriv_eval_trunc (fS : PowerSeries ℂ) (N i : ℕ) (hi : i ≤ N) :
    iteratedDeriv i (fun w : ℂ ↦ (fS.trunc (N + 1)).eval w) 0 =
      (i.factorial : ℂ) * fS.coeff i := by
  have heval : (fun w : ℂ ↦ (fS.trunc (N + 1)).eval w) =
      fun w ↦ ∑ j ∈ Finset.range (N + 1), fS.coeff j * w ^ j := by
    ext w; simpa using PowerSeries.eval₂_trunc_eq_sum_range w (RingHom.id ℂ) (N + 1) fS
  rw [heval, iteratedDeriv_fun_sum fun _ _ ↦ by fun_prop]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      iteratedDeriv i (fun w : ℂ ↦ fS.coeff j * w ^ j) 0 =
        if i = j then (j.factorial : ℂ) * fS.coeff j else 0 := fun j _ ↦ by
    rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero]; split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]

/-- Taylor coefficients of a composition `f ∘ q` at `0` with `q 0 = 0` match formal power series
substitution `fS.subst qS`. -/
theorem coeff_taylorMk_comp_eq_subst {f q : ℂ → ℂ} {fS qS : PowerSeries ℂ} {rf rq : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun k ↦ fS.coeff k) 0 rf)
    (hq : HasFPowerSeriesOnBall q (FormalMultilinearSeries.ofScalars ℂ fun k ↦ qS.coeff k) 0 rq)
    (hq0 : q 0 = 0) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f ∘ q) 0 = PowerSeries.coeff n (fS.subst qS) := by
  let P : Polynomial ℂ := fS.trunc (n + 1)
  let rem : ℂ → ℂ := fun w ↦ f w - P.eval w
  have heval : (fun w : ℂ ↦ P.eval w) =
      fun w ↦ ∑ j ∈ Finset.range (n + 1), fS.coeff j * w ^ j := by
    ext w; simpa [P] using PowerSeries.eval₂_trunc_eq_sum_range w (RingHom.id ℂ) (n + 1) fS
  have hP_an : AnalyticAt ℂ (fun w ↦ P.eval w) 0 := by
    rw [heval]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (analyticAt_id.pow j)
  have hrem_an : AnalyticAt ℂ rem 0 := hf.analyticAt.sub hP_an
  have hord_rem : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt rem 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hrem_an).mpr fun i hi ↦ by
      have hfi := PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall hf i
      rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))] at hfi
      rw [show rem = fun w ↦ f w - P.eval w from rfl,
        iteratedDeriv_fun_sub hf.analyticAt.contDiffAt hP_an.contDiffAt, hfi,
        iteratedDeriv_eval_trunc fS n i (Nat.lt_succ_iff.mp hi), sub_self]
  have hord_q : (1 : ℕ∞) ≤ analyticOrderAt (fun t ↦ q t - q 0) 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hq.analyticAt.sub analyticAt_const)).mpr
      fun i hi ↦ by obtain rfl := Nat.lt_one_iff.mp hi; simp
  have hord_comp : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (rem ∘ q) 0 := by
    have hcomp := (hq0.symm ▸ hrem_an).analyticOrderAt_comp hq.analyticAt
    rw [hq0] at hcomp; rw [hcomp]
    simpa [hq0] using mul_le_mul' hord_rem hord_q
  have hderiv_split : iteratedDeriv n (f ∘ q) 0 = iteratedDeriv n (fun t ↦ P.eval (q t)) 0 := by
    have hPq_an : AnalyticAt ℂ (fun t ↦ P.eval (q t)) 0 := hP_an.comp_of_eq hq.analyticAt hq0
    have hremq_an : AnalyticAt ℂ (fun t ↦ rem (q t)) 0 := hrem_an.comp_of_eq hq.analyticAt hq0
    have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hremq_an).mp hord_comp n
      (Nat.lt_succ_self n)
    rw [show f ∘ q = fun t ↦ P.eval (q t) + rem (q t) from by ext t; simp [rem],
      iteratedDeriv_fun_add hPq_an.contDiffAt hremq_an.contDiffAt, hzero, add_zero]
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
  have hr₀_posR : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_pos
  have hqS_disc : qS.OnOpenDisc (r₀ : ℝ) := PowerSeries.onOpenDisc_of_le_radius <| by
    rw [ENNReal.ofReal_coe_nnreal]
    exact hr₀_lt.le.trans (by simpa [PowerSeries.radius_eq_radius_ofScalars ℂ qS] using hq.r_le)
  have hq_eval : ∀ t ∈ Metric.ball (0 : ℂ) (r₀ : ℝ), q t = qS.evalAt t := fun t ht ↦ by
    have ht_eb : t ∈ Metric.eball (0 : ℂ) rq := by
      have h1 := (mem_eball_ofReal_iff hr₀_posR).mpr ht
      rw [ENNReal.ofReal_coe_nnreal] at h1; exact lt_trans h1 hr₀_lt
    exact (by simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hq.hasSum (by simpa using ht_eb) :
        HasSum (fun k ↦ qS.coeff k * t ^ k) (q t)).unique (by
      convert hqS_disc.hasSum_evalAt (by simpa [Metric.mem_ball, dist_zero_right] using ht) using 2)
  let G : PowerSeries ℂ := ∑ k ∈ Finset.range (n + 1), PowerSeries.C (fS.coeff k) * qS ^ k
  have hq_pow_eval : ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℂ) (r₀ : ℝ),
      (qS ^ k).evalAt t = (qS.evalAt t) ^ k := fun k t ht ↦ by
    have ht_n : ‖t‖ < (r₀ : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using ht
    induction k with
    | zero => simp [PowerSeries.evalAt_one]
    | succ k ih => rw [pow_succ, (hqS_disc.pow k).evalAt_mul hqS_disc ht_n, ih, pow_succ]
  have hG_ev : G.evalAt =ᶠ[𝓝 (0 : ℂ)] fun t ↦ P.eval (q t) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr₀_posR) fun t ht ↦ ?_
    have ht_n : ‖t‖ < (r₀ : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using ht
    dsimp only; rw [congrFun heval (q t), hq_eval t ht, PowerSeries.OnOpenDisc.evalAt_sum
      (Finset.range (n + 1)) (fun k _ ↦ (PowerSeries.onOpenDisc_C _).mul (hqS_disc.pow k)) ht_n]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(PowerSeries.onOpenDisc_C (fS.coeff k)).evalAt_mul (hqS_disc.pow k) ht_n,
        PowerSeries.evalAt_C, hq_pow_eval k t ht]; rfl
  have hqS0 : PowerSeries.constantCoeff qS = 0 := by
    have h0 := PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall hq 0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_mul, hq0] at h0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← h0]
  rw [hderiv_split, hG_ev.symm.iteratedDeriv_eq n,
    PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall
      (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hr₀_posR
        (PowerSeries.OnOpenDisc.sum fun k _ ↦ (PowerSeries.onOpenDisc_C _).mul (hqS_disc.pow k)))
      n,
    PowerSeries.coeff_subst_eq_sum_range fS hqS0 n]
  simp [map_sum, PowerSeries.coeff_C_mul]

/-- The derivative of `tProdQ` at `0` is `1`. -/
theorem deriv_tProdQ_zero : deriv tProdQ 0 = 1 := by
  simpa using PowerSeries.coeff_taylorMk_eq_of_hasFPowerSeriesOnBall hasFPowerSeriesOnBall_tProdQ 1

/-- Local analytic inverse `q = qLocInv t` of `tProdQ` near `0`. -/
def qLocInv : ℂ → ℂ :=
  hasFPowerSeriesOnBall_tProdQ.analyticAt.hasStrictDerivAt.localInverse
    tProdQ (deriv tProdQ 0) 0 (by rw [deriv_tProdQ_zero]; exact one_ne_zero)

/-- `qLocInv 0 = 0`. -/
theorem qLocInv_zero : qLocInv 0 = 0 := by
  simpa [qLocInv, HasStrictDerivAt.localInverse, tProdQ_zero] using
    HasStrictFDerivAt.localInverse_apply_image
      (hasFPowerSeriesOnBall_tProdQ.analyticAt.hasStrictDerivAt.hasStrictFDerivAt_equiv
        (by rw [deriv_tProdQ_zero]; exact one_ne_zero))

/-- `qLocInv` is analytic at `0`. -/
theorem analyticAt_qLocInv_zero : AnalyticAt ℂ qLocInv 0 := by
  simpa [qLocInv, tProdQ_zero] using
    hasFPowerSeriesOnBall_tProdQ.analyticAt.analyticAt_localInverse
      (by rw [deriv_tProdQ_zero]; exact one_ne_zero)

/-- Existence of an open ball `Metric.ball 0 r₀` (`0 < r₀ ≤ 1`) on which `qLocInv` is analytic,
maps into `Metric.ball 0 1`, satisfies `tProdQ (qLocInv t) = t`, and is a left inverse of
`tProdQ` on a smaller ball `Metric.ball 0 δ`. -/
theorem exists_ball_qLocInv :
    ∃ r₀ > 0, r₀ ≤ 1 ∧ AnalyticOnNhd ℂ qLocInv (Metric.ball 0 r₀) ∧
      (∀ t ∈ Metric.ball 0 r₀, ‖qLocInv t‖ < 1 ∧ tProdQ (qLocInv t) = t) ∧
      (∃ δ > 0, δ ≤ 1 ∧ ∀ q ∈ Metric.ball 0 δ, qLocInv (tProdQ q) = q) := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖qLocInv t‖ < 1 :=
    analyticAt_qLocInv_zero.continuousAt.norm.eventually
      (gt_mem_nhds (by dsimp only; rw [qLocInv_zero, norm_zero]; exact one_pos))
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), tProdQ (qLocInv t) = t := by
    simpa [qLocInv, tProdQ_zero] using
      hasFPowerSeriesOnBall_tProdQ.analyticAt.hasStrictDerivAt.eventually_right_inverse
        (by rw [deriv_tProdQ_zero]; exact one_ne_zero)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.mem_nhds_iff.mp (analyticAt_qLocInv_zero.eventually_analyticAt.and (h1.and h2))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp
    (hasFPowerSeriesOnBall_tProdQ.analyticAt.hasStrictDerivAt.eventually_left_inverse
      (by rw [deriv_tProdQ_zero]; exact one_ne_zero))
  refine ⟨min r₁ 1, lt_min hr₁_pos one_pos, min_le_right _ _,
    fun t ht ↦ (hr₁ (Metric.ball_subset_ball (min_le_left _ _) ht)).1,
    fun t ht ↦ (hr₁ (Metric.ball_subset_ball (min_le_left _ _) ht)).2,
    ⟨min δ₁ 1, lt_min hδ₁_pos one_pos, min_le_right _ _, fun q hq ↦
      hδ₁ (Metric.ball_subset_ball (min_le_left _ _) hq)⟩⟩

private lemma hasFPowerSeriesOnBall_qLocInv :
    ∃ r₀ > 0, HasFPowerSeriesOnBall qLocInv
      (FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n qLocInv 0) 0 (ENNReal.ofReal r₀) := by
  obtain ⟨r₀, hr₀_pos, _, han, _, _⟩ := exists_ball_qLocInv
  let Q : PowerSeries ℂ :=
    PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n qLocInv 0
  have hdisc : Q.OnOpenDisc r₀ :=
    PowerSeries.onOpenDisc_of_le_radius (PowerSeries.le_radius_taylorMk hr₀_pos han)
  have heq : ∀ y ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₀), Q.evalAt y = qLocInv y := fun y hy ↦
    (hdisc.hasSum_evalAt (by simpa [Metric.mem_ball, dist_zero_right] using
      (mem_eball_ofReal_iff hr₀_pos).mp hy)).unique
      ((PowerSeries.hasSum_taylorMk han ((mem_eball_ofReal_iff hr₀_pos).mp hy)).congr_fun
        fun n ↦ by simp [Q, smul_eq_mul])
  refine ⟨r₀, hr₀_pos, ?_⟩
  convert (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc hr₀_pos hdisc).congr
    fun {y} hy ↦ heq y (by simpa [Metric.mem_eball] using hy) using 2
  ext n; simp [Q]

/-- The Maclaurin coefficients of `qLocInv` at `0` equal those of `qSeriesZ`. -/
theorem coeff_taylorMk_qLocInv_eq (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n qLocInv 0 = (qSeriesZ.coeff n : ℂ) := by
  obtain ⟨r₀, _, hfps_q⟩ := hasFPowerSeriesOnBall_qLocInv
  let Q : PowerSeries ℂ :=
    PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k qLocInv 0
  have hfps_t : HasFPowerSeriesOnBall tProdQ
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (tSeriesZ.map (Int.castRingHom ℂ)).coeff k)
      0 1 := by convert hasFPowerSeriesOnBall_tProdQ using 2; ext m; simp
  have hcomp := coeff_taylorMk_comp_eq_subst hfps_t
    (by simpa [Q] using hfps_q :
      HasFPowerSeriesOnBall qLocInv (FormalMultilinearSeries.ofScalars ℂ fun k ↦ Q.coeff k)
        0 (ENNReal.ofReal r₀)) qLocInv_zero
  obtain ⟨r₁, hr₁_pos, _, _, hright, _⟩ := exists_ball_qLocInv
  have hev : (tProdQ ∘ qLocInv) =ᶠ[𝓝 (0 : ℂ)] id :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hr₁_pos) fun t ht ↦ (hright t ht).2
  have hsubst_eq_X : (tSeriesZ.map (Int.castRingHom ℂ)).subst Q = PowerSeries.X := by
    ext k; rw [← hcomp k, hev.iteratedDeriv_eq k, iteratedDeriv_id]
    rcases k with _ | _ | k <;> simp [PowerSeries.coeff_X]
  have hunit : IsUnit ((tSeriesZ.map (Int.castRingHom ℂ)).coeff 1) := by simp
  have ht0 : PowerSeries.constantCoeff (tSeriesZ.map (Int.castRingHom ℂ)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp
  have hinv_eq : Q = (tSeriesZ.map (Int.castRingHom ℂ)).substInvOfIsUnit hunit :=
    PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ ht0 hunit (.of_constantCoeff_zero' <| by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Q, qLocInv_zero]) hsubst_eq_X
  have hmap_inv : qSeriesZ.map (Int.castRingHom ℂ) =
      (tSeriesZ.map (Int.castRingHom ℂ)).substInvOfIsUnit hunit := by
    refine PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ ht0 hunit
      (hasSubst_qSeriesZ_map ℂ (Int.castRingHom ℂ)) ?_
    rw [← ps_map_subst (Int.castRingHom ℂ) hasSubst_qSeriesZ, tSeriesZ_subst_qSeriesZ,
      PowerSeries.map_X]
  simpa [Q] using congrArg (fun S : PowerSeries ℂ ↦ S.coeff n) (hinv_eq.trans hmap_inv.symm)

/-- Analytic `q`-series `aperyEQ q = ∑' n, (aperyECoeff n : ℂ) * q ^ n` on `‖q‖ < 1`. -/
def aperyEQ (q : ℂ) : ℂ := ∑' n : ℕ, (aperyECoeff n : ℂ) * q ^ n

/-- Definitional equality for `aperyEQ`. -/
theorem aperyEQ_def (q : ℂ) : aperyEQ q = ∑' n : ℕ, (aperyECoeff n : ℂ) * q ^ n := (rfl)

/-- Analytic `q`-series `aperyEichlerFQ q = ∑' n, (aperyFSeriesQ.coeff n : ℂ) * q ^ n`. -/
def aperyEichlerFQ (q : ℂ) : ℂ := ∑' n : ℕ, ((aperyFSeriesQ.coeff n : ℚ) : ℂ) * q ^ n

/-- Definitional equality for `aperyEichlerFQ`. -/
theorem aperyEichlerFQ_def (q : ℂ) :
    aperyEichlerFQ q = ∑' n : ℕ, ((aperyFSeriesQ.coeff n : ℚ) : ℂ) * q ^ n := (rfl)

/-- Analytic `q`-series `aperyHQ q = aperyEQ q * (aperyEichlerFQ q - ζ(3))` on `‖q‖ < 1`. -/
def aperyHQ (q : ℂ) : ℂ := aperyEQ q * (aperyEichlerFQ q - riemannZeta 3)

/-- Definitional equality for `aperyHQ`. -/
theorem aperyHQ_def (q : ℂ) : aperyHQ q = aperyEQ q * (aperyEichlerFQ q - riemannZeta 3) := (rfl)

private lemma one_mem_strictPeriods_six :
    (1 : ℝ) ∈ ((Gamma0 6).map (mapGL ℝ)).strictPeriods :=
  TauCeti.one_mem_strictPeriods_Gamma0_map 6

/-- On `ℍ`, `aperyEQ (qParam 1 τ) = aperyE τ`. -/
theorem aperyEQ_qParam (τ : ℍ) : aperyEQ (Function.Periodic.qParam 1 τ) = aperyE τ := by
  rw [aperyEQ_def, ((ModularForm.hasSum_qExpansion aperyE one_pos one_mem_strictPeriods_six
    τ).congr_fun fun n ↦ by rw [qExpansion_aperyE_eq, PowerSeries.coeff_map, Int.coe_castRingHom,
      aperyESeriesZ_def, PowerSeries.coeff_mk]).tsum_eq]

/-- On `ℍ`, `aperyEichlerFQ (qParam 1 τ) = aperyEichlerF τ`. -/
theorem aperyEichlerFQ_qParam (τ : ℍ) :
    aperyEichlerFQ (Function.Periodic.qParam 1 τ) = aperyEichlerF τ := by
  have hs := TauCeti.hasSum_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex aperyF one_mem_strictPeriods_six)
    (ModularFormClass.holo aperyF) (ModularFormClass.bdd_at_infty aperyF) 3 τ
  rw [aperyEichlerFQ_def, (hs.congr_fun fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [qExpansion_aperyF_coeff, coeff_aperyFSeriesQ, ite_eq_right hn,
        Complex.ofReal_one, one_div]; push_cast; ring).tsum_eq, aperyEichlerF_def]

/-- On `ℍ`, `aperyHQ (qParam 1 τ) = aperyH τ`. -/
theorem aperyHQ_qParam (τ : ℍ) : aperyHQ (Function.Periodic.qParam 1 τ) = aperyH τ := by
  rw [aperyHQ_def, aperyEQ_qParam, aperyEichlerFQ_qParam, aperyH_def]

private lemma tendsto_norm_qExpansion_mul_pow {k : ℤ}
    (f : ModularForm ((Gamma0 6).map (mapGL ℝ)) k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ * r ^ n) atTop (𝓝 0) := by
  have hnorm : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
  have ht := (UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_six)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)
      hnorm).summable.tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  exact ht.congr fun n ↦ by rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]

private lemma onOpenDisc_aperyESeriesC :
    (aperyESeriesZ.map (Int.castRingHom ℂ)).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]; intro r hr0 hr1; rw [PowerSeries.isRestricted_iff']
  exact (tendsto_norm_qExpansion_mul_pow aperyE hr0 hr1).congr fun n ↦ by
    simp [aperyESeriesZ_def, qExpansion_aperyE_eq]

private lemma onOpenDisc_aperyFSeriesC :
    (aperyFSeriesQ.map (Rat.castHom ℂ)).OnOpenDisc 1 := by
  rw [PowerSeries.onOpenDisc_iff]; intro r hr0 hr1; rw [PowerSeries.isRestricted_iff']
  have htend : Tendsto (fun n : ℕ ↦ ‖(aperyFCoeff n : ℂ)‖ * r ^ n) atTop (𝓝 0) :=
    (tendsto_norm_qExpansion_mul_pow aperyF hr0 hr1).congr fun n ↦ by simp [qExpansion_aperyF_coeff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ by positivity) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)
    rw [PowerSeries.coeff_map, Rat.coe_castHom, coeff_aperyFSeriesQ, ite_eq_right hn]
    push_cast; rw [norm_div, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) hn1) (by positivity)

private lemma hasFPowerSeriesOnBall_tsum_of_onOpenDisc {S : PowerSeries ℂ}
    (hS : S.OnOpenDisc 1) {f : ℂ → ℂ} (hf : ∀ q, f q = ∑' n : ℕ, S.coeff n * q ^ n) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ fun n ↦ S.coeff n) 0 1 := by
  rw [show f = S.evalAt from funext fun q ↦ by simp [hf, PowerSeries.evalAt_def],
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
  exact PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc zero_lt_one hS

/-- `aperyEQ` has the power series of `aperyESeriesZ` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_aperyEQ :
    HasFPowerSeriesOnBall aperyEQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (aperyECoeff n : ℂ)) 0 1 := by
  convert (hasFPowerSeriesOnBall_tsum_of_onOpenDisc (f := aperyEQ) onOpenDisc_aperyESeriesC
    fun q ↦ by simp [aperyEQ_def, aperyESeriesZ_def]) using 2
  ext n; simp [aperyESeriesZ_def]

/-- `aperyEichlerFQ` has the power series `aperyFSeriesQ` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_aperyEichlerFQ :
    HasFPowerSeriesOnBall aperyEichlerFQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((aperyFSeriesQ.coeff n : ℚ) : ℂ)) 0 1 := by
  convert (hasFPowerSeriesOnBall_tsum_of_onOpenDisc (f := aperyEichlerFQ) onOpenDisc_aperyFSeriesC
    fun q ↦ by simp [aperyEichlerFQ_def]) using 2
  ext n; simp

/-- `aperyEQ` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_aperyEQ : AnalyticOnNhd ℂ aperyEQ (Metric.ball 0 1) := fun _ hq ↦
  hasFPowerSeriesOnBall_aperyEQ.analyticAt_of_mem
    (by simpa using (mem_eball_ofReal_iff zero_lt_one).mpr hq)

/-- `aperyEichlerFQ` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_aperyEichlerFQ : AnalyticOnNhd ℂ aperyEichlerFQ (Metric.ball 0 1) :=
  fun _ hq ↦ hasFPowerSeriesOnBall_aperyEichlerFQ.analyticAt_of_mem
    (by simpa using (mem_eball_ofReal_iff zero_lt_one).mpr hq)

/-- `aperyHQ` is analytic on `Metric.ball 0 1`. -/
theorem analyticOnNhd_aperyHQ : AnalyticOnNhd ℂ aperyHQ (Metric.ball 0 1) :=
  analyticOnNhd_aperyEQ.mul (analyticOnNhd_aperyEichlerFQ.sub analyticOnNhd_const)

private def aperyHQSeriesC : PowerSeries ℂ :=
  aperyESeriesZ.map (Int.castRingHom ℂ) *
    (aperyFSeriesQ.map (Rat.castHom ℂ) - PowerSeries.C (riemannZeta 3))

/-- `aperyHQ` has its explicit `q`-series on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_aperyHQ :
    HasFPowerSeriesOnBall aperyHQ
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦
        (aperyESeriesZ.map (Int.castRingHom ℂ) *
          (aperyFSeriesQ.map (Rat.castHom ℂ) - PowerSeries.C (riemannZeta 3))).coeff n)
      0 1 := by
  have hdisc : aperyHQSeriesC.OnOpenDisc 1 :=
    onOpenDisc_aperyESeriesC.mul (onOpenDisc_aperyFSeriesC.sub (PowerSeries.onOpenDisc_C _))
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
  refine (PowerSeries.hasFPowerSeriesOnBall_evalAt_of_onOpenDisc zero_lt_one hdisc).congr
    fun {q} hq ↦ ?_
  have hqn : ‖q‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      (mem_eball_ofReal_iff zero_lt_one).mp (by simpa [Metric.mem_eball] using hq)
  rw [aperyHQ_def, aperyHQSeriesC, onOpenDisc_aperyESeriesC.evalAt_mul
    (onOpenDisc_aperyFSeriesC.sub (PowerSeries.onOpenDisc_C _)) hqn,
    sub_eq_add_neg _ (PowerSeries.C (riemannZeta 3)),
    onOpenDisc_aperyFSeriesC.evalAt_add (PowerSeries.onOpenDisc_C _).neg hqn,
    PowerSeries.evalAt_neg, PowerSeries.evalAt_C, ← sub_eq_add_neg]
  congr 1 <;> simp [aperyEQ_def, aperyEichlerFQ_def, PowerSeries.evalAt_def, aperyESeriesZ_def]

/-- The Maclaurin coefficients of `aperyHQ ∘ qLocInv` at `0` equal those of `aperyHSeriesC`. -/
theorem coeff_taylorMk_aperyHQ_comp_qLocInv (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (aperyHQ ∘ qLocInv) 0 = aperyHSeriesC.coeff n := by
  obtain ⟨r₀, _, hfps_q⟩ := hasFPowerSeriesOnBall_qLocInv
  let Q : PowerSeries ℂ :=
    PowerSeries.mk fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k qLocInv 0
  have hcomp := coeff_taylorMk_comp_eq_subst hasFPowerSeriesOnBall_aperyHQ
    (by simpa [Q] using hfps_q :
      HasFPowerSeriesOnBall qLocInv (FormalMultilinearSeries.ofScalars ℂ fun k ↦ Q.coeff k)
        0 (ENNReal.ofReal r₀)) qLocInv_zero n
  rw [show Q = qSeriesZ.map (Int.castRingHom ℂ) from by ext k; simp [Q, coeff_taylorMk_qLocInv_eq]]
    at hcomp
  have hint_qc : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext fun z ↦ by simp
  have hq_map : qSeriesZ.map (Int.castRingHom ℂ) =
      (qSeriesZ.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ) := by rw [ps_map_map, hint_qc]
  have hsubst_eq :
      PowerSeries.subst (qSeriesZ.map (Int.castRingHom ℂ)) aperyHQSeriesC = aperyHSeriesC := by
    have hq_subst := hasSubst_qSeriesZ_map ℂ (Int.castRingHom ℂ)
    rw [aperyHQSeriesC, mul_sub, PowerSeries.subst_sub hq_subst,
      show aperyESeriesZ.map (Int.castRingHom ℂ) * aperyFSeriesQ.map (Rat.castHom ℂ) =
        (aperyESeriesZ.map (Int.castRingHom ℚ) * aperyFSeriesQ).map (Rat.castHom ℂ) by
        rw [map_mul, ps_map_map, hint_qc],
      hq_map, ← ps_map_subst _ (hasSubst_qSeriesZ_map ℚ (Int.castRingHom ℚ)),
      ← hq_map, PowerSeries.subst_mul hq_subst, PowerSeries.subst_C,
      ← ps_map_subst _ hasSubst_qSeriesZ, ← aperyEfSeriesQ_def, ← aperyESeriesT_def,
      aperyHSeriesC_def]
    dsimp only [PowerSeries.C]; ring
  rw [hcomp, ← aperyHQSeriesC]; exact congrArg (fun S : PowerSeries ℂ ↦ S.coeff n) hsubst_eq

/-- On any ball `Metric.ball 0 r₀` (`0 < r₀ ≤ 1`) where `qLocInv` is analytic and maps into
`Metric.ball 0 1`, `aperyHSeriesC` converges to `aperyHQ (qLocInv t)`. -/
theorem hasSum_aperyHSeriesC_of_mem_ball {r₀ : ℝ}
    (han : AnalyticOnNhd ℂ qLocInv (Metric.ball 0 r₀))
    (hb : ∀ t ∈ Metric.ball 0 r₀, ‖qLocInv t‖ < 1) {t : ℂ} (ht : t ∈ Metric.ball 0 r₀) :
    HasSum (fun n : ℕ ↦ aperyHSeriesC.coeff n * t ^ n) (aperyHQ (qLocInv t)) :=
  (PowerSeries.hasSum_taylorMk (analyticOnNhd_aperyHQ.comp han fun z hz ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using hb z hz) ht).congr_fun fun n ↦ by
      rw [PowerSeries.coeff_mk, coeff_taylorMk_aperyHQ_comp_qLocInv]

/-- Existence of a small disc `Metric.ball 0 r₀` (`0 < r₀ ≤ 1`) on which `aperyHQ ∘ qLocInv` is
analytic and represented by `aperyHSeriesC`. -/
theorem exists_ball_hasSum_aperyHSeriesC :
    ∃ r₀ > 0, r₀ ≤ 1 ∧ AnalyticOnNhd ℂ (aperyHQ ∘ qLocInv) (Metric.ball 0 r₀) ∧
      (∀ t ∈ Metric.ball 0 r₀, ‖qLocInv t‖ < 1 ∧ tProdQ (qLocInv t) = t ∧
        HasSum (fun n : ℕ ↦ aperyHSeriesC.coeff n * t ^ n) (aperyHQ (qLocInv t))) := by
  obtain ⟨r₀, hr₀_pos, hr₀_le, han, hball, _⟩ := exists_ball_qLocInv
  exact ⟨r₀, hr₀_pos, hr₀_le, analyticOnNhd_aperyHQ.comp han fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using (hball z hz).1,
    fun t ht ↦ ⟨(hball t ht).1, (hball t ht).2,
      hasSum_aperyHSeriesC_of_mem_ball han (fun z hz ↦ (hball z hz).1) ht⟩⟩

/-! ### 4. Numerical Inequality $e^3 < (\sqrt{2} + 1)^4$ -/

/-- Numerical threshold inequality `Real.exp 3 < (Real.sqrt 2 + 1) ^ 4` for Beukers' criterion. -/
theorem exp_three_lt_tauOne_val : Real.exp 3 < (Real.sqrt 2 + 1) ^ 4 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hexp3 : Real.exp 3 < 27 := by
    rw [show Real.exp 3 = Real.exp 1 ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    linarith [pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 3 ≠ 0)]
  have hpow4 : (Real.sqrt 2 + 1) ^ 4 = 17 + 12 * Real.sqrt 2 := by
    linear_combination (Real.sqrt 2 ^ 2 + 4 * Real.sqrt 2 + 8) * Real.sq_sqrt zero_le_two
  linarith

end Papers.arxiv_2607_17123
