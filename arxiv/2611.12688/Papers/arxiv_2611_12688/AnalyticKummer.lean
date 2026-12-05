module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.ExactDiscreteSolutions
public import Papers.arxiv_2611_12688.ExactSolutions
public import Papers.arxiv_2611_12688.HypergeometricExamples
public import Papers.arxiv_2611_12688.LaplaceTable
public import Papers.arxiv_2611_12688.RemainderAndStokes
public import Papers.arxiv_2611_12688.ThetaIdentities

import PaperLib.Analysis.QCalculus.Basic
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Analytic $q$-Kummer Resummations and `ySol*` Identifications (§10)

This module formalizes the first part of §10 of `arXiv:2611.12688v1`
("Second-Order Linear $q$-Difference Equations" by Daniel Meikle and Adri Olde Daalhuis):

- Identifies `uKumMeromE`, `uKumMeromTheta`, and `uKumMeromDiscrete` with `Defs.lean`'s
  meromorphic-continuation definitions `uKumE`, `uKumTheta`, and `uKumDiscrete`
  (`\eqref{2phi0BorelLaplaceK}`, `\eqref{2phi0BorelLaplaceL}`).
- Proves exact scaling identities `uKumMerom*_eq_ySol*` / `uKum*_eq_ySol*` and second-order
  $q$-difference equations `uKumMerom*_satisfies_q_difference` / `uKum*_satisfies_q_difference`.
- Proves the global meromorphic identifications `qBorelMerom_zero_eq_qPochhammerInf_div` and
  `qBorelMerom_zero_zero_eq_inv_qPochhammerInf`, the full Table 1 Pair (8) transforms
  `qLaplaceE_qPochhammerInf_div` and `qLaplaceTheta_qPochhammerInf_div`, and the terminating
  polynomial specializations $a = q^{-N}$.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory QCalculus TauCeti
open scoped BigOperators Topology

section Helpers

private lemma q_norm_lt_one_ak {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_ak {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma one_sub_qpow_succ_ne_zero_ak {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun h0 ↦ by
  have hp : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hp
  exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne hp

private lemma integral_Ioi_comp_mul_ak {a : ℝ} (ha : 0 < a) (F : ℝ → ℂ) :
    ∫ u in Set.Ioi (0 : ℝ), F u = ∫ t in Set.Ioi (0 : ℝ), a • F (a * t) := by
  have him : (a * ·) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ mul_pos ha ht,
      fun hu ↦ ⟨a⁻¹ * u, mul_pos (inv_pos.mpr ha) hu, by field_simp [ha.ne']⟩⟩
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ a * x) a (Set.Ioi (0 : ℝ)) t := fun t _ ↦ by
    have hd := ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    simpa only [mul_one] using hd
  have hinj : Set.InjOn (fun x : ℝ ↦ a * x) (Set.Ioi (0 : ℝ)) := fun _ _ _ _ h ↦
    mul_left_cancel₀ ha.ne' h
  conv_lhs => rw [← him, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [abs_of_pos ha]

end Helpers

section UKumMerom

/-- Meromorphic-continuation $q$-Kummer $E$-resummation $\mathrm{U}_{q,E}(a, b; x)$ using
`qBorelMerom` for ${}_2\phi_1(a, b; 0; q, -t)$ (`\eqref{2phi0BorelLaplaceK}`). -/
noncomputable def uKumMeromE (q : ℝ) (a b x : ℂ) : ℂ :=
  qLaplaceE q
    (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x

/-- Defining formula for `uKumMeromE`. -/
theorem uKumMeromE_def (q : ℝ) (a b x : ℂ) :
    uKumMeromE q a b x =
      qLaplaceE q
        (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x := by
  unfold uKumMeromE; rfl

/-- Exact equality `uKumMeromE = uKumE`. -/
theorem uKumMeromE_eq_uKumE (q : ℝ) (a b x : ℂ) :
    uKumMeromE q a b x = uKumE q a b x := by
  rw [uKumMeromE_def, uKumE_def]

/-- Meromorphic-continuation $q$-Kummer $\theta$-resummation $\mathrm{U}_{q,\theta}(a, b; x)$
using `qBorelMerom` for ${}_2\phi_1(a, b; 0; q, -t)$ (`\eqref{2phi0BorelLaplaceK}`). -/
noncomputable def uKumMeromTheta (q : ℝ) (a b x : ℂ) : ℂ :=
  qLaplaceTheta q
    (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x

/-- Defining formula for `uKumMeromTheta`. -/
theorem uKumMeromTheta_def (q : ℝ) (a b x : ℂ) :
    uKumMeromTheta q a b x =
      qLaplaceTheta q
        (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x := by
  unfold uKumMeromTheta; rfl

/-- Exact equality `uKumMeromTheta = uKumTheta`. -/
theorem uKumMeromTheta_eq_uKumTheta (q : ℝ) (a b x : ℂ) :
    uKumMeromTheta q a b x = uKumTheta q a b x := by
  rw [uKumMeromTheta_def, uKumTheta_def]

/-- Meromorphic-continuation $q$-Kummer discrete $\lambda$-resummation
$\mathrm{U}_{q,\lambda}^{\mathrm{merom}}(a, b; x)$ using `qBorelMerom`
(`\eqref{2phi0BorelLaplaceL}`). -/
noncomputable def uKumMeromDiscrete (q : ℝ) (lam a b x : ℂ) : ℂ :=
  qLaplaceDiscrete q lam
    (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x

/-- Defining formula for `uKumMeromDiscrete`. -/
theorem uKumMeromDiscrete_def (q : ℝ) (lam a b x : ℂ) :
    uKumMeromDiscrete q lam a b x =
      qLaplaceDiscrete q lam
        (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ))) x := by
  unfold uKumMeromDiscrete; rfl

/-- Exact equality `uKumMeromDiscrete = uKumDiscrete`. -/
theorem uKumMeromDiscrete_eq_uKumDiscrete (q : ℝ) (lam a b x : ℂ) :
    uKumMeromDiscrete q lam a b x = uKumDiscrete q lam a b x := by
  rw [uKumMeromDiscrete_def, uKumDiscrete_def]

private lemma uKumMeromE_eq_ySolE_aux {q : ℝ} (hq0 : 0 < q) (a b z : ℂ) :
    uKumMeromE q a b ((q : ℂ) * z) =
      ySolE q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z := by
  have hq_ne := q_ne_zero_ak hq0
  rw [uKumMeromE_def, ySolE_def, qLaplaceE_def, qLaplaceE_def]
  conv_lhs => rw [integral_Ioi_comp_mul_ak hq0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
  rw [Complex.real_smul]; push_cast
  rw [mul_div_cancel_left₀ _ hq_ne, mul_div_mul_left _ _ hq_ne]
  field_simp [hq_ne, ht0]

private lemma uKumMeromTheta_eq_ySolTheta_aux {q : ℝ} (hq0 : 0 < q) (a b z : ℂ) :
    uKumMeromTheta q a b ((q : ℂ) * z) =
      ySolTheta q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z := by
  have hq_ne := q_ne_zero_ak hq0
  rw [uKumMeromTheta_def, ySolTheta_def, qLaplaceTheta_def, qLaplaceTheta_def]
  conv_lhs => rw [integral_Ioi_comp_mul_ak hq0]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp ht).ne'
  rw [Complex.real_smul]; push_cast
  rw [mul_div_cancel_left₀ _ hq_ne, mul_div_mul_left _ _ hq_ne]
  field_simp [hq_ne, ht0]

private lemma uKumMeromDiscrete_eq_ySolDiscrete_aux {q : ℝ} (hq0 : 0 < q) (lam a b z : ℂ) :
    uKumMeromDiscrete q lam a b ((q : ℂ) * z) =
      ySolDiscrete q lam (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z := by
  have hq_ne := q_ne_zero_ak hq0
  rw [uKumMeromDiscrete_def, ySolDiscrete_def, qLaplaceDiscrete_def, qLaplaceDiscrete_def]
  refine ((Equiv.addRight (1 : ℤ)).tsum_eq _).symm.trans (tsum_congr fun n ↦ ?_)
  dsimp only [Equiv.coe_addRight]
  have h1 : (q : ℂ) ^ (n + 1) * lam / (q : ℂ) = (q : ℂ) ^ n * lam := by
    rw [zpow_add_one₀ hq_ne]; field_simp [hq_ne]
  have h2 : (q : ℂ) ^ (n + 1) * lam / ((q : ℂ) * z) = (q : ℂ) ^ n * lam / z := by
    rw [zpow_add_one₀ hq_ne]; field_simp [hq_ne]
  rw [h1, h2]

/-- Exact identification $\mathrm{U}_{q,E}(a, b; q z) = y_E(z)$ on the slit plane
$z \in \mathbb{C} \setminus (-\infty, 0]$ within the convergence disk $\|z\| < q / D$
(`\eqref{2phi0BorelLaplaceK}`). -/
theorem uKumMeromE_eq_ySolE {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (_hM : 0 ≤ M)
    (_hD : 0 < D) (a b : ℂ)
    (_hsum : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
        alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane) (_hz_rad : ‖z‖ < q / D) :
    uKumMeromE q a b ((q : ℂ) * z) =
      ySolE q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z :=
  uKumMeromE_eq_ySolE_aux hq0 a b z

/-- Exact identification $\mathrm{U}_{q,E}(a, b; q z) = y_E(z)$ for `Defs.lean`'s `uKumE`
on $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$. -/
theorem uKumE_eq_ySolE {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (_hM : 0 ≤ M)
    (_hD : 0 < D) (a b : ℂ)
    (_hsum : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
        alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane) (_hz_rad : ‖z‖ < q / D) :
    uKumE q a b ((q : ℂ) * z) =
      ySolE q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z := by
  rw [← uKumMeromE_eq_uKumE]
  exact uKumMeromE_eq_ySolE_aux hq0 a b z

/-- Exact identification $\mathrm{U}_{q,\theta}(a, b; q z) = y_\theta(z)$ on the slit plane
$z \in \mathbb{C} \setminus (-\infty, 0]$ within the convergence disk $\|z\| < q / D$
(`\eqref{2phi0BorelLaplaceK}`). -/
theorem uKumMeromTheta_eq_ySolTheta {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (_hM : 0 ≤ M)
    (_hD : 0 < D) (a b : ℂ)
    (_hsum : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
        alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane) (_hz_rad : ‖z‖ < q / D) :
    uKumMeromTheta q a b ((q : ℂ) * z) =
      ySolTheta q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z :=
  uKumMeromTheta_eq_ySolTheta_aux hq0 a b z

/-- Exact identification $\mathrm{U}_{q,\theta}(a, b; q z) = y_\theta(z)$ for
`Defs.lean`'s `uKumTheta` on $z \in \mathbb{C} \setminus (-\infty, 0]$ with $\|z\| < q / D$. -/
theorem uKumTheta_eq_ySolTheta {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (_hM : 0 ≤ M)
    (_hD : 0 < D) (a b : ℂ)
    (_hsum : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
        alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane) (_hz_rad : ‖z‖ < q / D) :
    uKumTheta q a b ((q : ℂ) * z) =
      ySolTheta q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z := by
  rw [← uKumMeromTheta_eq_uKumTheta]
  exact uKumMeromTheta_eq_ySolTheta_aux hq0 a b z

/-- Exact identification $\mathrm{U}_{q,\lambda}(a, b; q z) = y_\lambda(z)$ off the discrete
poles ($\lambda \neq 0$, $\lambda \neq -q^m$, $z \neq 0$, $\lambda/(q z) \neq -q^k$) within
the convergence disk $\|z\| < q / D$ (`\eqref{2phi0BorelLaplaceL}`). -/
theorem uKumMeromDiscrete_eq_ySolDiscrete {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (_hM : 0 ≤ M) (_hD : 0 < D) {lam : ℂ} (_hlam : lam ≠ 0)
    (_hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) (a b : ℂ)
    (_hsum : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
        alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (_hz : z ≠ 0) (_hz_pole : ∀ k : ℤ, lam / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k))
    (_hz_rad : ‖z‖ < q / D) :
    uKumMeromDiscrete q lam a b ((q : ℂ) * z) =
      ySolDiscrete q lam (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z :=
  uKumMeromDiscrete_eq_ySolDiscrete_aux hq0 lam a b z

/-- Exact identification $\mathrm{U}_{q,\lambda}(a, b; q z) = y_\lambda(z)$ for
`Defs.lean`'s `uKumDiscrete` off the discrete poles within $\|z\| < q / D$. -/
theorem uKumDiscrete_eq_ySolDiscrete {q M D : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (_hM : 0 ≤ M) (_hD : 0 < D) {lam : ℂ} (_hlam : lam ≠ 0)
    (_hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) (a b : ℂ)
    (_hsum : ∀ l : ℕ, ∑ m ∈ Finset.range (l + 1),
      ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
        alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ ≤ M * D ^ l)
    {z : ℂ} (_hz : z ≠ 0) (_hz_pole : ∀ k : ℤ, lam / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k))
    (_hz_rad : ‖z‖ < q / D) :
    uKumDiscrete q lam a b ((q : ℂ) * z) =
      ySolDiscrete q lam (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) z := by
  rw [← uKumMeromDiscrete_eq_uKumDiscrete]
  exact uKumMeromDiscrete_eq_ySolDiscrete_aux hq0 lam a b z

/-- `uKumMeromE q a b` solves `\eqref{2phi0diffeq}` for small
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumMeromE_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      x * uKumMeromE q a b (x * (q : ℂ)⁻¹ ^ 2) +
        ((q : ℂ) - (a + b) * x) * uKumMeromE q a b (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * uKumMeromE q a b x = 0 := by
  have hq_ne := q_ne_zero_ak hq0
  obtain ⟨R, hR, hdiff⟩ := ySolE_twoPhi0_satisfies_q_difference hq0 hq1 a b
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have heq := hdiff x hx
  have hsc : ∀ t : ℂ, uKumMeromE q a b t =
      ySolE q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) := fun t ↦ by
    rw [← uKumMeromE_eq_ySolE_aux hq0 a b (t / (q : ℂ)), mul_div_cancel₀ _ hq_ne]
  simpa only [hsc] using heq

/-- `uKumE q a b` solves `\eqref{2phi0diffeq}` for small
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumE_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      x * uKumE q a b (x * (q : ℂ)⁻¹ ^ 2) +
        ((q : ℂ) - (a + b) * x) * uKumE q a b (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * uKumE q a b x = 0 := by
  simpa only [← uKumMeromE_eq_uKumE] using uKumMeromE_satisfies_q_difference hq0 hq1 a b

/-- `uKumMeromTheta q a b` solves `\eqref{2phi0diffeq}` for small
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumMeromTheta_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      x * uKumMeromTheta q a b (x * (q : ℂ)⁻¹ ^ 2) +
        ((q : ℂ) - (a + b) * x) * uKumMeromTheta q a b (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * uKumMeromTheta q a b x = 0 := by
  have hq_ne := q_ne_zero_ak hq0
  obtain ⟨R, hR, hdiff⟩ := ySolTheta_twoPhi0_satisfies_q_difference hq0 hq1 a b
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have heq := hdiff x hx
  have hsc : ∀ t : ℂ, uKumMeromTheta q a b t =
      ySolTheta q (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) := fun t ↦ by
    rw [← uKumMeromTheta_eq_ySolTheta_aux hq0 a b (t / (q : ℂ)), mul_div_cancel₀ _ hq_ne]
  simpa only [hsc] using heq

/-- `uKumTheta q a b` solves `\eqref{2phi0diffeq}` for small
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumTheta_satisfies_q_difference {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      x * uKumTheta q a b (x * (q : ℂ)⁻¹ ^ 2) +
        ((q : ℂ) - (a + b) * x) * uKumTheta q a b (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * uKumTheta q a b x = 0 := by
  simpa only [← uKumMeromTheta_eq_uKumTheta] using uKumMeromTheta_satisfies_q_difference hq0 hq1 a b

/-- `uKumMeromDiscrete q lam a b` ($\lambda > 0$) solves `\eqref{2phi0diffeq}` for small
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumMeromDiscrete_satisfies_q_difference {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      x * uKumMeromDiscrete q (lam : ℂ) a b (x * (q : ℂ)⁻¹ ^ 2) +
        ((q : ℂ) - (a + b) * x) * uKumMeromDiscrete q (lam : ℂ) a b (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * uKumMeromDiscrete q (lam : ℂ) a b x = 0 := by
  have hq_ne := q_ne_zero_ak hq0
  obtain ⟨R, hR, hdiff⟩ := ySolDiscrete_twoPhi0_satisfies_q_difference hq0 hq1 hlam a b
  refine ⟨R, hR, fun x hx ↦ ?_⟩
  have heq := hdiff x hx
  have hsc : ∀ t : ℂ, uKumMeromDiscrete q (lam : ℂ) a b t =
      ySolDiscrete q (lam : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) :=
    fun t ↦ by rw [← uKumMeromDiscrete_eq_ySolDiscrete_aux hq0 _ a b (t / (q : ℂ)),
      mul_div_cancel₀ _ hq_ne]
  simpa only [hsc] using heq

/-- `uKumDiscrete q lam a b` ($\lambda > 0$) solves `\eqref{2phi0diffeq}` for small
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumDiscrete_satisfies_q_difference {q lam : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hlam : 0 < lam) (a b : ℂ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Complex.slitPlane ∩ Metric.ball (0 : ℂ) R,
      x * uKumDiscrete q (lam : ℂ) a b (x * (q : ℂ)⁻¹ ^ 2) +
        ((q : ℂ) - (a + b) * x) * uKumDiscrete q (lam : ℂ) a b (x * (q : ℂ)⁻¹) -
        ((q : ℂ) - a * b * x) * uKumDiscrete q (lam : ℂ) a b x = 0 := by
  simpa only [← uKumMeromDiscrete_eq_uKumDiscrete] using
    uKumMeromDiscrete_satisfies_q_difference hq0 hq1 hlam a b

/-! #### Analytic continuation of `qBorelMerom` for $a = b = 0$ and terminating polynomials -/

private noncomputable def poleSet (q : ℝ) : Set ℂ :=
  ⋃ m : ℕ, { -((q : ℂ) ^ (-(m : ℤ))) }

private lemma isOpen_poleSet_compl {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsOpen (poleSet q)ᶜ := by
  rw [isOpen_iff_forall_mem_open]
  intro w hw
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : 0 < ‖w‖ + 1)) hq1
  have hM_gt : ∀ m : ℕ, M ≤ m → ‖w‖ + 1 < q ^ (-(m : ℤ)) := fun m hm ↦ by
    have hqm : q ^ m < (‖w‖ + 1)⁻¹ :=
      (pow_le_pow_of_le_one hq0.le hq1.le hm).trans_lt hM
    rw [zpow_neg, zpow_natCast]
    exact (lt_inv_comm₀ (pow_pos hq0 m) (show 0 < ‖w‖ + 1 by positivity)).mp hqm
  have hfin : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ m : ℕ, m < M → δ ≤ ‖w - -((q : ℂ) ^ (-(m : ℤ)))‖ := by
    clear hM hM_gt
    induction M with
    | zero => exact ⟨1, one_pos, le_rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ M ih =>
      obtain ⟨δ, hδ0, hδ1, hle⟩ := ih
      have hne : w ≠ -((q : ℂ) ^ (-(M : ℤ))) := fun h ↦
        hw (Set.mem_iUnion.mpr ⟨M, Set.mem_singleton_iff.mpr h⟩)
      refine ⟨min δ ‖w - -((q : ℂ) ^ (-(M : ℤ)))‖,
        lt_min hδ0 (norm_pos_iff.mpr (sub_ne_zero.mpr hne)),
        (min_le_left _ _).trans hδ1, fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact (min_le_left _ _).trans (hle m hlt)
      · exact min_le_right _ _
  obtain ⟨δ, hδ0, hδ1, hle⟩ := hfin
  refine ⟨Metric.ball w δ, fun t ht htp ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ0⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp htp
  rw [Set.mem_singleton_iff] at hm
  rcases lt_or_ge m M with hm_lt | hm_ge
  · have hlt := (Metric.mem_ball.mp ht).trans_le (hle m hm_lt)
    rw [dist_eq_norm, hm, norm_sub_rev] at hlt
    exact lt_irrefl _ hlt
  · have h1 : ‖t‖ < ‖w‖ + 1 := by
      have hsub := norm_sub_norm_le t w
      have hlt := (Metric.mem_ball.mp ht).trans_le hδ1
      rw [dist_eq_norm] at hlt; linarith
    have h2 : ‖t‖ = q ^ (-(m : ℤ)) := by
      rw [hm, norm_neg, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    linarith [hM_gt m hm_ge]

private lemma isPreconnected_poleSet_compl (q : ℝ) : IsPreconnected (poleSet q)ᶜ := by
  have hcnt : (poleSet q).Countable := Set.countable_iUnion fun _ ↦ Set.countable_singleton _
  have hrk : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  exact (hcnt.isPathConnected_compl_of_one_lt_rank hrk).isConnected.isPreconnected

private lemma analyticOnNhd_qBorelMerom_div_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℂ) :
    AnalyticOnNhd ℂ
      (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)))
      (poleSet q)ᶜ := by
  have hopen := isOpen_poleSet_compl hq0 hq1
  rw [analyticOnNhd_iff_differentiableOn hopen]
  intro w hw
  have hq_ne := q_ne_zero_ak hq0
  have hq_real_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1
    (by positivity : 0 < ‖a + b‖ + 1) (by positivity : 0 < ‖a * b‖ + 1)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (by positivity : 0 < ‖w‖ + 2)) hq1
  have hK_gt : ∀ m : ℕ, K ≤ m → ‖w‖ + 2 < q ^ (-(m : ℤ)) := fun m hm ↦ by
    have hqm : q ^ m < (‖w‖ + 2)⁻¹ := (pow_le_pow_of_le_one hq0.le hq1.le hm).trans_lt hK
    rw [zpow_neg, zpow_natCast]
    exact (lt_inv_comm₀ (pow_pos hq0 m) (show 0 < ‖w‖ + 2 by positivity)).mp hqm
  have hfin : ∃ d : ℝ, 0 < d ∧ ∀ m : ℕ, m < K → d ≤ ‖w + (q : ℂ) ^ (-(m : ℤ))‖ := by
    clear hK hK_gt
    induction K with
    | zero => exact ⟨1, one_pos, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    | succ K ih =>
      obtain ⟨d, hd0, hdm⟩ := ih
      have hne : w + (q : ℂ) ^ (-(K : ℤ)) ≠ 0 := fun h0 ↦
        hw (Set.mem_iUnion.mpr ⟨K, Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h0)⟩)
      refine ⟨min d ‖w + (q : ℂ) ^ (-(K : ℤ))‖, lt_min hd0 (norm_pos_iff.mpr hne), fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact (min_le_left _ _).trans (hdm m hlt)
      · exact min_le_right _ _
  obtain ⟨d, hd0, hdm⟩ := hfin
  set r := min (d / 2) 1
  have hr0 : 0 < r := lt_min (half_pos hd0) one_pos
  set δ := r / q
  have hδ0 : 0 < δ := div_pos hr0 hq0
  have hsep : ∀ t ∈ Metric.ball w r, ∀ m : ℕ, δ ≤ ‖t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ))‖ :=
    fun t ht m ↦ by
      have ht_w : ‖t - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have hdiff : t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)) =
          ((t - w) + (w + (q : ℂ) ^ (-(m : ℤ)))) / (q : ℂ) := by
        rw [show -(m + 1 : ℤ) = -(m : ℤ) - 1 by ring, zpow_sub₀ hq_ne, zpow_one]
        field_simp [hq_ne]; ring
      rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      refine div_le_div_of_nonneg_right ?_ hq0.le
      rcases lt_or_ge m K with hm_lt | hm_ge
      · have hw_m : d ≤ ‖w + (q : ℂ) ^ (-(m : ℤ))‖ := hdm m hm_lt
        have htri : ‖w + (q : ℂ) ^ (-(m : ℤ))‖ ≤
            ‖(t - w) + (w + (q : ℂ) ^ (-(m : ℤ)))‖ + ‖t - w‖ := by
          have h1 := norm_add_le ((t - w) + (w + (q : ℂ) ^ (-(m : ℤ)))) (-(t - w))
          rw [show (t - w) + (w + (q : ℂ) ^ (-(m : ℤ))) + -(t - w) =
            w + (q : ℂ) ^ (-(m : ℤ)) by ring, norm_neg] at h1
          exact h1
        have hr_half : r ≤ d / 2 := min_le_left _ _
        linarith
      · have hq_gt : ‖w‖ + 2 < q ^ (-(m : ℤ)) := hK_gt m hm_ge
        have hr_one : r ≤ 1 := min_le_right _ _
        have ht_bd : ‖t‖ < ‖w‖ + 1 := by
          have := norm_sub_norm_le t w
          linarith
        have hqnorm_eq : ‖(q : ℂ) ^ (-(m : ℤ))‖ = q ^ (-(m : ℤ)) := by
          rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have htri : q ^ (-(m : ℤ)) - ‖t‖ ≤ ‖t + (q : ℂ) ^ (-(m : ℤ))‖ := by
          rw [← hqnorm_eq, ← norm_neg t]
          simpa [add_comm] using norm_sub_norm_le ((q : ℂ) ^ (-(m : ℤ))) (-t)
        rw [show (t - w) + (w + (q : ℂ) ^ (-(m : ℤ))) = t + (q : ℂ) ^ (-(m : ℤ)) by ring]
        linarith
  let term : ℕ → ℂ → ℂ := fun l t ↦
    (t / (q : ℂ)) ^ l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1) *
      ∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
          alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m) /
          (t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))
  have hterm_diff : ∀ l : ℕ, DifferentiableOn ℂ (term l) (Metric.ball w r) := fun l ↦ by
    refine ((differentiableOn_id.div_const (q : ℂ)).pow l |>.mul
      (differentiableOn_const _)).mul ?_
    refine DifferentiableOn.fun_sum fun m _ ↦ ?_
    refine DifferentiableOn.div (differentiableOn_const _)
      ((differentiableOn_id.div_const (q : ℂ)).add (differentiableOn_const _)) fun t ht ↦ ?_
    intro h0
    have := hsep t ht m
    rw [h0, norm_zero] at this
    linarith
  set T : ℝ := (‖w‖ + r) / q
  have hT_nn : 0 ≤ T := by positivity
  let u : ℕ → ℝ := fun l ↦
    (M / (q * δ)) * (q ^ (l.choose 2) * (D * T / q) ^ l / TauCeti.qPochhammer q q l)
  have hM_sum : Summable u := by
    refine (QCalculus.summable_norm_euler_qPochhammerInf (q := q) hq_real_norm
      (-(D * T / q))).mul_left (M / (q * δ)) |>.congr fun l ↦ ?_
    have hqp_pos : 0 < TauCeti.qPochhammer q q l := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_pos fun k _ ↦ ?_
      have hqk : q * q ^ k < 1 := by
        have h1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
        nlinarith
      linarith
    have hnn : 0 ≤ q ^ (l.choose 2) * (D * T / q) ^ l / TauCeti.qPochhammer q q l := by positivity
    rw [show (-1 : ℝ) ^ l * q ^ (l.choose 2) * (-(D * T / q)) ^ l =
        q ^ (l.choose 2) * (D * T / q) ^ l by
      rw [← mul_rotate, ← mul_pow]; ring, Real.norm_of_nonneg hnn]
  have hchoose_fn : ∀ l : ℕ, ((l.choose 2 : ℕ) : ℤ) = (l : ℤ) * ((l : ℤ) - 1) / 2 := by
    intro l
    induction l with
    | zero => simp
    | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self (m : ℤ)
      have h1 : (m : ℤ) * ((m : ℤ) - 1) / 2 = k := by omega
      have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (k + m) := by
        rw [mul_add 2 k, two_mul k, ← hk]; push_cast; ring
      rw [h1, h2]; omega
  have hqp_le_fn : ∀ l : ℕ, TauCeti.qPochhammer q q l ≤ 1 := by
    intro l
    induction l with
    | zero => simp
    | succ n ihn =>
      rw [TauCeti.qPochhammer_succ]
      have h2 : 1 - q * q ^ n ≤ 1 := by
        have : 0 ≤ q * q ^ n := by positivity
        linarith
      have hnn : 0 ≤ TauCeti.qPochhammer q q n := by
        rw [TauCeti.qPochhammer_def]
        exact Finset.prod_nonneg fun k _ ↦ by
          have : q * q ^ k ≤ 1 := (mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)).trans
            hq1.le
          linarith
      exact (mul_le_of_le_one_right hnn h2).trans ihn
  have hM_bound : ∀ l : ℕ, ∀ t ∈ Metric.ball w r, ‖term l t‖ ≤ u l := fun l t ht ↦ by
    dsimp only [term, u]
    have ht_bd : ‖t / (q : ℂ)‖ ≤ T := by
      have hdist : ‖t - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using ht
      have ht_le : ‖t‖ ≤ ‖w‖ + r := by
        have := norm_sub_le (t - w) (-w)
        rw [show (t - w) - (-w) = t by ring, norm_neg] at this
        linarith
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      exact div_le_div_of_nonneg_right ht_le hq0.le
    have hinner : ‖∑ m ∈ Finset.range (l + 1),
        dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
          alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m) /
          (t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ ≤ (M * D ^ l) / δ := by
      calc ‖∑ m ∈ Finset.range (l + 1), _‖
          ≤ ∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
                alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m) /
                (t / (q : ℂ) + (q : ℂ) ^ (-(m + 1 : ℤ)))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
                alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖ / δ := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_div]
            exact div_le_div_of_nonneg_left (norm_nonneg _) hδ0 (hsep t ht m)
        _ = (∑ m ∈ Finset.range (l + 1),
              ‖dCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) m *
                alphaCoeff (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (l - m)‖) / δ :=
            (Finset.sum_div _ _ _).symm
        _ ≤ (M * D ^ l) / δ := div_le_div_of_nonneg_right (hsum l) hδ0.le
    have hqexp : (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1 : ℤ) =
        ((l.choose 2 : ℕ) : ℤ) - ((l : ℤ) + 1) := by
      rw [hchoose_fn l]
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self (l : ℤ)
      have h1 : (l : ℤ) * ((l : ℤ) - 1) / 2 = k := by omega
      have h2 : (l : ℤ) * ((l : ℤ) - 3) = 2 * (k - l) := by linarith
      omega
    have hqnorm_pow : ‖(q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 3)) / 2 - 1)‖ =
        q ^ (l.choose 2) / (q ^ l * q) := by
      rw [hqexp, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
        zpow_sub₀ hq0.ne', zpow_natCast, zpow_add₀ hq0.ne', zpow_natCast, zpow_one]
    have hqp_pos : 0 < TauCeti.qPochhammer q q l := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_pos fun k _ ↦ ?_
      have hqk : q * q ^ k < 1 := by
        have h1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
        nlinarith
      linarith
    have hqp_le : TauCeti.qPochhammer q q l ≤ 1 := hqp_le_fn l
    rw [norm_mul, norm_mul, norm_pow, hqnorm_pow]
    calc ‖t / (q : ℂ)‖ ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ‖∑ m ∈ Finset.range (l + 1), _‖
        ≤ T ^ l * (q ^ (l.choose 2) / (q ^ l * q)) * ((M * D ^ l) / δ) := by
            gcongr
      _ = (M / (q * δ)) * (q ^ (l.choose 2) * (D * T / q) ^ l) := by
            dsimp only [T]
            rw [div_pow, div_pow, mul_pow, div_pow]
            field_simp [hq0.ne', hδ0.ne']
      _ ≤ (M / (q * δ)) * (q ^ (l.choose 2) * (D * T / q) ^ l / TauCeti.qPochhammer q q l) := by
            gcongr
            exact le_div_self (by positivity) hqp_pos hqp_le
  have hdiff_ball : DifferentiableOn ℂ (fun t ↦ ∑' l : ℕ, term l t) (Metric.ball w r) :=
    differentiableOn_tsum_of_summable_norm hM_sum hterm_diff Metric.isOpen_ball hM_bound
  have heq_ball : Set.EqOn
      (fun t ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)))
      (fun t ↦ ∑' l : ℕ, term l t) (Metric.ball w r) := fun t _ ↦ by
    dsimp only; rw [qBorelMerom_def]
  exact ((hdiff_ball.congr heq_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr0))).differentiableWithinAt

private lemma analyticOnNhd_qPochhammerInf_div_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c : ℂ) :
    AnalyticOnNhd ℂ
      (fun t ↦ TauCeti.qPochhammerInf (-c * t) (q : ℂ) / TauCeti.qPochhammerInf (-t) (q : ℂ))
      (poleSet q)ᶜ := by
  have hopen := isOpen_poleSet_compl hq0 hq1
  have hqnorm := q_norm_lt_one_ak hq0 hq1
  have hq_ne := q_ne_zero_ak hq0
  rw [analyticOnNhd_iff_differentiableOn hopen]
  refine DifferentiableOn.div ?_ ?_ fun t ht ↦ ?_
  · exact ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
      ((differentiable_const (-c)).mul differentiable_id)).differentiableOn
  · exact ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
      differentiable_neg).differentiableOn
  · refine TauCeti.qPochhammerInf_ne_zero hqnorm fun m hm ↦ ?_
    apply ht
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_singleton_iff.mpr ?_⟩
    rw [zpow_neg, zpow_natCast]
    have h1 : (-t) * (q : ℂ) ^ m = 1 := hm
    field_simp [pow_ne_zero m hq_ne]
    linear_combination -h1

private lemma basicHypergeom_zero_eq_one_zero_ak (c q x : ℂ) :
    basicHypergeom ![0, c] ![0] q x = basicHypergeom ![c] ![] q x := by
  rw [basicHypergeom_def, basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.basicHypergeomTerm_def, QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two,
    Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left, one_mul,
    mul_one, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [show (1 : ℤ) + (0 + 1) - (1 + 1) = 0 by omega,
    show (1 : ℤ) - (0 + 1) = 0 by omega, zpow_zero]

/-- Exact closed-form evaluation of `qBorelMerom` for $a = 0$ and arbitrary $c \in \mathbb{C}$:
$B_q(t / q) = (-c t; q)_\infty / (-t; q)_\infty$ for all
$t \notin \{-q^{-m} : m \in \mathbb{N}\}$. -/
theorem qBorelMerom_zero_eq_qPochhammerInf_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c : ℂ) {t : ℂ} (ht : ∀ m : ℕ, t ≠ -((q : ℂ) ^ (-(m : ℤ)))) :
    qBorelMerom (q : ℂ) (twoPhi0ACoeff 0 c) (twoPhi0BCoeff 0 c) (t / (q : ℂ)) =
      TauCeti.qPochhammerInf (-c * t) (q : ℂ) / TauCeti.qPochhammerInf (-t) (q : ℂ) := by
  have hq_ne := q_ne_zero_ak hq0
  have hf1 := analyticOnNhd_qBorelMerom_div_q hq0 hq1 0 c
  have hf2 := analyticOnNhd_qPochhammerInf_div_neg hq0 hq1 c
  have h0_mem : (0 : ℂ) ∈ (poleSet q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    exact (neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)).symm (Set.mem_singleton_iff.mp hm)
  have hev : (fun s ↦ qBorelMerom (q : ℂ) (twoPhi0ACoeff 0 c) (twoPhi0BCoeff 0 c)
        (s / (q : ℂ))) =ᶠ[𝓝 (0 : ℂ)]
      fun s ↦ TauCeti.qPochhammerInf (-c * s) (q : ℂ) / TauCeti.qPochhammerInf (-s) (q : ℂ) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun s hs ↦ ?_
    have hs_lt : ‖-s‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hs
    have hnorm := q_norm_lt_one_ak hq0 hq1
    have h1 := basicHypergeom_two_one_zero_eq_qBorelMerom hq0 hq1 0 c
      (by simpa [Metric.mem_ball, dist_zero_right] using hs)
    have h2 : basicHypergeom ![0, c] ![0] (q : ℂ) (-s) =
        TauCeti.qPochhammerInf (-c * s) (q : ℂ) / TauCeti.qPochhammerInf (-s) (q : ℂ) := by
      rw [basicHypergeom_zero_eq_one_zero_ak, QCalculus.basicHypergeom_one_zero c hnorm hs_lt,
        mul_neg, ← neg_mul]
    exact h1.symm.trans h2
  have ht_mem : t ∈ (poleSet q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    exact ht m (Set.mem_singleton_iff.mp hm)
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 (isPreconnected_poleSet_compl q) h0_mem hev
    ht_mem

/-- Exact closed-form evaluation of `qBorelMerom` for $a = b = 0$ (`main.tex` L1018):
$B_q(t / q) = 1 / (-t; q)_\infty$ for all $t \notin \{-q^{-m} : m \in \mathbb{N}\}$. -/
theorem qBorelMerom_zero_zero_eq_inv_qPochhammerInf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {t : ℂ} (ht : ∀ m : ℕ, t ≠ -((q : ℂ) ^ (-(m : ℤ)))) :
    qBorelMerom (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) (t / (q : ℂ)) =
      (TauCeti.qPochhammerInf (-t) (q : ℂ))⁻¹ := by
  simpa only [neg_zero, zero_mul, TauCeti.qPochhammerInf_zero_left, one_div] using
    qBorelMerom_zero_eq_qPochhammerInf_div hq0 hq1 0 ht

/-- Table 1, Pair (8) for `qLaplaceE`: for all $0 < q < 1$, $b > 0$, $a \in \mathbb{C}$, and
$z \in \mathbb{C} \setminus (-\infty, 0]$,
$\mathcal{L}_{q,E}\{(-a t; q)_\infty / (-b t; q)_\infty\}(z) =
\mathrm{U}_{q,E}(0, a / b; b z)$. -/
theorem qLaplaceE_qPochhammerInf_div {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (a : ℂ) {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    qLaplaceE q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) /
        TauCeti.qPochhammerInf (-(b : ℂ) * t) (q : ℂ)) z =
      uKumE q 0 (a / (b : ℂ)) ((b : ℂ) * z) := by
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [uKumE_def, qLaplaceE_def, qLaplaceE_def]
  conv_rhs => rw [integral_Ioi_comp_mul_ak hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hbt_pole : ∀ m : ℕ, ((b : ℂ) * (t : ℂ)) ≠ -((q : ℂ) ^ (-(m : ℤ))) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow,
      Complex.ofReal_re] at hre
    linarith [mul_pos hb ht_pos, zpow_pos hq0 (-(m : ℤ))]
  have hbm := qBorelMerom_zero_eq_qPochhammerInf_div hq0 hq1 (a / (b : ℂ)) hbt_pole
  rw [Complex.real_smul]
  push_cast
  rw [hbm, show -(a / (b : ℂ)) * ((b : ℂ) * (t : ℂ)) = -a * (t : ℂ) by field_simp [hb_ne],
    show -((b : ℂ) * (t : ℂ)) = -(b : ℂ) * (t : ℂ) by ring,
    mul_div_mul_left _ _ hb_ne]
  field_simp [hb_ne, ht_ne]

/-- Table 1, Pair (8) for `qLaplaceTheta`: for all $0 < q < 1$, $b > 0$, $a \in \mathbb{C}$,
and $z \in \mathbb{C} \setminus (-\infty, 0]$,
$\mathcal{L}_{q,\theta}\{(-a t; q)_\infty / (-b t; q)_\infty\}(z) =
\mathrm{U}_{q,\theta}(0, a / b; b z)$. -/
theorem qLaplaceTheta_qPochhammerInf_div {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (a : ℂ) {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    qLaplaceTheta q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) /
        TauCeti.qPochhammerInf (-(b : ℂ) * t) (q : ℂ)) z =
      uKumTheta q 0 (a / (b : ℂ)) ((b : ℂ) * z) := by
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [uKumTheta_def, qLaplaceTheta_def, qLaplaceTheta_def]
  conv_rhs => rw [integral_Ioi_comp_mul_ak hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hbt_pole : ∀ m : ℕ, ((b : ℂ) * (t : ℂ)) ≠ -((q : ℂ) ^ (-(m : ℤ))) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow,
      Complex.ofReal_re] at hre
    linarith [mul_pos hb ht_pos, zpow_pos hq0 (-(m : ℤ))]
  have hbm := qBorelMerom_zero_eq_qPochhammerInf_div hq0 hq1 (a / (b : ℂ)) hbt_pole
  rw [Complex.real_smul]
  push_cast
  rw [hbm, show -(a / (b : ℂ)) * ((b : ℂ) * (t : ℂ)) = -a * (t : ℂ) by field_simp [hb_ne],
    show -((b : ℂ) * (t : ℂ)) = -(b : ℂ) * (t : ℂ) by ring,
    mul_div_mul_left _ _ hb_ne]
  field_simp [hb_ne, ht_ne]

/-- Table 1, Pair (8) for `qLaplaceE` ($a = b q^{-n}$, $b > 0$,
$z \in \mathbb{C} \setminus (-\infty, 0]$). -/
theorem qLaplaceE_qPochhammerInf_div_of_inv_pow {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    let a : ℂ := (b : ℂ) * ((q : ℂ) ^ n)⁻¹
    qLaplaceE q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) /
        TauCeti.qPochhammerInf (-(b : ℂ) * t) (q : ℂ)) z =
      uKumE q 0 (a / (b : ℂ)) ((b : ℂ) * z) :=
  qLaplaceE_qPochhammerInf_div hq0 hq1 hb _ hz

/-- Table 1, Pair (8) for `qLaplaceTheta` ($a = b q^{-n}$, $b > 0$,
$z \in \mathbb{C} \setminus (-\infty, 0]$). -/
theorem qLaplaceTheta_qPochhammerInf_div_of_inv_pow {q b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (n : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    let a : ℂ := (b : ℂ) * ((q : ℂ) ^ n)⁻¹
    qLaplaceTheta q (fun t ↦ TauCeti.qPochhammerInf (-a * t) (q : ℂ) /
        TauCeti.qPochhammerInf (-(b : ℂ) * t) (q : ℂ)) z =
      uKumTheta q 0 (a / (b : ℂ)) ((b : ℂ) * z) :=
  qLaplaceTheta_qPochhammerInf_div hq0 hq1 hb _ hz

private lemma basicHypergeom_inv_pow_eq_qBorelMerom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) (b : ℂ) :
    Set.EqOn
      (fun t ↦ basicHypergeom ![(((q : ℂ) ^ N)⁻¹), b] ![0] (q : ℂ) (-t))
      (fun t ↦ qBorelMerom (q : ℂ)
        (twoPhi0ACoeff (((q : ℂ) ^ N)⁻¹) b)
        (twoPhi0BCoeff (((q : ℂ) ^ N)⁻¹) b) (t / (q : ℂ)))
      (poleSet q)ᶜ := by
  have hq_ne := q_ne_zero_ak hq0
  set a : ℂ := ((q : ℂ) ^ N)⁻¹
  have hf1 : AnalyticOnNhd ℂ (fun t ↦ basicHypergeom ![a, b] ![0] (q : ℂ) (-t)) (poleSet q)ᶜ := by
    have heq : ∀ t : ℂ, basicHypergeom ![a, b] ![0] (q : ℂ) (-t) =
        ∑ n ∈ Finset.range (N + 1),
          (TauCeti.qPochhammer a (q : ℂ) n * TauCeti.qPochhammer b (q : ℂ) n /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) * (-t) ^ n := fun t ↦ by
      have hterm : ∀ n : ℕ, QCalculus.basicHypergeomTerm ![a, b] ![0] (q : ℂ) (-t) n =
          (TauCeti.qPochhammer a (q : ℂ) n * TauCeti.qPochhammer b (q : ℂ) n /
            TauCeti.qPochhammer (q : ℂ) (q : ℂ) n) * (-t) ^ n := fun n ↦ by
        rw [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two, Fin.prod_univ_one]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TauCeti.qPochhammer_zero_left,
          mul_one, Nat.cast_one]
        norm_num
      have hterm_zero : ∀ n : ℕ, N < n → TauCeti.qPochhammer a (q : ℂ) n = 0 := fun n hn ↦ by
        rw [TauCeti.qPochhammer_def, Finset.prod_eq_zero_iff]
        refine ⟨N, Finset.mem_range.mpr hn, ?_⟩
        dsimp only [a]; rw [inv_mul_cancel₀ (pow_ne_zero N hq_ne), sub_self]
      rw [basicHypergeom_def, tsum_eq_sum (s := Finset.range (N + 1)) fun n hn ↦ by
        have hn_gt : N < n := by
          by_contra hle; exact hn (Finset.mem_range.mpr (by omega))
        rw [hterm n, hterm_zero n hn_gt, zero_mul, zero_div, zero_mul]]
      exact Finset.sum_congr rfl fun n _ ↦ hterm n
    simp_rw [heq]
    intro t _
    exact Finset.analyticAt_fun_sum _ fun n _ ↦ analyticAt_const.mul (analyticAt_id.neg.pow n)
  have hf2 := analyticOnNhd_qBorelMerom_div_q hq0 hq1 a b
  have h0_mem : (0 : ℂ) ∈ (poleSet q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    exact (neg_ne_zero.mpr (zpow_ne_zero _ hq_ne)).symm (Set.mem_singleton_iff.mp hm)
  have hev : (fun t ↦ basicHypergeom ![a, b] ![0] (q : ℂ) (-t))
      =ᶠ[𝓝 (0 : ℂ)] fun t ↦ qBorelMerom (q : ℂ)
        (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) (t / (q : ℂ)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun s hs ↦
      basicHypergeom_two_one_zero_eq_qBorelMerom hq0 hq1 a b
        (by simpa [Metric.mem_ball, dist_zero_right] using hs)
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 (isPreconnected_poleSet_compl q) h0_mem hev

/-- Exact coincidence for `Defs.lean`'s `uKumE` in the terminating polynomial case
$a = q^{-N}$ on the slit plane $z \in \mathbb{C} \setminus (-\infty, 0]$ (`uKumE = ySolE`). -/
theorem uKumE_eq_ySolE_of_inv_pow {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (N : ℕ) (b : ℂ)
    {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    uKumE q (((q : ℂ) ^ N)⁻¹) b ((q : ℂ) * z) =
      ySolE q (twoPhi0ACoeff (((q : ℂ) ^ N)⁻¹) b) (twoPhi0BCoeff (((q : ℂ) ^ N)⁻¹) b) z := by
  rw [← uKumMeromE_eq_uKumE]
  exact uKumMeromE_eq_ySolE_aux hq0 _ b z

/-- Terminating polynomial coincidence: `uKumE` agrees with the $q$-Laplace transform of the
polynomial ${}_2\phi_1(q^{-N}, b; 0; q, -t)$ for $a = q^{-N}$ on the slit plane
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumE_eq_basicHypergeom_of_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (b : ℂ) {x : ℂ} (_hx : x ∈ Complex.slitPlane) :
    uKumE q (((q : ℂ) ^ N)⁻¹) b x =
      qLaplaceE q (fun t ↦ basicHypergeom ![(((q : ℂ) ^ N)⁻¹), b] ![0] (q : ℂ) (-t)) x := by
  have hident := basicHypergeom_inv_pow_eq_qBorelMerom hq0 hq1 N b
  rw [uKumE_def, qLaplaceE_def, qLaplaceE_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have ht_mem : (t : ℂ) ∈ (poleSet q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    have hre := congrArg Complex.re (Set.mem_singleton_iff.mp hm)
    rw [Complex.ofReal_re, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [zpow_pos hq0 (-(m : ℤ))]
  have hpt := (hident ht_mem).symm
  dsimp only at hpt
  rw [hpt]

/-- Exact coincidence for `Defs.lean`'s `uKumTheta` in the terminating polynomial case
$a = q^{-N}$ on the slit plane $z \in \mathbb{C} \setminus (-\infty, 0]$
(`uKumTheta = ySolTheta`). -/
theorem uKumTheta_eq_ySolTheta_of_inv_pow {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (N : ℕ)
    (b : ℂ) {z : ℂ} (_hz : z ∈ Complex.slitPlane) :
    uKumTheta q (((q : ℂ) ^ N)⁻¹) b ((q : ℂ) * z) =
      ySolTheta q (twoPhi0ACoeff (((q : ℂ) ^ N)⁻¹) b)
        (twoPhi0BCoeff (((q : ℂ) ^ N)⁻¹) b) z := by
  rw [← uKumMeromTheta_eq_uKumTheta]
  exact uKumMeromTheta_eq_ySolTheta_aux hq0 _ b z

/-- Terminating polynomial coincidence: `uKumTheta` agrees with the $q$-Laplace transform of the
polynomial ${}_2\phi_1(q^{-N}, b; 0; q, -t)$ for $a = q^{-N}$ on the slit plane
$x \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem uKumTheta_eq_basicHypergeom_of_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ)
    (b : ℂ) {x : ℂ} (_hx : x ∈ Complex.slitPlane) :
    uKumTheta q (((q : ℂ) ^ N)⁻¹) b x =
      qLaplaceTheta q (fun t ↦ basicHypergeom ![(((q : ℂ) ^ N)⁻¹), b] ![0] (q : ℂ) (-t)) x := by
  have hident := basicHypergeom_inv_pow_eq_qBorelMerom hq0 hq1 N b
  rw [uKumTheta_def, qLaplaceTheta_def, qLaplaceTheta_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have ht_mem : (t : ℂ) ∈ (poleSet q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    have hre := congrArg Complex.re (Set.mem_singleton_iff.mp hm)
    rw [Complex.ofReal_re, ← Complex.ofReal_zpow, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [zpow_pos hq0 (-(m : ℤ))]
  have hpt := (hident ht_mem).symm
  dsimp only at hpt
  rw [hpt]

/-- Exact coincidence for `Defs.lean`'s `uKumDiscrete` in the terminating polynomial case
$a = q^{-N}$ off the discrete poles ($\lambda \neq 0$, $\lambda \neq -q^m$, $z \neq 0$,
$\lambda / (q z) \neq -q^k$). -/
theorem uKumDiscrete_eq_ySolDiscrete_of_inv_pow {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (N : ℕ) {lam : ℂ} (_hlam0 : lam ≠ 0) (_hlam : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) (b : ℂ)
    {z : ℂ} (_hz : z ≠ 0) (_hz_pole : ∀ k : ℤ, lam / ((q : ℂ) * z) ≠ -((q : ℂ) ^ k)) :
    uKumDiscrete q lam (((q : ℂ) ^ N)⁻¹) b ((q : ℂ) * z) =
      ySolDiscrete q lam (twoPhi0ACoeff (((q : ℂ) ^ N)⁻¹) b)
        (twoPhi0BCoeff (((q : ℂ) ^ N)⁻¹) b) z := by
  rw [← uKumMeromDiscrete_eq_uKumDiscrete]
  exact uKumMeromDiscrete_eq_ySolDiscrete_aux hq0 lam _ b z

/-- Terminating polynomial coincidence: `uKumDiscrete` agrees with the discrete $q$-Laplace
transform of the polynomial ${}_2\phi_1(q^{-N}, b; 0; q, -t)$ for $a = q^{-N}$ off the
discrete poles ($\lambda \neq 0$, $\lambda \neq -q^m$, $x \neq 0$, $\lambda / x \neq -q^k$). -/
theorem uKumDiscrete_eq_basicHypergeom_of_inv_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) {lam : ℂ} (_hlam0 : lam ≠ 0) (hlam : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) (b : ℂ)
    {x : ℂ} (_hx : x ≠ 0) (_hx_pole : ∀ k : ℤ, lam / x ≠ -((q : ℂ) ^ k)) :
    uKumDiscrete q lam (((q : ℂ) ^ N)⁻¹) b x =
      qLaplaceDiscrete q lam
        (fun t ↦ basicHypergeom ![(((q : ℂ) ^ N)⁻¹), b] ![0] (q : ℂ) (-t)) x := by
  have hq_ne := q_ne_zero_ak hq0
  have hident := basicHypergeom_inv_pow_eq_qBorelMerom hq0 hq1 N b
  rw [uKumDiscrete_def, qLaplaceDiscrete_def, qLaplaceDiscrete_def]
  refine tsum_congr fun n ↦ ?_
  have hn_mem : (q : ℂ) ^ n * lam ∈ (poleSet q)ᶜ := fun h ↦ by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h
    apply hlam (-(m : ℤ) - n)
    rw [zpow_sub₀ hq_ne]
    field_simp [zpow_ne_zero n hq_ne]
    linear_combination Set.mem_singleton_iff.mp hm
  have hpt := (hident hn_mem).symm
  dsimp only at hpt
  rw [hpt]

end UKumMerom

end Papers.arxiv_2611_12688
