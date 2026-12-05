module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37375.PointerRecords
public import Papers.arxiv_2609_37375.CosinePower

/-!
# Spin-$S$ Coherent Record Asymptotics, Continuity, and $\mathbb{S}^2$ Realization (Example 2.1)

This module formalizes the analytic estimates, continuity, and canonical $\mathbb{S}^2$
realization of spin-$S$ coherent record states in Example 2.1 of
Andrew Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of
Hilbert spaces"* (`arXiv:2609.37375v1`), building on `PointerRecords` and `CosinePower`:

* `one_sub_exp_neg_quarter_ge`, `spinCoherent_defect_sharp_bounds`,
  `spinCoherent_defect_upper_sharp_antipodal`, `tendsto_spinCoherent_defect_lower_sharp`:
  the sharp global coherent defect estimate `\eqref{eq:coherent-defect-sharp}` and optimality of
  both constants $1 - e^{-1/4}$ and $1$.
* `spinCoherentSmallAngleErr`, `spinCoherentSmallAngleErr_bounds`,
  `spinCoherentSmallAngleErr_isBigO`, `spinCoherent_small_angle_asymptotics`:
  the uniform-in-$S$ small-angle asymptotic `\eqref{eq:coherent-small-angle}` with
  $E(d) = O(d^2)$.
* `TopologicalSpace SphereLabel`, `spinCoherentFamily_isContinuous`, `SphereLabel.ofSphere`,
  `SphereLabel.unitVec_ofSphere`, `spinCoherentSphereFamily`,
  `spinCoherentSphereFamily_twoPointFidelity`, `spinCoherentSphereFamily_isNondegenerate`:
  continuity in polar coordinates and nondegenerate realization indexed directly by
  $\mathbb{S}^2 \subset \mathbb{R}^3$.
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open Filter Set
open scoped Real ComplexInnerProductSpace Topology

/-- Auxiliary lower bound for $1 - e^{-u / 4}$ on $[0, \infty)$:
$(1 - e^{-1/4}) \min(1, u) \le 1 - e^{-u / 4}$ for $u \ge 0$. -/
theorem one_sub_exp_neg_quarter_ge {u : ℝ} (hu : 0 ≤ u) :
    (1 - Real.exp (-1 / 4)) * min 1 u ≤ 1 - Real.exp (-u / 4) := by
  rcases le_total 1 u with hu1 | hu1
  · rw [min_eq_left hu1, mul_one]
    have hexp : Real.exp (-u / 4) ≤ Real.exp (-1 / 4) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [min_eq_right hu1]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (-1 / 4 : ℝ)) (by linarith : 0 ≤ 1 - u) hu (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : u * (-1 / 4 : ℝ) = -u / 4 := by ring
    rw [harg] at hconv
    linarith

/-- **Sharp global coherent defect estimate**:
For $2S \ge 1$ and $S = (2S) / 2$,
$$(1 - e^{-1/4}) \min\bigl(1, S\,d(\omega, \omega')^2\bigr) \le
1 - F(\omega, \omega') \le \min\bigl(1, S\,d(\omega, \omega')^2\bigr).$$ -/
theorem spinCoherent_defect_sharp_bounds {twoS : ℕ} (hS : 1 ≤ twoS)
    (ω ω' : SphereLabel) :
    let S : ℝ := (twoS : ℝ) / 2
    (1 - Real.exp (-1 / 4)) * min 1 (S * sphereGeodesicDist ω ω' ^ 2) ≤
        1 - (spinCoherentFamily twoS).twoPointFidelity ω ω' ∧
      1 - (spinCoherentFamily twoS).twoPointFidelity ω ω' ≤
        min 1 (S * sphereGeodesicDist ω ω' ^ 2) := by
  intro S
  simp only [spinCoherentFamily_twoPointFidelity, ← Real.rpow_natCast (n := twoS)]
  have hp : 1 ≤ (twoS : ℝ) := by exact_mod_cast hS
  have hx : |sphereGeodesicDist ω ω' / 2| ≤ Real.pi / 2 := by
    rw [abs_of_nonneg (by linarith [sphereGeodesicDist_nonneg ω ω'])]
    linarith [sphereGeodesicDist_le_pi ω ω']
  have hcos_nn : 0 ≤ Real.cos (sphereGeodesicDist ω ω' / 2) :=
    cos_half_sphereGeodesicDist_nonneg ω ω'
  have ha_nn : 0 ≤ S * sphereGeodesicDist ω ω' ^ 2 := by
    dsimp [S]
    positivity
  constructor
  · have h1 :
        (Real.cos (sphereGeodesicDist ω ω' / 2)) ^ (twoS : ℝ) ≤
          (Real.exp (-((sphereGeodesicDist ω ω' / 2) ^ 2 / 2))) ^ (twoS : ℝ) :=
      Real.rpow_le_rpow hcos_nn (cos_le_exp_neg_half_sq hx) (by positivity)
    have h2 :
        (Real.exp (-((sphereGeodesicDist ω ω' / 2) ^ 2 / 2))) ^ (twoS : ℝ) =
          Real.exp (-(S * sphereGeodesicDist ω ω' ^ 2) / 4) := by
      rw [← Real.exp_mul]
      congr 1
      dsimp [S]
      ring
    rw [h2] at h1
    have h3 := one_sub_exp_neg_quarter_ge ha_nn
    linarith
  · have hupper := (cosine_power_estimate hp hx).2
    have hle :
        min 1 ((twoS : ℝ) * (sphereGeodesicDist ω ω' / 2) ^ 2 / 2) ≤
          min 1 (S * sphereGeodesicDist ω ω' ^ 2) := by
      apply min_le_min_left 1
      have : (twoS : ℝ) * (sphereGeodesicDist ω ω' / 2) ^ 2 / 2 =
          (S * sphereGeodesicDist ω ω' ^ 2) / 4 := by
        dsimp [S]
        ring
      rw [this]
      linarith
    exact hupper.trans hle

/-- Sharpness of the upper constant $1$ in the coherent defect estimate at antipodal pairs
$d(\omega, \omega') = \pi$:
$1 - F(\omega, \omega') = 1 = \min(1, S\,d(\omega, \omega')^2)$. -/
theorem spinCoherent_defect_upper_sharp_antipodal {twoS : ℕ} (hS : 1 ≤ twoS)
    {ω ω' : SphereLabel} (hantipodal : sphereGeodesicDist ω ω' = Real.pi) :
    let S : ℝ := (twoS : ℝ) / 2
    1 - (spinCoherentFamily twoS).twoPointFidelity ω ω' = 1 ∧
      min 1 (S * sphereGeodesicDist ω ω' ^ 2) = 1 := by
  intro S
  have hF0 : (spinCoherentFamily twoS).twoPointFidelity ω ω' = 0 :=
    (spinCoherentFamily_twoPointFidelity_eq_zero_iff hS ω ω').mpr hantipodal
  refine ⟨by linarith, ?_⟩
  apply min_eq_left
  rw [hantipodal]
  have hS_ge : (1 / 2 : ℝ) ≤ S := by
    dsimp [S]
    have : (1 : ℝ) ≤ (twoS : ℝ) := by exact_mod_cast hS
    linarith
  have hpi_sq : (4 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.two_le_pi]
  nlinarith

/-- Sharpness of the lower constant $1 - e^{-1/4}$ in the coherent defect estimate along
$S \to \infty$ with $d = S^{-1/2}$:
$1 - \cos^{2S}(\frac{1}{2} S^{-1/2}) \to 1 - e^{-1/4}$ as $S \to \infty$. -/
theorem tendsto_spinCoherent_defect_lower_sharp :
    Tendsto (fun S : ℝ => 1 - (Real.cos (S ^ (-1 / 2 : ℝ) / 2)) ^ (2 * S))
      atTop (𝓝 (1 - Real.exp (-1 / 4))) := by
  suffices hcos :
      Tendsto (fun S : ℝ => (Real.cos (S ^ (-1 / 2 : ℝ) / 2)) ^ (2 * S))
        atTop (𝓝 (Real.exp (-1 / 4))) from
    tendsto_const_nhds.sub hcos
  have hlower_tendsto :
      Tendsto (fun S : ℝ => Real.exp (-(1 / (4 * (1 - 1 / (8 * S))))))
        atTop (𝓝 (Real.exp (-1 / 4))) := by
    have hinv : Tendsto (fun S : ℝ => 1 / (8 * S)) atTop (𝓝 0) := by
      have h8 : Tendsto (fun S : ℝ => 8 * S) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 8) tendsto_id
      exact h8.inv_tendsto_atTop.congr (fun S => (one_div (8 * S)).symm)
    have hsub : Tendsto (fun S : ℝ => 4 * (1 - 1 / (8 * S))) atTop (𝓝 4) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).const_mul (4 : ℝ)
      simpa using h1
    have hdiv : Tendsto (fun S : ℝ => -(1 / (4 * (1 - 1 / (8 * S))))) atTop (𝓝 (-1 / 4)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).div hsub (by norm_num)).neg
      simpa [neg_div] using this
    exact (Real.continuous_exp.tendsto _).comp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
    have hx_sq : (S ^ (-1 / 2 : ℝ) / 2) ^ 2 = 1 / (4 * S) := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      have : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      ring
    have ht_pos : 0 < 1 - 1 / (8 * S) := by
      have : 1 / (8 * S) ≤ 1 / 8 := by
        rw [div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)]
        linarith
      linarith
    have hexp_bound :
        Real.exp (-((1 / (8 * S)) / (1 - 1 / (8 * S)))) ≤ 1 - 1 / (8 * S) := by
      have h1 := Real.add_one_le_exp ((1 / (8 * S)) / (1 - 1 / (8 * S)))
      have h2 : (1 / (8 * S)) / (1 - 1 / (8 * S)) + 1 = (1 - 1 / (8 * S))⁻¹ := by
        rw [div_add_one ht_pos.ne', add_sub_cancel, one_div]
      rw [h2] at h1
      have h3 := inv_anti₀ (inv_pos.mpr ht_pos) h1
      rwa [inv_inv, ← Real.exp_neg] at h3
    have hcos_ge :
        Real.exp (-((1 / (8 * S)) / (1 - 1 / (8 * S)))) ≤
          Real.cos (S ^ (-1 / 2 : ℝ) / 2) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := S ^ (-1 / 2 : ℝ) / 2)
      rw [hx_sq] at h
      have hdiv : (1 / (4 * S)) / 2 = 1 / (8 * S) := by ring
      rw [hdiv] at h
      exact hexp_bound.trans h
    have hrpow := Real.rpow_le_rpow (Real.exp_pos _).le hcos_ge (by positivity : 0 ≤ 2 * S)
    have hexp_eq :
        (Real.exp (-((1 / (8 * S)) / (1 - 1 / (8 * S))))) ^ (2 * S) =
          Real.exp (-(1 / (4 * (1 - 1 / (8 * S))))) := by
      rw [← Real.exp_mul]
      congr 1
      have : S ≠ 0 := hS_pos.ne'
      field_simp
      ring
    rwa [hexp_eq] at hrpow
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with S hS
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS
    have hx_le_one : S ^ (-1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hS (by norm_num)
    have hx_nn : 0 ≤ S ^ (-1 / 2 : ℝ) / 2 := by positivity
    have hx_pi : |S ^ (-1 / 2 : ℝ) / 2| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg hx_nn]
      linarith [Real.two_le_pi]
    have hcos_nn : 0 ≤ Real.cos (S ^ (-1 / 2 : ℝ) / 2) :=
      cos_nonneg_of_abs_le_pi_div_two hx_pi
    have hrpow := Real.rpow_le_rpow hcos_nn (cos_le_exp_neg_half_sq hx_pi)
      (by positivity : 0 ≤ 2 * S)
    have hx_sq : (S ^ (-1 / 2 : ℝ) / 2) ^ 2 = 1 / (4 * S) := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      have : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [this, Real.rpow_neg_one]
      ring
    have hexp_eq :
        (Real.exp (-((S ^ (-1 / 2 : ℝ) / 2) ^ 2 / 2))) ^ (2 * S) =
          Real.exp (-1 / 4) := by
      rw [← Real.exp_mul, hx_sq]
      congr 1
      have : S ≠ 0 := hS_pos.ne'
      field_simp
    rwa [hexp_eq] at hrpow

/-- The small-angle relative error in $\log \cos(d/2) = -(d^2/8)(1 + E(d))$, independent of the
spin $S$. -/
noncomputable def spinCoherentSmallAngleErr (d : ℝ) : ℝ :=
  if d = 0 then 0 else -8 * Real.log (Real.cos (d / 2)) / d ^ 2 - 1

/-- Uniform small-angle bound for `spinCoherentSmallAngleErr`: for $|d| \le 2$,
$0 \le E(d) \le d^2 / 4$ (and hence $E(d) = O(d^2)$ as $d \to 0$). -/
theorem spinCoherentSmallAngleErr_bounds {d : ℝ} (hd : |d| ≤ 2) :
    0 ≤ spinCoherentSmallAngleErr d ∧ spinCoherentSmallAngleErr d ≤ d ^ 2 / 4 := by
  by_cases hd0 : d = 0
  · simp [spinCoherentSmallAngleErr, hd0]
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
  set u : ℝ := d / 2
  have hu_abs : |u| ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hu2_le : u ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg u) hu_abs
  have hu_pi : |u| ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos_ge : 1 - u ^ 2 / 2 ≤ Real.cos u := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos u := by linarith
  have hcos_exp : Real.cos u ≤ Real.exp (-(u ^ 2 / 2)) := cos_le_exp_neg_half_sq hu_pi
  have hlog_le : Real.log (Real.cos u) ≤ -(u ^ 2 / 2) := by
    have h1 := Real.log_le_log hcos_pos hcos_exp
    rwa [Real.log_exp] at h1
  have ht_pos : 0 < 1 - u ^ 2 / 2 := by linarith
  have hlog_div : -Real.log (1 - u ^ 2 / 2) ≤ (u ^ 2 / 2) / (1 - u ^ 2 / 2) := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at hlog
    have hsub : (1 - u ^ 2 / 2)⁻¹ - 1 = (u ^ 2 / 2) / (1 - u ^ 2 / 2) := by
      rw [inv_eq_one_div, div_sub_one ht_pos.ne']
      ring
    linarith
  have hdiv_le : (u ^ 2 / 2) / (1 - u ^ 2 / 2) ≤ u ^ 2 / 2 + u ^ 4 / 2 := by
    rw [div_le_iff₀ ht_pos]
    have hsq : 0 ≤ u ^ 4 * (1 - u ^ 2) := by positivity
    nlinarith
  have hneg_log_le : -Real.log (Real.cos u) ≤ u ^ 2 / 2 + u ^ 4 / 2 := by
    have h1 := neg_le_neg (Real.log_le_log ht_pos hcos_ge)
    linarith
  have hu_eq : u = d / 2 := rfl
  have hlog_d_lower : d ^ 2 / 8 ≤ -Real.log (Real.cos (d / 2)) := by
    rw [← hu_eq]
    have : u ^ 2 / 2 = d ^ 2 / 8 := by dsimp [u]; ring
    linarith
  have hlog_d_upper : -Real.log (Real.cos (d / 2)) ≤ d ^ 2 / 8 + d ^ 4 / 32 := by
    rw [← hu_eq]
    have h1 : u ^ 2 / 2 + u ^ 4 / 2 = d ^ 2 / 8 + d ^ 4 / 32 := by dsimp [u]; ring
    linarith
  unfold spinCoherentSmallAngleErr
  simp only [hd0, ↓reduceIte]
  constructor
  · have hmul : d ^ 2 ≤ -8 * Real.log (Real.cos (d / 2)) := by linarith
    have hdiv := (one_le_div hd2_pos).mpr hmul
    linarith
  · have hmul : -8 * Real.log (Real.cos (d / 2)) ≤ (1 + d ^ 2 / 4) * d ^ 2 := by linarith
    have hdiv := (div_le_iff₀ hd2_pos).mpr hmul
    linarith

/-- Big-O asymptotic statement for the uniform small-angle error:
`spinCoherentSmallAngleErr d = O(d ^ 2)` as `d → 0`. -/
theorem spinCoherentSmallAngleErr_isBigO :
    spinCoherentSmallAngleErr =O[𝓝 (0 : ℝ)] (fun d : ℝ => d ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 4, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) two_pos] with d hd
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hd
  obtain ⟨h0, hle⟩ := spinCoherentSmallAngleErr_bounds hd.le
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (sq_nonneg d)]
  linarith

/-- **Uniform small-angle spin-coherent asymptotic**:
for any spin $S = (2S)/2$ and any $\omega, \omega' \in \mathbb{S}^2$ with geodesic distance
$d(\omega, \omega') \le 2$,
$$F(\omega, \omega') = \exp\Bigl(-\frac{S\,d(\omega, \omega')^2}{4}
\bigl(1 + E(d(\omega, \omega'))\bigr)\Bigr),$$
where $0 \le E(d) \le d^2 / 4$ uniformly in $S$ and $E(d) = O(d^2)$ as $d \to 0$. -/
theorem spinCoherent_small_angle_asymptotics (twoS : ℕ) {ω ω' : SphereLabel}
    (hd : sphereGeodesicDist ω ω' ≤ 2) :
    let S : ℝ := (twoS : ℝ) / 2
    let d : ℝ := sphereGeodesicDist ω ω'
    (spinCoherentFamily twoS).twoPointFidelity ω ω' =
        Real.exp (-(S * d ^ 2 / 4) * (1 + spinCoherentSmallAngleErr d)) ∧
      0 ≤ spinCoherentSmallAngleErr d ∧
      spinCoherentSmallAngleErr d ≤ d ^ 2 / 4 := by
  intro S d
  have hd_nn : 0 ≤ d := sphereGeodesicDist_nonneg ω ω'
  have hd_abs : |d| ≤ 2 := by rwa [abs_of_nonneg hd_nn]
  obtain ⟨hE0, hEle⟩ := spinCoherentSmallAngleErr_bounds hd_abs
  refine ⟨?_, hE0, hEle⟩
  by_cases hd0 : d = 0
  · simp [spinCoherentFamily_twoPointFidelity, hd0, show sphereGeodesicDist ω ω' = 0 from hd0]
  · have hcos_ge : 1 - (d / 2) ^ 2 / 2 ≤ Real.cos (d / 2) := Real.one_sub_sq_div_two_le_cos
    have hcos_pos : 0 < Real.cos (d / 2) := by
      have : (d / 2) ^ 2 ≤ 1 := by
        have : d / 2 ≤ 1 := by linarith
        nlinarith
      linarith
    have hd2_ne : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
    have hexp_arg : -(S * d ^ 2 / 4) * (1 + spinCoherentSmallAngleErr d) =
        (twoS : ℝ) * Real.log (Real.cos (d / 2)) := by
      dsimp [spinCoherentSmallAngleErr, S]
      simp only [hd0, ↓reduceIte]
      field_simp [hd2_ne]
      ring
    rw [spinCoherentFamily_twoPointFidelity, hexp_arg, Real.exp_nat_mul, Real.exp_log hcos_pos]

/-!
## Continuity in Polar Coordinates and Nondegenerate Realization on $\mathbb{S}^2$
-/

instance : TopologicalSpace SphereLabel :=
  TopologicalSpace.induced (fun ω : SphereLabel => (ω.θ, ω.φ)) inferInstance

theorem SphereLabel.continuous_θ : Continuous (fun ω : SphereLabel => ω.θ) :=
  continuous_fst.comp (continuous_induced_dom (f := fun ω : SphereLabel => (ω.θ, ω.φ)))

theorem SphereLabel.continuous_φ : Continuous (fun ω : SphereLabel => ω.φ) :=
  continuous_snd.comp (continuous_induced_dom (f := fun ω : SphereLabel => (ω.θ, ω.φ)))

/-- Continuity of the spin-$S$ coherent record map $\omega \mapsto \ket{\omega}$ in polar
coordinates $\omega = (\theta, \varphi)$. -/
theorem spinCoherentFamily_isContinuous (twoS : ℕ) :
    (spinCoherentFamily twoS).IsContinuous := by
  rw [RecordFamily.isContinuous_iff]
  change Continuous (spinCoherentVec twoS)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (twoS + 1) => ℂ)).comp (continuous_pi fun k => ?_)
  have hθ := SphereLabel.continuous_θ
  have hφ := SphereLabel.continuous_φ
  have hcos : Continuous (fun ω : SphereLabel => ((Real.cos (ω.θ / 2) : ℂ) ^ (twoS - k.1))) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (hθ.div_const 2)))).pow _
  have hsin : Continuous (fun ω : SphereLabel => (Real.sin (ω.θ / 2) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp (hθ.div_const 2))
  have hexp : Continuous (fun ω : SphereLabel => Complex.exp ((ω.φ : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφ).mul continuous_const)
  exact (continuous_const.mul hcos).mul ((hexp.mul hsin).pow _)

/-- Polar-coordinate section $\mathbb{S}^2 \to \mathrm{SphereLabel}$ on the canonical Euclidean
unit sphere $X = \mathbb{S}^2 \subset \mathbb{R}^3$. -/
noncomputable def SphereLabel.ofSphere
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : SphereLabel where
  θ := Real.arccos (n.1 2)
  φ := Complex.arg ((n.1 0 : ℂ) + (n.1 1 : ℂ) * Complex.I)

/-- Every unit vector $n \in \mathbb{S}^2$ is recovered by `unitVec (SphereLabel.ofSphere n)`. -/
@[simp]
theorem SphereLabel.unitVec_ofSphere
    (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (SphereLabel.ofSphere n).unitVec = n.1 := by
  have hnorm_sq : (n.1 0) ^ 2 + (n.1 1) ^ 2 + (n.1 2) ^ 2 = 1 := by
    have hn : ‖n.1‖ = 1 := by simp
    have hsq : ‖n.1‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hz_abs : |n.1 2| ≤ 1 := by
    have hle : (n.1 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  set ζ : ℂ := (n.1 0 : ℂ) + (n.1 1 : ℂ) * Complex.I
  have hζ_norm : ‖ζ‖ = Real.sqrt (1 - (n.1 2) ^ 2) := by
    have hnsq : Complex.normSq ζ = (n.1 0) ^ 2 + (n.1 1) ^ 2 := by
      dsimp [ζ]
      rw [Complex.normSq_add_mul_I]
    rw [Complex.norm_def, hnsq]
    congr 1
    linarith
  have hsin : Real.sin (SphereLabel.ofSphere n).θ = ‖ζ‖ := by
    dsimp [SphereLabel.ofSphere]
    rw [Real.sin_arccos, hζ_norm]
  have hcos : Real.cos (SphereLabel.ofSphere n).θ = n.1 2 := by
    dsimp [SphereLabel.ofSphere]
    exact Real.cos_arccos (abs_le.mp hz_abs).1 (abs_le.mp hz_abs).2
  have hx : ‖ζ‖ * Real.cos (SphereLabel.ofSphere n).φ = n.1 0 := by
    simp [SphereLabel.ofSphere, ζ]
  have hy : ‖ζ‖ * Real.sin (SphereLabel.ofSphere n).φ = n.1 1 := by
    simp [SphereLabel.ofSphere, ζ]
  ext i
  fin_cases i
  · simpa [SphereLabel.unitVec_def, hsin] using hx
  · simpa [SphereLabel.unitVec_def, hsin] using hy
  · simpa [SphereLabel.unitVec_def] using hcos

/-- The spin-$S$ coherent record family indexed directly by the unit sphere
$X = \mathbb{S}^2 \subset \mathbb{R}^3$. -/
noncomputable def spinCoherentSphereFamily (twoS : ℕ) :
    RecordFamily (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℂ (Fin (twoS + 1))) where
  vec n := spinCoherentVec twoS (SphereLabel.ofSphere n)
  norm_vec n := norm_spinCoherentVec twoS (SphereLabel.ofSphere n)

/-- Two-point fidelity of `spinCoherentSphereFamily` on $\mathbb{S}^2$:
$F(n, n') = \cos^{2S}(\arccos(n \cdot n') / 2)$. -/
theorem spinCoherentSphereFamily_twoPointFidelity (twoS : ℕ)
    (n n' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (spinCoherentSphereFamily twoS).twoPointFidelity n n' =
      (Real.cos (Real.arccos (inner ℝ n.1 n'.1) / 2)) ^ twoS := by
  change (spinCoherentFamily twoS).twoPointFidelity
    (SphereLabel.ofSphere n) (SphereLabel.ofSphere n') = _
  rw [spinCoherentFamily_twoPointFidelity, sphereGeodesicDist_def,
    SphereLabel.unitVec_ofSphere, SphereLabel.unitVec_ofSphere]

/-- For $2S \ge 1$, the spin-$S$ coherent record family on $\mathbb{S}^2$ is strictly
nondegenerate: $F(n, n') < 1$ whenever $n \neq n'$ in $\mathbb{S}^2$. -/
theorem spinCoherentSphereFamily_isNondegenerate {twoS : ℕ} (hS : 1 ≤ twoS) :
    (spinCoherentSphereFamily twoS).IsNondegenerate := by
  intro n n' hne
  change (spinCoherentFamily twoS).twoPointFidelity
    (SphereLabel.ofSphere n) (SphereLabel.ofSphere n') < 1
  apply spinCoherentFamily_twoPointFidelity_lt_one hS
  rw [ne_eq, sphereGeodesicDist_eq_zero_iff, SphereLabel.unitVec_ofSphere,
    SphereLabel.unitVec_ofSphere]
  exact fun heq => hne (Subtype.ext heq)

end Papers.arxiv_2609_37375
