module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On the
   Zero-Mass Problem of Bandle, Levine, and Zhang", arXiv:2609.22458,
   https://arxiv.org/abs/2609.22458. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2609_22458.PerturbedCutoff

/-!
# Global Nonexistence for the Semilinear Heat Equation with Zero-Mass Forcing

Complete proof of the zero-mass nonexistence theorem of Bandle, Levine, and Zhang (resolved by
Jleli and Samet) for the inhomogeneous semilinear heat equation
$$\partial_t u - \Delta_x u = |u|^p + w(x) \qquad \text{in } (0, \infty) \times \mathbb{R}^N,$$
where $w \in L^1(\mathbb{R}^N)$ is nontrivial ($w \not\equiv 0$) and has zero total mass
$\int_{\mathbb{R}^N} w(x)\,dx = 0$:

1. **Initial-trace vanishing**: any parabolic test function
   $\varphi \in C_c^{1,2}((0,\infty)\times E)$ satisfies $\varphi(0, x) = 0$
   (`TauCeti.PDE.IsParabolicTestFun.apply_zero_eq_zero`).
2. **Subcritical nonexistence** ($N < 2p'$, covering $N \le 2$ for all $p > 1$ and $N \ge 3$
   for $1 < p < N / (N - 2)$): testing against $\eta_T(t) \phi_R(x)$ with $T = R^2$,
   $\phi_R = H_\varepsilon \theta_R$, absorbing the $c_p C_\psi \varepsilon^{p'}$ error into the
   lower bound $\tfrac{1}{2}\varepsilon A$ by choosing $\varepsilon > 0$ sufficiently small, and
   letting $R \to \infty$
   (`TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical`).
3. **Critical nonexistence** ($N \ge 3$, $p = N / (N - 2)$): testing against
   $\eta_T(t) \bar{\phi}_R(x)$ with $T = R^2 \ln R$ and
   $\bar{\phi}_R = H_\varepsilon \bar{\theta}_R$, absorbing the $\varepsilon^{p'}$ error, and
   letting $R \to \infty$ using $p' = N / 2 > 1$
   (`TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical`).
4. **Unified general-space and Euclidean statements**:
   `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero`,
   `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass`, and
   `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass_of_continuous`.

## Main declarations

* `TauCeti.PDE.IsParabolicTestFun.apply_zero_eq_zero`: vanishing of parabolic test functions at
  $t = 0$.
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical`:
  subcritical nonexistence on a finite-dimensional real inner product space `E` for $N < 2p'$.
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical`:
  critical nonexistence on a finite-dimensional real inner product space `E` for $N \ge 3$ and
  $p = N / (N - 2)$.
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero`: unified nonexistence
  covering both $N \le 2$ ($p > 1$) and $N \ge 3$ ($1 < p \le N / (N - 2)$).
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass`,
  `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass_of_continuous`: specializations to
  `EuclideanSpace ℝ (Fin N)` for $N \ge 3$ and $1 < p \le N / (N - 2)$.

## Source correspondence

* `paper.tex`:
  * Remark after `\label{D-weak}` (lines 410–415):
    `TauCeti.PDE.IsParabolicTestFun.apply_zero_eq_zero`.
  * Section 2, subcritical proof (lines 521–725):
    `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical`.
  * Section 2, critical proof (lines 727–913):
    `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical`.
  * Theorem `\label{T-main}` (lines 289–306):
    `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero`,
    `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass`,
    `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_mass_of_continuous`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian

namespace TauCeti.PDE

/-! ### 1. Initial-Trace Remark on Parabolic Test Functions -/

section TestRemark

/-- Any parabolic test function `φ` vanishes at `t = 0` for every spatial point `x : E`. -/
theorem IsParabolicTestFun.apply_zero_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : ℝ × E → ℝ} (hφ : IsParabolicTestFun φ) (x : E) :
    φ (0, x) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  exact (lt_self_iff_false (0 : ℝ)).mp (((isParabolicTestFun_iff φ).mp hφ).2.2.1 hmem).1

end TestRemark

/-! ### 2. Shared Perturbation Absorption and Temporal Cutoff Helpers -/

section ZeroMassHelpers

private lemma exists_eps_absorb (ε₀ c A q : ℝ) (hε₀ : 0 < ε₀) (hA : 0 < A) (hq1 : 1 < q) :
    ∃ ε ∈ Set.Ioc 0 ε₀, c * ε ^ q ≤ ε * A / 4 := by
  have hq_sub : 0 < q - 1 := sub_pos.mpr hq1
  set M : ℝ := max c 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε : ℝ := min ε₀ ((A / (4 * M)) ^ (1 / (q - 1)))
  have hbase_pos : 0 < A / (4 * M) := by positivity
  have hε_pos : 0 < ε := lt_min hε₀ (Real.rpow_pos_of_pos hbase_pos _)
  refine ⟨ε, ⟨hε_pos, min_le_left _ _⟩, ?_⟩
  have hε_pow : ε ^ (q - 1) ≤ A / (4 * M) := by
    calc
      ε ^ (q - 1) ≤ ((A / (4 * M)) ^ (1 / (q - 1))) ^ (q - 1) :=
        Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hq_sub.le
      _ = (A / (4 * M)) ^ ((1 / (q - 1)) * (q - 1)) :=
        (Real.rpow_mul hbase_pos.le _ _).symm
      _ = A / (4 * M) := by rw [one_div_mul_cancel hq_sub.ne', Real.rpow_one]
  have hc_le : c * ε ^ (q - 1) ≤ A / 4 := by
    calc
      c * ε ^ (q - 1) ≤ M * (A / (4 * M)) :=
        mul_le_mul (le_max_left _ _) hε_pow (Real.rpow_nonneg hε_pos.le _) hM.le
      _ = A / 4 := by field_simp [hM.ne']
  have hmul : ε * (c * ε ^ (q - 1)) ≤ ε * (A / 4) := mul_le_mul_of_nonneg_left hc_le hε_pos.le
  have hpow_eq : ε * ε ^ (q - 1) = ε ^ q := by
    calc
      ε * ε ^ (q - 1) = ε ^ (1 : ℝ) * ε ^ (q - 1) := by rw [Real.rpow_one]
      _ = ε ^ (1 + (q - 1)) := (Real.rpow_add hε_pos _ _).symm
      _ = ε ^ q := by ring_nf
  calc
    c * ε ^ q = ε * (c * ε ^ (q - 1)) := by rw [← hpow_eq]; ring
    _ ≤ ε * (A / 4) := hmul
    _ = ε * A / 4 := by ring

private lemma parabolicCapBumpUnit_time_factor {p : ℝ} (hp : 1 < p) {k : ℕ}
    (hkq : Real.conjExponent p < k) :
    ∃ I0 I1 : ℝ, 0 < I0 ∧ 0 ≤ I1 ∧ ∀ {T : ℝ}, 0 < T →
      ContDiff ℝ 1 (timePowerCutoff parabolicCapBumpUnit k T) ∧
      HasCompactSupport (timePowerCutoff parabolicCapBumpUnit k T) ∧
      tsupport (timePowerCutoff parabolicCapBumpUnit k T) ⊆ Set.Ioi 0 ∧
      (∀ t : ℝ, 0 ≤ timePowerCutoff parabolicCapBumpUnit k T t) ∧
      0 < timeProfileCapI0 (timePowerCutoff parabolicCapBumpUnit k T) ∧
      timeProfileCapI1 p (timePowerCutoff parabolicCapBumpUnit k T) < ⊤ ∧
      (timeProfileCapI1 p (timePowerCutoff parabolicCapBumpUnit k T)).toReal /
          timeProfileCapI0 (timePowerCutoff parabolicCapBumpUnit k T) =
        (I1 / I0) * T ^ (-Real.conjExponent p) := by
  set η := parabolicCapBumpUnit
  set q := Real.conjExponent p
  have hq0 : 0 < q := (Real.HolderConjugate.conjExponent hp).symm.pos
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := hq0.trans hkq
    exact_mod_cast hk_real
  have hη_cd : ContDiff ℝ 1 η := contDiff_parabolicCapBumpUnit
  have hη_cs : HasCompactSupport η := hasCompactSupport_parabolicCapBumpUnit
  have hη_supp : tsupport η ⊆ Set.Ioo (1 : ℝ) 2 := tsupport_parabolicCapBumpUnit_subset_Ioo
  have hη_nn : ∀ s, 0 ≤ η s := parabolicCapBumpUnit_nonneg
  set I0 : ℝ := ∫ s in Set.Ioo (1 : ℝ) 2, η s ^ k
  set I1 : ℝ := (k : ℝ) ^ q *
    ∫ s in Set.Ioo (1 : ℝ) 2, η s ^ ((k : ℝ) - q) * |deriv η s| ^ q
  have hI0_pos : 0 < I0 :=
    setIntegral_Ioo_pow_pos hη_cd.continuous hη_nn parabolicCapBumpUnit_ne_zero hη_supp k
  have hI1_nn : 0 ≤ I1 := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    (integral_nonneg fun s ↦
      mul_nonneg (Real.rpow_nonneg (hη_nn s) _) (Real.rpow_nonneg (abs_nonneg _) _))
  refine ⟨I0, I1, hI0_pos, hI1_nn, fun {T} hT ↦ ?_⟩
  have hI0_eq : timeProfileCapI0 (timePowerCutoff η k T) = I0 * T :=
    timeProfileCapI0_timePowerCutoff hη_supp hk_pos hT
  have hI1_eq : timeProfileCapI1 p (timePowerCutoff η k T) =
      ENNReal.ofReal I1 * ENNReal.ofReal (T ^ (1 - q)) :=
    timeProfileCapI1_timePowerCutoff hp hη_cd hη_nn hη_supp hkq hT
  have hI1_toReal : (timeProfileCapI1 p (timePowerCutoff η k T)).toReal = I1 * T ^ (1 - q) := by
    rw [hI1_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI1_nn,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)]
  refine ⟨contDiff_timePowerCutoff hη_cd k T,
    hasCompactSupport_timePowerCutoff hη_cs hk_pos hT.ne',
    tsupport_timePowerCutoff_subset_Ioi hη_supp hk_pos hT,
    timePowerCutoff_nonneg hη_nn k T,
    by rw [hI0_eq]; exact mul_pos hI0_pos hT,
    timeProfileCapI1_timePowerCutoff_lt_top hp hη_cd hη_nn hη_supp hkq hT, ?_⟩
  rw [hI1_toReal, hI0_eq]
  have hT_pow : T ^ (1 - q) / T = T ^ (-q) := by
    calc
      T ^ (1 - q) / T = T ^ (1 - q) * T ^ (-1 : ℝ) := by rw [div_eq_mul_inv, Real.rpow_neg_one]
      _ = T ^ ((1 - q) + (-1 : ℝ)) := (Real.rpow_add hT _ _).symm
      _ = T ^ (-q) := by ring_nf
  calc
    I1 * T ^ (1 - q) / (I0 * T) = (I1 / I0) * (T ^ (1 - q) / T) := by ring
    _ = (I1 / I0) * T ^ (-q) := by rw [hT_pow]

private lemma separable_perturbedCutoff_forcing_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p : ℝ} (hp : 1 < p) {w : E → ℝ} {u : ℝ × E → ℝ}
    (hu : IsGlobalWeakSemilinearHeat p w u) {η : ℝ → ℝ} (hη_cd : ContDiff ℝ 1 η)
    (hη_cs : HasCompactSupport η) (hη_supp : tsupport η ⊆ Set.Ioi 0) (hη_nn : ∀ t, 0 ≤ η t)
    (hI0_pos : 0 < timeProfileCapI0 η) (hI1_lt : timeProfileCapI1 p η < ⊤)
    {ε : ℝ} {ψ θ : E → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hH_ge : ∀ x : E, 1 / 2 ≤ perturbedUnitTest ε ψ x)
    (hH_le : ∀ x : E, perturbedUnitTest ε ψ x ≤ 3 / 2)
    (hθ_cd : ContDiff ℝ 2 θ) (hθ_cs : HasCompactSupport θ) (hθ_nn : ∀ x : E, 0 ≤ θ x)
    {U : Set E} (hU : IsOpen U) (hψU : tsupport ψ ⊆ U) (hθU : ∀ x ∈ U, θ x = 1)
    (hK2_θ_lt : spaceProfileCapK2 p θ < ⊤)
    (hK2_H_lt : spaceProfileCapK2 p (perturbedUnitTest ε ψ) < ⊤)
    {M0 M2 MH : ℝ} (hM0 : spaceProfileCapK0 θ ≤ M0)
    (hM2 : (spaceProfileCapK2 p θ).toReal ≤ M2)
    (hMH : (spaceProfileCapK2 p (perturbedUnitTest ε ψ)).toReal ≤ MH) :
    ∫ x : E, w x * perturbedCutoff (perturbedUnitTest ε ψ) θ x ≤
      youngCapacityConst p *
        (3 / 2 * ((timeProfileCapI1 p η).toReal / timeProfileCapI0 η) * M0 + M2 + MH) := by
  let φ := perturbedCutoff (perturbedUnitTest ε ψ) θ
  have hH_nn : ∀ x : E, 0 ≤ perturbedUnitTest ε ψ x := fun x ↦ by linarith [hH_ge x]
  have hθ_int : Integrable θ := hθ_cd.continuous.integrable_of_hasCompactSupport hθ_cs
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_perturbedCutoff (contDiff_perturbedUnitTest ε hψ_cd) hθ_cd
  have hφ_cs : HasCompactSupport φ := hasCompactSupport_perturbedCutoff _ hθ_cs
  have hφ_nn : ∀ x : E, 0 ≤ φ x := perturbedCutoff_nonneg hH_nn hθ_nn
  have hK2_eq := spaceProfileCapK2_perturbedCutoff_eq_add hp ε hU hψU hθU hψ_cd
  have hK2_φ_lt : spaceProfileCapK2 p φ < ⊤ := by
    change spaceProfileCapK2 p (perturbedCutoff (perturbedUnitTest ε ψ) θ) < ⊤
    rw [hK2_eq]
    exact ENNReal.add_lt_top.mpr ⟨hK2_θ_lt, hK2_H_lt⟩
  have hsep := hu.integral_forcing_mul_le_separable hη_cd hη_cs hη_supp hη_nn
    hφ_cd hφ_cs hφ_nn hI0_pos hI1_lt hK2_φ_lt
  have hK0 : spaceProfileCapK0 φ ≤ (3 / 2) * M0 :=
    (spaceProfileCapK0_perturbedCutoff_le hH_le hθ_nn hθ_int).trans
      (mul_le_mul_of_nonneg_left hM0 (by norm_num))
  have hK2 : (spaceProfileCapK2 p φ).toReal ≤ M2 + MH := by
    change (spaceProfileCapK2 p (perturbedCutoff (perturbedUnitTest ε ψ) θ)).toReal ≤ M2 + MH
    rw [hK2_eq, ENNReal.toReal_add hK2_θ_lt.ne hK2_H_lt.ne]
    exact add_le_add hM2 hMH
  have hratio_nn : 0 ≤ (timeProfileCapI1 p η).toReal / timeProfileCapI0 η :=
    div_nonneg ENNReal.toReal_nonneg hI0_pos.le
  have hterm1 : (timeProfileCapI1 p η).toReal / timeProfileCapI0 η * spaceProfileCapK0 φ ≤
      3 / 2 * ((timeProfileCapI1 p η).toReal / timeProfileCapI0 η) * M0 := by
    calc
      (timeProfileCapI1 p η).toReal / timeProfileCapI0 η * spaceProfileCapK0 φ
        ≤ (timeProfileCapI1 p η).toReal / timeProfileCapI0 η * ((3 / 2) * M0) :=
          mul_le_mul_of_nonneg_left hK0 hratio_nn
      _ = 3 / 2 * ((timeProfileCapI1 p η).toReal / timeProfileCapI0 η) * M0 := by ring
  refine hsep.trans (mul_le_mul_of_nonneg_left ?_ (youngCapacityConst_pos hp).le)
  linarith

end ZeroMassHelpers

/-! ### 3. Subcritical and Critical Nonexistence Theorems -/

section NonexistenceGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Subcritical zero-mass nonexistence**: on a finite-dimensional real inner product space `E`, if
`1 < p` and `dim E < 2 * Real.conjExponent p`, and `w ∈ L^1(E)` is not a.e. zero with
`∫ x, w x = 0`, then `∂_t u - Δ_x u = |u|^p + w(x)` admits no global weak solution in
`(0, ∞) × E`. -/
theorem not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical
    {p : ℝ} (hp : 1 < p) (hsub : (Module.finrank ℝ E : ℝ) < 2 * Real.conjExponent p)
    {w : E → ℝ} (hw_int : Integrable w) (hw_ne : ¬ w =ᵐ[volume] 0)
    (hw_zero : ∫ x : E, w x = 0) (u : ℝ × E → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u := by
  intro hu
  obtain ⟨-, hw_loc, -, -⟩ := (isGlobalWeakSemilinearHeat_iff.mp hu)
  obtain ⟨ψ, hψ_inf, hψ_cs, hA⟩ :=
    exists_contDiff_hasCompactSupport_integral_mul_pos_of_not_ae_zero hw_loc hw_ne
  have hψ_cd : ContDiff ℝ 2 ψ := hψ_inf.of_le (by simp)
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  obtain ⟨ε₀, hε₀_pos, hH_bounds⟩ := exists_perturbedUnitTest_mem_Icc hψ_cont hψ_cs
  set N := Module.finrank ℝ E
  set q := Real.conjExponent p
  have hq1 : 1 < q := (Real.HolderConjugate.conjExponent hp).symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨k, hk2q⟩ := exists_nat_gt (2 * q)
  have hkq : q < k := lt_trans (by linarith) hk2q
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 2 * q).trans hk2q
    exact_mod_cast hk_real
  obtain ⟨I0, I1, hI0_pos, hI1_nn, hη_spec⟩ := parabolicCapBumpUnit_time_factor hp hkq
  set ξ := radialCutoffProfile
  have hξ_cd : ContDiff ℝ 2 ξ := contDiff_radialCutoffProfile
  have hξ_cont : Continuous ξ := hξ_cd.continuous
  have hξ_nn : ∀ s, 0 ≤ ξ s := radialCutoffProfile_nonneg
  have hξ_le : ∀ s, ξ s ≤ 1 := radialCutoffProfile_le_one
  have hξ_one : ∀ s ≤ 1, ξ s = 1 := fun _ hs ↦ radialCutoffProfile_eq_one_of_le hs
  have hξ_zero : ∀ s, 2 ≤ s → ξ s = 0 := fun _ hs ↦ radialCutoffProfile_eq_zero_of_ge hs
  set A : ℝ := ∫ x : E, w x * ψ x
  set c_p : ℝ := youngCapacityConst p
  have hc_p_pos : 0 < c_p := youngCapacityConst_pos hp
  set C_ψ : ℝ := 2 ^ (q - 1) * ∫ x : E, |Δ ψ x| ^ q
  have hC_ψ_nn : 0 ≤ C_ψ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  obtain ⟨ε, hε_mem, hε_abs⟩ := exists_eps_absorb ε₀ (c_p * C_ψ) A q hε₀_pos hA hq1
  have hε_pos : 0 < ε := hε_mem.1
  have hH_ge : ∀ x : E, 1 / 2 ≤ perturbedUnitTest ε ψ x := fun x ↦ (hH_bounds ε hε_mem x).1
  have hH_le : ∀ x : E, perturbedUnitTest ε ψ x ≤ 3 / 2 := fun x ↦ (hH_bounds ε hε_mem x).2
  have hK2_H_le := spaceProfileCapK2_perturbedUnitTest_le hp hε_pos.le hψ_cd hψ_cs hH_ge
  have hK2_H_lt : spaceProfileCapK2 p (perturbedUnitTest ε ψ) < ⊤ :=
    spaceProfileCapK2_perturbedUnitTest_lt_top hp hψ_cd hψ_cs hH_ge
  have hK2_H_toReal : (spaceProfileCapK2 p (perturbedUnitTest ε ψ)).toReal ≤ C_ψ * ε ^ q :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_ψ_nn (Real.rpow_nonneg hε_pos.le _)) hK2_H_le
  obtain ⟨R₀, -, hψ_ball⟩ := exists_tsupport_subset_ball hψ_cs
  obtain ⟨R₁, hR₁_lower⟩ := exists_integral_mul_perturbedCutoff_subcritical_ge
    hw_int hw_zero hε_pos hψ_cont hψ_cs hA hξ_cont hξ_nn hξ_le hξ_one k
  set C₀ : ℝ := (2 : ℝ) ^ ((N : ℝ) / 2) * (volume : Measure E).real (Metric.ball (0 : E) 1)
  set K2_1 : ℝ := (spaceProfileCapK2 p (subcriticalRadialCutoff (E := E) ξ k 1)).toReal
  set C_R : ℝ := c_p * (3 / 2 * (I1 / I0) * C₀ + K2_1)
  have hR_bound : ∀ᶠ R : ℝ in atTop, ε * A / 4 ≤ C_R * R ^ ((N : ℝ) - 2 * q) := by
    filter_upwards [eventually_ge_atTop (max (max R₀ R₁) 1)] with R hR
    have hR₀R : R₀ ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hR₁R : R₁ ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR)
    obtain ⟨hη_cd, hη_cs, hη_supp, hη_nn, hI0_T, hI1_T, hratio_T⟩ := hη_spec (sq_pos_of_pos hR_pos)
    have hK2_θ_toReal :
        (spaceProfileCapK2 p (subcriticalRadialCutoff (E := E) ξ k R)).toReal ≤
          K2_1 * R ^ ((N : ℝ) - 2 * q) := by
      have hsc := spaceProfileCapK2_subcriticalRadialCutoff (E := E) hp ξ k hR_pos
      rw [hsc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hR_pos.le _)]
    have hup := separable_perturbedCutoff_forcing_le hp hu hη_cd hη_cs hη_supp hη_nn hI0_T hI1_T
      hψ_cd hH_ge hH_le (contDiff_subcriticalRadialCutoff hξ_cd k R)
      (hasCompactSupport_subcriticalRadialCutoff hξ_zero hk_pos hR_pos)
      (subcriticalRadialCutoff_nonneg hξ_nn k R) isOpen_ball
      (hψ_ball.trans (Metric.ball_subset_ball hR₀R))
      (subcriticalRadialCutoff_eq_one_on_ball hξ_one k hR_pos)
      (spaceProfileCapK2_subcriticalRadialCutoff_lt_top hp hξ_cd hξ_nn hξ_zero hk2q hR_pos)
      hK2_H_lt
      (spaceProfileCapK0_subcriticalRadialCutoff_le hξ_cont hξ_nn hξ_le hξ_zero hk_pos hR_pos)
      hK2_θ_toReal hK2_H_toReal
    have hrpow_id : (R ^ 2) ^ (-q) * R ^ N = R ^ ((N : ℝ) - 2 * q) := by
      calc
        (R ^ 2) ^ (-q) * R ^ N = (R ^ (2 : ℝ)) ^ (-q) * R ^ (N : ℝ) := by
          conv_lhs => rw [← Real.rpow_natCast R 2, ← Real.rpow_natCast R N, Nat.cast_ofNat]
        _ = R ^ (2 * (-q)) * R ^ (N : ℝ) := by rw [← Real.rpow_mul hR_pos.le]
        _ = R ^ (2 * (-q) + (N : ℝ)) := (Real.rpow_add hR_pos _ _).symm
        _ = R ^ ((N : ℝ) - 2 * q) := by congr 1; ring
    have hlow := hR₁_lower R hR₁R
    rw [hratio_T] at hup
    have hcomb : ε * A / 2 ≤ C_R * R ^ ((N : ℝ) - 2 * q) + c_p * C_ψ * ε ^ q := by
      calc
        ε * A / 2 ≤ ∫ x : E, w x *
            perturbedCutoff (perturbedUnitTest ε ψ) (subcriticalRadialCutoff ξ k R) x := hlow
        _ ≤ c_p * (3 / 2 * (I1 / I0 * (R ^ 2) ^ (-q)) * (C₀ * R ^ N) +
            K2_1 * R ^ ((N : ℝ) - 2 * q) + C_ψ * ε ^ q) := hup
        _ = c_p * (3 / 2 * (I1 / I0) * C₀ * ((R ^ 2) ^ (-q) * R ^ N) +
            K2_1 * R ^ ((N : ℝ) - 2 * q) + C_ψ * ε ^ q) := by ring
        _ = C_R * R ^ ((N : ℝ) - 2 * q) + c_p * C_ψ * ε ^ q := by
          rw [hrpow_id]; simp only [C_R]; ring
    linarith [hε_abs]
  have h_tendsto : Tendsto (fun R : ℝ ↦ C_R * R ^ ((N : ℝ) - 2 * q)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ ↦ R ^ (- (2 * q - (N : ℝ)))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hsub)
    have hpow' : Tendsto (fun R : ℝ ↦ R ^ ((N : ℝ) - 2 * q)) atTop (𝓝 0) := by
      simpa [neg_sub] using hpow
    simpa [mul_zero] using hpow'.const_mul C_R
  have hle0 : ε * A / 4 ≤ 0 := ge_of_tendsto h_tendsto hR_bound
  linarith [show 0 < ε * A / 4 by positivity]

/-- **Critical zero-mass nonexistence**: on a finite-dimensional real inner product space `E` of
dimension `N ≥ 3`, if `p = N / (N - 2)` and `w ∈ L^1(E)` is not a.e. zero with `∫ x, w x = 0`,
then `∂_t u - Δ_x u = |u|^p + w(x)` admits no global weak solution in `(0, ∞) × E`. -/
theorem not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical
    (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : p = (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {w : E → ℝ} (hw_int : Integrable w) (hw_ne : ¬ w =ᵐ[volume] 0)
    (hw_zero : ∫ x : E, w x = 0) (u : ℝ × E → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u := by
  intro hu
  set N := Module.finrank ℝ E
  have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hp1 : 1 < p := by rw [hp, one_lt_div hN2]; linarith
  have hq : Real.conjExponent p = (N : ℝ) / 2 := by
    rw [Real.conjExponent, hp]; field_simp [hN2.ne']; ring
  set q := Real.conjExponent p
  have hq1 : 1 < q := (Real.HolderConjugate.conjExponent hp1).symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h2q : 2 * q = N := by rw [hq]; ring
  obtain ⟨-, hw_loc, -, -⟩ := (isGlobalWeakSemilinearHeat_iff.mp hu)
  obtain ⟨ψ, hψ_inf, hψ_cs, hA⟩ :=
    exists_contDiff_hasCompactSupport_integral_mul_pos_of_not_ae_zero hw_loc hw_ne
  have hψ_cd : ContDiff ℝ 2 ψ := hψ_inf.of_le (by simp)
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  obtain ⟨ε₀, hε₀_pos, hH_bounds⟩ := exists_perturbedUnitTest_mem_Icc hψ_cont hψ_cs
  obtain ⟨k, hkN⟩ := exists_nat_gt (N : ℝ)
  have hkq : q < k := lt_trans (by linarith [h2q, hq0]) hkN
  have hk_pos : 0 < k := by
    have hk_real : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hkN
    exact_mod_cast hk_real
  obtain ⟨I0, I1, hI0_pos, hI1_nn, hη_spec⟩ := parabolicCapBumpUnit_time_factor hp1 hkq
  set ζ := logCutoffProfile
  have hζ_cd : ContDiff ℝ 2 ζ := contDiff_logCutoffProfile
  have hζ_cont : Continuous ζ := hζ_cd.continuous
  have hζ_nn : ∀ s, 0 ≤ ζ s := logCutoffProfile_nonneg
  have hζ_le : ∀ s, ζ s ≤ 1 := logCutoffProfile_le_one
  have hζ_one : ∀ s ≤ 0, ζ s = 1 := fun _ hs ↦ logCutoffProfile_eq_one_of_le hs
  have hζ_zero : ∀ s, 1 ≤ s → ζ s = 0 := fun _ hs ↦ logCutoffProfile_eq_zero_of_ge hs
  obtain ⟨C_log, hC_log_nn, hK2_log_bound⟩ :=
    exists_spaceProfileCapK2_criticalLogRadialCutoff_le_of_exp_le (E := E) hN hp hkN
      hζ_cd hζ_nn hζ_le hζ_one hζ_zero
  set A : ℝ := ∫ x : E, w x * ψ x
  set c_p : ℝ := youngCapacityConst p
  have hc_p_pos : 0 < c_p := youngCapacityConst_pos hp1
  set C_ψ : ℝ := 2 ^ (q - 1) * ∫ x : E, |Δ ψ x| ^ q
  have hC_ψ_nn : 0 ≤ C_ψ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  obtain ⟨ε, hε_mem, hε_abs⟩ := exists_eps_absorb ε₀ (c_p * C_ψ) A q hε₀_pos hA hq1
  have hε_pos : 0 < ε := hε_mem.1
  have hH_ge : ∀ x : E, 1 / 2 ≤ perturbedUnitTest ε ψ x := fun x ↦ (hH_bounds ε hε_mem x).1
  have hH_le : ∀ x : E, perturbedUnitTest ε ψ x ≤ 3 / 2 := fun x ↦ (hH_bounds ε hε_mem x).2
  have hK2_H_le := spaceProfileCapK2_perturbedUnitTest_le hp1 hε_pos.le hψ_cd hψ_cs hH_ge
  have hK2_H_lt : spaceProfileCapK2 p (perturbedUnitTest ε ψ) < ⊤ :=
    spaceProfileCapK2_perturbedUnitTest_lt_top hp1 hψ_cd hψ_cs hH_ge
  have hK2_H_toReal : (spaceProfileCapK2 p (perturbedUnitTest ε ψ)).toReal ≤ C_ψ * ε ^ q :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_ψ_nn (Real.rpow_nonneg hε_pos.le _)) hK2_H_le
  obtain ⟨R₀, -, hψ_ball⟩ := exists_tsupport_subset_ball hψ_cs
  obtain ⟨R₁, hR₁_lower⟩ := exists_integral_mul_perturbedCutoff_critical_ge
    hw_int hw_zero hε_pos hψ_cont hψ_cs hA hζ_cont hζ_nn hζ_le k
  set ωN : ℝ := (volume : Measure E).real (Metric.ball (0 : E) 1)
  set C₁ : ℝ := c_p * (3 / 2 * (I1 / I0) * ωN)
  set C₂ : ℝ := c_p * C_log
  have hR_bound : ∀ᶠ R : ℝ in atTop,
      ε * A / 4 ≤ C₁ * Real.log R ^ (-q) + C₂ * Real.log R ^ (1 - q) := by
    filter_upwards [eventually_ge_atTop (max (max (Real.exp 1) (R₀ ^ 2 + 1)) R₁)] with R hR
    have hR_exp : Real.exp 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
    have hR₀_sq : R₀ ^ 2 + 1 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have hR₁R : R₁ ≤ R := (le_max_right _ _).trans hR
    have hR_gt1 : 1 < R := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hR_exp
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
    have hlogR_pos : 0 < Real.log R := Real.log_pos hR_gt1
    obtain ⟨hη_cd, hη_cs, hη_supp, hη_nn, hI0_T, hI1_T, hratio_T⟩ :=
      hη_spec (mul_pos (sq_pos_of_pos hR_pos) hlogR_pos)
    have hK2_θ_toReal :
        (spaceProfileCapK2 p (criticalLogRadialCutoff (E := E) ζ k R)).toReal ≤
          C_log * Real.log R ^ (1 - q) :=
      ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hC_log_nn (Real.rpow_nonneg hlogR_pos.le _)) (hK2_log_bound R hR_exp)
    have hup := separable_perturbedCutoff_forcing_le hp1 hu hη_cd hη_cs hη_supp hη_nn hI0_T hI1_T
      hψ_cd hH_ge hH_le (contDiff_criticalLogRadialCutoff hζ_cd hζ_one k hR_gt1)
      (hasCompactSupport_criticalLogRadialCutoff hζ_zero hk_pos hR_gt1)
      (criticalLogRadialCutoff_nonneg hζ_nn k R) isOpen_ball
      (hψ_ball.trans (Metric.ball_subset_ball (Real.le_sqrt_of_sq_le (by linarith))))
      (criticalLogRadialCutoff_eq_one_on_ball_sqrt ζ k hR_pos)
      (spaceProfileCapK2_criticalLogRadialCutoff_lt_top hN hp hkN
        hζ_cd hζ_nn hζ_le hζ_one hζ_zero hR_gt1)
      hK2_H_lt
      (spaceProfileCapK0_criticalLogRadialCutoff_le hζ_cont hζ_nn hζ_le hζ_one hζ_zero
        hk_pos hR_gt1)
      hK2_θ_toReal hK2_H_toReal
    have hrpow_id : (R ^ 2 * Real.log R) ^ (-q) * R ^ N = Real.log R ^ (-q) := by
      calc
        (R ^ 2 * Real.log R) ^ (-q) * R ^ N
          = ((R ^ 2) ^ (-q) * Real.log R ^ (-q)) * R ^ N := by
              rw [Real.mul_rpow (sq_nonneg R) hlogR_pos.le]
        _ = ((R ^ (2 : ℝ)) ^ (-q) * R ^ (N : ℝ)) * Real.log R ^ (-q) := by
              conv_lhs => rw [← Real.rpow_natCast R 2, ← Real.rpow_natCast R N, Nat.cast_ofNat]
              ring
        _ = (R ^ (2 * (-q)) * R ^ (N : ℝ)) * Real.log R ^ (-q) := by
              rw [← Real.rpow_mul hR_pos.le]
        _ = R ^ (2 * (-q) + (N : ℝ)) * Real.log R ^ (-q) := by
              rw [← Real.rpow_add hR_pos]
        _ = R ^ (0 : ℝ) * Real.log R ^ (-q) := by congr 2; linarith [h2q]
        _ = Real.log R ^ (-q) := by rw [Real.rpow_zero, one_mul]
    have hlow := hR₁_lower R hR₁R
    rw [hratio_T] at hup
    have hcomb : ε * A / 2 ≤
        C₁ * Real.log R ^ (-q) + C₂ * Real.log R ^ (1 - q) + c_p * C_ψ * ε ^ q := by
      calc
        ε * A / 2 ≤ ∫ x : E, w x *
            perturbedCutoff (perturbedUnitTest ε ψ) (criticalLogRadialCutoff ζ k R) x := hlow
        _ ≤ c_p * (3 / 2 * (I1 / I0 * (R ^ 2 * Real.log R) ^ (-q)) * (ωN * R ^ N) +
            C_log * Real.log R ^ (1 - q) + C_ψ * ε ^ q) := hup
        _ = c_p * (3 / 2 * (I1 / I0) * ωN * ((R ^ 2 * Real.log R) ^ (-q) * R ^ N) +
            C_log * Real.log R ^ (1 - q) + C_ψ * ε ^ q) := by ring
        _ = C₁ * Real.log R ^ (-q) + C₂ * Real.log R ^ (1 - q) + c_p * C_ψ * ε ^ q := by
          rw [hrpow_id]; simp only [C₁, C₂]; ring
    linarith [hε_abs]
  have hlog_neg_q : Tendsto (fun R : ℝ ↦ Real.log R ^ (-q)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hq0).comp Real.tendsto_log_atTop
  have hlog_one_sub_q : Tendsto (fun R : ℝ ↦ Real.log R ^ (1 - q)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hq1)).comp Real.tendsto_log_atTop
    simpa [Function.comp_def, neg_sub] using hpow
  have h_tendsto : Tendsto (fun R : ℝ ↦ C₁ * Real.log R ^ (-q) + C₂ * Real.log R ^ (1 - q))
      atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using (hlog_neg_q.const_mul C₁).add (hlog_one_sub_q.const_mul C₂)
  have hle0 : ε * A / 4 ≤ 0 := ge_of_tendsto h_tendsto hR_bound
  linarith [show 0 < ε * A / 4 by positivity]

/-- **Unified zero-mass nonexistence** on a finite-dimensional real inner product space `E`:
if `w ∈ L^1(E)` is not a.e. zero with `∫ x, w x = 0`, and either `dim E ≤ 2` (with `1 < p`) or
`dim E ≥ 3` with `1 < p ≤ dim E / (dim E - 2)`, then `∂_t u - Δ_x u = |u|^p + w(x)` admits no
global weak solution in `(0, ∞) × E`. -/
theorem not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero
    {p : ℝ} (hp1 : 1 < p)
    (hp2 : 3 ≤ Module.finrank ℝ E →
      p ≤ (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2))
    {w : E → ℝ} (hw_int : Integrable w) (hw_ne : ¬ w =ᵐ[volume] 0)
    (hw_mass : ∫ x : E, w x = 0) (u : ℝ × E → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u := by
  rcases le_or_gt (Module.finrank ℝ E) 2 with hN2 | hN3
  · have hq1 : 1 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp1).symm.lt
    have hsub : (Module.finrank ℝ E : ℝ) < 2 * Real.conjExponent p := by
      have hN_le : (Module.finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hN2
      linarith
    exact not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical
      hp1 hsub hw_int hw_ne hw_mass u
  · rcases (hp2 hN3).eq_or_lt with rfl | hp_lt
    · exact not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical
        hN3 rfl hw_int hw_ne hw_mass u
    · have hN_sub : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 2 := by
        have h3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN3
        linarith
      have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
      have hmul : p * ((Module.finrank ℝ E : ℝ) - 2) < Module.finrank ℝ E :=
        (lt_div_iff₀ hN_sub).mp hp_lt
      have hsub : (Module.finrank ℝ E : ℝ) < 2 * Real.conjExponent p := by
        rw [Real.conjExponent, mul_div_assoc', lt_div_iff₀ hp_sub]
        linarith
      exact not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical
        hp1 hsub hw_int hw_ne hw_mass u

end NonexistenceGeneral

/-! ### 4. Main Euclidean Space Specialization -/

section EuclideanMain

/-- **Bandle--Levine--Zhang zero-mass nonexistence theorem**: for `N ≥ 3`, `1 < p ≤ N / (N - 2)`,
and `w ∈ L^1(ℝ^N)` not almost everywhere zero with `∫ x, w x = 0`, the inhomogeneous semilinear
heat equation `∂_t u - Δ_x u = |u|^p + w(x)` admits no global weak solution in `(0, ∞) × ℝ^N`. -/
theorem not_isGlobalWeakSemilinearHeat_zero_mass
    {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ (N : ℝ) / ((N : ℝ) - 2))
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_int : Integrable w)
    (hw_ne : ¬ w =ᵐ[volume] 0) (hw_mass : ∫ x, w x = 0)
    (u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u := by
  have hN3 : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    simpa [finrank_euclideanSpace_fin] using hN
  rcases eq_or_lt_of_le (by simpa [finrank_euclideanSpace_fin] using hp2 :
      p ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) /
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2)) with rfl | hp_lt
  · exact not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_critical
      hN3 rfl hw_int hw_ne hw_mass u
  · have hN_sub : (0 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2 := by
      have h3 : (3 : ℝ) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by exact_mod_cast hN3
      linarith
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
    have hmul : p * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) - 2) <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := (lt_div_iff₀ hN_sub).mp hp_lt
    have hsub : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < 2 * Real.conjExponent p := by
      rw [Real.conjExponent, mul_div_assoc', lt_div_iff₀ hp_sub]
      linarith
    exact not_isGlobalWeakSemilinearHeat_of_integral_zero_not_ae_zero_subcritical
      hp1 hsub hw_int hw_ne hw_mass u

/-- Continuous-forcing variant of the zero-mass nonexistence theorem on `ℝ^N`: when `w` is
continuous, integrable, nonzero (`w ≠ 0`), and satisfies `∫ x, w x = 0`, no global weak solution
exists for `N ≥ 3` and `1 < p ≤ N / (N - 2)`. -/
theorem not_isGlobalWeakSemilinearHeat_zero_mass_of_continuous
    {N : ℕ} (hN : 3 ≤ N) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ (N : ℝ) / ((N : ℝ) - 2))
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw_cont : Continuous w) (hw_int : Integrable w)
    (hw_ne : w ≠ 0) (hw_mass : ∫ x, w x = 0)
    (u : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) :
    ¬ IsGlobalWeakSemilinearHeat p w u :=
  not_isGlobalWeakSemilinearHeat_zero_mass hN hp1 hp2 hw_int
    ((hw_cont.ae_eq_iff_eq volume continuous_zero).not.mpr hw_ne) hw_mass u

end EuclideanMain

end TauCeti.PDE
