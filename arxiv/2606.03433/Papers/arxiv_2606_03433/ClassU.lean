module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski,
   "First-order Schwartian derivative and some classes of univalent functions",
   arXiv:2606.03433, https://arxiv.org/abs/2606.03433. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03433.Defs
public import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Section 2 (Class $\mathcal{U}(\lambda)$): Representation Lemma and Theorem 4

Formalizes the representation lemma (`\label{eq-10}`, `\label{eq-11}`, lines 338–348) and
**Theorem 4** (`\label{th4}`, lines 352–378) of Milutin Obradović and Nikola Tuneski,
*First-order Schwartian derivative and some classes of univalent functions* (`arXiv:2606.03433v1`),
proved under standard Lean axioms:

- **Lemma 2** (`lemma_two_classU_repr`): for every $f \in \mathcal{U}(\lambda)$ with
  $0 < \lambda \le 1$, there exists a holomorphic function $\omega$ on $\mathbb{D}$ satisfying
  $|\omega(z)| \le |z| < 1$ and $|\omega'(z)| \le 1$ on $\mathbb{D}$, Equation (10)
  $$z / f(z) = 1 - a_2 z - \lambda z \omega(z) \quad (z \in \mathbb{D} \setminus \{0\}),$$
  and Equation (11) $|c_1| \le 1$ and $|c_2| \le \frac{1}{2}(1 - |c_1|^2)$.
- **Coefficient identities** (`classU_coeffs_of_repr`): from Equation (10),
  $a_3 = \lambda c_1 + a_2^2$ and $a_4 = \lambda c_2 + 2\lambda a_2 c_1 + a_2^3$, hence
  $S'_f(0) = 24 \lambda c_2$.
- **Theorem 4** (`theorem_four_classU` and `theorem_four_classU_sharp`): for every
  $f \in \mathcal{U}(\lambda)$ with $0 < \lambda \le 1$, $|S'_f(0)| \le 12\lambda$, and equality
  is attained by the extremal function $f(z) = z / (1 - \frac{\lambda}{2} z^3)$.
-/

public section

namespace Papers.arxiv_2606_03433

open Complex Filter Metric Set Topology

/-! ### 1. Elementary Taylor-coefficient helpers on the unit disc -/

private lemma taylorCoeffZero_dslope_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (k : ℕ) :
    taylorCoeffZero (dslope f 0) k = taylorCoeffZero f (k + 1) := by
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ taylorCoeffZero f (m + 1) * w ^ m) (dslope f 0 w) := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [hf.dslope_zero]
      have h1 : taylorCoeffZero f 1 = 1 := by
        rw [taylorCoeffZero_one, hf.deriv_zero]
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
      ext m
      rcases m with _ | m
      · simp [h1]
      · simp
    · have hs := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hw
      have h0 : taylorCoeffZero f 0 = 0 := by rw [taylorCoeffZero_zero, hf.map_zero]
      have hshift : HasSum (fun m : ℕ ↦ taylorCoeffZero f (m + 1) * w ^ (m + 1)) (f w) := by
        simpa [Finset.sum_range_one, h0] using (hasSum_nat_add_iff' 1).mpr hs
      have hdiv := hshift.div_const w
      rw [hf.dslope_eq_div hw0]
      refine hdiv.congr_fun fun m ↦ ?_
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hw0]
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum k

private lemma analyticAt_of_differentiableOn_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) : AnalyticAt ℂ g 0 :=
  hg.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma hasDerivAt_iteratedDeriv_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g 0) 0 := by
  have han : ∀ m : ℕ, AnalyticAt ℂ (iteratedDeriv m g) 0 := by
    intro m
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using hg
    | succ m ih => simpa only [iteratedDeriv_succ] using ih.deriv
  rw [iteratedDeriv_succ]
  exact (han k).differentiableAt.hasDerivAt

private lemma taylorCoeffZero_mul_three {p q : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) :
    taylorCoeffZero (fun z ↦ p z * q z) 2 =
        taylorCoeffZero p 0 * taylorCoeffZero q 2 +
          taylorCoeffZero p 1 * taylorCoeffZero q 1 +
          taylorCoeffZero p 2 * taylorCoeffZero q 0 ∧
      taylorCoeffZero (fun z ↦ p z * q z) 3 =
        taylorCoeffZero p 0 * taylorCoeffZero q 3 +
          taylorCoeffZero p 1 * taylorCoeffZero q 2 +
          taylorCoeffZero p 2 * taylorCoeffZero q 1 +
          taylorCoeffZero p 3 * taylorCoeffZero q 0 := by
  have hpa : AnalyticAt ℂ p 0 := analyticAt_of_differentiableOn_ball hp
  have hqa : AnalyticAt ℂ q 0 := analyticAt_of_differentiableOn_ball hq
  have hp_sm : ContDiffAt ℂ (3 : ℕ) p 0 := hpa.contDiffAt.of_le le_top
  have hq_sm : ContDiffAt ℂ (3 : ℕ) q 0 := hqa.contDiffAt.of_le le_top
  have h2 : iteratedDeriv 2 (fun z ↦ p z * q z) 0 =
      p 0 * iteratedDeriv 2 q 0 + 2 * deriv p 0 * deriv q 0 + iteratedDeriv 2 p 0 * q 0 := by
    have hmul := iteratedDeriv_mul (n := 2) (hp_sm.of_le (by norm_num)) (hq_sm.of_le (by norm_num))
    rw [show (fun z ↦ p z * q z) = p * q from rfl, hmul]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.choose]
    norm_num
  have h3 : iteratedDeriv 3 (fun z ↦ p z * q z) 0 =
      p 0 * iteratedDeriv 3 q 0 + 3 * deriv p 0 * iteratedDeriv 2 q 0 +
        3 * iteratedDeriv 2 p 0 * deriv q 0 + iteratedDeriv 3 p 0 * q 0 := by
    have hmul := iteratedDeriv_mul (n := 3) hp_sm hq_sm
    rw [show (fun z ↦ p z * q z) = p * q from rfl, hmul]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.choose]
    norm_num
  constructor
  · simp only [taylorCoeffZero_def, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    rw [h2]
    push_cast
    ring
  · simp only [taylorCoeffZero_def, iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial]
    rw [h3]
    push_cast
    ring

private lemma taylorCoeffZero_mul_id_succ {ω : ℂ → ℂ}
    (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero (fun z ↦ z * ω z) (k + 1) = taylorCoeffZero ω k := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ) else taylorCoeffZero ω (m - 1)) * z ^ m)
        (z * ω z) := by
    intro z hz
    have hs := (hasSum_taylorCoeffZero_mul_pow hω hz).mul_left z
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    refine hs.congr_fun fun m ↦ ?_
    simp [pow_succ']
    ring
  simpa using taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)

private lemma norm_le_one_of_norm_sq_mul_lt_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hbd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z ^ 2 * φ z‖ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖φ z‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsqrt_gt : 1 < Real.sqrt ‖φ z‖ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hgt
  have hinv_lt : (Real.sqrt ‖φ z‖)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
  set r : ℝ := (max ‖z‖ (Real.sqrt ‖φ z‖)⁻¹ + 1) / 2 with hr_def
  have hmax_lt : max ‖z‖ (Real.sqrt ‖φ z‖)⁻¹ < 1 := max_lt hz_lt hinv_lt
  have hzr : ‖z‖ < r := by
    have : ‖z‖ ≤ max ‖z‖ (Real.sqrt ‖φ z‖)⁻¹ := le_max_left _ _
    linarith [hr_def]
  have hinv_r : (Real.sqrt ‖φ z‖)⁻¹ < r := by
    have : (Real.sqrt ‖φ z‖)⁻¹ ≤ max ‖z‖ (Real.sqrt ‖φ z‖)⁻¹ := le_max_right _ _
    linarith [hr_def]
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hr_lt : r < 1 := by linarith [hr_def]
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball hr_lt
  have hdiff : DiffContOnCl ℂ φ (Metric.ball 0 r) := by
    refine ⟨hφ.mono (Metric.ball_subset_ball hr_lt.le), ?_⟩
    rw [closure_ball (0 : ℂ) hr_pos.ne']
    exact (hφ.mono hsub).continuousOn
  have hle_bdry : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r), ‖φ w‖ ≤ (r ^ 2)⁻¹ := by
    intro w hw
    have hwsph : ‖w‖ = r := by
      have hmem := frontier_ball_subset_sphere hw
      simpa [Metric.mem_sphere, dist_zero_right] using hmem
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hwsph]
      exact hr_lt
    have hlt := hbd w hw_ball
    rw [norm_mul, norm_pow, hwsph] at hlt
    have hr2_pos : 0 < r ^ 2 := pow_pos hr_pos 2
    rw [← one_div, le_div_iff₀ hr2_pos]
    nlinarith
  have hle_z : ‖φ z‖ ≤ (r ^ 2)⁻¹ := by
    have hmem_cl : z ∈ closure (Metric.ball (0 : ℂ) r) :=
      subset_closure (mem_ball_zero_iff.mpr hzr)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hle_bdry hmem_cl
  have hsq_gt : (Real.sqrt ‖φ z‖)⁻¹ ^ 2 < r ^ 2 := by
    have hpos : 0 < (Real.sqrt ‖φ z‖)⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hsqrt_gt)
    nlinarith
  have hinv_eq : (Real.sqrt ‖φ z‖)⁻¹ ^ 2 = ‖φ z‖⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  rw [hinv_eq] at hsq_gt
  have hcontr : (r ^ 2)⁻¹ < ‖φ z‖ := by
    have h1 : 0 < ‖φ z‖⁻¹ := inv_pos.mpr (by linarith)
    have h2 : (r ^ 2)⁻¹ < (‖φ z‖⁻¹)⁻¹ := (inv_lt_inv₀ (pow_pos hr_pos 2) h1).mpr hsq_gt
    simpa using h2
  linarith

/-! ### 2. Lemma 2: Representation and coefficient bounds for $\mathcal{U}(\lambda)$ -/

/-- **Lemma 2** (`\label{eq-10}`, `\label{eq-11}`, `MONT-2026-3-v1.tex`, lines 338–348):
for every $f \in \mathcal{U}(\lambda)$ with $0 < \lambda \le 1$, there exists a holomorphic
function $\omega$ on $\mathbb{D}$ satisfying:
1. $|\omega(z)| \le |z| < 1$ and $|\omega'(z)| \le 1$ for all $z \in \mathbb{D}$ (with
   $\omega(0) = 0$);
2. **Equation (10)**: $z / f(z) = 1 - a_2 z - \lambda z \omega(z)$ for all
   $z \in \mathbb{D} \setminus \{0\}$ (and equivalently
   $(\mathrm{dslope}\, f\, 0\, z)^{-1} = 1 - a_2 z - \lambda z \omega(z)$ on $\mathbb{D}$);
3. **Equation (11)**: $|c_1| \le 1$ and $|c_2| \le \frac{1}{2}(1 - |c_1|^2)$, where
   $c_n = \mathrm{taylorCoeffZero}\, \omega\, n$. -/
theorem lemma_two_classU_repr {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassU lam f) :
    ∃ ω : ℂ → ℂ,
      DifferentiableOn ℂ ω (Metric.ball 0 1) ∧
      ω 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - (lam : ℂ) * z * ω z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        z / f z = 1 - taylorCoeffZero f 2 * z - (lam : ℂ) * z * ω z) ∧
      ‖taylorCoeffZero ω 1‖ ≤ 1 ∧
      ‖taylorCoeffZero ω 2‖ ≤ (1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
  let d : ℂ → ℂ := dslope f 0
  let g : ℂ → ℂ := fun z ↦ (d z)⁻¹
  let a2 : ℂ := taylorCoeffZero f 2
  let h : ℂ → ℂ := fun z ↦ g z - (1 - a2 * z)
  let ω : ℂ → ℂ := fun z ↦ -((lam : ℂ)⁻¹ * dslope h 0 z)
  have hd_diff : DifferentiableOn ℂ d (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hd_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, d z ≠ 0 := fun z hz ↦ hf.dslope_ne_zero hlam1 hz
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hd_diff.inv hd_ne
  have hg0 : g 0 = 1 := by
    simp [g, d, hf.isNormalizedAnalytic.deriv_zero]
  have hd_deriv0 : deriv d 0 = a2 := by
    have h1 := taylorCoeffZero_dslope_eq hf.isNormalizedAnalytic 1
    simpa [d, a2, taylorCoeffZero_one] using h1
  have hg_deriv0 : deriv g 0 = -a2 := by
    have hdat : HasDerivAt d a2 0 := by
      rw [← hd_deriv0]
      exact (hd_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hinv := hdat.fun_inv (by simp [d, hf.isNormalizedAnalytic.deriv_zero])
    simpa [g, d, hf.isNormalizedAnalytic.deriv_zero] using hinv.deriv
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    refine hg_diff.sub ?_
    exact (differentiableOn_const 1).sub ((differentiableOn_const a2).mul differentiableOn_id)
  have hh0 : h 0 = 0 := by
    simp [h, hg0]
  have hh_deriv0 : deriv h 0 = 0 := by
    have hg_at : HasDerivAt g (-a2) 0 := by
      rw [← hg_deriv0]
      exact (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - a2 * z) (-a2) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub
        ((hasDerivAt_id (0 : ℂ)).const_mul a2)
    simpa [h] using (hg_at.fun_sub hlin).deriv
  have hds_h_diff : DifferentiableOn ℂ (dslope h 0) (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hh_diff
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    ((differentiableOn_const ((lam : ℂ)⁻¹)).mul hds_h_diff).neg
  have hω0 : ω 0 = 0 := by
    simp [ω, dslope_same, hh_deriv0]
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0.ne'
  have hg_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      g z = 1 - a2 * z - (lam : ℂ) * z * ω z := by
    intro z _
    have hsub : h z = z * dslope h 0 z := by
      have := sub_smul_dslope h 0 z
      simpa [hh0, smul_eq_mul] using this.symm
    have hval : (lam : ℂ) * z * ω z = -(z * dslope h 0 z) := by
      dsimp [ω]
      field_simp [hlamC]
    rw [hval, ← hsub]
    dsimp [h]
    ring
  have hidentity : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z / (d z) ^ 2 - 1 = (lam : ℂ) * z ^ 2 * deriv ω z := by
    intro z hz
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    have hd_at : HasDerivAt d (deriv d z) z := (hd_diff.differentiableAt hnhds).hasDerivAt
    have hf_at : HasDerivAt f (d z + z * deriv d z) z := by
      have heq : f = fun w ↦ w * d w := funext hf.isNormalizedAnalytic.eq_mul_dslope
      rw [heq]
      simpa using (hasDerivAt_id z).fun_mul hd_at
    have hfd : deriv f z = d z + z * deriv d z := hf_at.deriv
    have hg_at1 : HasDerivAt g (-(deriv d z) / (d z) ^ 2) z := hd_at.fun_inv (hd_ne z hz)
    have hω_at : HasDerivAt ω (deriv ω z) z := (hω_diff.differentiableAt hnhds).hasDerivAt
    have hg_at2 : HasDerivAt g (-a2 - (lam : ℂ) * ω z - (lam : ℂ) * z * deriv ω z) z := by
      have hloc : g =ᶠ[𝓝 z] fun w ↦ 1 - a2 * w - (lam : ℂ) * w * ω w :=
        Filter.eventuallyEq_of_mem hnhds fun w hw ↦ hg_eq w hw
      have hrhs : HasDerivAt (fun w ↦ 1 - a2 * w - (lam : ℂ) * w * ω w)
          (0 - a2 * 1 - ((lam : ℂ) * 1 * ω z + (lam : ℂ) * z * deriv ω z)) z := by
        refine ((hasDerivAt_const z (1 : ℂ)).fun_sub
          ((hasDerivAt_id z).const_mul a2)).fun_sub ?_
        exact ((hasDerivAt_id z).const_mul (lam : ℂ)).fun_mul hω_at
      refine (hrhs.congr_of_eventuallyEq hloc).congr_deriv ?_
      ring
    have hdg : -(deriv d z) / (d z) ^ 2 = -a2 - (lam : ℂ) * ω z - (lam : ℂ) * z * deriv ω z :=
      hg_at1.unique hg_at2
    have hdz0 : d z ≠ 0 := hd_ne z hz
    have hlhs : deriv f z / (d z) ^ 2 - 1 = g z - z * (-(deriv d z) / (d z) ^ 2) - 1 := by
      rw [hfd]
      dsimp [g]
      field_simp [hdz0]
      ring
    rw [hlhs, hdg, hg_eq z hz]
    ring
  have hsq_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z ^ 2 * deriv ω z‖ < 1 := by
    intro z hz
    have hlt := hf.norm_deriv_div_dslope_sq_sub_one_lt hz
    rw [hidentity z hz, mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam0.le] at hlt
    exact (mul_lt_iff_lt_one_right hlam0).mp (by simpa [mul_comm] using hlt)
  have hderiv_diff : DifferentiableOn ℂ (deriv ω) (Metric.ball 0 1) :=
    hω_diff.deriv isOpen_ball
  have hderiv_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv ω z‖ ≤ 1 :=
    fun z hz ↦ norm_le_one_of_norm_sq_mul_lt_one hderiv_diff hsq_bd hz
  have hω_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖ := by
    intro z hz
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := ω) (s := Metric.ball (0 : ℂ) 1) (C := 1)
      (fun w hw ↦ hω_diff.differentiableAt (isOpen_ball.mem_nhds hw))
      hderiv_le (convex_ball (0 : ℂ) 1) (mem_ball_self one_pos) hz
    simpa [hω0] using hmvt
  have hc1_le : ‖taylorCoeffZero ω 1‖ ≤ 1 := by
    rw [taylorCoeffZero_one]
    exact hderiv_le 0 (mem_ball_self one_pos)
  have hc2_le : ‖taylorCoeffZero ω 2‖ ≤ (1 / 2 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) := by
    let ψ : ℂ → ℂ := fun z ↦ z * deriv ω z
    have hψ : IsSchwarzMap ψ := by
      refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.fun_mul hderiv_diff, ?_, by simp [ψ]⟩
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      calc ‖z * deriv ω z‖ = ‖z‖ * ‖deriv ω z‖ := norm_mul _ _
        _ ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left (hderiv_le z (mem_ball_zero_iff.mpr hz)) (norm_nonneg z)
        _ < 1 := by linarith
    have hle := hψ.norm_coeff_two_le
    have hdψ : deriv ψ 0 = taylorCoeffZero ω 1 := by
      have h1 : taylorCoeffZero ψ 1 = taylorCoeffZero (deriv ω) 0 :=
        taylorCoeffZero_mul_id_succ hderiv_diff 0
      simpa [taylorCoeffZero_one, taylorCoeffZero_zero] using h1
    have hd2ψ : iteratedDeriv 2 ψ 0 / 2 = 2 * taylorCoeffZero ω 2 := by
      have h2 : taylorCoeffZero ψ 2 = taylorCoeffZero (deriv ω) 1 :=
        taylorCoeffZero_mul_id_succ hderiv_diff 1
      have hcoeff : taylorCoeffZero ψ 2 = iteratedDeriv 2 ψ 0 / 2 := by
        simp [taylorCoeffZero_def, Nat.factorial]
      have hcoeff2 : taylorCoeffZero (deriv ω) 1 = 2 * taylorCoeffZero ω 2 := by
        rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_one, iteratedDeriv_succ,
          iteratedDeriv_one]
        simp only [Nat.factorial]
        push_cast
        ring
      rw [← hcoeff, h2, hcoeff2]
    rw [hdψ, hd2ψ, norm_mul, Complex.norm_ofNat] at hle
    linarith
  refine ⟨ω, hω_diff, hω0, hω_le, hderiv_le, hg_eq, ?_, hc1_le, hc2_le⟩
  intro z hz hz0
  have hds := hf.isNormalizedAnalytic.dslope_eq_div hz0
  have heq := hg_eq z hz
  dsimp [g, d, a2] at heq
  rw [hds, inv_div] at heq
  exact heq

/-! ### 3. Coefficient identities and Theorem 4 for $\mathcal{U}(\lambda)$ -/

/-- Coefficient identities in the proof of Theorem 4 (`MONT-2026-3-v1.tex`, lines 358–372):
from Equation (10), $a_3 = \lambda c_1 + a_2^2$,
$a_4 = \lambda c_2 + 2\lambda a_2 c_1 + a_2^3$, and $S'_f(0) = 24 \lambda c_2$. -/
theorem classU_coeffs_of_repr {lam : ℝ} {f ω : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hω : DifferentiableOn ℂ ω (Metric.ball 0 1)) (hω0 : ω 0 = 0)
    (hrepr : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope f 0 z)⁻¹ = 1 - taylorCoeffZero f 2 * z - (lam : ℂ) * z * ω z)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) :
    taylorCoeffZero f 3 = (lam : ℂ) * taylorCoeffZero ω 1 + (taylorCoeffZero f 2) ^ 2 ∧
      taylorCoeffZero f 4 =
        (lam : ℂ) * taylorCoeffZero ω 2 +
          2 * (lam : ℂ) * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
          (taylorCoeffZero f 2) ^ 3 ∧
      deriv (TauCeti.schwarzian f) 0 = 24 * ((lam : ℂ) * taylorCoeffZero ω 2) := by
  let p : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ 1 - taylorCoeffZero f 2 * z - (lam : ℂ) * z * ω z
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) := hf.differentiableOn_dslope
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) := by
    refine ((differentiableOn_const 1).sub
      ((differentiableOn_const (taylorCoeffZero f 2)).mul differentiableOn_id)).sub ?_
    exact ((differentiableOn_const (lam : ℂ)).mul differentiableOn_id).mul hω
  have hpq_eq : Set.EqOn (fun z ↦ p z * q z) (fun _ ↦ (1 : ℂ)) (Metric.ball 0 1) := by
    intro z hz
    dsimp [p, q]
    rw [← hrepr z hz, mul_inv_cancel₀ (hne z hz)]
  have hmul_zero : ∀ k : ℕ, 1 ≤ k → taylorCoeffZero (fun z ↦ p z * q z) k = 0 := by
    intro k hk
    have hloc : (fun z ↦ p z * q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hpq_eq
    rw [taylorCoeffZero_def, hloc.iteratedDeriv_eq k]
    rcases k with _ | k
    · omega
    · simp [iteratedDeriv_succ']
  have hp0 : taylorCoeffZero p 0 = 1 := by
    rw [taylorCoeffZero_zero]; exact hf.dslope_zero
  have hp1 : taylorCoeffZero p 1 = taylorCoeffZero f 2 := taylorCoeffZero_dslope_eq hf 1
  have hp2 : taylorCoeffZero p 2 = taylorCoeffZero f 3 := taylorCoeffZero_dslope_eq hf 2
  have hp3 : taylorCoeffZero p 3 = taylorCoeffZero f 4 := taylorCoeffZero_dslope_eq hf 3
  have hq_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦
        (if m = 0 then (1 : ℂ)
         else if m = 1 then -taylorCoeffZero f 2
         else -(lam : ℂ) * taylorCoeffZero ω (m - 1)) * z ^ m) (q z) := by
    intro z hz
    have hω_sum := (hasSum_taylorCoeffZero_mul_pow hω hz).mul_left (-(lam : ℂ) * z)
    have hω_shift : HasSum (fun m : ℕ ↦
        (if m = 0 then (0 : ℂ) else -(lam : ℂ) * taylorCoeffZero ω (m - 1)) * z ^ m)
        (-(lam : ℂ) * z * ω z) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
      refine hω_sum.congr_fun fun m ↦ ?_
      simp [pow_succ']
      ring
    have hlin : HasSum (fun m : ℕ ↦
        (if m = 0 then (1 : ℂ) else if m = 1 then -taylorCoeffZero f 2 else 0) * z ^ m)
        (1 - taylorCoeffZero f 2 * z) := by
      refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
      · exact summable_of_ne_finset_zero (s := Finset.range 2) fun m hm ↦ by
          have hm2 : 2 ≤ m := by
            rw [Finset.mem_range, not_lt] at hm; exact hm
          have h0 : m ≠ 0 := by omega
          have h1 : m ≠ 1 := by omega
          simp [h0, h1]
      · refine tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ ?_
        have hsub : Finset.range 2 ⊆ Finset.range n := Finset.range_mono hn
        rw [← Finset.sum_subset hsub]
        · simp [Finset.sum_range_succ]
          ring
        · intro m _ hm
          have hm2 : 2 ≤ m := by
            rw [Finset.mem_range, not_lt] at hm; exact hm
          have h0 : m ≠ 0 := by omega
          have h1 : m ≠ 1 := by omega
          simp [h0, h1]
    have hadd := hlin.add hω_shift
    have hq_val : 1 - taylorCoeffZero f 2 * z + -(lam : ℂ) * z * ω z = q z := by
      dsimp [q]; ring
    rw [hq_val] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp [taylorCoeffZero_zero, hω0]
      · simp
  have hq0 : taylorCoeffZero q 0 = 1 := by
    simpa using taylorCoeffZero_eq_of_hasSum_on_ball hq_sum 0
  have hq1 : taylorCoeffZero q 1 = -taylorCoeffZero f 2 := by
    simpa using taylorCoeffZero_eq_of_hasSum_on_ball hq_sum 1
  have hq2 : taylorCoeffZero q 2 = -(lam : ℂ) * taylorCoeffZero ω 1 := by
    simpa using taylorCoeffZero_eq_of_hasSum_on_ball hq_sum 2
  have hq3 : taylorCoeffZero q 3 = -(lam : ℂ) * taylorCoeffZero ω 2 := by
    simpa using taylorCoeffZero_eq_of_hasSum_on_ball hq_sum 3
  have ⟨hmul2, hmul3⟩ := taylorCoeffZero_mul_three hp_diff hq_diff
  have hz2 : taylorCoeffZero (fun z ↦ p z * q z) 2 = 0 := hmul_zero 2 (by omega)
  have hz3 : taylorCoeffZero (fun z ↦ p z * q z) 3 = 0 := hmul_zero 3 (by omega)
  rw [hz2, hp0, hp1, hp2, hq0, hq1, hq2] at hmul2
  rw [hz3, hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3] at hmul3
  have ha3 : taylorCoeffZero f 3 = (lam : ℂ) * taylorCoeffZero ω 1 + (taylorCoeffZero f 2) ^ 2 := by
    linear_combination -hmul2
  have ha4 : taylorCoeffZero f 4 =
      (lam : ℂ) * taylorCoeffZero ω 2 +
        2 * (lam : ℂ) * taylorCoeffZero f 2 * taylorCoeffZero ω 1 +
        (taylorCoeffZero f 2) ^ 3 := by
    rw [ha3] at hmul3
    linear_combination -hmul3
  refine ⟨ha3, ha4, ?_⟩
  rw [deriv_schwarzian_zero_of_isNormalizedAnalytic hf, ha3, ha4]
  ring

/-- **Theorem 4** (`\label{th4}`, `MONT-2026-3-v1.tex`, lines 352–355):
if $f \in \mathcal{U}(\lambda)$ with $0 < \lambda \le 1$, then $|S'_f(0)| \le 12\lambda$. -/
theorem theorem_four_classU {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsClassU lam f) :
    ‖deriv (TauCeti.schwarzian f) 0‖ ≤ 12 * lam := by
  obtain ⟨ω, hω_diff, hω0, _, _, hrepr, _, _, hc2⟩ :=
    lemma_two_classU_repr hlam0 hlam1 hf
  have hS := (classU_coeffs_of_repr hf.isNormalizedAnalytic hω_diff hω0 hrepr
    (fun z hz ↦ hf.dslope_ne_zero hlam1 hz)).2.2
  rw [hS, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hlam0.le]
  have h1 : ‖taylorCoeffZero ω 2‖ ≤ 1 / 2 := by nlinarith [sq_nonneg ‖taylorCoeffZero ω 1‖]
  nlinarith

/-- Extremal function $f_\lambda(z) = z / (1 - \frac{\lambda}{2} z^3)$ for Theorem 4
(`MONT-2026-3-v1.tex`, line 377). -/
noncomputable def extremalClassU (lam : ℝ) (z : ℂ) : ℂ :=
  z / (1 - ((lam / 2 : ℝ) : ℂ) * z ^ 3)

/-- Definitional unfolding of `extremalClassU`. -/
theorem extremalClassU_def (lam : ℝ) :
    extremalClassU lam = fun z ↦ z / (1 - ((lam / 2 : ℝ) : ℂ) * z ^ 3) := by
  ext z
  rw [extremalClassU]

/-- Evaluation formula for `extremalClassU`. -/
@[simp]
theorem extremalClassU_apply (lam : ℝ) (z : ℂ) :
    extremalClassU lam z = z / (1 - ((lam / 2 : ℝ) : ℂ) * z ^ 3) := by
  rw [extremalClassU]

/-- Sharpness of **Theorem 4** (`MONT-2026-3-v1.tex`, lines 376–377):
for every $0 < \lambda \le 1$, the function $f(z) = z / (1 - \frac{\lambda}{2} z^3)$ belongs to
$\mathcal{U}(\lambda)$ and attains $|S'_f(0)| = 12\lambda$. -/
theorem theorem_four_classU_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    IsClassU lam (extremalClassU lam) ∧
      ‖deriv (TauCeti.schwarzian (extremalClassU lam)) 0‖ = 12 * lam := by
  set c : ℂ := ((lam / 2 : ℝ) : ℂ)
  have hc_norm : ‖c‖ = lam / 2 := by
    rw [show c = ((lam / 2 : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hdenom_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - c * z ^ 3 ≠ 0 := by
    intro z hz h0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hcz : ‖c * z ^ 3‖ < 1 := by
      rw [norm_mul, norm_pow, hc_norm]
      have hz3 : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
      nlinarith
    have heq : c * z ^ 3 = 1 := by linear_combination -h0
    rw [heq, norm_one] at hcz
    linarith
  have hhasDeriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (extremalClassU lam) ((1 + 2 * c * z ^ 3) / (1 - c * z ^ 3) ^ 2) z := by
    intro z hz
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - c * w ^ 3) (-c * (3 * z ^ 2)) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ c * w ^ 3) (c * ((3 : ℕ) * z ^ (3 - 1))) z :=
        (hasDerivAt_pow 3 z).const_mul c
      exact ((hasDerivAt_const z (1 : ℂ)).fun_sub h1).congr_deriv (by push_cast; ring)
    have hq := (hasDerivAt_id' z).fun_div hden (hdenom_ne z hz)
    have hfun : extremalClassU lam = fun w : ℂ ↦ w / (1 - c * w ^ 3) := extremalClassU_def lam
    rw [hfun]
    refine hq.congr_deriv ?_
    ring
  have hnorm : IsNormalizedAnalytic (extremalClassU lam) := by
    refine isNormalizedAnalytic_iff.mpr ⟨?_, by simp [extremalClassU_apply], ?_⟩
    · intro z hz
      exact (hhasDeriv z hz).differentiableAt.differentiableWithinAt
    · have hd0 := (hhasDeriv 0 (mem_ball_self one_pos)).deriv
      simpa using hd0
  have hU : IsClassU lam (extremalClassU lam) := by
    refine (isClassU_iff_punctured hlam0).mpr ⟨hnorm, fun z hz hz0 ↦ ?_⟩
    have hd := (hhasDeriv z hz).deriv
    have hne := hdenom_ne z hz
    have hval : (z / extremalClassU lam z) ^ 2 * deriv (extremalClassU lam) z - 1 =
        (lam : ℂ) * z ^ 3 := by
      rw [hd, extremalClassU_apply]
      have hdiv : z / (z / (1 - c * z ^ 3)) = 1 - c * z ^ 3 := by
        field_simp [hz0, hne]
      rw [hdiv]
      have h2c : 2 * c = (lam : ℂ) := by
        dsimp [c]; push_cast; ring
      field_simp [hne]
      rw [← h2c]
      ring
    rw [hval, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam0.le]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz3 : ‖z‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
    nlinarith
  refine ⟨hU, ?_⟩
  let ω : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z ^ 2
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (differentiableOn_const (1 / 2 : ℂ)).mul (differentiableOn_id.pow 2)
  have hω0 : ω 0 = 0 := by simp [ω]
  have hds_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (extremalClassU lam) 0 z =
      (1 - c * z ^ 3)⁻¹ := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hnorm.dslope_zero]
      simp
    · rw [hnorm.dslope_eq_div hz0, extremalClassU_apply]
      change (z / (1 - c * z ^ 3)) / z = (1 - c * z ^ 3)⁻¹
      field_simp [hz0, hdenom_ne z hz]
  have ha2 : taylorCoeffZero (extremalClassU lam) 2 = 0 := by
    have h1 := taylorCoeffZero_dslope_eq hnorm 1
    rw [← h1, taylorCoeffZero_one]
    have hloc : dslope (extremalClassU lam) 0 =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 - c * z ^ 3)⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hds_eq
    rw [hloc.deriv_eq]
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - c * w ^ 3) 0 0 := by
      have h0 : HasDerivAt (fun w : ℂ ↦ c * w ^ 3) (c * ((3 : ℕ) * (0 : ℂ) ^ (3 - 1))) 0 :=
        (hasDerivAt_pow 3 (0 : ℂ)).const_mul c
      exact ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub h0).congr_deriv (by simp)
    simpa using (hden.fun_inv (by norm_num)).deriv
  have hrepr : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (dslope (extremalClassU lam) 0 z)⁻¹ =
        1 - taylorCoeffZero (extremalClassU lam) 2 * z - (lam : ℂ) * z * ω z := by
    intro z hz
    rw [hds_eq z hz, inv_inv, ha2]
    dsimp [c, ω]
    push_cast
    ring
  have hS := (classU_coeffs_of_repr hnorm hω_diff hω0 hrepr
    (fun z hz ↦ hU.dslope_ne_zero hlam1 hz)).2.2
  have hc2 : taylorCoeffZero ω 2 = 1 / 2 := by
    have hd1 : deriv ω = fun z ↦ z := funext fun z ↦ by
      have h := (hasDerivAt_pow 2 z).const_mul (1 / 2 : ℂ)
      rw [h.deriv]; norm_num; ring
    rw [taylorCoeffZero_def, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    simp [Nat.factorial]
  rw [hS, hc2]
  have hval : 24 * ((lam : ℂ) * (1 / 2 : ℂ)) = ((12 * lam : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

end Papers.arxiv_2606_03433
