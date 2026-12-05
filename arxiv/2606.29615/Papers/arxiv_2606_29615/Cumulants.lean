module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia de la Cerda, "A Characterization of
   the Cumulants as Continuous Moment-Based Statistics", arXiv:2606.29615,
   https://arxiv.org/abs/2606.29615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29615.Defs
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance

/-!
# Section 1: Characteristic-Function Cumulants, Bell Inversion, and Moment Equivalence

This module formalizes Section 1 of Sofia de la Cerda's *A Characterization of the Cumulants as
Continuous Moment-Based Statistics* (`arXiv:2606.29615`):

1. Local $C^n$ regularity and iterated derivatives at $0$ of
   $t \mapsto \log \mathbb{E}[e^{i t X}] = \log(\mathrm{charFun}\,(P.\mathrm{map}\,X)\,t)$ for
   $X \in L^n(P)$, identifying the coefficients with `bellCumulant P k X`.
2. The little-$o$ Taylor expansion $\log \mathbb{E}[e^{i t X}] =
   \sum_{\ell=1}^n \frac{(it)^\ell}{\ell!} \kappa_\ell(X) + o(t^n)$ as $t \to 0$ and uniqueness of
   its coefficients.
3. Additivity of `bellCumulant` for independent random variables $X, Y \in L^n(P)$.
4. Faà di Bruno polynomial inversion between moments and cumulants, coincidence of `bellCumulant`
   with MGF-based `ProbabilityTheory.cumulant` on the interior of `integrableExpSet`, vanishing of
   higher Gaussian cumulants, and the mutually inverse polynomial equivalence `momentCumulantEquiv`.

## Main declarations

- `Papers.arxiv_2606_29615.memLp_id_map_of_memLp`: pushforward $L^p$-regularity of `id`.
- `Papers.arxiv_2606_29615.contDiffAt_log_charFun`: $C^n$ regularity at $0$ of
  `fun t ↦ Complex.log (charFun (P.map X) t)` for `MemLp X n P`.
- `Papers.arxiv_2606_29615.iteratedDeriv_log_charFun_zero`: exact identification of the $k$-th
  derivative at $0$ of `Complex.log (charFun (P.map X) ·)` with $i^k \kappa_k(X)$.
- `Papers.arxiv_2606_29615.log_charFun_sub_bellCumulant_isLittleO`,
  `Papers.arxiv_2606_29615.bellCumulant_unique_of_log_charFun_isLittleO`: characteristic
  function Taylor expansion and coefficient uniqueness.
- `Papers.arxiv_2606_29615.bellCumulant_add_of_indepFun`: additivity under independence on $L^n$.
- `Papers.arxiv_2606_29615.completeBellPoly_bellCumulant`,
  `Papers.arxiv_2606_29615.moment_eq_completeBellPoly_bellCumulant`,
  `Papers.arxiv_2606_29615.bellCumulant_eq_cumulant`,
  `Papers.arxiv_2606_29615.momentCumulantEquiv`: Bell polynomial inversion, agreement with
  MGF cumulants, and the polynomial equivalence between cumulants and moments.

## Source correspondence

- `main.tex` (`arXiv:2606.29615`, Section 1, lines 64–107).
-/

public section

namespace Papers.arxiv_2606_29615

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Real

section LogCharFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `X` belongs to $L^p(P)$, then `id` belongs to $L^p(P.\mathrm{map}\,X)$. -/
theorem memLp_id_map_of_memLp {p : ℝ≥0∞} {X : Ω → ℝ} (hX : MemLp X p P) :
    MemLp (id : ℝ → ℝ) p (P.map X) :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX

/-- For a probability measure `P` and $X \in L^n(P)$, the principal branch log-characteristic
function $t \mapsto \log(\mathrm{charFun}\,(P.\mathrm{map}\,X)\,t)$ is $C^n$ in a neighborhood of
$t = 0$. -/
theorem contDiffAt_log_charFun [IsProbabilityMeasure P] {n : ℕ} {X : Ω → ℝ}
    (hX : MemLp X n P) :
    ContDiffAt ℝ n (fun t : ℝ ↦ Complex.log (charFun (P.map X) t)) 0 := by
  have hphi : ContDiffAt ℝ n (charFun (P.map X)) 0 :=
    (contDiff_charFun (memLp_id_map_of_memLp hX)).contDiffAt
  have hphi0 : charFun (P.map X) 0 = 1 := by
    rw [charFun_zero, probReal_univ, Complex.ofReal_one]
  have hlog : ContDiffAt ℝ n Complex.log (charFun (P.map X) 0) := by
    rw [hphi0]
    exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  exact hlog.comp 0 hphi

private lemma iteratedDeriv_charFun_map_zero [IsProbabilityMeasure P] {n r : ℕ} {X : Ω → ℝ}
    (hX : MemLp X n P) (hr : r ≤ n) :
    iteratedDeriv r (charFun (P.map X)) 0 = Complex.I ^ r * (moment X r P : ℂ) := by
  have hXr : MemLp (id : ℝ → ℝ) r (P.map X) :=
    (memLp_id_map_of_memLp hX).mono_exponent (by exact_mod_cast hr)
  have hm : moment (id : ℝ → ℝ) r (P.map X) = ∫ x : ℝ, x ^ r ∂(P.map X) := by
    rw [moment_def]
    rfl
  rw [iteratedDeriv_charFun_zero hXr, ← hm, moment_id_map hX.aemeasurable r]

/-- For a probability measure `P`, $X \in L^n(P)$, and $k \le n$, the $k$-th derivative at $0$ of
$t \mapsto \log(\mathrm{charFun}\,(P.\mathrm{map}\,X)\,t)$ equals $i^k \kappa_k(X)$. -/
theorem iteratedDeriv_log_charFun_zero [IsProbabilityMeasure P] {n k : ℕ} {X : Ω → ℝ}
    (hX : MemLp X n P) (hkn : k ≤ n) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.log (charFun (P.map X) t)) 0 =
      Complex.I ^ k * (bellCumulant P k X : ℂ) := by
  let φ : ℝ → ℂ := charFun (P.map X)
  let ψ : ℝ → ℂ := fun t ↦ Complex.log (φ t)
  change iteratedDeriv k ψ 0 = Complex.I ^ k * (bellCumulant P k X : ℂ)
  rcases eq_or_ne k 0 with rfl | hk0
  · have hφ0 : φ 0 = 1 := by simp [φ, charFun_zero]
    simp [ψ, hφ0]
  have hn1 : 1 ≤ n := by omega
  have hφ_diff : Differentiable ℝ φ :=
    (contDiff_charFun ((memLp_id_map_of_memLp hX).mono_exponent
      (by exact_mod_cast hn1))).differentiable one_ne_zero
  have hφ0_slit : φ 0 ∈ Complex.slitPlane := by
    have hφ0 : φ 0 = 1 := by simp [φ, charFun_zero]
    rw [hφ0]
    exact Complex.one_mem_slitPlane
  have h_slit : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ∈ Complex.slitPlane :=
    (continuous_charFun (μ := P.map X)).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hφ0_slit)
  have h_deriv_eq : deriv φ =ᶠ[𝓝 0] φ * deriv ψ := by
    filter_upwards [h_slit] with t ht
    have hdψ : HasDerivAt ψ (deriv φ t / φ t) t :=
      (hφ_diff.differentiableAt (x := t)).hasDerivAt.clog_real ht
    have hne : φ t ≠ 0 := Complex.slitPlane_ne_zero ht
    rw [Pi.mul_apply, hdψ.deriv, mul_div_cancel₀ _ hne]
  let x : ℕ → ℂ := fun m ↦ (moment X m P : ℂ)
  let κ : ℕ → ℂ := fun m ↦ (Complex.I ^ m)⁻¹ * iteratedDeriv m ψ 0
  have hrec : ∀ m < n, x (m + 1) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℂ) * (if m - j = 0 then 1 else x (m - j)) * κ (j + 1) := by
    intro m hm
    have hφ_cd : ContDiffAt ℝ m φ 0 :=
      (contDiff_charFun ((memLp_id_map_of_memLp hX).mono_exponent
        (by exact_mod_cast hm.le))).contDiffAt
    have hψ'_cd : ContDiffAt ℝ m (deriv ψ) 0 :=
      (contDiffAt_log_charFun hX).derivWithin (by exact_mod_cast hm)
    have hstep : iteratedDeriv (m + 1) φ 0 =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℂ) * iteratedDeriv (m - j) φ 0 * iteratedDeriv (j + 1) ψ 0 := by
      rw [iteratedDeriv_succ', h_deriv_eq.iteratedDeriv_eq m,
        iteratedDeriv_mul (f := φ) (g := deriv ψ) hφ_cd hψ'_cd, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show m + 1 - 1 - j = m - j from rfl, Nat.choose_symm hjm, Nat.sub_sub_self hjm,
        ← iteratedDeriv_succ']
    have hlhs : iteratedDeriv (m + 1) φ 0 = Complex.I ^ (m + 1) * x (m + 1) :=
      iteratedDeriv_charFun_map_zero hX hm
    have hrhs :
        ∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℂ) * iteratedDeriv (m - j) φ 0 * iteratedDeriv (j + 1) ψ 0 =
          Complex.I ^ (m + 1) *
            ∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℂ) * (if m - j = 0 then 1 else x (m - j)) * κ (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmj_le : m - j ≤ n := (Nat.sub_le m j).trans hm.le
      rw [iteratedDeriv_charFun_map_zero hX hmj_le]
      have hxmj : (if m - j = 0 then 1 else x (m - j)) = x (m - j) := by
        split_ifs with h0
        · simp [x, h0, moment_def]
        · rfl
      have hκ : iteratedDeriv (j + 1) ψ 0 = Complex.I ^ (j + 1) * κ (j + 1) := by
        simp only [κ]
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_mul]
      have hI : Complex.I ^ (m - j) * Complex.I ^ (j + 1) = Complex.I ^ (m + 1) := by
        rw [← pow_add, show (m - j) + (j + 1) = m + 1 by omega]
      rw [hxmj, hκ]
      calc
        (m.choose j : ℂ) * (Complex.I ^ (m - j) * x (m - j)) * (Complex.I ^ (j + 1) * κ (j + 1))
          = (Complex.I ^ (m - j) * Complex.I ^ (j + 1)) *
              ((m.choose j : ℂ) * x (m - j) * κ (j + 1)) := by ring
        _ = Complex.I ^ (m + 1) * ((m.choose j : ℂ) * x (m - j) * κ (j + 1)) := by rw [hI]
    rw [hlhs, hrhs] at hstep
    exact mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) hstep
  have hk_eq := Combinatorics.eq_logarithmicBellPoly_of_rec hrec k (Nat.pos_of_ne_zero hk0) hkn
  have hmap : Combinatorics.logarithmicBellPoly k x = (bellCumulant P k X : ℂ) := by
    rw [bellCumulant_def]
    change Combinatorics.logarithmicBellPoly k x =
      algebraMap ℝ ℂ (Combinatorics.logarithmicBellPoly k fun m ↦ moment X m P)
    rw [Combinatorics.map_logarithmicBellPoly (algebraMap ℝ ℂ)]
    rfl
  rw [hmap] at hk_eq
  calc
    iteratedDeriv k ψ 0 = Complex.I ^ k * κ k := by
      simp only [κ]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_mul]
    _ = Complex.I ^ k * (bellCumulant P k X : ℂ) := by rw [hk_eq]

end LogCharFun

section TaylorAndUniqueness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Taylor expansion of the log-characteristic function around $0$ in little-$o$ form:
for a probability measure `P` and $X \in L^n(P)$,
$\log \mathbb{E}[e^{i t X}] = \sum_{\ell=1}^n \frac{(i t)^\ell}{\ell!}\kappa_\ell(X) + o(t^n)$ as
$t \to 0$. -/
theorem log_charFun_sub_bellCumulant_isLittleO [IsProbabilityMeasure P] {n : ℕ} {X : Ω → ℝ}
    (hX : MemLp X n P) :
    (fun t : ℝ ↦ Complex.log (charFun (P.map X) t) -
      ∑ ℓ ∈ Finset.Icc 1 n,
        ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (bellCumulant P ℓ X : ℂ)) =o[𝓝 0]
      fun t ↦ t ^ n := by
  let ψ : ℝ → ℂ := fun t ↦ Complex.log (charFun (P.map X) t)
  have hcd : ContDiffAt ℝ n ψ 0 := contDiffAt_log_charFun hX
  obtain ⟨u, huo, h0u, hψu⟩ := hcd.contDiffOn' le_rfl (by simp)
  simp only [Set.mem_univ, Set.insert_eq_of_mem, Set.univ_inter] at hψu
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp huo 0 h0u
  have hlo := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) (hψu.mono hball)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hr)] at hlo
  have hpoly : ∀ t : ℝ, taylorWithinEval ψ n (Metric.ball 0 r) 0 t =
      ∑ ℓ ∈ Finset.Icc 1 n,
        ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (bellCumulant P ℓ X : ℂ) := by
    intro t
    rw [taylor_within_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
    have h0term : (((0 : ℕ).factorial : ℝ)⁻¹ * (t - 0) ^ 0) •
        iteratedDerivWithin 0 ψ (Metric.ball 0 r) 0 = 0 := by
      have hid0 : iteratedDerivWithin 0 ψ (Metric.ball 0 r) 0 = iteratedDeriv 0 ψ 0 :=
        iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
          (hcd.of_le (by simp)) (Metric.mem_ball_self hr)
      rw [hid0, iteratedDeriv_log_charFun_zero hX (Nat.zero_le n)]
      simp
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext ℓ
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [h0term, zero_add, hIco]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓn : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
    have hidℓ : iteratedDerivWithin ℓ ψ (Metric.ball 0 r) 0 = iteratedDeriv ℓ ψ 0 :=
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hcd.of_le (by exact_mod_cast hℓn)) (Metric.mem_ball_self hr)
    rw [hidℓ, iteratedDeriv_log_charFun_zero hX hℓn, sub_zero, Complex.real_smul]
    push_cast
    rw [mul_pow, div_eq_mul_inv]
    ring
  simpa only [sub_zero, hpoly] using hlo

private lemma bellCumulant_diff_eq_zero_of_isLittleO {n : ℕ} {d : ℕ → ℝ}
    (ho : (fun t : ℝ ↦ ∑ ℓ ∈ Finset.Icc 1 n,
      ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ)) =o[𝓝 0] fun t ↦ t ^ n) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → d ℓ = 0 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro h1 hℓn
    have hpow_O : (fun t : ℝ ↦ t ^ n) =O[𝓝 0] fun t : ℝ ↦ t ^ ℓ := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      have hdist : |t| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact ht.le
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hℓn
      rw [pow_add, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, one_mul]
      exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) ℓ) (pow_le_one₀ (abs_nonneg _) hdist)
    have hoℓ : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 n,
        ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ)) =o[𝓝 0] fun t ↦ t ^ ℓ :=
      ho.trans_isBigO hpow_O
    have htail : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc (ℓ + 1) n,
        ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ)) =o[𝓝 0] fun t ↦ t ^ ℓ := by
      refine Asymptotics.IsLittleO.fun_sum fun j hj ↦ ?_
      have hℓj : ℓ + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hℓj
      have hzero : (fun t : ℝ ↦
          ((Complex.I ^ j / (j.factorial : ℂ)) * (d j : ℂ)) * (t : ℂ) ^ (r + 1)) =o[𝓝 0]
          fun _ ↦ (1 : ℝ) := by
        rw [Asymptotics.isLittleO_one_iff]
        have hc : Continuous fun t : ℝ ↦
            ((Complex.I ^ j / (j.factorial : ℂ)) * (d j : ℂ)) * (t : ℂ) ^ (r + 1) :=
          continuous_const.mul (Complex.continuous_ofReal.pow (r + 1))
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hprod : (fun t : ℝ ↦ ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ)) =
          fun t : ℝ ↦ (t : ℂ) ^ ℓ *
            (((Complex.I ^ j / (j.factorial : ℂ)) * (d j : ℂ)) * (t : ℂ) ^ (r + 1)) := by
        ext t
        have hj_eq : j = ℓ + (r + 1) := by omega
        rw [hj_eq, mul_pow, pow_add (t : ℂ)]
        ring
      rw [hprod]
      rw [Asymptotics.isLittleO_iff] at hzero ⊢
      intro c hc
      filter_upwards [hzero hc] with t ht
      rw [norm_one, mul_one] at ht
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
        mul_comm c]
      exact mul_le_mul_of_nonneg_left ht (pow_nonneg (abs_nonneg t) ℓ)
    have hsplit : ∀ t : ℝ, ∑ j ∈ Finset.Icc 1 n,
        ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ) =
        ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ) +
          ∑ j ∈ Finset.Icc (ℓ + 1) n,
            ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ) := by
      intro t
      have hIcc : Finset.Icc 1 n = Finset.Icc 1 ℓ ∪ Finset.Icc (ℓ + 1) n := by
        ext j
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 ℓ) (Finset.Icc (ℓ + 1) n) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2
        omega
      rw [hIcc, Finset.sum_union hdisj]
      congr 1
      have hIcc_split : Finset.Icc 1 ℓ = insert ℓ (Finset.Icc 1 (ℓ - 1)) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnotmem : ℓ ∉ Finset.Icc 1 (ℓ - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc_split, Finset.sum_insert hnotmem]
      have hprev : ∑ j ∈ Finset.Icc 1 (ℓ - 1),
          ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjlt : j < ℓ := by
          have := (Finset.mem_Icc.mp hj).2
          omega
        rw [ih j hjlt hj1 (hjlt.le.trans hℓn), Complex.ofReal_zero, mul_zero]
      rw [hprev, add_zero]
    have hsingle : (fun t : ℝ ↦ ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ)) =o[𝓝 0]
        fun t ↦ t ^ ℓ := by
      have hdiff := hoℓ.sub htail
      have heq : (fun t : ℝ ↦ (∑ j ∈ Finset.Icc 1 n,
          ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ)) -
          ∑ j ∈ Finset.Icc (ℓ + 1) n,
            ((Complex.I * t) ^ j / (j.factorial : ℂ)) * (d j : ℂ)) =
          fun t : ℝ ↦ ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ) := by
        ext t
        rw [hsplit t, add_sub_cancel_right]
      rwa [heq] at hdiff
    have hnorm_zero : ‖(Complex.I ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      rw [Asymptotics.isLittleO_iff] at hsingle
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hsingle hε)
      set t : ℝ := δ / 2
      have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ
      have ht_ne : t ≠ 0 := ne_of_gt (half_pos hδ)
      have hpow_pos : 0 < |t ^ ℓ| := abs_pos.mpr (pow_ne_zero ℓ ht_ne)
      have hle : ‖((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ)‖ ≤ ε * ‖t ^ ℓ‖ :=
        hball ht_mem
      have hfact : ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ) =
          (t : ℂ) ^ ℓ * ((Complex.I ^ ℓ / (ℓ.factorial : ℂ)) * (d ℓ : ℂ)) := by
        rw [mul_pow]
        ring
      rw [hfact, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow,
        Real.norm_eq_abs, mul_comm ε] at hle
      exact le_of_mul_le_mul_left hle hpow_pos
    have hmul_zero := norm_eq_zero.mp hnorm_zero
    have hcoeff_ne : Complex.I ^ ℓ / (ℓ.factorial : ℂ) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ))
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left hcoeff_ne)

/-- Uniqueness of the log-characteristic Taylor coefficients: any real sequence `c` satisfying the
same little-$o$ expansion around $t = 0$ up to order $n$ agrees with `bellCumulant P · X` on
$1 \le \ell \le n$. -/
theorem bellCumulant_unique_of_log_charFun_isLittleO [IsProbabilityMeasure P] {n : ℕ}
    {X : Ω → ℝ} (hX : MemLp X n P) {c : ℕ → ℝ}
    (hc : (fun t : ℝ ↦ Complex.log (charFun (P.map X) t) -
      ∑ ℓ ∈ Finset.Icc 1 n,
        ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (c ℓ : ℂ)) =o[𝓝 0]
      fun t ↦ t ^ n) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ n → c ℓ = bellCumulant P ℓ X := by
  have hdiff := (log_charFun_sub_bellCumulant_isLittleO hX).sub hc
  have heq : (fun t : ℝ ↦
      (Complex.log (charFun (P.map X) t) -
        ∑ ℓ ∈ Finset.Icc 1 n,
          ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (bellCumulant P ℓ X : ℂ)) -
      (Complex.log (charFun (P.map X) t) -
        ∑ ℓ ∈ Finset.Icc 1 n, ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * (c ℓ : ℂ))) =
      fun t : ℝ ↦ ∑ ℓ ∈ Finset.Icc 1 n,
        ((Complex.I * t) ^ ℓ / (ℓ.factorial : ℂ)) * ((c ℓ - bellCumulant P ℓ X : ℝ) : ℂ) := by
    ext t
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    push_cast
    ring
  rw [heq] at hdiff
  intro ℓ h1 hℓn
  exact sub_eq_zero.mp (bellCumulant_diff_eq_zero_of_isLittleO hdiff ℓ h1 hℓn)

end TaylorAndUniqueness

section IndependenceAdditivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- On a neighborhood of $0$, the principal logarithm of the characteristic function of an
independent sum $X + Y$ splits as the sum of the principal logarithms. -/
theorem log_charFun_add_eventuallyEq_of_indepFun [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : X ⟂ᵢ[P] Y) :
    (fun t : ℝ ↦ Complex.log (charFun (P.map (X + Y)) t)) =ᶠ[𝓝 0]
      fun t : ℝ ↦ Complex.log (charFun (P.map X) t) + Complex.log (charFun (P.map Y) t) := by
  have hchar : charFun (P.map (X + Y)) = charFun (P.map X) * charFun (P.map Y) :=
    hXY.charFun_map_add_eq_mul hX hY
  have hreX0 : 0 < (charFun (P.map X) 0).re := by simp [charFun_zero]
  have hreY0 : 0 < (charFun (P.map Y) 0).re := by simp [charFun_zero]
  have hreX : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (charFun (P.map X) t).re :=
    (Complex.continuous_re.comp (continuous_charFun (μ := P.map X))).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hreX0)
  have hreY : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (charFun (P.map Y) t).re :=
    (Complex.continuous_re.comp (continuous_charFun (μ := P.map Y))).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hreY0)
  filter_upwards [hreX, hreY] with t htX htY
  have hneX : charFun (P.map X) t ≠ 0 := fun h ↦ by simp [h] at htX
  have hneY : charFun (P.map Y) t ≠ 0 := fun h ↦ by simp [h] at htY
  have hargX : |Complex.arg (charFun (P.map X) t)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl htX)
  have hargY : |Complex.arg (charFun (P.map Y) t)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl htY)
  have harg_sum :
      Complex.arg (charFun (P.map X) t) + Complex.arg (charFun (P.map Y) t) ∈ Set.Ioc (-π) π := by
    rw [abs_lt] at hargX hargY
    exact ⟨by linarith, by linarith⟩
  rw [hchar, Pi.mul_apply, (Complex.log_mul_eq_add_log_iff hneX hneY).mpr harg_sum]

/-- **Additivity of moment-based cumulants under independence**: if $X, Y \in L^n(P)$ are
independent on a probability space `(Ω, P)`, then $\kappa_\ell(X + Y) = \kappa_\ell(X) +
\kappa_\ell(Y)$ for every $\ell \le n$. -/
theorem bellCumulant_add_of_indepFun [IsProbabilityMeasure P] {n ℓ : ℕ} {X Y : Ω → ℝ}
    (hX : MemLp X n P) (hY : MemLp Y n P) (hXY : X ⟂ᵢ[P] Y) (hℓ : ℓ ≤ n) :
    bellCumulant P ℓ (X + Y) = bellCumulant P ℓ X + bellCumulant P ℓ Y := by
  have hadd : MemLp (X + Y) n P := hX.add hY
  have hev := log_charFun_add_eventuallyEq_of_indepFun hX.aemeasurable hY.aemeasurable hXY
  have hderiv := hev.iteratedDeriv_eq ℓ
  change _ = iteratedDeriv ℓ
      ((fun t ↦ Complex.log (charFun (P.map X) t)) +
        (fun t ↦ Complex.log (charFun (P.map Y) t))) 0 at hderiv
  rw [iteratedDeriv_log_charFun_zero hadd hℓ,
    iteratedDeriv_add (f := fun t ↦ Complex.log (charFun (P.map X) t))
      (g := fun t ↦ Complex.log (charFun (P.map Y) t))
      ((contDiffAt_log_charFun hX).of_le (by exact_mod_cast hℓ))
      ((contDiffAt_log_charFun hY).of_le (by exact_mod_cast hℓ)),
    iteratedDeriv_log_charFun_zero hX hℓ, iteratedDeriv_log_charFun_zero hY hℓ] at hderiv
  have hmul : Complex.I ^ ℓ * (bellCumulant P ℓ (X + Y) : ℂ) =
      Complex.I ^ ℓ * ((bellCumulant P ℓ X + bellCumulant P ℓ Y : ℝ) : ℂ) := by
    rw [hderiv]
    push_cast
    ring
  exact Complex.ofReal_inj.mp (mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) hmul)

/-- Pointwise-sum form of `bellCumulant_add_of_indepFun`. -/
theorem bellCumulant_fun_add_of_indepFun [IsProbabilityMeasure P] {n ℓ : ℕ} {X Y : Ω → ℝ}
    (hX : MemLp X n P) (hY : MemLp Y n P) (hXY : X ⟂ᵢ[P] Y) (hℓ : ℓ ≤ n) :
    bellCumulant P ℓ (fun ω ↦ X ω + Y ω) = bellCumulant P ℓ X + bellCumulant P ℓ Y :=
  bellCumulant_add_of_indepFun hX hY hXY hℓ

end IndependenceAdditivity

section BellInversionAndEquivalence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expressing raw moments in terms of `bellCumulant` via complete exponential Bell polynomials:
$B_k(\kappa_1(X), \dots, \kappa_k(X)) = \mathbb{E}[X^k]$ for $k \ge 1$ (and $1$ at $k = 0$). -/
theorem completeBellPoly_bellCumulant (P : Measure Ω) (k : ℕ) (X : Ω → ℝ) :
    Combinatorics.completeBellPoly k (fun m ↦ bellCumulant P m X) =
      if k = 0 then 1 else moment X k P := by
  have hfun : (fun m ↦ bellCumulant P m X) =
      fun m ↦ Combinatorics.logarithmicBellPoly m (fun r ↦ moment X r P) :=
    funext fun m ↦ bellCumulant_def P m X
  rw [hfun, Combinatorics.completeBellPoly_comp_logarithmicBellPoly]

/-- For every $k \ge 1$, the $k$-th raw moment is the complete exponential Bell polynomial in
the moment-based cumulants $\kappa_1(X), \dots, \kappa_k(X)$. -/
theorem moment_eq_completeBellPoly_bellCumulant (P : Measure Ω) {k : ℕ} (hk : 1 ≤ k)
    (X : Ω → ℝ) :
    moment X k P = Combinatorics.completeBellPoly k (fun m ↦ bellCumulant P m X) := by
  rw [completeBellPoly_bellCumulant, ite_eq_right (Nat.ne_of_gt hk)]

/-- On a probability space, `moment X k P = Combinatorics.completeBellPoly k (bellCumulant P · X)`
for every $k \in \mathbb{N}$ (including $k = 0$). -/
theorem moment_eq_completeBellPoly_bellCumulant_of_prob (P : Measure Ω)
    [IsProbabilityMeasure P] (k : ℕ) (X : Ω → ℝ) :
    moment X k P = Combinatorics.completeBellPoly k (fun m ↦ bellCumulant P m X) := by
  rw [completeBellPoly_bellCumulant]
  cases k with
  | zero => simp [moment_def]
  | succ m => rfl

/-- On a probability space, whenever $0$ lies in the interior of `integrableExpSet X P`, the
moment-based cumulant `bellCumulant P k X` coincides with the MGF-based classical cumulant
`ProbabilityTheory.cumulant X k P` for every $k \in \mathbb{N}$. -/
theorem bellCumulant_eq_cumulant {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X P)) (k : ℕ) :
    bellCumulant P k X = ProbabilityTheory.cumulant X k P := by
  cases k with
  | zero => simp
  | succ m =>
    have hrec : ∀ j < m + 1, moment X (j + 1) P =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * (if j - i = 0 then 1 else moment X (j - i) P) *
            ProbabilityTheory.cumulant X (i + 1) P := by
      intro j _
      rw [ProbabilityTheory.moment_succ_eq_sum_moment_mul_cumulant hX j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h0
      · simp [h0, moment_def]
      · rfl
    have heq := Combinatorics.eq_logarithmicBellPoly_of_rec
      (x := fun r ↦ moment X r P) (κ := fun r ↦ ProbabilityTheory.cumulant X r P)
      hrec (m + 1) (Nat.succ_pos m) le_rfl
    rw [bellCumulant_def, ← heq]

/-- First `bellCumulant` of a real Gaussian random variable $X \sim \mathcal{N}(m, v)$. -/
theorem bellCumulant_gaussianReal_one {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) :
    bellCumulant P 1 X = m := by
  rw [← bellCumulant_id_map hX.aemeasurable 1, hX.map_eq,
    bellCumulant_eq_cumulant (by simp) 1, cumulant_id_gaussianReal_one]

/-- Second `bellCumulant` of a real Gaussian random variable $X \sim \mathcal{N}(m, v)$. -/
theorem bellCumulant_gaussianReal_two {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) :
    bellCumulant P 2 X = v := by
  rw [← bellCumulant_id_map hX.aemeasurable 2, hX.map_eq,
    bellCumulant_eq_cumulant (by simp) 2, cumulant_id_gaussianReal_two]

/-- Vanishing of higher-order ($k \ge 3$) `bellCumulant`s of a real Gaussian random variable. -/
theorem bellCumulant_gaussianReal_of_three_le {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal m v) P) {k : ℕ} (hk : 3 ≤ k) :
    bellCumulant P k X = 0 := by
  rw [← bellCumulant_id_map hX.aemeasurable k, hX.map_eq,
    bellCumulant_eq_cumulant (by simp) k, cumulant_id_gaussianReal_of_three_le m v hk]

/-- The mutually inverse polynomial equivalence `(Fin n → ℝ) ≃ (Fin n → ℝ)` sending cumulant
tuples $(x_1, \dots, x_n)$ to moment tuples $(B_1(x), \dots, B_n(x))$ with inverse
$(u_1, \dots, u_n) \mapsto (\overline{B}_1(u), \dots, \overline{B}_n(u))$. -/
@[expose] noncomputable def momentCumulantEquiv (n : ℕ) : (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun x i := Combinatorics.completeBellPoly (i.1 + 1) (extendSeq x)
  invFun u i := Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u)
  left_inv x := by
    ext i
    have hcongr :
        Combinatorics.logarithmicBellPoly (i.1 + 1)
            (extendSeq fun j : Fin n ↦ Combinatorics.completeBellPoly (j.1 + 1) (extendSeq x)) =
          Combinatorics.logarithmicBellPoly (i.1 + 1)
            (fun m ↦ Combinatorics.completeBellPoly m (extendSeq x)) := by
      refine Combinatorics.logarithmicBellPoly_congr fun m hm1 hmi ↦ ?_
      have hmn : m ≤ n := hmi.trans i.isLt
      rw [extendSeq_eq_of_le _ hm1 hmn]
      congr 1
      dsimp
      omega
    dsimp only
    rw [hcongr, Combinatorics.logarithmicBellPoly_comp_completeBellPoly,
      ite_eq_right (Nat.succ_ne_zero i.1), extendSeq_apply]
  right_inv u := by
    ext i
    have hcongr :
        Combinatorics.completeBellPoly (i.1 + 1)
            (extendSeq fun j : Fin n ↦
              Combinatorics.logarithmicBellPoly (j.1 + 1) (extendSeq u)) =
          Combinatorics.completeBellPoly (i.1 + 1)
            (fun m ↦ Combinatorics.logarithmicBellPoly m (extendSeq u)) := by
      refine Combinatorics.completeBellPoly_congr fun m hm1 hmi ↦ ?_
      have hmn : m ≤ n := hmi.trans i.isLt
      rw [extendSeq_eq_of_le _ hm1 hmn]
      congr 1
      dsimp
      omega
    dsimp only
    rw [hcongr, Combinatorics.completeBellPoly_comp_logarithmicBellPoly,
      ite_eq_right (Nat.succ_ne_zero i.1), extendSeq_apply]

/-- Definitional unfolding of the forward map of `momentCumulantEquiv`. -/
theorem momentCumulantEquiv_def (n : ℕ) (x : Fin n → ℝ) :
    momentCumulantEquiv n x = fun i ↦ Combinatorics.completeBellPoly (i.1 + 1) (extendSeq x) := by
  rfl

/-- Definitional unfolding of the inverse map of `momentCumulantEquiv`. -/
theorem momentCumulantEquiv_symm_def (n : ℕ) (u : Fin n → ℝ) :
    (momentCumulantEquiv n).symm u =
      fun i ↦ Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u) := by
  rfl

/-- Coordinate evaluation of the forward map of `momentCumulantEquiv`. -/
@[simp, grind =]
theorem momentCumulantEquiv_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    momentCumulantEquiv n x i = Combinatorics.completeBellPoly (i.1 + 1) (extendSeq x) := by
  rfl

/-- Coordinate evaluation of the inverse map of `momentCumulantEquiv`. -/
@[simp, grind =]
theorem momentCumulantEquiv_symm_apply (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    (momentCumulantEquiv n).symm u i =
      Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq u) := by
  rfl

/-- Applying `(momentCumulantEquiv n).symm` to the truncated moment tuple produces the truncated
cumulant tuple `(bellCumulant P 1 X, ..., bellCumulant P n X)`. -/
theorem momentCumulantEquiv_symm_momentTuple (P : Measure Ω) (n : ℕ) (X : Ω → ℝ) (i : Fin n) :
    (momentCumulantEquiv n).symm (momentTuple P n X) i = bellCumulant P (i.1 + 1) X := by
  rw [momentCumulantEquiv_symm_apply,
    bellCumulant_eq_logarithmicBellPoly_momentTuple P i.isLt X]

/-- Applying `momentCumulantEquiv n` to the truncated `bellCumulant` tuple recovers
`momentTuple P n X`. -/
theorem momentCumulantEquiv_bellCumulant (P : Measure Ω) (n : ℕ) (X : Ω → ℝ) :
    momentCumulantEquiv n (fun i ↦ bellCumulant P (i.1 + 1) X) = momentTuple P n X := by
  ext i
  rw [momentCumulantEquiv_apply]
  have hcongr :
      Combinatorics.completeBellPoly (i.1 + 1)
          (extendSeq fun j : Fin n ↦ bellCumulant P (j.1 + 1) X) =
        Combinatorics.completeBellPoly (i.1 + 1) (fun m ↦ bellCumulant P m X) := by
    refine Combinatorics.completeBellPoly_congr fun m hm1 hmi ↦ ?_
    have hmn : m ≤ n := hmi.trans i.isLt
    rw [extendSeq_eq_of_le _ hm1 hmn]
    congr 1
    dsimp
    omega
  rw [hcongr, ← moment_eq_completeBellPoly_bellCumulant P (Nat.succ_pos i.1) X, momentTuple_apply]

/-- Truncated formal power series identity (Eq. (1)): for any `u : Fin n → ℝ` and
`ℓ : ℕ`, the `ℓ`-th coefficient of $\log\bigl(1 + \sum_{k=1}^n \frac{u_k}{k!} z^k\bigr)$
equals $\frac{\overline{B}_\ell(u_1, \dots, u_\ell)}{\ell!}$. -/
theorem coeff_logOf_one_add_expGenSeries_extendSeq (n ℓ : ℕ) (u : Fin n → ℝ) :
    PowerSeries.coeff ℓ (PowerSeries.logOf (1 + PowerSeries.expGenSeries (extendSeq u))) =
      Combinatorics.logarithmicBellPoly ℓ (extendSeq u) / (ℓ.factorial : ℝ) := by
  have h := PowerSeries.coeff_logOf_one_add_expGenSeries ℓ (extendSeq u)
  rw [h]
  simp [div_eq_inv_mul]

/-- On a probability space, the second cumulant `bellCumulant P 2 X` of `X ∈ L²(P)` coincides with
the variance `Var[X; P]`. -/
theorem bellCumulant_two_eq_variance {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) :
    bellCumulant P 2 X = Var[X; P] := by
  rw [bellCumulant_two, moment_def, moment_one, ← variance_eq_sub hX]

/-- Translation invariance of the second cumulant (Thiele's first property, Section 2): for
`X ∈ L²(P)` on a probability space and `c : ℝ`, `bellCumulant P 2 (fun ω ↦ X ω + c) =
bellCumulant P 2 X`. -/
theorem bellCumulant_two_add_const {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (c : ℝ) :
    bellCumulant P 2 (fun ω ↦ X ω + c) = bellCumulant P 2 X := by
  have hXc : MemLp (fun ω ↦ X ω + c) 2 P := hX.add (memLp_const c)
  rw [bellCumulant_two_eq_variance hXc, bellCumulant_two_eq_variance hX,
    variance_add_const hX.aestronglyMeasurable c]

end BellInversionAndEquivalence

end Papers.arxiv_2606_29615
