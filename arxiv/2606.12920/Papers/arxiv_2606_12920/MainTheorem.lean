module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava,
"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums",
arXiv:2606.12920 (v1), https://arxiv.org/abs/2606.12920v1.
Original paper copyright (c) 2026 Ushangi Goginava, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2606_12920/README.md.
-/

public import Papers.arxiv_2606_12920.MaximalEstimate
public import Papers.arxiv_2606_12920.ValleePoussin

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums

This module formalizes the main almost-everywhere Pringsheim convergence theorems, endpoint
corollaries, classical Zhizhiashvili and Zhizhiashvili--Marcinkiewicz consequences, the open
Oskolkov--Zhizhiashvili $L^p$ endpoint problem, and a concrete infinite-spectrum non-vacuity
witness on the $d$-dimensional $2\pi$-periodic torus
$\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$ from Sections 1, 5, and 6 of Ushangi Goginava,
*"An Oskolkov--Zhizhiashvili Criterion for Rectangular Fourier Sums"* (`arXiv:2606.12920v1`).

## Main declarations

* `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_of_summable_modulus`,
  `Papers.arxiv_2606_12920.ae_tendsto_atTop_rectPartialSum_of_summable_modulus`: almost-everywhere
  Pringsheim convergence of rectangular Fourier partial sums $S_{\mathbf{n}} f(x) \to f(x)$ for
  $d \ge 2$, $1 \le p \le 2$, and $f \in L^p(\mathbb{T}^d)$ under the summable
  iterated-logarithmic modulus bound
  $\omega(\delta, f)_p \le A \Lambda_1(\delta)^{-d/p} \psi(\Lambda_2(\delta))$.
* `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_of_doubleLog_modulus`: the double-logarithmic
  endpoint criterion under
  $\omega(\delta, f)_p \le A / ((\log(1/\delta))^{d/p} (\log\log(e^e/\delta))^{1+\eta})$
  for $\eta > 0$.
* `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_of_oskolkov_modulus`: the $d$-dimensional
  $L^p$ Oskolkov-type criterion under
  $\omega(\delta, f)_p \le A / ((\log(1/\delta))^{d/p} \log\log(e^e/\delta)
    (\log\log\log(e^{e^e}/\delta))^{1+\eta})$ for $\eta > 0$.
* `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_zhizhiashvili_marcinkiewicz`,
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_zhizhiashvili_one`,
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_zhizhiashvili_two`: affirmative resolution of
  the Zhizhiashvili--Marcinkiewicz problem ($1 < p < 2$) and recovery of Zhizhiashvili's $L^1$ and
  $L^2$ logarithmic convergence criteria.
* `Papers.arxiv_2606_12920.OskolkovZhizhiashviliEndpointProblem`,
  `Papers.arxiv_2606_12920.oskolkovZhizhiashviliEndpointProblem_def`,
  `Papers.arxiv_2606_12920.oskolkovZhizhiashviliEndpointProblem_iff`,
  `Papers.arxiv_2606_12920.isLittleO_oskolkov_endpoint_of_oskolkov_modulus`: the open
  Oskolkov--Zhizhiashvili $L^p$ endpoint problem under the triple-logarithmic little-$o$ condition
  and the proof that the $L^p$ Oskolkov-type modulus hypothesis strictly implies its little-$o$
  assumption.
* `Papers.arxiv_2606_12920.lacunaryTorusWitness`,
  `Papers.arxiv_2606_12920.exists_nonTrigPoly_satisfying_main_and_oskolkov_hypotheses`: explicit
  non-polynomial infinite-spectrum function in $L^{3/2}(\mathbb{T}^2)$ jointly inhabiting the
  hypotheses and almost-everywhere Pringsheim convergence conclusion of the main theorem and its
  corollaries.

## Source correspondence

* Section 1 (`\label{thm:Zhizhiashvili-intro}`, `\eqref{eq:Zh-p1}`, `\eqref{eq:Zh-p2}`):
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_zhizhiashvili_one`,
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_zhizhiashvili_two`.
* Section 1 (`\label{prob:Zh-Marcinkiewicz}`, `\eqref{eq:Zh-Marcinkiewicz-condition}`):
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_zhizhiashvili_marcinkiewicz`.
* Section 1 & Section 5 (`\label{thm:main}`, `\eqref{eq:psi-summable}`,
  `\eqref{eq:main-condition}`):
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_of_summable_modulus`,
  `Papers.arxiv_2606_12920.ae_tendsto_atTop_rectPartialSum_of_summable_modulus`.
* Section 1 & Section 5 (`\label{cor:double-log}`, `\eqref{eq:double-log-condition}`):
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_of_doubleLog_modulus`.
* Section 1 & Section 5 (`\label{cor:L2-oskolkov}`, `\eqref{eq:L2-oskolkov-condition}`):
  `Papers.arxiv_2606_12920.ae_tendsto_rectPartialSum_of_oskolkov_modulus`.
* Section 6 (`\label{prob:oskolkov-lp}`, `\eqref{eq:oskolkov-lp-little-o}`):
  `Papers.arxiv_2606_12920.OskolkovZhizhiashviliEndpointProblem`,
  `Papers.arxiv_2606_12920.isLittleO_oskolkov_endpoint_of_oskolkov_modulus`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2606_12920

open AddCircle

/-! ### 1. Super-Dyadic de la Vallée Poussin Scales and Iterated-Logarithm Bounds -/

private def vpScale (k : ℕ) : ℕ := 2 ^ (2 ^ k - 1)

private lemma one_le_vpScale (k : ℕ) : 1 ≤ vpScale k := Nat.one_le_two_pow

private lemma two_le_vpScale {k : ℕ} (hk : 1 ≤ k) : 2 ≤ vpScale k := by
  have h1 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  exact le_trans (by decide : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 2 ^ k - 1))

private lemma two_mul_vpScale (k : ℕ) : 2 * vpScale k = 2 ^ (2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  change 2 ^ 1 * 2 ^ (2 ^ k - 1) = 2 ^ (2 ^ k)
  rw [← pow_add, show 1 + (2 ^ k - 1) = 2 ^ k by omega]

private lemma vpScale_mono : Monotone vpScale := fun _ _ hab ↦
  Nat.pow_le_pow_right (by omega)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hab) 1)

private lemma le_vpScale_succ (m : ℕ) : m ≤ vpScale (m + 1) := by
  have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  exact (by omega : m ≤ 2 ^ (m + 1) - 1).trans (Nat.lt_two_pow_self (n := 2 ^ (m + 1) - 1)).le

private lemma one_div_vpScale_mem_Ioc {m : ℕ} (hm : 1 ≤ m) :
    (1 / (vpScale m : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  have h2 : (2 : ℝ) ≤ (vpScale m : ℝ) := by exact_mod_cast two_le_vpScale hm
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_two h2⟩

private lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.exp_neg] at h
  have hexp : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right h (by positivity : 0 < 2 * Real.exp (1 / 2))
  have hlhs : (1 / 2 : ℝ) * (2 * Real.exp (1 / 2)) = Real.exp (1 / 2) := by ring
  have hrhs : (Real.exp (1 / 2))⁻¹ * (2 * Real.exp (1 / 2)) = 2 := by field_simp [hexp.ne']
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.log_exp (1 / 2)]
  exact Real.log_lt_log (Real.exp_pos _) exp_half_lt_two

private lemma iterLog1_one_div_vpScale_eq (m : ℕ) :
    iterLog1 (1 / (vpScale m : ℝ)) = ((2 ^ m - 1 : ℕ) : ℝ) * Real.log 2 := by
  rw [iterLog1_def, one_div_one_div, vpScale, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma iterLog1_one_div_vpScale_ge {m : ℕ} (hm : 1 ≤ m) :
    (Real.log 2 / 2) * (2 : ℝ) ^ m ≤ iterLog1 (1 / (vpScale m : ℝ)) := by
  rw [iterLog1_one_div_vpScale_eq]
  have h2m : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hm)
  have hreal : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((2 ^ m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hreal
  nlinarith [Real.log_pos one_lt_two]

private lemma iterLog1_one_div_vpScale_rpow_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 ≤ q) :
    iterLog1 (1 / (vpScale m : ℝ)) ^ (-q) ≤
      (2 / Real.log 2) ^ q * ((2 : ℝ) ^ m) ^ (-q) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlow_pos : 0 < (Real.log 2 / 2) * (2 : ℝ) ^ m := by positivity
  have hge := iterLog1_one_div_vpScale_ge hm
  have hL_pos : 0 < iterLog1 (1 / (vpScale m : ℝ)) := hlow_pos.trans_le hge
  rw [Real.rpow_neg hL_pos.le]
  calc
    (iterLog1 (1 / (vpScale m : ℝ)) ^ q)⁻¹
        ≤ (((Real.log 2 / 2) * (2 : ℝ) ^ m) ^ q)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hlow_pos q) (Real.rpow_le_rpow hlow_pos.le hge hq)
    _ = (2 / Real.log 2) ^ q * ((2 : ℝ) ^ m) ^ (-q) := by
          rw [Real.mul_rpow (by positivity) h2m.le, mul_inv,
            ← Real.inv_rpow (by positivity), Real.rpow_neg h2m.le, inv_div]

private lemma div_three_le_iterLog2_one_div_vpScale {m : ℕ} (hm : 3 ≤ m) :
    (m : ℝ) / 3 ≤ iterLog2 (1 / (vpScale m : ℝ)) := by
  have hδ := one_div_vpScale_mem_Ioc (by omega : 1 ≤ m)
  rw [iterLog2_eq_log_exp_one_add_iterLog1 hδ.1, iterLog1_one_div_vpScale_eq]
  have h1_le_2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub h1_le_2m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have he1 : (1 / 2 : ℝ) < Real.exp 1 := by linarith [Real.one_le_exp zero_le_one]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h1_le_2m
  have hpow_split : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have harg_ge : (2 : ℝ) ^ (m - 1) ≤ Real.exp 1 + ((2 ^ m - 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [hcast]; nlinarith
  have hexp_le_pow : Real.exp (((m - 1 : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (m - 1) := by
    rw [show (((m - 1 : ℕ) : ℝ) / 2) = ((m - 1 : ℕ) : ℝ) * (1 / 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_lt_two.le (m - 1)
  have hm_div : (m : ℝ) / 3 ≤ ((m - 1 : ℕ) : ℝ) / 2 := by
    have hreal : (2 : ℝ) * (m : ℝ) ≤ 3 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  rw [← Real.log_exp ((m : ℝ) / 3)]
  exact Real.log_le_log (Real.exp_pos _)
    ((Real.exp_le_exp.mpr hm_div).trans (hexp_le_pow.trans harg_ge))

private lemma summable_psi_div_three {ψ : ℝ → ℝ}
    (hψ_pos : ∀ t ≥ 1, 0 < ψ t) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_sum : Summable fun j : ℕ ↦ ψ ((j : ℝ) + 1)) :
    Summable fun m : ℕ ↦ ψ (((m + 3 : ℕ) : ℝ) / 3) := by
  have hnn (m : ℕ) : 0 ≤ ψ (((m + 3 : ℕ) : ℝ) / 3) :=
    (hψ_pos _ (by have := Nat.cast_nonneg (α := ℝ) m; push_cast; linarith)).le
  have hnn_j (j : ℕ) : 0 ≤ ψ ((j : ℝ) + 1) :=
    (hψ_pos _ (by linarith [Nat.cast_nonneg (α := ℝ) j])).le
  have h3n : ∀ N : ℕ,
      ∑ m ∈ Finset.range (3 * N), ψ (((m + 3 : ℕ) : ℝ) / 3) ≤
        3 * ∑ j ∈ Finset.range N, ψ ((j : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 3 * (N + 1) = 3 * N + 3 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have h1N : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hb (s : ℕ) : ψ (((3 * N + s + 3 : ℕ) : ℝ) / 3) ≤ ψ ((N : ℝ) + 1) := by
        have hle : (N : ℝ) + 1 ≤ ((3 * N + s + 3 : ℕ) : ℝ) / 3 := by
          have := Nat.cast_nonneg (α := ℝ) s; push_cast; linarith
        exact hψ_anti h1N (h1N.trans hle) hle
      have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
      simp only [add_zero, show 3 * N + 1 + 3 = 3 * N + 3 + 1 by omega,
        show 3 * N + 2 + 3 = 3 * N + 3 + 2 by omega] at hb0 hb1 hb2
      linarith
  refine summable_of_sum_range_le hnn (c := 3 * ∑' j : ℕ, ψ ((j : ℝ) + 1)) fun n ↦ ?_
  calc
    ∑ m ∈ Finset.range n, ψ (((m + 3 : ℕ) : ℝ) / 3)
        ≤ ∑ m ∈ Finset.range (3 * n), ψ (((m + 3 : ℕ) : ℝ) / 3) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ ↦ hnn m
    _ ≤ 3 * ∑' j : ℕ, ψ ((j : ℝ) + 1) :=
          (h3n n).trans (mul_le_mul_of_nonneg_left
            (hψ_sum.sum_le_tsum (Finset.range n) fun j _ ↦ hnn_j j) (by positivity))

private lemma tendsto_tsum_nat_add_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun N : ℕ ↦ ∑' j : ℕ, u (j + N)) Filter.atTop (𝓝 0) := by
  have hsub : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k)
      Filter.atTop (𝓝 ((∑' k : ℕ, u k) - ∑' k : ℕ, u k)) :=
    tendsto_const_nhds.sub hu.hasSum.tendsto_sum_nat
  rw [sub_self] at hsub
  exact hsub.congr fun N ↦ (eq_sub_of_add_eq' (hu.sum_add_tsum_nat_add N)).symm

/-! ### 2. Telescoping Frequency Blocks and Almost-Everywhere Convergence Proof -/

private def vpApprox {d : ℕ} (f : PeriodicTorus d → ℂ) (k : ℕ) : PeriodicTorus d → ℂ :=
  rectValleePoussin (vpScale k) f

private def vpBlock {d : ℕ} (f : PeriodicTorus d → ℂ) : ℕ → PeriodicTorus d → ℂ
  | 0 => vpApprox f 0
  | k + 1 => vpApprox f (k + 1) - vpApprox f k

private lemma sum_range_vpBlock {d : ℕ} (f : PeriodicTorus d → ℂ) :
    ∀ (K : ℕ) (x : PeriodicTorus d),
      ∑ k ∈ Finset.range (K + 1), vpBlock f k x = vpApprox f K x
  | 0, x => by simp [vpBlock]
  | K + 1, x => by rw [Finset.sum_range_succ, sum_range_vpBlock f K x]; simp [vpBlock]

private lemma sum_Ico_vpBlock {d : ℕ} (f : PeriodicTorus d → ℂ) {K m : ℕ} (hKm : K ≤ m)
    (x : PeriodicTorus d) :
    ∑ k ∈ Finset.Ico (K + 1) (m + 1), vpBlock f k x = vpApprox f m x - vpApprox f K x := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ vpBlock f k x) (Nat.succ_le_succ hKm)
  rw [sum_range_vpBlock f K x, sum_range_vpBlock f m x] at hsplit
  exact eq_sub_of_add_eq' hsplit

private lemma isMultiTrigPoly_vpApprox {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (k : ℕ) :
    IsMultiTrigPoly (vpApprox f k) :=
  isMultiTrigPoly_rectValleePoussin (vpScale k) hf

private lemma hasRectSpectrumLe_vpApprox {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) (k : ℕ) :
    HasRectSpectrumLe (2 ^ (2 ^ k)) (vpApprox f k) := by
  rw [← two_mul_vpScale k]
  exact hasRectSpectrumLe_rectValleePoussin (vpScale k) hf

private lemma isMultiTrigPoly_vpBlock {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) :
    ∀ k : ℕ, IsMultiTrigPoly (vpBlock f k)
  | 0 => isMultiTrigPoly_vpApprox hf 0
  | k + 1 => (isMultiTrigPoly_vpApprox hf (k + 1)).sub (isMultiTrigPoly_vpApprox hf k)

private lemma hasRectSpectrumLe_vpBlock {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf : Integrable f (periodicTorusHaar d)) :
    ∀ k : ℕ, HasRectSpectrumLe (2 ^ (2 ^ k)) (vpBlock f k)
  | 0 => hasRectSpectrumLe_vpApprox hf 0
  | k + 1 =>
      HasRectSpectrumLe.sub
        (isMultiTrigPoly_vpApprox hf (k + 1)).integrable
        (isMultiTrigPoly_vpApprox hf k).integrable
        (hasRectSpectrumLe_vpApprox hf (k + 1))
        ((hasRectSpectrumLe_vpApprox hf k).mono
          (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))))

private lemma ae_summable_of_summable_periodicLpNorm_one {d : ℕ}
    {M : ℕ → PeriodicTorus d → ℝ}
    (hM_cont : ∀ k, Continuous (M k)) (hM_nn : ∀ k x, 0 ≤ M k x)
    (hM_sum : Summable fun k : ℕ ↦ periodicLpNorm 1 (fun x ↦ (M k x : ℂ))) :
    ∀ᵐ x ∂periodicTorusHaar d, Summable fun k : ℕ ↦ M k x := by
  let μ := periodicTorusHaar d
  have hlint_eq (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal (M k x) ∂μ =
        ENNReal.ofReal (periodicLpNorm 1 (fun x ↦ (M k x : ℂ))) := by
    have hint_c : Integrable (fun x ↦ (M k x : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (hM_cont k)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint_r : Integrable (M k) μ :=
      (hM_cont k).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Eventually.of_forall (hM_nn k)),
      periodicLpNorm_one_eq_integral_norm hint_c]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (hM_nn k x)])
  have htsum_lt : (∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (M k x) ∂μ) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hM_cont k).measurable.ennreal_ofReal.aemeasurable]
    simp_rw [hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ periodicLpNorm_nonneg 1 _) hM_sum]
    exact ENNReal.ofReal_lt_top
  have hmeas_tsum : Measurable fun x : PeriodicTorus d ↦ ∑' k : ℕ, ENNReal.ofReal (M k x) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun k _ ↦ (hM_cont k).measurable.ennreal_ofReal
  filter_upwards [ae_lt_top hmeas_tsum htsum_lt.ne] with x hx
  refine summable_of_sum_range_le (hM_nn · x) (c := (∑' k : ℕ, ENNReal.ofReal (M k x)).toReal)
    fun N ↦ ?_
  have hle : ENNReal.ofReal (∑ k ∈ Finset.range N, M k x) ≤
      ∑' k : ℕ, ENNReal.ofReal (M k x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hM_nn k x]
    exact sum_le_tsum (Finset.range N)
  exact (ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ hM_nn k x)).symm.trans_le
    (ENNReal.toReal_mono hx.ne hle)

private lemma ae_eq_tsum_vpBlock {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf_int : Integrable f (periodicTorusHaar d))
    (hL1 : Tendsto (fun K : ℕ ↦ periodicLpNorm 1 (f - vpApprox f K)) Filter.atTop (𝓝 0))
    (hM_ae : ∀ᵐ x ∂periodicTorusHaar d,
      Summable fun k : ℕ ↦ rectMaximal (vpBlock f k) x) :
    ∀ᵐ x ∂periodicTorusHaar d, f x = ∑' k : ℕ, vpBlock f k x := by
  let μ := periodicTorusHaar d
  let F : PeriodicTorus d → ℂ := fun x ↦ ∑' k : ℕ, vpBlock f k x
  have hPK_ae : ∀ᵐ x ∂μ, Tendsto (fun K : ℕ ↦ vpApprox f K x) Filter.atTop (𝓝 (F x)) := by
    filter_upwards [hM_ae] with x hx
    have hg_sum : Summable fun k : ℕ ↦ vpBlock f k x :=
      Summable.of_norm_bounded hx fun k ↦
        norm_le_rectMaximal_of_isMultiTrigPoly (isMultiTrigPoly_vpBlock hf_int k) x
    exact (hg_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun K ↦ sum_range_vpBlock f K x
  have heLp : Tendsto (fun K : ℕ ↦ eLpNorm (vpApprox f K - f) 1 μ) Filter.atTop (𝓝 0) := by
    have hconv : Tendsto (fun K : ℕ ↦ eLpNorm (vpApprox f K - f) 1 μ)
        Filter.atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.tendsto_ofReal hL1).congr fun K ↦ by
        have hmem : MemLp (f - vpApprox f K) 1 μ :=
          memLp_one_iff_integrable.mpr (hf_int.sub (isMultiTrigPoly_vpApprox hf_int K).integrable)
        rw [periodicLpNorm_def, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne, ← eLpNorm_neg, neg_sub]
    simpa using hconv
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp)
    (tendstoInMeasure_of_tendsto_ae
      (fun K ↦ (isMultiTrigPoly_vpApprox hf_int K).continuous.aestronglyMeasurable) hPK_ae)

private lemma norm_rectPartialSum_sub_vpApprox_le_tsum {d : ℕ} {f : PeriodicTorus d → ℂ}
    (hf_int : Integrable f (periodicTorusHaar d))
    (hL1 : Tendsto (fun m : ℕ ↦ periodicLpNorm 1 (f - vpApprox f m)) Filter.atTop (𝓝 0))
    {x : PeriodicTorus d} (hMx : Summable fun k : ℕ ↦ rectMaximal (vpBlock f k) x)
    (K : ℕ) (n : Fin d → ℕ) :
    ‖rectPartialSum n (f - vpApprox f K) x‖ ≤
      ∑' j : ℕ, rectMaximal (vpBlock f (j + (K + 1))) x := by
  let L : ℕ := max K ((Finset.univ.sup n) + 1)
  have hKL : K ≤ L := le_max_left _ _
  have hn_le (j : Fin d) : n j ≤ vpScale L :=
    ((Finset.le_sup (f := n) (Finset.mem_univ j)).trans
      (le_vpScale_succ (Finset.univ.sup n))).trans (vpScale_mono (le_max_right _ _))
  set S : ℂ := ∑ k ∈ Finset.Ico (K + 1) (L + 1), rectPartialSum n (vpBlock f k) x
  have hstab (m : ℕ) (hm : L ≤ m) :
      rectPartialSum n (f - vpApprox f K) x = rectPartialSum n (f - vpApprox f m) x + S := by
    have hsplit_fun : f - vpApprox f K = (f - vpApprox f m) + (vpApprox f m - vpApprox f K) := by
      ext y; simp [Pi.sub_apply]
    rw [hsplit_fun, rectPartialSum_add n
      (hf_int.sub (isMultiTrigPoly_vpApprox hf_int m).integrable)
      ((isMultiTrigPoly_vpApprox hf_int m).integrable.sub
        (isMultiTrigPoly_vpApprox hf_int K).integrable) x]
    congr 1
    have hIco : vpApprox f m - vpApprox f K =
        fun y ↦ ∑ k ∈ Finset.Ico (K + 1) (m + 1), vpBlock f k y :=
      funext fun y ↦ (sum_Ico_vpBlock f (hKL.trans hm) y).symm
    rw [hIco, rectPartialSum_finset_sum n _ _
      (fun k _ ↦ (isMultiTrigPoly_vpBlock hf_int k).integrable) x,
      ← Finset.sum_Ico_consecutive (fun k ↦ rectPartialSum n (vpBlock f k) x)
        (Nat.succ_le_succ hKL) (Nat.succ_le_succ hm)]
    have hzero : ∑ k ∈ Finset.Ico (L + 1) (m + 1), rectPartialSum n (vpBlock f k) x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact rectPartialSum_rectValleePoussin_sub_eq_zero (one_le_vpScale k')
        (vpScale_mono (Nat.le_succ k')) hf_int
        (fun j ↦ (hn_le j).trans (vpScale_mono (by omega : L ≤ k'))) x
    rw [hzero, add_zero]
  have hrem_zero : Tendsto (fun m : ℕ ↦ rectPartialSum n (f - vpApprox f m) x)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) ((hL1.const_mul ((rectFreqBox n).card : ℝ)).trans_eq ?_)
    · rw [periodicLpNorm_one_eq_integral_norm
        (hf_int.sub (isMultiTrigPoly_vpApprox hf_int m).integrable)]
      exact norm_rectPartialSum_le_card_mul_integral_norm n (f - vpApprox f m) x
    · rw [mul_zero]
  have hlim1 : Tendsto (fun m : ℕ ↦ rectPartialSum n (f - vpApprox f m) x + S)
      Filter.atTop (𝓝 S) := by simpa [zero_add] using hrem_zero.add_const S
  have hlim2 : Tendsto (fun m : ℕ ↦ rectPartialSum n (f - vpApprox f m) x + S)
      Filter.atTop (𝓝 (rectPartialSum n (f - vpApprox f K) x)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop L] with m hm; exact hstab m hm)
  rw [tendsto_nhds_unique hlim2 hlim1]
  have htail : Summable fun j : ℕ ↦ rectMaximal (vpBlock f (j + (K + 1))) x :=
    (summable_nat_add_iff (K + 1)).mpr hMx
  calc
    ‖S‖ ≤ ∑ k ∈ Finset.Ico (K + 1) (L + 1), ‖rectPartialSum n (vpBlock f k) x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico (K + 1) (L + 1), rectMaximal (vpBlock f k) x :=
          Finset.sum_le_sum fun k _ ↦
            le_rectMaximal_of_isMultiTrigPoly (isMultiTrigPoly_vpBlock hf_int k) n x
    _ = ∑ j ∈ Finset.range (L - K), rectMaximal (vpBlock f (j + (K + 1))) x := by
          rw [Finset.sum_Ico_eq_sum_range, show L + 1 - (K + 1) = L - K by omega]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm (K + 1) j]
    _ ≤ ∑' j : ℕ, rectMaximal (vpBlock f (j + (K + 1))) x :=
          htail.sum_le_tsum _ fun j _ ↦ rectMaximal_nonneg _ x

private lemma tendsto_rectPartialSum_of_summable_rectMaximal {d : ℕ} (hd : 1 ≤ d)
    {f : PeriodicTorus d → ℂ} (hf_int : Integrable f (periodicTorusHaar d))
    (hL1 : Tendsto (fun m : ℕ ↦ periodicLpNorm 1 (f - vpApprox f m)) Filter.atTop (𝓝 0))
    {x : PeriodicTorus d} (hMx : Summable fun k : ℕ ↦ rectMaximal (vpBlock f k) x)
    (hfx : f x = ∑' k : ℕ, vpBlock f k x) :
    Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
      (Filter.comap (pringsheimMin hd) Filter.atTop) (𝓝 (f x)) := by
  have hg_sum : Summable fun k : ℕ ↦ vpBlock f k x :=
    Summable.of_norm_bounded hMx fun k ↦
      norm_le_rectMaximal_of_isMultiTrigPoly (isMultiTrigPoly_vpBlock hf_int k) x
  have htail_zero : Tendsto
      (fun K : ℕ ↦ 2 * ∑' j : ℕ, rectMaximal (vpBlock f (j + (K + 1))) x)
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_tsum_nat_add_zero hMx).comp (tendsto_add_atTop_nat 1)).const_mul 2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (htail_zero.eventually (gt_mem_nhds hε)).exists
  refine Filter.mem_of_superset
    (Filter.preimage_mem_comap (Filter.Ici_mem_atTop (2 ^ (2 ^ K)))) fun n hn ↦ ?_
  change dist (rectPartialSum n f x) (f x) < ε
  have hn_coord : ∀ j : Fin d, 2 ^ (2 ^ K) ≤ n j := le_pringsheimMin_iff.mp hn
  have hPK_eq : rectPartialSum n (vpApprox f K) x = vpApprox f K x :=
    rectPartialSum_eq_self_of_isMultiTrigPoly_of_hasRectSpectrumLe
      (isMultiTrigPoly_vpApprox hf_int K) (hasRectSpectrumLe_vpApprox hf_int K) hn_coord x
  have herr : rectPartialSum n f x - f x =
      rectPartialSum n (f - vpApprox f K) x - (f x - vpApprox f K x) := by
    rw [rectPartialSum_sub n hf_int (isMultiTrigPoly_vpApprox hf_int K).integrable x, hPK_eq]
    ring
  have htail_M : Summable fun j : ℕ ↦ rectMaximal (vpBlock f (j + (K + 1))) x :=
    (summable_nat_add_iff (K + 1)).mpr hMx
  have htail_g : Summable fun j : ℕ ↦ vpBlock f (j + (K + 1)) x :=
    (summable_nat_add_iff (K + 1)).mpr hg_sum
  have hf_sub_PK : f x - vpApprox f K x = ∑' j : ℕ, vpBlock f (j + (K + 1)) x := by
    have hsplit := hg_sum.sum_add_tsum_nat_add (K + 1)
    rw [sum_range_vpBlock f K x, ← hfx] at hsplit
    exact sub_eq_of_eq_add' hsplit.symm
  have hRK_le : ‖f x - vpApprox f K x‖ ≤
      ∑' j : ℕ, rectMaximal (vpBlock f (j + (K + 1))) x := by
    rw [hf_sub_PK]
    exact (norm_tsum_le_tsum_norm htail_g.norm).trans
      (htail_g.norm.tsum_le_tsum
        (fun j ↦ norm_le_rectMaximal_of_isMultiTrigPoly
          (isMultiTrigPoly_vpBlock hf_int (j + (K + 1))) x) htail_M)
  have hSnRK_le := norm_rectPartialSum_sub_vpApprox_le_tsum hf_int hL1 hMx K n
  rw [dist_eq_norm, herr]
  calc
    ‖rectPartialSum n (f - vpApprox f K) x - (f x - vpApprox f K x)‖
        ≤ ‖rectPartialSum n (f - vpApprox f K) x‖ + ‖f x - vpApprox f K x‖ := norm_sub_le _ _
    _ ≤ 2 * ∑' j : ℕ, rectMaximal (vpBlock f (j + (K + 1))) x := by linarith
    _ < ε := hK

private lemma summable_rectMaximal_vpBlock_of_rate
    {d : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hdp_pos : 0 < (d : ℝ) / p)
    {ψ : ℝ → ℝ} (hψ_pos : ∀ t ≥ 1, 0 < ψ t) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_sum : Summable fun k : ℕ ↦ ψ ((k : ℝ) + 1))
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hPK_rate : ∀ m : ℕ, 3 ≤ m → periodicLpNorm p (f - vpApprox f m) ≤
      C₁ * ((2 : ℝ) ^ m) ^ (-(d : ℝ) / p) * ψ ((m : ℝ) / 3)) :
    Summable fun k : ℕ ↦ periodicLpNorm p (fun x ↦ (rectMaximal (vpBlock f k) x : ℂ)) := by
  have hf_int : Integrable f (periodicTorusHaar d) := hf.integrable (ENNReal.one_le_ofReal.mpr hp1)
  obtain ⟨C_max, hCmax_pos, hCmax⟩ := exists_periodicLpNorm_rectMaximal_le d hp1 hp2
  let C₂ : ℝ := 2 * C_max * C₁ * (3 : ℝ) ^ ((d : ℝ) / p)
  rw [← summable_nat_add_iff 4]
  refine Summable.of_nonneg_of_le (fun m ↦ periodicLpNorm_nonneg p _) (fun m ↦ ?_)
    ((summable_psi_div_three hψ_pos hψ_anti hψ_sum).mul_left C₂)
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmax := hCmax (2 ^ (m + 4)) (vpBlock f (m + 4))
    (isMultiTrigPoly_vpBlock hf_int (m + 4)) (hasRectSpectrumLe_vpBlock hf_int (m + 4))
  have hg_eq : vpBlock f (m + 4) = (f - vpApprox f (m + 3)) - (f - vpApprox f (m + 4)) := by
    ext x; simp [vpBlock, Pi.sub_apply]
  have hg_norm : periodicLpNorm p (vpBlock f (m + 4)) ≤
      periodicLpNorm p (f - vpApprox f (m + 3)) + periodicLpNorm p (f - vpApprox f (m + 4)) := by
    rw [hg_eq]
    exact periodicLpNorm_sub_le hp1
      (hf.sub ((isMultiTrigPoly_vpApprox hf_int (m + 3)).memLp _))
      (hf.sub ((isMultiTrigPoly_vpApprox hf_int (m + 4)).memLp _))
  have hr3 := hPK_rate (m + 3) (by omega)
  have hr4 := hPK_rate (m + 4) (by omega)
  have hpow_le : ((2 : ℝ) ^ (m + 4)) ^ (-(d : ℝ) / p) ≤ ((2 : ℝ) ^ (m + 3)) ^ (-(d : ℝ) / p) := by
    have hle : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (m + 4) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (m + 3) := by positivity
    have hpos4 : (0 : ℝ) < (2 : ℝ) ^ (m + 4) := by positivity
    rw [show -(d : ℝ) / p = -((d : ℝ) / p) by ring,
      Real.rpow_neg hpos4.le, Real.rpow_neg hpos3.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos3 _) (Real.rpow_le_rpow hpos3.le hle hdp_pos.le)
  have h1_m3 : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) / 3 := by push_cast; linarith
  have h2_m34 : ((m + 3 : ℕ) : ℝ) / 3 ≤ ((m + 4 : ℕ) : ℝ) / 3 := by push_cast; linarith
  have hpsi_step : ψ (((m + 4 : ℕ) : ℝ) / 3) ≤ ψ (((m + 3 : ℕ) : ℝ) / 3) :=
    hψ_anti h1_m3 (h1_m3.trans h2_m34) h2_m34
  have hpsi4_nn : 0 ≤ ψ (((m + 4 : ℕ) : ℝ) / 3) := (hψ_pos _ (h1_m3.trans h2_m34)).le
  have hr4' : periodicLpNorm p (f - vpApprox f (m + 4)) ≤
      C₁ * ((2 : ℝ) ^ (m + 3)) ^ (-(d : ℝ) / p) * ψ (((m + 3 : ℕ) : ℝ) / 3) :=
    hr4.trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC₁_nn)
      hpsi4_nn).trans (mul_le_mul_of_nonneg_left hpsi_step (by positivity))
  have hg_rate : periodicLpNorm p (vpBlock f (m + 4)) ≤
      2 * C₁ * ((2 : ℝ) ^ (m + 3)) ^ (-(d : ℝ) / p) * ψ (((m + 3 : ℕ) : ℝ) / 3) := by linarith
  have hbase_le : 1 + ((2 ^ (m + 4) : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ (m + 3) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show m + 4 = (m + 3) + 1 by omega, pow_succ']
    linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (m + 3) from one_le_pow₀ one_le_two]
  have hfac_le : (1 + ((2 ^ (m + 4) : ℕ) : ℝ)) ^ ((d : ℝ) / p) ≤
      (3 : ℝ) ^ ((d : ℝ) / p) * ((2 : ℝ) ^ (m + 3)) ^ ((d : ℝ) / p) :=
    (Real.rpow_le_rpow (by positivity) hbase_le hdp_pos.le).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  have hcancel : ((2 : ℝ) ^ (m + 3)) ^ ((d : ℝ) / p) *
      ((2 : ℝ) ^ (m + 3)) ^ (-(d : ℝ) / p) = 1 := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 3)),
      show (d : ℝ) / p + -(d : ℝ) / p = 0 by ring, Real.rpow_zero]
  calc
    periodicLpNorm p (fun x ↦ (rectMaximal (vpBlock f (m + 4)) x : ℂ))
        ≤ C_max * ((3 : ℝ) ^ ((d : ℝ) / p) * ((2 : ℝ) ^ (m + 3)) ^ ((d : ℝ) / p)) *
            (2 * C₁ * ((2 : ℝ) ^ (m + 3)) ^ (-(d : ℝ) / p) * ψ (((m + 3 : ℕ) : ℝ) / 3)) :=
          hmax.trans (mul_le_mul (mul_le_mul_of_nonneg_left hfac_le hCmax_pos.le) hg_rate
            (periodicLpNorm_nonneg p _) (by positivity))
    _ = C₂ * ((((2 : ℝ) ^ (m + 3)) ^ ((d : ℝ) / p) *
          ((2 : ℝ) ^ (m + 3)) ^ (-(d : ℝ) / p)) * ψ (((m + 3 : ℕ) : ℝ) / 3)) := by
          dsimp only [C₂]; ring
    _ = C₂ * ψ (((m + 3 : ℕ) : ℝ) / 3) := by rw [hcancel, one_mul]

/-- **Almost-everywhere Pringsheim convergence under a summable iterated-logarithmic modulus**:
if `d ≥ 2`, `1 ≤ p ≤ 2`, `ψ : ℝ → ℝ` is positive and non-increasing on `[1, ∞)` with
`∑_{k=1}^∞ ψ(k) < ∞`, and `f ∈ L^p(𝕋^d)` satisfies
`ω(δ, f)_p ≤ A Λ_1(δ)^{-d/p} ψ(Λ_2(δ))` for all `δ ∈ (0, 1/2]`, then the rectangular Fourier
partial sums `S_n f(x)` converge to `f(x)` for almost every `x ∈ 𝕋^d` as
`min_{1 ≤ j ≤ d} n_j → ∞`. -/
theorem ae_tendsto_rectPartialSum_of_summable_modulus
    {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {ψ : ℝ → ℝ} (hψ_pos : ∀ t ≥ 1, 0 < ψ t) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_sum : Summable fun k : ℕ ↦ ψ ((k : ℝ) + 1))
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤ A * iterLog1 δ ^ (-(d : ℝ) / p) * ψ (iterLog2 δ)) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdp_pos : 0 < (d : ℝ) / p := div_pos hd_pos hp_pos
  have hf_int : Integrable f (periodicTorusHaar d) := hf.integrable (ENNReal.one_le_ofReal.mpr hp1)
  have hA_nonneg : 0 ≤ A := by
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have h0 := (periodicLpModulus_nonneg p (1 / 2) f).trans (hω (1 / 2) hhalf)
    have hfac : 0 < iterLog1 (1 / 2) ^ (-(d : ℝ) / p) * ψ (iterLog2 (1 / 2)) :=
      mul_pos (Real.rpow_pos_of_pos (iterLog1_pos hhalf) _)
        (hψ_pos _ (one_lt_iterLog2 hhalf).le)
    rw [mul_assoc] at h0
    exact nonneg_of_mul_nonneg_left h0 hfac
  obtain ⟨C_vp, hCvp_pos, hCvp⟩ := exists_periodicLpNorm_sub_rectValleePoussin_le d hp1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := C_vp * A * (2 / Real.log 2) ^ ((d : ℝ) / p)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hPK_rate (m : ℕ) (hm : 3 ≤ m) :
      periodicLpNorm p (f - vpApprox f m) ≤
        C₁ * ((2 : ℝ) ^ m) ^ (-(d : ℝ) / p) * ψ ((m : ℝ) / 3) := by
    have hδ := one_div_vpScale_mem_Ioc (by omega : 1 ≤ m)
    have hvp := hCvp f hf (vpScale m) (two_le_vpScale (by omega))
    have hrpow := iterLog1_one_div_vpScale_rpow_le (m := m) (by omega) hdp_pos.le
    rw [show -((d : ℝ) / p) = -(d : ℝ) / p by ring] at hrpow
    have hm3_ge : (1 : ℝ) ≤ (m : ℝ) / 3 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hlog2_ge := div_three_le_iterLog2_one_div_vpScale hm
    have hpsi_le : ψ (iterLog2 (1 / (vpScale m : ℝ))) ≤ ψ ((m : ℝ) / 3) :=
      hψ_anti hm3_ge (hm3_ge.trans hlog2_ge) hlog2_ge
    have hpsi_nn : 0 ≤ ψ (iterLog2 (1 / (vpScale m : ℝ))) := (hψ_pos _ (hm3_ge.trans hlog2_ge)).le
    have hstep1 : periodicLpModulus p (1 / (vpScale m : ℝ)) f ≤
        A * ((2 / Real.log 2) ^ ((d : ℝ) / p) * ((2 : ℝ) ^ m) ^ (-(d : ℝ) / p)) *
          ψ ((m : ℝ) / 3) :=
      (hω _ hδ).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hA_nonneg) hpsi_nn).trans
          (mul_le_mul_of_nonneg_left hpsi_le (by positivity))
    exact hvp.trans ((mul_le_mul_of_nonneg_left hstep1 hCvp_pos.le).trans_eq (by dsimp [C₁]; ring))
  have hLp_tendsto : Tendsto (fun m : ℕ ↦ periodicLpNorm p (f - vpApprox f m))
      Filter.atTop (𝓝 0) := by
    let r : ℝ := (2 : ℝ) ^ (-(d : ℝ) / p)
    have hr_lt : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by rw [neg_div]; exact neg_lt_zero.mpr hdp_pos)
    have hgeom : Tendsto (fun m : ℕ ↦ (C₁ * ψ 1) * r ^ m) Filter.atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).const_mul (C₁ * ψ 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun m ↦ periodicLpNorm_nonneg p _) ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm3 : (1 : ℝ) ≤ (m : ℝ) / 3 := by
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hr_pow : ((2 : ℝ) ^ m) ^ (-(d : ℝ) / p) = r ^ m := by
      dsimp only [r]
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul zero_lt_two.le,
        ← Real.rpow_natCast _ m, ← Real.rpow_mul zero_lt_two.le, mul_comm]
    calc
      periodicLpNorm p (f - vpApprox f m)
          ≤ C₁ * (r ^ m) * ψ ((m : ℝ) / 3) := by rw [← hr_pow]; exact hPK_rate m hm
      _ ≤ C₁ * (r ^ m) * ψ 1 :=
            mul_le_mul_of_nonneg_left (hψ_anti le_rfl hm3 hm3) (by positivity)
      _ = (C₁ * ψ 1) * r ^ m := by ring
  have hL1_tendsto : Tendsto (fun m : ℕ ↦ periodicLpNorm 1 (f - vpApprox f m))
      Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLp_tendsto
      (Eventually.of_forall fun m ↦ periodicLpNorm_nonneg 1 _)
      (Eventually.of_forall fun m ↦ periodicLpNorm_one_le_periodicLpNorm hp1
        (hf.sub ((isMultiTrigPoly_vpApprox hf_int m).memLp _)))
  have hMp_sum := summable_rectMaximal_vpBlock_of_rate hp1 hp2 hdp_pos
    hψ_pos hψ_anti hψ_sum hf hC₁_nn hPK_rate
  have hM1_sum : Summable fun k : ℕ ↦
      periodicLpNorm 1 (fun x ↦ (rectMaximal (vpBlock f k) x : ℂ)) :=
    Summable.of_nonneg_of_le (fun k ↦ periodicLpNorm_nonneg 1 _)
      (fun k ↦ periodicLpNorm_one_le_periodicLpNorm hp1
        ((isMultiTrigPoly_vpBlock hf_int k).memLp_rectMaximal_ofReal _)) hMp_sum
  have hM_ae := ae_summable_of_summable_periodicLpNorm_one
    (fun k ↦ (isMultiTrigPoly_vpBlock hf_int k).continuous_rectMaximal)
    (fun k x ↦ rectMaximal_nonneg _ x) hM1_sum
  filter_upwards [hM_ae, ae_eq_tsum_vpBlock hf_int hL1_tendsto hM_ae] with x hMx hfx
  exact tendsto_rectPartialSum_of_summable_rectMaximal (Nat.one_le_of_lt hd)
    hf_int hL1_tendsto hMx hfx

/-- Product-order `Filter.atTop` formulation of
`AddCircle.ae_tendsto_rectPartialSum_of_summable_modulus`. -/
theorem ae_tendsto_atTop_rectPartialSum_of_summable_modulus
    {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {ψ : ℝ → ℝ} (hψ_pos : ∀ t ≥ 1, 0 < ψ t) (hψ_anti : AntitoneOn ψ (Set.Ici 1))
    (hψ_sum : Summable fun k : ℕ ↦ ψ ((k : ℝ) + 1))
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤ A * iterLog1 δ ^ (-(d : ℝ) / p) * ψ (iterLog2 δ)) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x) Filter.atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_rectPartialSum_of_summable_modulus hd hp1 hp2 hψ_pos hψ_anti
    hψ_sum hf hω] with x hx
  exact (tendsto_pringsheim_iff (Nat.one_le_of_lt hd) _ _).mpr hx

/-! ### 3. Double-Logarithmic and $d$-Dimensional $L^p$ Oskolkov-Type Corollaries -/

/-- **Double-logarithmic endpoint criterion**: if `d ≥ 2`, `1 ≤ p ≤ 2`, `η > 0`, and
`f ∈ L^p(𝕋^d)` satisfies
`ω(δ, f)_p ≤ A / ((log(1/δ))^{d/p} (log(log(e^e/δ)))^{1+η})` for all `δ ∈ (0, 1/2]`, then the
rectangular Fourier partial sums `S_n f(x)` converge to `f(x)` almost everywhere on `𝕋^d` in the
sense of Pringsheim. -/
theorem ae_tendsto_rectPartialSum_of_doubleLog_modulus
    {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {η : ℝ} (hη : 0 < η)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤
        A / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
          Real.log (Real.log (Real.exp (Real.exp 1) / δ)) ^ (1 + η))) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  let ψ : ℝ → ℝ := fun t ↦ t ^ (-(1 + η))
  have hψ_pos : ∀ t ≥ 1, 0 < ψ t := fun t ht ↦
    Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _
  have hψ_anti : AntitoneOn ψ (Set.Ici 1) := fun t₁ ht₁ t₂ ht₂ h12 ↦ by
    have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁
    have ht₂_pos : 0 < t₂ := zero_lt_one.trans_le ht₂
    dsimp only [ψ]
    rw [Real.rpow_neg ht₁_pos.le, Real.rpow_neg ht₂_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht₁_pos _)
      (Real.rpow_le_rpow ht₁_pos.le h12 (by positivity))
  have hψ_sum : Summable fun k : ℕ ↦ ψ ((k : ℝ) + 1) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow (p := -(1 + η)).mpr (by linarith))).congr fun k ↦ by
      dsimp only [ψ]; push_cast; rfl
  refine ae_tendsto_rectPartialSum_of_summable_modulus hd hp1 hp2 hψ_pos hψ_anti hψ_sum hf
    (A := A) fun δ hδ ↦ (hω δ hδ).trans_eq ?_
  rw [← iterLog1_def, ← iterLog2_def]
  have h1 : 0 < iterLog1 δ := iterLog1_pos hδ
  have h2 : 0 < iterLog2 δ := zero_lt_one.trans (one_lt_iterLog2 hδ)
  dsimp only [ψ]
  rw [show -(d : ℝ) / p = -((d : ℝ) / p) by ring, Real.rpow_neg h1.le, Real.rpow_neg h2.le,
    div_eq_mul_inv, mul_inv, mul_assoc]

private lemma one_lt_log_exp_one_add {t : ℝ} (ht : 1 ≤ t) :
    1 < Real.log (Real.exp 1 + t) := by
  conv_lhs => rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right _ (zero_lt_one.trans_le ht))

private lemma antitoneOn_oskolkov_weight {η : ℝ} (hη : 0 < η) :
    AntitoneOn (fun t : ℝ ↦ 1 / (t * Real.log (Real.exp 1 + t) ^ (1 + η))) (Set.Ici 1) := by
  intro t₁ ht₁ t₂ _ h12
  change 1 ≤ t₁ at ht₁
  have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁
  have ht₂_nn : 0 ≤ t₂ := ht₁_pos.le.trans h12
  have hl1 : 0 < Real.log (Real.exp 1 + t₁) := zero_lt_one.trans (one_lt_log_exp_one_add ht₁)
  have hl_le : Real.log (Real.exp 1 + t₁) ≤ Real.log (Real.exp 1 + t₂) :=
    Real.log_le_log (add_pos (Real.exp_pos 1) ht₁_pos) (add_le_add_right h12 _)
  exact one_div_le_one_div_of_le (mul_pos ht₁_pos (Real.rpow_pos_of_pos hl1 _))
    (mul_le_mul h12 (Real.rpow_le_rpow hl1.le hl_le (by positivity))
      (Real.rpow_nonneg hl1.le _) ht₂_nn)

private lemma summable_oskolkov_weight {η : ℝ} (hη : 0 < η) :
    Summable fun n : ℕ ↦
      1 / (((n : ℝ) + 1) * Real.log (Real.exp 1 + ((n : ℝ) + 1)) ^ (1 + η)) := by
  have hanti := antitoneOn_oskolkov_weight hη
  rw [← summable_condensed_iff_of_nonneg]
  · rw [← summable_nat_add_iff 1]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hp : Summable fun m : ℕ ↦
        (Real.log 2 ^ (1 + η))⁻¹ * (1 / ((m + 1 : ℕ) : ℝ) ^ (1 + η)) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + η))).mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hp
    · have hl : 0 < Real.log (Real.exp 1 + (((2 ^ (m + 1) : ℕ) : ℝ) + 1)) :=
        zero_lt_one.trans
          (one_lt_log_exp_one_add (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ (m + 1))]))
      positivity
    · set k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.le_add_left 1 m)
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hlog_ge : (k : ℝ) * Real.log 2 ≤
          Real.log (Real.exp 1 + (((2 ^ k : ℕ) : ℝ) + 1)) := by
        rw [← Real.log_pow 2 k, Nat.cast_pow, Nat.cast_ofNat]
        exact Real.log_le_log h2k_pos (by linarith [Real.exp_pos 1])
      have hkl_pos : 0 < (k : ℝ) * Real.log 2 := mul_pos hk_pos hlog2
      set L : ℝ := Real.log (Real.exp 1 + (((2 ^ k : ℕ) : ℝ) + 1)) ^ (1 + η)
      have hrpow_ge : ((k : ℝ) * Real.log 2) ^ (1 + η) ≤ L :=
        Real.rpow_le_rpow hkl_pos.le hlog_ge (by positivity)
      have hinv_nn : 0 ≤ 1 / ((k : ℝ) * Real.log 2) ^ (1 + η) :=
        one_div_nonneg.mpr (Real.rpow_nonneg hkl_pos.le _)
      calc
        (2 : ℝ) ^ k * (1 / ((((2 ^ k : ℕ) : ℝ) + 1) * L))
            = ((2 : ℝ) ^ k / (((2 ^ k : ℕ) : ℝ) + 1)) * (1 / L) := by
              rw [one_div, one_div, mul_inv]; ring
        _ ≤ 1 * (1 / ((k : ℝ) * Real.log 2) ^ (1 + η)) := by
              refine mul_le_mul ?_
                (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hkl_pos _) hrpow_ge)
                (one_div_nonneg.mpr ((Real.rpow_pos_of_pos hkl_pos _).le.trans hrpow_ge))
                zero_le_one
              rw [Nat.cast_pow, Nat.cast_ofNat, div_le_one (by positivity)]
              linarith
        _ = (Real.log 2 ^ (1 + η))⁻¹ * (1 / (k : ℝ) ^ (1 + η)) := by
              rw [one_mul, Real.mul_rpow hk_pos.le hlog2.le]; ring
  · intro n
    have hl : 0 < Real.log (Real.exp 1 + ((n : ℝ) + 1)) :=
      zero_lt_one.trans (one_lt_log_exp_one_add (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    positivity
  · intro m n _ hmn
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact hanti hm1 (hm1.trans hmn1) hmn1

private lemma nonneg_of_oskolkov_modulus {d : ℕ} {p η A : ℝ} {f : PeriodicTorus d → ℂ}
    (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤
        A / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
          Real.log (Real.log (Real.exp (Real.exp 1) / δ)) *
          Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))) ^ (1 + η))) :
    0 ≤ A := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h0 := (periodicLpModulus_nonneg p (1 / 2) f).trans (hω (1 / 2) hhalf)
  rw [← iterLog1_def, ← iterLog2_def, ← iterLog3_def] at h0
  have hden : 0 < iterLog1 (1 / 2) ^ ((d : ℝ) / p) * iterLog2 (1 / 2) *
      iterLog3 (1 / 2) ^ (1 + η) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (iterLog1_pos hhalf) _)
      (zero_lt_one.trans (one_lt_iterLog2 hhalf)))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_iterLog3 hhalf)) _)
  simpa using (le_div_iff₀ hden).mp h0

/-- **$d$-dimensional $L^p$ Oskolkov-type criterion**: if `d ≥ 2`, `η > 0`, `1 ≤ p ≤ 2`, and
`f ∈ L^p(𝕋^d)` satisfies
`ω(δ, f)_p ≤ A / ((log(1/δ))^{d/p} log(log(e^e/δ)) (log(log(log(e^{e^e}/δ))))^{1+η})` for all
`δ ∈ (0, 1/2]`, then the rectangular Fourier partial sums `S_n f(x)` converge to `f(x)` almost
everywhere on `𝕋^d` in the sense of Pringsheim. -/
theorem ae_tendsto_rectPartialSum_of_oskolkov_modulus
    {d : ℕ} (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤
        A / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
          Real.log (Real.log (Real.exp (Real.exp 1) / δ)) *
          Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))) ^ (1 + η))) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  let ψ : ℝ → ℝ := fun t ↦ 1 / (t * Real.log (Real.exp 1 + t) ^ (1 + η))
  have hψ_pos : ∀ t ≥ 1, 0 < ψ t := fun t ht ↦
    one_div_pos.mpr (mul_pos (zero_lt_one.trans_le ht)
      (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_log_exp_one_add ht)) _))
  have hA_nn : 0 ≤ A := nonneg_of_oskolkov_modulus hω
  refine ae_tendsto_rectPartialSum_of_summable_modulus hd hp1 hp2 hψ_pos
    (antitoneOn_oskolkov_weight hη) (summable_oskolkov_weight hη) hf
    (A := A * (2 : ℝ) ^ (1 + η)) fun δ hδ ↦ ?_
  have hbound := hω δ hδ
  rw [← iterLog1_def, ← iterLog2_def, ← iterLog3_def] at hbound
  have h1 : 0 < iterLog1 δ := iterLog1_pos hδ
  have h2 : 1 < iterLog2 δ := one_lt_iterLog2 hδ
  have h3_cmp := half_mul_log_exp_one_add_iterLog2_le_iterLog3 hδ
  have hl_pos : 0 < Real.log (Real.exp 1 + iterLog2 δ) :=
    zero_lt_one.trans (one_lt_log_exp_one_add h2.le)
  have hrpow_cmp : ((1 / 2 : ℝ) * Real.log (Real.exp 1 + iterLog2 δ)) ^ (1 + η) ≤
      iterLog3 δ ^ (1 + η) := Real.rpow_le_rpow (by positivity) h3_cmp (by positivity)
  have hinv_cmp : 1 / iterLog3 δ ^ (1 + η) ≤
      (2 : ℝ) ^ (1 + η) / Real.log (Real.exp 1 + iterLog2 δ) ^ (1 + η) := by
    have h12 : ((1 / 2 : ℝ) * Real.log (Real.exp 1 + iterLog2 δ)) ^ (1 + η) =
        ((2 : ℝ) ^ (1 + η))⁻¹ * Real.log (Real.exp 1 + iterLog2 δ) ^ (1 + η) := by
      rw [Real.mul_rpow (by positivity) hl_pos.le, one_div, Real.inv_rpow zero_le_two]
    calc
      1 / iterLog3 δ ^ (1 + η)
          ≤ 1 / (((1 / 2 : ℝ) * Real.log (Real.exp 1 + iterLog2 δ)) ^ (1 + η)) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _) hrpow_cmp
      _ = (2 : ℝ) ^ (1 + η) / Real.log (Real.exp 1 + iterLog2 δ) ^ (1 + η) := by
            rw [h12]; field_simp [hl_pos.ne']
  refine hbound.trans ?_
  calc
    A / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog2 δ * iterLog3 δ ^ (1 + η))
        = (A / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog2 δ)) * (1 / iterLog3 δ ^ (1 + η)) := by ring
    _ ≤ (A / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog2 δ)) *
          ((2 : ℝ) ^ (1 + η) / Real.log (Real.exp 1 + iterLog2 δ) ^ (1 + η)) :=
          mul_le_mul_of_nonneg_left hinv_cmp
            (div_nonneg hA_nn (mul_nonneg (Real.rpow_nonneg h1.le _) (zero_lt_one.trans h2).le))
    _ = (A * (2 : ℝ) ^ (1 + η)) * iterLog1 δ ^ (-(d : ℝ) / p) * ψ (iterLog2 δ) := by
          dsimp only [ψ]
          rw [show -(d : ℝ) / p = -((d : ℝ) / p) by ring, Real.rpow_neg h1.le]
          ring

/-! ### 4. Zhizhiashvili's Theorem and Resolution of the Zhizhiashvili--Marcinkiewicz Problem -/

private lemma ae_tendsto_rectPartialSum_of_log_power_add
    {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {ε : ℝ} (hε : 0 < ε)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤ A / Real.log (1 / δ) ^ ((d : ℝ) / p + ε)) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_nn : 0 ≤ A := by
    have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have h0 := (periodicLpModulus_nonneg p (1 / 2) f).trans (hω (1 / 2) hhalf)
    have hden : 0 < Real.log (1 / (1 / 2 : ℝ)) ^ ((d : ℝ) / p + ε) :=
      Real.rpow_pos_of_pos (by rw [← iterLog1_def]; exact iterLog1_pos hhalf) _
    simpa using (le_div_iff₀ hden).mp h0
  let K_ε : ℝ := (2 / ε) ^ 2 * (1 + Real.exp 1 / Real.log 2) ^ ε
  refine ae_tendsto_rectPartialSum_of_doubleLog_modulus hd hp1 hp2 zero_lt_one hf
    (A := A * K_ε) fun δ hδ ↦ ?_
  have hbound := hω δ hδ
  have h1_ge : Real.log 2 ≤ iterLog1 δ := log_two_le_iterLog1 hδ
  have h1_pos : 0 < iterLog1 δ := hlog2.trans_le h1_ge
  let u : ℝ := Real.exp 1 + iterLog1 δ
  have hu_pos : 0 < u := by positivity
  have hlog_u : Real.log u ≤ (2 / ε) * u ^ (ε / 2) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (ε / 2))
    rw [Real.log_rpow hu_pos (ε / 2)] at h
    calc
      Real.log u = (2 / ε) * ((ε / 2) * Real.log u) := by field_simp [hε.ne']
      _ ≤ (2 / ε) * u ^ (ε / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2_pos : 0 < iterLog2 δ := zero_lt_one.trans (one_lt_iterLog2 hδ)
  have hu_le : u ≤ (1 + Real.exp 1 / Real.log 2) * iterLog1 δ := by
    have he_le : Real.exp 1 ≤ (Real.exp 1 / Real.log 2) * iterLog1 δ := by
      calc
        Real.exp 1 = (Real.exp 1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ (Real.exp 1 / Real.log 2) * iterLog1 δ :=
              mul_le_mul_of_nonneg_left h1_ge (by positivity)
    dsimp only [u]; linarith
  have hlog2_sq : iterLog2 δ ^ (1 + (1 : ℝ)) ≤ K_ε * iterLog1 δ ^ ε := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2_eq : iterLog2 δ = Real.log u := iterLog2_eq_log_exp_one_add_iterLog1 hδ.1
    calc
      iterLog2 δ ^ 2 ≤ ((2 / ε) * u ^ (ε / 2)) ^ 2 :=
            pow_le_pow_left₀ h2_pos.le (h2_eq ▸ hlog_u) 2
      _ = (2 / ε) ^ 2 * u ^ ε := by
            rw [mul_pow, ← Real.rpow_natCast (u ^ (ε / 2)) 2, ← Real.rpow_mul hu_pos.le,
              Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
      _ ≤ (2 / ε) ^ 2 * ((1 + Real.exp 1 / Real.log 2) * iterLog1 δ) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le hu_le hε.le) (by positivity)
      _ = K_ε * iterLog1 δ ^ ε := by
            rw [Real.mul_rpow (by positivity) h1_pos.le]; dsimp only [K_ε]; ring
  refine hbound.trans ?_
  rw [← iterLog1_def, ← iterLog2_def, Real.rpow_add h1_pos]
  have hinv_le : 1 / iterLog1 δ ^ ε ≤ K_ε / iterLog2 δ ^ (1 + (1 : ℝ)) := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos h1_pos ε) (Real.rpow_pos_of_pos h2_pos _), one_mul]
    exact hlog2_sq
  calc
    A / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog1 δ ^ ε)
        = (A / iterLog1 δ ^ ((d : ℝ) / p)) * (1 / iterLog1 δ ^ ε) := by ring
    _ ≤ (A / iterLog1 δ ^ ((d : ℝ) / p)) * (K_ε / iterLog2 δ ^ (1 + (1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le (div_nonneg hA_nn (Real.rpow_nonneg h1_pos.le _))
    _ = (A * K_ε) / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog2 δ ^ (1 + (1 : ℝ))) := by ring

/-- **Affirmative solution of the Zhizhiashvili--Marcinkiewicz problem**: if `d ≥ 2`,
`1 < p < 2`, `ε > 0`, and `f ∈ L^p(𝕋^d)` satisfies
`ω(δ, f)_p ≤ A / (log(1/δ))^{d/p + ε}` for all `δ ∈ (0, 1/2]`, then the rectangular Fourier
partial sums `S_n f(x)` converge to `f(x)` almost everywhere on `𝕋^d` in the sense of
Pringsheim. -/
theorem ae_tendsto_rectPartialSum_zhizhiashvili_marcinkiewicz
    {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {ε : ℝ} (hε : 0 < ε)
    {f : PeriodicTorus d → ℂ} (hf : MemLp f (ENNReal.ofReal p) (periodicTorusHaar d))
    {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤ A / Real.log (1 / δ) ^ ((d : ℝ) / p + ε)) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) :=
  ae_tendsto_rectPartialSum_of_log_power_add hd hp1.le hp2.le hε hf hω

/-- **Zhizhiashvili's $L^1(\mathbb{T}^d)$ convergence theorem**: if `d ≥ 2`,
`f ∈ L^1(𝕋^d)`, `ε > 0`, and `ω(δ, f)_1 ≤ A / (log(1/δ))^{d + ε}` for all `δ ∈ (0, 1/2]`, then
the rectangular Fourier partial sums `S_n f(x)` converge to `f(x)` almost everywhere on `𝕋^d` in
the sense of Pringsheim. -/
theorem ae_tendsto_rectPartialSum_zhizhiashvili_one
    {d : ℕ} (hd : 2 ≤ d) {f : PeriodicTorus d → ℂ} (hf : Integrable f (periodicTorusHaar d))
    {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus 1 δ f ≤ A / Real.log (1 / δ) ^ ((d : ℝ) + ε)) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  refine ae_tendsto_rectPartialSum_of_log_power_add hd le_rfl one_le_two hε
    (by simpa using memLp_one_iff_integrable.mpr hf) (A := A) fun δ hδ ↦ ?_
  simpa only [div_one] using hω δ hδ

/-- **Zhizhiashvili's $L^2(\mathbb{T}^d)$ convergence theorem**: if `d ≥ 2`,
`f ∈ L^2(𝕋^d)`, `ε > 0`, and `ω(δ, f)_2 ≤ A / (log(1/δ))^{d/2 + ε}` for all `δ ∈ (0, 1/2]`, then
the rectangular Fourier partial sums `S_n f(x)` converge to `f(x)` almost everywhere on `𝕋^d` in
the sense of Pringsheim. -/
theorem ae_tendsto_rectPartialSum_zhizhiashvili_two
    {d : ℕ} (hd : 2 ≤ d) {f : PeriodicTorus d → ℂ} (hf : MemLp f 2 (periodicTorusHaar d))
    {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus 2 δ f ≤ A / Real.log (1 / δ) ^ ((d : ℝ) / 2 + ε)) :
    ∀ᵐ x ∂periodicTorusHaar d,
      Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
        (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) :=
  ae_tendsto_rectPartialSum_of_log_power_add hd one_le_two le_rfl hε (by simpa using hf) hω

/-! ### 5. The Open Oskolkov--Zhizhiashvili $L^p$ Endpoint Problem -/

/-- **Open Oskolkov--Zhizhiashvili $L^p$ endpoint problem** (Goginava 2026, `arXiv:2606.12920v1`,
Section 6): whether, for every `d ≥ 2`, `1 ≤ p ≤ 2`, and `f ∈ L^p(𝕋^d)`, the triple-logarithmic
little-$o$ condition
`ω(δ, f)_p = o(1 / ((log(1/δ))^{d/p} log(log(log(e^{e^e}/δ)))))` as `δ → 0+` implies
almost-everywhere Pringsheim convergence of the rectangular Fourier partial sums `S_n f`. -/
def OskolkovZhizhiashviliEndpointProblem : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ), 1 ≤ p → p ≤ 2 →
    ∀ f : PeriodicTorus d → ℂ, MemLp f (ENNReal.ofReal p) (periodicTorusHaar d) →
      Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) (fun δ ↦ periodicLpModulus p δ f)
        (fun δ ↦ 1 / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
          Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))))) →
      ∀ᵐ x ∂periodicTorusHaar d,
        Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
          (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x))

/-- Definitional formula for `AddCircle.OskolkovZhizhiashviliEndpointProblem`. -/
theorem oskolkovZhizhiashviliEndpointProblem_def :
    OskolkovZhizhiashviliEndpointProblem =
      ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ), 1 ≤ p → p ≤ 2 →
        ∀ f : PeriodicTorus d → ℂ, MemLp f (ENNReal.ofReal p) (periodicTorusHaar d) →
          Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) (fun δ ↦ periodicLpModulus p δ f)
            (fun δ ↦ 1 / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
              Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))))) →
          ∀ᵐ x ∂periodicTorusHaar d,
            Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
              (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  rfl

@[simp, grind =]
theorem oskolkovZhizhiashviliEndpointProblem_iff :
    OskolkovZhizhiashviliEndpointProblem ↔
      ∀ (d : ℕ) (hd : 2 ≤ d) (p : ℝ), 1 ≤ p → p ≤ 2 →
        ∀ f : PeriodicTorus d → ℂ, MemLp f (ENNReal.ofReal p) (periodicTorusHaar d) →
          Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) (fun δ ↦ periodicLpModulus p δ f)
            (fun δ ↦ 1 / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
              Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))))) →
          ∀ᵐ x ∂periodicTorusHaar d,
            Tendsto (fun n : Fin d → ℕ ↦ rectPartialSum n f x)
              (Filter.comap (pringsheimMin (Nat.one_le_of_lt hd)) Filter.atTop) (𝓝 (f x)) := by
  rfl

/-- Every function `f` satisfying the summable $L^p$ Oskolkov-type modulus bound with `η > 0`
on `(0, 1/2]` automatically satisfies the weaker triple-logarithmic little-$o$ assumption of
`AddCircle.OskolkovZhizhiashviliEndpointProblem` as `δ → 0+`. -/
theorem isLittleO_oskolkov_endpoint_of_oskolkov_modulus
    {d : ℕ} {p : ℝ} {η : ℝ} (hη : 0 < η) {f : PeriodicTorus d → ℂ} {A : ℝ}
    (hω : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus p δ f ≤
        A / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
          Real.log (Real.log (Real.exp (Real.exp 1) / δ)) *
          Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))) ^ (1 + η))) :
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ)) (fun δ ↦ periodicLpModulus p δ f)
      (fun δ ↦ 1 / (Real.log (1 / δ) ^ ((d : ℝ) / p) *
        Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))))) := by
  have hA_nn : 0 ≤ A := nonneg_of_oskolkov_modulus hω
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  let δ₀ : ℝ := min (1 / 2) (Real.exp (-Real.exp (A / c)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (Real.exp_pos _)
  filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ_ioo
  have hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨hδ_ioo.1, hδ_ioo.2.le.trans (min_le_left _ _)⟩
  have hδ_lt_exp : δ < Real.exp (-Real.exp (A / c)) :=
    hδ_ioo.2.trans_le (min_le_right _ _)
  have hinv_gt : Real.exp (Real.exp (A / c)) < 1 / δ := by
    rw [Real.exp_neg] at hδ_lt_exp
    have hmul := mul_lt_mul_of_pos_left hδ_lt_exp (Real.exp_pos (Real.exp (A / c)))
    rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hmul
    exact (lt_div_iff₀ hδ.1).mpr hmul
  have h1_gt : Real.exp (A / c) < iterLog1 δ := by
    rw [iterLog1_def, ← Real.log_exp (Real.exp (A / c))]
    exact Real.log_lt_log (Real.exp_pos _) hinv_gt
  have h2_gt : A / c < iterLog2 δ := by
    rw [iterLog2_eq_log_exp_one_add_iterLog1 hδ.1, ← Real.log_exp (A / c)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith [Real.exp_pos 1])
  have h2_pos : 0 < iterLog2 δ := zero_lt_one.trans (one_lt_iterLog2 hδ)
  have hAc_le : A / iterLog2 δ ≤ c := by
    rw [div_le_iff₀ h2_pos]
    have hmul := mul_lt_mul_of_pos_left h2_gt hc_pos
    linarith [mul_div_cancel₀ A hc_pos.ne']
  have h1_pos : 0 < iterLog1 δ := iterLog1_pos hδ
  have h3_gt : 1 < iterLog3 δ := one_lt_iterLog3 hδ
  have h3_pos : 0 < iterLog3 δ := zero_lt_one.trans h3_gt
  have h3_pow : iterLog3 δ ≤ iterLog3 δ ^ (1 + η) := by
    conv_lhs => rw [← Real.rpow_one (iterLog3 δ)]
    exact Real.rpow_le_rpow_of_exponent_le h3_gt.le (by linarith)
  have hg_pos : 0 < 1 / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog3 δ) :=
    one_div_pos.mpr (mul_pos (Real.rpow_pos_of_pos h1_pos _) h3_pos)
  rw [← iterLog1_def, ← iterLog3_def, Real.norm_of_nonneg (periodicLpModulus_nonneg p δ f),
    Real.norm_of_nonneg hg_pos.le]
  have hbound := hω δ hδ
  rw [← iterLog1_def, ← iterLog2_def, ← iterLog3_def] at hbound
  refine hbound.trans ?_
  calc
    A / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog2 δ * iterLog3 δ ^ (1 + η))
        ≤ A / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog2 δ * iterLog3 δ) :=
          div_le_div_of_nonneg_left hA_nn
            (mul_pos (mul_pos (Real.rpow_pos_of_pos h1_pos _) h2_pos) h3_pos)
            (mul_le_mul_of_nonneg_left h3_pow
              (mul_nonneg (Real.rpow_nonneg h1_pos.le _) h2_pos.le))
    _ = (A / iterLog2 δ) * (1 / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog3 δ)) := by ring
    _ ≤ c * (1 / (iterLog1 δ ^ ((d : ℝ) / p) * iterLog3 δ)) :=
          mul_le_mul_of_nonneg_right hAc_le hg_pos.le

/-! ### 6. Concrete Infinite-Spectrum Non-Vacuity Witness on $\mathbb{T}^2$ -/

/-- Explicit infinite-spectrum function
`W(x) = ∑_{m=0}^∞ 2^{-(m+1)} e_{(m+1, m+1)}(x)` on `PeriodicTorus 2`. -/
def lacunaryTorusWitness (x : PeriodicTorus 2) : ℂ :=
  ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) x

/-- Function-level definitional formula for `AddCircle.lacunaryTorusWitness`. -/
theorem lacunaryTorusWitness_def :
    lacunaryTorusWitness = fun x : PeriodicTorus 2 ↦
      ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) x := by
  rfl

@[simp, grind =]
theorem lacunaryTorusWitness_apply (x : PeriodicTorus 2) :
    lacunaryTorusWitness x =
      ∑' m : ℕ, ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) x := by
  rfl

private lemma summable_two_inv_pow_succ :
    Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))

private lemma norm_lacunaryTerm_eq (m : ℕ) (x : PeriodicTorus 2) :
    ‖(((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) x)‖ =
      (2 : ℝ)⁻¹ ^ (m + 1) := by
  rw [norm_mul, norm_multiFourier, mul_one, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

private lemma continuous_lacunaryTorusWitness : Continuous lacunaryTorusWitness := by
  rw [lacunaryTorusWitness_def]
  exact continuous_tsum
    (fun m ↦ continuous_const.mul (continuous_multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ))))
    summable_two_inv_pow_succ fun m x ↦ (norm_lacunaryTerm_eq m x).le

private lemma memLp_lacunaryTorusWitness (q : ℝ≥0∞) :
    MemLp lacunaryTorusWitness q (periodicTorusHaar 2) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    continuous_lacunaryTorusWitness.continuousOn
  exact (memLp_top_of_bound continuous_lacunaryTorusWitness.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ hM x (Set.mem_univ x))).mono_exponent le_top

private lemma multiFourierCoeff_lacunaryTorusWitness_diag (n : ℕ) :
    multiFourierCoeff lacunaryTorusWitness (fun _ : Fin 2 ↦ ((n + 1 : ℕ) : ℤ)) =
      ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) := by
  let kn : Fin 2 → ℤ := fun _ ↦ ((n + 1 : ℕ) : ℤ)
  let term : ℕ → PeriodicTorus 2 → ℂ := fun m x ↦
    ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) x
  let S : ℕ → PeriodicTorus 2 → ℂ := fun N x ↦ ∑ m ∈ Finset.range N, term m x
  have hS_cont (N : ℕ) : Continuous (S N) := by
    have hs := Finset.sum_induction term Continuous (fun _ _ ↦ Continuous.add) continuous_const
      (s := Finset.range N) fun m _ ↦ continuous_const.mul (continuous_multiFourier _)
    rwa [show (∑ m ∈ Finset.range N, term m) = S N from
      funext fun x ↦ Finset.sum_apply x (Finset.range N) term] at hs
  have hS_int (N : ℕ) : Integrable (S N) (periodicTorusHaar 2) :=
    (hS_cont N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hW_int : Integrable lacunaryTorusWitness (periodicTorusHaar 2) :=
    (memLp_lacunaryTorusWitness 1).integrable le_rfl
  have hS_coeff (N : ℕ) (hN : n < N) : multiFourierCoeff (S N) kn = ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ) := by
    rw [multiFourierCoeff_finset_sum (Finset.range N) term
      (fun m _ ↦ ((continuous_multiFourier _).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _) kn]
    have hsingle (m : ℕ) : multiFourierCoeff (term m) kn =
        if m = n then ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) else 0 := by
      rw [show term m = ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) • multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) from
        rfl, multiFourierCoeff_const_smul, multiFourierCoeff_multiFourier]
      by_cases hmn : m = n
      · subst hmn; simp [kn]
      · have hne : (fun _ : Fin 2 ↦ ((m + 1 : ℕ) : ℤ)) ≠ kn := fun h ↦ by
          have h0 := congr_fun h 0; dsimp [kn] at h0; omega
        rw [ite_eq_right hne, ite_eq_right hmn, mul_zero]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single n (fun m _ hmn ↦ by simp [hmn])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hN) hnot)]
    simp
  have hdiff_tendsto : Tendsto
      (fun N : ℕ ↦ ‖multiFourierCoeff lacunaryTorusWitness kn - ((2 : ℝ)⁻¹ ^ (n + 1) : ℂ)‖)
      Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_tsum_nat_add_zero summable_two_inv_pow_succ)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop n] with N hN
    rw [← hS_coeff N hN, ← multiFourierCoeff_sub hW_int (hS_int N) kn]
    refine (norm_multiFourierCoeff_le_integral_norm _ kn).trans ?_
    have hpoint (x : PeriodicTorus 2) :
        ‖(lacunaryTorusWitness - S N) x‖ ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ ((j + N) + 1) := by
      have hsum_x : Summable fun m : ℕ ↦ term m x :=
        Summable.of_norm_bounded summable_two_inv_pow_succ fun m ↦ (norm_lacunaryTerm_eq m x).le
      have hsub_x : (lacunaryTorusWitness - S N) x = ∑' j : ℕ, term (j + N) x := by
        change lacunaryTorusWitness x - S N x = _
        rw [lacunaryTorusWitness_apply]
        exact sub_eq_of_eq_add' (hsum_x.sum_add_tsum_nat_add N).symm
      have htail_term : Summable fun j : ℕ ↦ term (j + N) x := (summable_nat_add_iff N).mpr hsum_x
      rw [hsub_x]
      exact (norm_tsum_le_tsum_norm htail_term.norm).trans
        (htail_term.norm.tsum_le_tsum (fun j ↦ (norm_lacunaryTerm_eq (j + N) x).le)
          ((summable_nat_add_iff N).mpr summable_two_inv_pow_succ))
    calc
      ∫ x, ‖(lacunaryTorusWitness - S N) x‖ ∂periodicTorusHaar 2
          ≤ ∫ _x, (∑' j : ℕ, (2 : ℝ)⁻¹ ^ ((j + N) + 1)) ∂periodicTorusHaar 2 :=
            integral_mono (hW_int.sub (hS_int N)).norm (integrable_const _) hpoint
      _ = ∑' j : ℕ, (2 : ℝ)⁻¹ ^ ((j + N) + 1) := by simp
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hdiff_tendsto))

private lemma not_isMultiTrigPoly_lacunaryTorusWitness :
    ¬ IsMultiTrigPoly lacunaryTorusWitness := by
  rw [isMultiTrigPoly_iff]
  rintro ⟨S, c, hc⟩
  let M : ℕ := S.sup fun k ↦ (k 0).natAbs
  let kM : Fin 2 → ℤ := fun _ ↦ ((M + 1 : ℕ) : ℤ)
  have hkM_not : kM ∉ S := fun hmem ↦ by
    have hle := Finset.le_sup (f := fun k : Fin 2 → ℤ ↦ (k 0).natAbs) hmem
    dsimp [kM] at hle; omega
  have hzero : multiFourierCoeff lacunaryTorusWitness kM = 0 := by
    rw [funext hc, multiFourierCoeff_finset_sum S (fun k x ↦ c k * multiFourier k x)
      (fun k _ ↦ ((continuous_multiFourier k).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _) kM]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : k ≠ kM := fun h ↦ hkM_not (h ▸ hk)
    rw [show (fun x ↦ c k * multiFourier k x) = c k • multiFourier k from rfl,
      multiFourierCoeff_const_smul, multiFourierCoeff_multiFourier, ite_eq_right hne, mul_zero]
  have hval := multiFourierCoeff_lacunaryTorusWitness_diag M
  change multiFourierCoeff lacunaryTorusWitness kM = _ at hval
  rw [hzero] at hval
  exact pow_ne_zero (M + 1) (Complex.ofReal_ne_zero.mpr (by norm_num)) hval.symm

private lemma nat_succ_le_two_mul_three_halves_pow :
    ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ m
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
      have ih := nat_succ_le_two_mul_three_halves_pow (k + 1)
      have hstep : ((k + 3 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
      calc
        ((k + 2 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) := hstep
        _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 * (3 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ']; ring

private lemma norm_lacunaryTorusWitness_add_sub_le (x h : PeriodicTorus 2) :
    ‖lacunaryTorusWitness (x + h) - lacunaryTorusWitness x‖ ≤ 8 * ‖h‖ := by
  let term : ℕ → PeriodicTorus 2 → ℂ := fun m y ↦
    ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * multiFourier (fun _ ↦ ((m + 1 : ℕ) : ℤ)) y
  have hsum (y : PeriodicTorus 2) : Summable fun m : ℕ ↦ term m y :=
    Summable.of_norm_bounded summable_two_inv_pow_succ fun m ↦ (norm_lacunaryTerm_eq m y).le
  rw [lacunaryTorusWitness_apply, lacunaryTorusWitness_apply, ← (hsum (x + h)).tsum_sub (hsum x)]
  obtain ⟨u₀, hu₀_coe, hu₀_abs, -⟩ := exists_real_lift_norm_addCircle_two_pi (h 0)
  obtain ⟨u₁, hu₁_coe, hu₁_abs, -⟩ := exists_real_lift_norm_addCircle_two_pi (h 1)
  let u : Fin 2 → ℝ := ![u₀, u₁]
  have hu_eq : (fun j : Fin 2 ↦ (u j : AddCircle (2 * Real.pi))) = h := by
    ext j; fin_cases j <;> simpa [u]
  have hu_sum_le : |u 0 + u 1| ≤ 2 * ‖h‖ := by
    calc
      |u 0 + u 1| ≤ |u 0| + |u 1| := abs_add_le _ _
      _ = ‖h 0‖ + ‖h 1‖ := by dsimp [u]; rw [hu₀_abs, hu₁_abs]
      _ ≤ 2 * ‖h‖ := by
            linarith [norm_coord_le_norm_periodicTorus h 0, norm_coord_le_norm_periodicTorus h 1]
  have hterm_diff (m : ℕ) :
      ‖term m (x + h) - term m x‖ ≤ (2 * ‖h‖) * (3 / 4 : ℝ) ^ m := by
    let km : Fin 2 → ℤ := fun _ ↦ ((m + 1 : ℕ) : ℤ)
    have hchar : ‖multiFourier km (x + h) - multiFourier km x‖ ≤ ((m + 1 : ℕ) : ℝ) * (2 * ‖h‖) := by
      have hfac : multiFourier km (x + h) - multiFourier km x =
          multiFourier km x * (multiFourier km h - 1) := by rw [multiFourier_map_add]; ring
      rw [hfac, norm_mul, norm_multiFourier, one_mul]
      conv_lhs => rw [← hu_eq, multiFourier_coe_eq_exp]
      have hexp_arg : Complex.I * ∑ j : Fin 2, (km j : ℂ) * (u j : ℂ) =
          Complex.I * ((((m + 1 : ℕ) : ℝ) * (u 0 + u 1) : ℝ) : ℂ) := by
        rw [Fin.sum_univ_two]; dsimp [km, u]; push_cast; ring
      rw [hexp_arg]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonneg_left hu_sum_le (by positivity)
    have hfactor : term m (x + h) - term m x =
        ((2 : ℝ)⁻¹ ^ (m + 1) : ℂ) * (multiFourier km (x + h) - multiFourier km x) := by
      dsimp [term, km]; ring
    rw [hfactor, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpow : (2 : ℝ)⁻¹ ^ (m + 1) * (2 * (3 / 2 : ℝ) ^ m) = (3 / 4 : ℝ) ^ m := by
      rw [pow_succ']
      calc
        (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ m * (2 * (3 / 2 : ℝ) ^ m)
            = ((2 : ℝ)⁻¹ * (3 / 2 : ℝ)) ^ m := by rw [mul_pow]; ring
        _ = (3 / 4 : ℝ) ^ m := by norm_num
    calc
      (2 : ℝ)⁻¹ ^ (m + 1) * ‖multiFourier km (x + h) - multiFourier km x‖
          ≤ (2 : ℝ)⁻¹ ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * (2 * ‖h‖)) :=
            mul_le_mul_of_nonneg_left hchar (by positivity)
      _ = (2 * ‖h‖) * ((2 : ℝ)⁻¹ ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (2 * ‖h‖) * ((2 : ℝ)⁻¹ ^ (m + 1) * (2 * (3 / 2 : ℝ) ^ m)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (nat_succ_le_two_mul_three_halves_pow m) (by positivity))
              (by positivity)
      _ = (2 * ‖h‖) * (3 / 4 : ℝ) ^ m := by rw [hpow]
  have hgeom : Summable fun m : ℕ ↦ (2 * ‖h‖) * (3 / 4 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 * ‖h‖)
  have hdiff_sum : Summable fun m : ℕ ↦ term m (x + h) - term m x := (hsum (x + h)).sub (hsum x)
  calc
    ‖∑' m : ℕ, (term m (x + h) - term m x)‖
        ≤ ∑' m : ℕ, ‖term m (x + h) - term m x‖ := norm_tsum_le_tsum_norm hdiff_sum.norm
    _ ≤ ∑' m : ℕ, (2 * ‖h‖) * (3 / 4 : ℝ) ^ m := hdiff_sum.norm.tsum_le_tsum hterm_diff hgeom
    _ = 8 * ‖h‖ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private lemma periodicLpModulus_lacunaryTorusWitness_le {p δ : ℝ} (hp : 1 ≤ p) (hδ : 0 ≤ δ) :
    periodicLpModulus p δ lacunaryTorusWitness ≤ 8 * δ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [periodicLpModulus_def, max_eq_right hδ]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨h, hh, rfl⟩
  dsimp only
  change ‖h‖ ≤ δ at hh
  have hmeas : AEStronglyMeasurable
      (fun x ↦ lacunaryTorusWitness (x + h) - lacunaryTorusWitness x) (periodicTorusHaar 2) :=
    ((continuous_lacunaryTorusWitness.comp (continuous_id.add continuous_const)).sub
      continuous_lacunaryTorusWitness).aestronglyMeasurable
  have heLp : eLpNorm (fun x ↦ lacunaryTorusWitness (x + h) - lacunaryTorusWitness x)
      (ENNReal.ofReal p) (periodicTorusHaar 2) ≤ ENNReal.ofReal (8 * δ) := by
    calc
      eLpNorm (fun x ↦ lacunaryTorusWitness (x + h) - lacunaryTorusWitness x)
          (ENNReal.ofReal p) (periodicTorusHaar 2)
          ≤ eLpNorm (fun _ : PeriodicTorus 2 ↦ ((8 * δ : ℝ) : ℂ))
              (ENNReal.ofReal p) (periodicTorusHaar 2) := by
            refine eLpNorm_mono hmeas fun x ↦ ?_
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact (norm_lacunaryTorusWitness_add_sub_le x h).trans (by linarith)
      _ = ENNReal.ofReal (8 * δ) := by
            have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
            rw [eLpNorm_const _ hp0 (MeasureTheory.IsProbabilityMeasure.ne_zero _),
              measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
  rw [periodicLpNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Intended-domain joint non-vacuity theorem**: `AddCircle.lacunaryTorusWitness` is a genuine
infinite-spectrum non-trigonometric-polynomial function in `L^{3/2}(𝕋^2)` (`d = 2`,
`p = 3/2 ∈ (1, 2)`) that satisfies the $L^{3/2}$ Oskolkov-type modulus hypothesis on `(0, 1/2]`
with `η = 1` and whose rectangular Fourier partial sums converge almost everywhere in the sense of
Pringsheim to `lacunaryTorusWitness`. -/
theorem exists_nonTrigPoly_satisfying_main_and_oskolkov_hypotheses :
    ¬ IsMultiTrigPoly lacunaryTorusWitness ∧
    MemLp lacunaryTorusWitness (ENNReal.ofReal (3 / 2)) (periodicTorusHaar 2) ∧
    (∃ A > 0, ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus (3 / 2) δ lacunaryTorusWitness ≤
        A / (Real.log (1 / δ) ^ ((2 : ℝ) / (3 / 2)) *
          Real.log (Real.log (Real.exp (Real.exp 1) / δ)) *
          Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))) ^ (1 + (1 : ℝ)))) ∧
    (∀ᵐ x ∂periodicTorusHaar 2,
      Tendsto (fun n : Fin 2 → ℕ ↦ rectPartialSum n lacunaryTorusWitness x)
        (Filter.comap (pringsheimMin (by decide)) Filter.atTop)
        (𝓝 (lacunaryTorusWitness x))) := by
  have hmem : MemLp lacunaryTorusWitness (ENNReal.ofReal (3 / 2)) (periodicTorusHaar 2) :=
    memLp_lacunaryTorusWitness _
  let A : ℝ := 32 * (5 : ℝ) ^ 5 * Real.exp (Real.exp 1)
  have hA_pos : 0 < A := by positivity
  have hmod : ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      periodicLpModulus (3 / 2) δ lacunaryTorusWitness ≤
        A / (Real.log (1 / δ) ^ ((2 : ℝ) / (3 / 2)) *
          Real.log (Real.log (Real.exp (Real.exp 1) / δ)) *
          Real.log (Real.log (Real.log (Real.exp (Real.exp (Real.exp 1)) / δ))) ^
            (1 + (1 : ℝ))) := by
    intro δ hδ
    have hδ_pos : 0 < δ := hδ.1
    rw [← iterLog1_def, ← iterLog2_def, ← iterLog3_def]
    have h1_pos : 0 < iterLog1 δ := iterLog1_pos hδ
    have h2_gt : 1 < iterLog2 δ := one_lt_iterLog2 hδ
    have h3_gt : 1 < iterLog3 δ := one_lt_iterLog3 hδ
    let u : ℝ := Real.exp 1 + iterLog1 δ
    have hu_gt_one : 1 < u := by
      have : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      dsimp [u]; linarith
    have hu_pos : 0 < u := zero_lt_one.trans hu_gt_one
    have hf1 : iterLog1 δ ^ ((2 : ℝ) / (3 / 2)) ≤ u ^ 2 := by
      calc
        iterLog1 δ ^ ((2 : ℝ) / (3 / 2))
            ≤ u ^ ((2 : ℝ) / (3 / 2)) :=
              Real.rpow_le_rpow h1_pos.le (by dsimp [u]; linarith [Real.exp_pos 1]) (by norm_num)
        _ ≤ u ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_gt_one.le (by norm_num)
        _ = u ^ 2 := Real.rpow_two u
    have hf2 : iterLog2 δ ≤ u := by
      rw [iterLog2_eq_log_exp_one_add_iterLog1 hδ_pos]
      exact (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hf3 : iterLog3 δ ^ (1 + (1 : ℝ)) ≤ 4 * u ^ 2 := by
      have h3_le : iterLog3 δ ≤ 2 * u := by
        calc
          iterLog3 δ ≤ Real.log (Real.exp 1 + iterLog2 δ) :=
                iterLog3_le_log_exp_one_add_iterLog2 hδ
          _ ≤ Real.exp 1 + iterLog2 δ :=
                (Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos 1])).trans (by linarith)
          _ ≤ 2 * u := by dsimp [u]; linarith
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc
        iterLog3 δ ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (zero_lt_one.trans h3_gt).le h3_le 2
        _ = 4 * u ^ 2 := by ring
    have hden_le : iterLog1 δ ^ ((2 : ℝ) / (3 / 2)) * iterLog2 δ *
        iterLog3 δ ^ (1 + (1 : ℝ)) ≤ 4 * u ^ 5 := by
      calc
        iterLog1 δ ^ ((2 : ℝ) / (3 / 2)) * iterLog2 δ * iterLog3 δ ^ (1 + (1 : ℝ))
            ≤ (u ^ 2 * u) * (4 * u ^ 2) :=
              mul_le_mul (mul_le_mul hf1 hf2 (zero_lt_one.trans h2_gt).le (by positivity))
                hf3 (by positivity) (by positivity)
        _ = 4 * u ^ 5 := by ring
    have hu5_exp : u ^ 5 ≤ (5 : ℝ) ^ 5 * (Real.exp (Real.exp 1) * (1 / δ)) := by
      have hstep : u / 5 ≤ Real.exp (u / 5) :=
        (by linarith : u / 5 ≤ u / 5 + 1).trans (Real.add_one_le_exp (u / 5))
      have hpow5 : (u / 5) ^ 5 ≤ Real.exp u := by
        calc
          (u / 5) ^ 5 ≤ Real.exp (u / 5) ^ 5 := pow_le_pow_left₀ (by positivity) hstep 5
          _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexp_u : Real.exp u = Real.exp (Real.exp 1) * (1 / δ) := by
        dsimp [u]; rw [iterLog1_def, Real.exp_add, Real.exp_log (one_div_pos.mpr hδ_pos)]
      rw [div_pow, hexp_u] at hpow5
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ 5)).mp hpow5]
    have hprod_le : (8 * δ) * (iterLog1 δ ^ ((2 : ℝ) / (3 / 2)) * iterLog2 δ *
        iterLog3 δ ^ (1 + (1 : ℝ))) ≤ A := by
      calc
        (8 * δ) * (iterLog1 δ ^ ((2 : ℝ) / (3 / 2)) * iterLog2 δ * iterLog3 δ ^ (1 + (1 : ℝ)))
            ≤ (8 * δ) * (4 * u ^ 5) := mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (32 * δ) * u ^ 5 := by ring
        _ ≤ (32 * δ) * ((5 : ℝ) ^ 5 * (Real.exp (Real.exp 1) * (1 / δ))) :=
              mul_le_mul_of_nonneg_left hu5_exp (by positivity)
        _ = A := by dsimp [A]; field_simp [hδ_pos.ne']
    have hden_pos : 0 < iterLog1 δ ^ ((2 : ℝ) / (3 / 2)) * iterLog2 δ *
        iterLog3 δ ^ (1 + (1 : ℝ)) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos h1_pos _) (zero_lt_one.trans h2_gt))
        (Real.rpow_pos_of_pos (zero_lt_one.trans h3_gt) _)
    exact (periodicLpModulus_lacunaryTorusWitness_le (by norm_num) hδ_pos.le).trans
      ((le_div_iff₀ hden_pos).mpr hprod_le)
  refine ⟨not_isMultiTrigPoly_lacunaryTorusWitness, hmem, ⟨A, hA_pos, hmod⟩, ?_⟩
  exact ae_tendsto_rectPartialSum_of_oskolkov_modulus (by decide) zero_lt_one
    (by norm_num) (by norm_num) hmem hmod

end Papers.arxiv_2606_12920
