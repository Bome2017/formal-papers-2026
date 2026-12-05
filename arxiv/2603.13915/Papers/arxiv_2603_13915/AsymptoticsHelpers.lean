module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.Bijection
public import Papers.arxiv_2603_13915.Monotonicity
public import Papers.arxiv_2603_13915.Prelims

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Auxiliary Tauberian, Stolz-Sector, and Combinatorial Tail Estimates

Provides the analytic and combinatorial infrastructure for proving Theorems `\label{asymp2}` and
`\label{asymp}` of `arXiv:2603.13915v1` without termwise Stolz-sector blow-up:

## Main declarations

- `isLittleO_stolz_cpow_mul_exp_inv`: polynomial-vs-exponential decay in Stolz sectors
  $\Sigma_\Delta$.
- `ingham_tauberian_eventually_monotone`, `ingham_tauberian_step2`: Ingham Tauberian wrappers for
  eventually-monotone and step-2 monotone sequences.
- `a1_neg_stolz_asymp`, `a1_neg_div_qPochhammer_isLittleO`: Stolz-sector cancellation and decay of
  $A_1(-e^{-z}) / (e^{-z}; e^{-2z})_k$.
- `pOdFrom_asymp`: asymptotic of $p_{od}(n, 2k)$ for every fixed $k \ge 0$.
- `noTwoFrom`, `pow_two_mul_pOdFrom_le`, `pow_two_mul_noTwoFrom_le`: uniform combinatorial tail
  bounds.
- `isEquivalent_of_sandwich`, `isEquivalent_model_shift`: $\varepsilon$-sandwich and shift
  invariance lemmas.

All proofs use standard Lean axioms.
-/

public section

open Filter Finset Multiset Complex
open scoped Topology Asymptotics

namespace Papers.arxiv_2603_13915

/-! ### 1. Stolz-Sector Decay and Tauberian Helpers -/

/-- In any Stolz sector $\Sigma_\Delta$ ($\Delta > 0$), `z ^ a = o(z ^ b * exp(ξ / z))` as
`z → 0` for any `a b : ℝ` and `ξ > 0`. -/
theorem isLittleO_stolz_cpow_mul_exp_inv {Δ ξ : ℝ} (hΔ : 0 < Δ) (hξ : 0 < ξ) (a b : ℝ) :
    (fun z : ℂ ↦ z ^ (a : ℂ)) =o[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦ z ^ (b : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set c : ℝ := ξ / (1 + Δ ^ 2) with hc_def
  have hc : 0 < c := div_pos hξ (by positivity)
  set m : ℕ := Nat.ceil (max (b - a) 0)
  have hm : b - a ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hpow : Tendsto (fun u : ℝ ↦ u ^ m * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h1 : Tendsto (fun z : ℂ ↦ c / ‖z‖) (𝓝[Asymptotics.stolzSector Δ] 0) atTop := by
    have hnorm0 : Tendsto (fun z : ℂ ↦ ‖z‖) (𝓝[Asymptotics.stolzSector Δ] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
        exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
    exact Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hnorm0)
  have hlim : Tendsto (fun z : ℂ ↦ (c / ‖z‖) ^ m * Real.exp (-(c / ‖z‖)))
      (𝓝[Asymptotics.stolzSector Δ] 0) (𝓝 0) := hpow.comp h1
  have hδ : 0 < ε / c ^ (a - b) := div_pos hε (Real.rpow_pos_of_pos hc _)
  filter_upwards [self_mem_nhdsWithin,
    h1.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
    hlim.eventually (Iio_mem_nhds hδ)] with z hz hu1 hsmall
  rw [Asymptotics.mem_stolzSector_iff] at hz
  have hre : 0 < z.re := hz.1
  have hzne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hzne
  have hcpow_norm (r : ℝ) : ‖z ^ (r : ℂ)‖ = ‖z‖ ^ r := by
    rw [Complex.norm_cpow_of_ne_zero hzne, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Real.exp_zero, div_one]
  have hre_div : c / ‖z‖ ≤ ((ξ : ℂ) / z).re := by
    rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have hnsq : Complex.normSq z ≤ (1 + Δ ^ 2) * z.re ^ 2 := by
      rw [Complex.normSq_apply]
      have him : z.im * z.im ≤ Δ ^ 2 * z.re ^ 2 := by
        have h1' : |z.im| ^ 2 ≤ (Δ * z.re) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hz.2 2
        rw [sq_abs] at h1'; nlinarith
      nlinarith
    have hnsq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hzne
    have h1d : 0 < 1 + Δ ^ 2 := by positivity
    have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
    calc c / ‖z‖ = ξ / ((1 + Δ ^ 2) * ‖z‖) := by rw [hc_def, div_div]
      _ ≤ ξ / ((1 + Δ ^ 2) * z.re) := by gcongr
      _ = ξ * z.re / ((1 + Δ ^ 2) * z.re ^ 2) := by field_simp [hre.ne', h1d.ne']
      _ ≤ ξ * z.re / Complex.normSq z := by gcongr
  rw [hcpow_norm a, norm_mul, hcpow_norm b, Complex.norm_exp]
  have hexp_ge : Real.exp (c / ‖z‖) ≤ Real.exp (((ξ : ℂ) / z).re) :=
    Real.exp_le_exp.mpr hre_div
  have hstep : ‖z‖ ^ (a - b) * Real.exp (-(c / ‖z‖)) ≤ ε := by
    have hrew : ‖z‖ ^ (a - b) = c ^ (a - b) * (c / ‖z‖) ^ (b - a) := by
      rw [Real.div_rpow hc.le hnz.le, mul_div_assoc', ← Real.rpow_add hc,
        show a - b + (b - a) = 0 by ring, Real.rpow_zero, one_div, ← Real.rpow_neg hnz.le,
        neg_sub]
    rw [hrew, mul_assoc]
    have hpow_le : (c / ‖z‖) ^ (b - a) ≤ (c / ‖z‖) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hm
    have hlt : c ^ (a - b) * ((c / ‖z‖) ^ m * Real.exp (-(c / ‖z‖))) < ε := by
      have hcpos : 0 < c ^ (a - b) := Real.rpow_pos_of_pos hc _
      calc c ^ (a - b) * ((c / ‖z‖) ^ m * Real.exp (-(c / ‖z‖)))
          < c ^ (a - b) * (ε / c ^ (a - b)) := by gcongr
        _ = ε := mul_div_cancel₀ _ hcpos.ne'
    have hle1 : c ^ (a - b) * ((c / ‖z‖) ^ (b - a) * Real.exp (-(c / ‖z‖))) ≤
        c ^ (a - b) * ((c / ‖z‖) ^ m * Real.exp (-(c / ‖z‖))) := by
      gcongr
    exact hle1.trans hlt.le
  have hmul : ‖z‖ ^ a = (‖z‖ ^ (a - b) * Real.exp (-(c / ‖z‖))) *
      (‖z‖ ^ b * Real.exp (c / ‖z‖)) := by
    have h1' : ‖z‖ ^ (a - b) * ‖z‖ ^ b = ‖z‖ ^ a := by
      rw [← Real.rpow_add hnz, sub_add_cancel]
    have h2' : Real.exp (-(c / ‖z‖)) * Real.exp (c / ‖z‖) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ‖z‖ ^ a = (‖z‖ ^ (a - b) * ‖z‖ ^ b) * (Real.exp (-(c / ‖z‖)) * Real.exp (c / ‖z‖)) := by
          rw [h1', h2', mul_one]
      _ = (‖z‖ ^ (a - b) * Real.exp (-(c / ‖z‖))) * (‖z‖ ^ b * Real.exp (c / ‖z‖)) := by ring
  rw [hmul]
  calc (‖z‖ ^ (a - b) * Real.exp (-(c / ‖z‖))) * (‖z‖ ^ b * Real.exp (c / ‖z‖))
      ≤ ε * (‖z‖ ^ b * Real.exp (c / ‖z‖)) := by gcongr
    _ ≤ ε * (‖z‖ ^ b * Real.exp (((ξ : ℂ) / z).re)) := by gcongr

/-- **Ingham's Tauberian theorem for eventually-monotone sequences**: if `R : ℕ → ℝ` is nonneg,
monotone for `n ≥ N₀`, and satisfies the Stolz-sector generating-function asymptotic, then `R` has
the Ingham asymptotic. -/
theorem ingham_tauberian_eventually_monotone
    {R : ℕ → ℝ} (N₀ : ℕ) (hR_nonneg : ∀ n, 0 ≤ R n)
    (hR_mono : ∀ ⦃m n : ℕ⦄, N₀ ≤ m → m ≤ n → R m ≤ R n)
    (hR_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ R n * r ^ n)
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hT : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z))) :
    R ~[atTop] fun n : ℕ ↦
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * n)) := by
  let R' : ℕ → ℝ := fun n ↦ if n < N₀ then 0 else R n
  have hR'_nonneg : ∀ n, 0 ≤ R' n := fun n ↦ by
    dsimp [R']; split_ifs <;> [exact le_rfl; exact hR_nonneg n]
  have hR'_mono : Monotone R' := by
    intro m n hmn
    dsimp [R']
    split_ifs with hm hn hn
    · exact le_rfl
    · exact hR_nonneg n
    · omega
    · exact hR_mono (not_lt.mp hm) hmn
  have hR'_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ ↦ R' n * r ^ n := by
    intro r hr
    refine (hR_sum r hr).congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
    by_contra hge
    simp only [Set.mem_ofPred_eq] at hn hge
    exact hn (by simp [R', hge])
  have hT' : ∀ Δ > 0,
      (fun z : ℂ ↦ ∑' n : ℕ, (R' n : ℂ) * (Complex.exp (-z)) ^ n)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
    intro Δ hΔ
    have hdiff : (fun z : ℂ ↦
        (∑' n : ℕ, (R' n : ℂ) * (Complex.exp (-z)) ^ n) -
          (∑' n : ℕ, (R n : ℂ) * (Complex.exp (-z)) ^ n))
        =o[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
      have h1 : (fun z : ℂ ↦ (1 : ℂ)) =o[𝓝[Asymptotics.stolzSector Δ] 0]
          (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
        have ho := isLittleO_stolz_cpow_mul_exp_inv hΔ hξ 0 τ
        have hzero : (fun z : ℂ ↦ z ^ ((0 : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
          ext z; simp
        rw [hzero] at ho
        have hconst : (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) =
            fun z : ℂ ↦ (ρ : ℂ) * (z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
          ext z; ring
        rw [hconst]
        exact ho.const_mul_right (Complex.ofReal_ne_zero.mpr hρ.ne')
      refine Asymptotics.IsBigO.trans_isLittleO ?_ h1
      rw [Asymptotics.isBigO_iff]
      refine ⟨∑ k ∈ Finset.range N₀, R k, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
      set r : ℝ := Real.exp (-z.re)
      have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
      have hsumR : Summable fun n : ℕ ↦ (R n : ℂ) * (Complex.exp (-z)) ^ n := by
        refine Summable.of_norm ((hR_sum r hr).congr fun n ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_nonneg n), norm_pow,
          Complex.norm_exp, Complex.neg_re]
      have hsumR' : Summable fun n : ℕ ↦ (R' n : ℂ) * (Complex.exp (-z)) ^ n := by
        refine Summable.of_norm ((hR'_sum r hr).congr fun n ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR'_nonneg n), norm_pow,
          Complex.norm_exp, Complex.neg_re]
      rw [← hsumR'.tsum_sub hsumR]
      have hsupp : (∑' n : ℕ, ((R' n : ℂ) * (Complex.exp (-z)) ^ n -
            (R n : ℂ) * (Complex.exp (-z)) ^ n)) =
          ∑ n ∈ Finset.range N₀, (-(R n : ℂ) * (Complex.exp (-z)) ^ n) := by
        rw [tsum_eq_sum (s := Finset.range N₀)]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp only [R', Finset.mem_range.mp hn, ite_true, Complex.ofReal_zero, zero_mul,
            zero_sub, neg_mul]
        · intro n hn
          simp only [Finset.mem_range, not_lt] at hn
          simp [R', not_lt.mpr hn]
      rw [hsupp, norm_one, mul_one]
      calc ‖∑ n ∈ Finset.range N₀, -(R n : ℂ) * (Complex.exp (-z)) ^ n‖
          ≤ ∑ n ∈ Finset.range N₀, ‖-(R n : ℂ) * (Complex.exp (-z)) ^ n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.range N₀, R n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hR_nonneg n),
              norm_pow, Complex.norm_exp, Complex.neg_re]
            calc R n * r ^ n ≤ R n * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ hr.1.le hr.2.le) (hR_nonneg n)
              _ = R n := mul_one _
    have hadd := (hT Δ hΔ).add_isLittleO hdiff
    refine hadd.congr_left ?_
    filter_upwards with z
    dsimp only [Pi.add_apply]; ring
  have hres := ingham_tauberian hR'_nonneg hR'_mono hR'_sum hρ hξ hT'
  have heq : R =ᶠ[atTop] R' := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    simp [R', not_lt.mpr hn]
  exact heq.isEquivalent.trans hres

/-- Extract the even-index subseries of a power series on `‖q‖ < 1`. -/
lemma hasSum_even_subseries {f : ℕ → ℂ} {q S₁ S₂ : ℂ}
    (h1 : HasSum (fun n : ℕ ↦ f n * q ^ n) S₁)
    (h2 : HasSum (fun n : ℕ ↦ f n * (-q) ^ n) S₂) :
    HasSum (fun m : ℕ ↦ f (2 * m) * (q ^ 2) ^ m) ((S₁ + S₂) / 2) := by
  have hadd : HasSum (fun n : ℕ ↦ (f n * q ^ n + f n * (-q) ^ n) / 2) ((S₁ + S₂) / 2) :=
    (h1.add h2).div_const 2
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp only at h; omega
  have hcomp := (hinj.hasSum_iff (f := fun n : ℕ ↦ (f n * q ^ n + f n * (-q) ^ n) / 2)
    (fun n hn ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
      · exact (hn ⟨k, by dsimp only; omega⟩).elim
      · rw [hodd.neg_pow]; ring)).mpr hadd
  refine hcomp.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hev : Even (2 * m) := ⟨m, by omega⟩
  rw [hev.neg_pow, ← pow_mul]
  ring

/-- Extract the odd-index subseries of a power series on `‖q‖ < 1` (`q ≠ 0`). -/
lemma hasSum_odd_subseries {f : ℕ → ℂ} {q S₁ S₂ : ℂ} (hq0 : q ≠ 0)
    (h1 : HasSum (fun n : ℕ ↦ f n * q ^ n) S₁)
    (h2 : HasSum (fun n : ℕ ↦ f n * (-q) ^ n) S₂) :
    HasSum (fun m : ℕ ↦ f (2 * m + 1) * (q ^ 2) ^ m) ((S₁ - S₂) / (2 * q)) := by
  have hsub : HasSum (fun n : ℕ ↦ (f n * q ^ n - f n * (-q) ^ n) / (2 * q))
      ((S₁ - S₂) / (2 * q)) := (h1.sub h2).div_const (2 * q)
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h ↦ by dsimp only at h; omega
  have hcomp := (hinj.hasSum_iff (f := fun n : ℕ ↦ (f n * q ^ n - f n * (-q) ^ n) / (2 * q))
    (fun n hn ↦ by
      rcases Nat.even_or_odd n with hev | ⟨k, rfl⟩
      · rw [hev.neg_pow]; ring
      · exact (hn ⟨k, rfl⟩).elim)).mpr hsub
  refine hcomp.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [hodd.neg_pow, ← pow_mul, pow_succ]
  field_simp [hq0]
  ring

/-- Shifting the index `n ↦ n - c` (or `n ↦ n + c`) preserves `exp(2 √(ξ n)) / n^α`. -/
theorem isEquivalent_exp_sqrt_div_rpow_add (ξ α : ℝ) (hξ : 0 < ξ) (c : ℕ) :
    (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (ξ * ((n + c : ℕ) : ℝ))) /
        (((n + c : ℕ) : ℝ) ^ α))
      ~[atTop]
    (fun n : ℕ ↦ Real.exp (2 * Real.sqrt (ξ * (n : ℝ))) / ((n : ℝ) ^ α)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + c : ℕ) : ℝ)) ^ α) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + c : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ (n : ℝ) / ((n + c : ℕ) : ℝ)) =ᶠ[atTop]
            (fun n : ℕ ↦ (1 + (c : ℝ) / (n : ℝ))⁻¹) := by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast; field_simp [hn0]
        refine Tendsto.congr' hrew.symm ?_
        have hinv : Tendsto (fun n : ℕ ↦ (c : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)
        have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (c : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hinv
        simpa using hsum.inv₀ one_ne_zero
      have hc1 : ContinuousAt (fun x : ℝ ↦ x ^ α) 1 :=
        Real.continuousAt_rpow_const (1 : ℝ) α (Or.inl one_ne_zero)
      have hcomp := hc1.tendsto.comp h1
      simpa [Function.comp_def] using hcomp
    have hexp : Tendsto (fun n : ℕ ↦
        Real.exp (2 * Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - 2 * Real.sqrt (ξ * (n : ℝ))))
        atTop (𝓝 1) := by
      have hdiff : Tendsto (fun n : ℕ ↦
          2 * Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - 2 * Real.sqrt (ξ * (n : ℝ)))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n : ℕ ↦ 2 * ξ * (c : ℝ) / Real.sqrt (ξ * (n : ℝ))) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsq0 : 0 < Real.sqrt (ξ * (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hξ hn0)
          have hsq1 : 0 < Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) :=
            Real.sqrt_pos.mpr (mul_pos hξ (by positivity))
          have hle : Real.sqrt (ξ * (n : ℝ)) ≤ Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) :=
            Real.sqrt_le_sqrt (by push_cast; nlinarith)
          rw [Real.norm_of_nonneg (by linarith)]
          have hmul : (Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - Real.sqrt (ξ * (n : ℝ))) *
              (Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) + Real.sqrt (ξ * (n : ℝ))) = ξ * (c : ℝ) := by
            have h1 := Real.sq_sqrt (mul_nonneg hξ.le (Nat.cast_nonneg (n + c)))
            have h2 := Real.sq_sqrt (mul_nonneg hξ.le (Nat.cast_nonneg n))
            push_cast at h1 ⊢; nlinarith
          have hdiv : Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - Real.sqrt (ξ * (n : ℝ)) =
              ξ * (c : ℝ) / (Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) + Real.sqrt (ξ * (n : ℝ))) := by
            rw [eq_div_iff (by linarith)]; exact hmul
          rw [show 2 * Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - 2 * Real.sqrt (ξ * (n : ℝ)) =
              2 * (Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - Real.sqrt (ξ * (n : ℝ))) by ring, hdiv]
          calc 2 * (ξ * (c : ℝ) / (Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) + Real.sqrt (ξ * (n : ℝ))))
              = 2 * ξ * (c : ℝ) / (Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) + Real.sqrt (ξ * (n : ℝ))) :=
                by ring
            _ ≤ 2 * ξ * (c : ℝ) / Real.sqrt (ξ * (n : ℝ)) := by
                gcongr; linarith
        · have hsq_inf : Tendsto (fun n : ℕ ↦ Real.sqrt (ξ * (n : ℝ))) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop hξ tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.div_atTop hsq_inf
      have hcomp := (Real.continuous_exp.tendsto 0).comp hdiff
      simpa only [Function.comp_def, Real.exp_zero] using hcomp
    have hmul1 : Tendsto (fun n : ℕ ↦
        Real.exp (2 * Real.sqrt (ξ * ((n + c : ℕ) : ℝ)) - 2 * Real.sqrt (ξ * (n : ℝ))) *
          ((n : ℝ) / ((n + c : ℕ) : ℝ)) ^ α) atTop (𝓝 1) := by
      simpa only [mul_one] using hexp.mul hpow
    refine hmul1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnc0 : (0 : ℝ) < ((n + c : ℕ) : ℝ) := by positivity
    dsimp only [Pi.div_apply]
    rw [Real.exp_sub, Real.div_rpow hn0.le hnc0.le]
    field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hn0 α).ne',
      (Real.rpow_pos_of_pos hnc0 α).ne']
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hn0 α)).ne'

/-- Shifting `n ↦ n - c` preserves `exp(π √(n/2)) / (4 √2 n)`. -/
theorem isEquivalent_model1_sub (c : ℕ) :
    (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt (((n - c : ℕ) : ℝ) / 2)) /
        (4 * Real.sqrt 2 * ((n - c : ℕ) : ℝ)))
      ~[atTop]
    (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ))) := by
  have hbase := isEquivalent_exp_sqrt_div_rpow_add (Real.pi ^ 2 / 8) 1 (by positivity) c
  have hcomp := hbase.symm.comp_tendsto (tendsto_sub_atTop_nat c)
  have h1 : (fun n : ℕ ↦
      Real.exp (2 * Real.sqrt (Real.pi ^ 2 / 8 * (((n - c : ℕ) : ℝ)))) /
        (((n - c : ℕ) : ℝ) ^ (1 : ℝ)))
      =ᶠ[atTop]
      (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt (((n - c : ℕ) : ℝ) / 2)) /
        ((n - c : ℕ) : ℝ)) := by
    filter_upwards with n
    rw [Real.rpow_one]
    congr 2
    have hmul : Real.pi ^ 2 / 8 * ((n - c : ℕ) : ℝ) = (Real.pi / 2) ^ 2 * (((n - c : ℕ) : ℝ) / 2) :=
      by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have h2 : (fun n : ℕ ↦
      Real.exp (2 * Real.sqrt (Real.pi ^ 2 / 8 * (((n - c + c : ℕ) : ℝ)))) /
        (((n - c + c : ℕ) : ℝ) ^ (1 : ℝ)))
      =ᶠ[atTop]
      (fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop c] with n hn
    rw [Nat.sub_add_cancel hn, Real.rpow_one]
    congr 2
    have hmul : Real.pi ^ 2 / 8 * (n : ℝ) = (Real.pi / 2) ^ 2 * ((n : ℝ) / 2) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  have h3 := (h1.symm.isEquivalent.trans hcomp).trans h2.isEquivalent
  have h4 := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (4 * Real.sqrt 2)⁻¹)).mul h3
  refine h4.congr_left ?_ |>.trans (EventuallyEq.isEquivalent ?_)
  · filter_upwards with n; dsimp only [Pi.mul_apply]; ring
  · filter_upwards with n; dsimp only [Pi.mul_apply]; ring

/-- **Step-2 Ingham Tauberian theorem**: if `f : ℕ → ℝ` is nonneg, satisfies `f n ≤ f (n + 2)` for
all `n`, has analytic generating function `F q` on `‖q‖ < 1` such that in every Stolz sector
$\Sigma_\Delta$ we have `F (exp (-z)) ~ ρ * z ^ τ * exp (ξ / z)` and
`F (-exp (-z)) = o(z ^ τ * exp (ξ / z))`, then `f` satisfies the Ingham asymptotic. -/
theorem ingham_tauberian_step2
    {f : ℕ → ℝ} {F : ℂ → ℂ} (hf_nonneg : ∀ n, 0 ≤ f n) (hf_step2 : ∀ n, f n ≤ f (n + 2))
    (hF : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (f n : ℂ) * q ^ n) (F q))
    {ρ τ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hF_pos : ∀ Δ > 0,
      (fun z : ℂ ↦ F (Complex.exp (-z))) ~[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)))
    (hF_neg : ∀ Δ > 0,
      (fun z : ℂ ↦ F (-Complex.exp (-z))) =o[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z))) :
    f ~[atTop] fun n : ℕ ↦
      ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (ξ * n)) := by
  let fe : ℕ → ℝ := fun m ↦ f (2 * m)
  let fo : ℕ → ℝ := fun m ↦ f (2 * m + 1)
  have hfe_mono : Monotone fe := monotone_nat_of_le_succ fun m ↦ by
    simpa [fe, Nat.mul_succ] using hf_step2 (2 * m)
  have hfo_mono : Monotone fo := monotone_nat_of_le_succ fun m ↦ by
    simpa [fo, Nat.mul_succ, Nat.add_assoc] using hf_step2 (2 * m + 1)
  have hfe_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun m : ℕ ↦ fe m * r ^ m := by
    intro r hr
    have hsr : ‖(Real.sqrt r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hr.1.le hr.2
    have hsrn : ‖-(Real.sqrt r : ℂ)‖ < 1 := by simpa using hsr
    have hhe := hasSum_even_subseries (hF _ hsr) (hF _ hsrn)
    refine hhe.summable.norm.congr fun m ↦ ?_
    dsimp [fe]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_nonneg _), norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr.1.le]
  have hfo_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable fun m : ℕ ↦ fo m * r ^ m := by
    intro r hr
    have hsr : ‖(Real.sqrt r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hr.1.le hr.2
    have hsr0 : (Real.sqrt r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr.1).ne'
    have hho := hasSum_odd_subseries hsr0 (hF _ hsr) (hF _ (by simpa using hsr))
    refine hho.summable.norm.congr fun m ↦ ?_
    dsimp [fo]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_nonneg _), norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr.1.le]
  set ρ' : ℝ := ρ / (2 : ℝ) ^ (τ + 1)
  have hρ' : 0 < ρ' := div_pos hρ (Real.rpow_pos_of_pos two_pos _)
  have h2ξ : 0 < 2 * ξ := by positivity
  have hhalf_tendsto : ∀ {Δ : ℝ}, 0 < Δ →
      Tendsto (fun w : ℂ ↦ w / 2) (𝓝[Asymptotics.stolzSector Δ] 0)
        (𝓝[Asymptotics.stolzSector Δ] 0) := by
    intro Δ _
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_id.div_const (2 : ℂ)).tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hsmul : w / 2 = ((1 / 2 : ℝ) • w) := by
        rw [Complex.real_smul]; push_cast; ring
      rw [hsmul]
      exact Asymptotics.smul_mem_stolzSector (by norm_num : (0 : ℝ) < 1 / 2) hw
  have hscale : ∀ {Δ : ℝ}, 0 < Δ →
      (fun w : ℂ ↦ ((ρ / 2 : ℝ) : ℂ) * (w / 2) ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / (w / 2)))
      =ᶠ[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun w : ℂ ↦ (ρ' : ℂ) * w ^ (τ : ℂ) * Complex.exp (((2 * ξ : ℝ) : ℂ) / w)) := by
    intro Δ _
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hre : 0 < w.re := (Asymptotics.mem_stolzSector_iff Δ w).mp hw |>.1
    have hwne : w ≠ 0 := fun h0 ↦ by simp [h0] at hre
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hmul : (w / 2) ^ (τ : ℂ) = (((1 / 2 : ℝ) ^ τ : ℝ) : ℂ) * w ^ (τ : ℂ) := by
      have heq : w / 2 = ((1 / 2 : ℝ) : ℂ) * w := by push_cast; ring
      have hne1 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhalf_pos.ne'
      rw [heq, Complex.cpow_def_of_ne_zero (mul_ne_zero hne1 hwne),
        Complex.log_ofReal_mul hhalf_pos hwne, Complex.ofReal_log hhalf_pos.le, add_mul,
        Complex.exp_add, ← Complex.cpow_def_of_ne_zero hwne,
        ← Complex.cpow_def_of_ne_zero hne1, Complex.ofReal_cpow hhalf_pos.le]
    rw [hmul]
    have hexp_eq : (ξ : ℂ) / (w / 2) = ((2 * ξ : ℝ) : ℂ) / w := by push_cast; field_simp [hwne]
    rw [hexp_eq]
    have hcoeff : ((ρ / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ τ : ℝ) : ℂ) = (ρ' : ℂ) := by
      norm_cast
      rw [one_div, Real.inv_rpow two_pos.le, show ρ' = ρ / (2 : ℝ) ^ (τ + 1) by rfl,
        Real.rpow_add two_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos two_pos τ).ne']
    calc ((ρ / 2 : ℝ) : ℂ) * ((((1 / 2 : ℝ) ^ τ : ℝ) : ℂ) * w ^ (τ : ℂ)) *
          Complex.exp (((2 * ξ : ℝ) : ℂ) / w)
        = (((ρ / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) ^ τ : ℝ) : ℂ)) * w ^ (τ : ℂ) *
            Complex.exp (((2 * ξ : ℝ) : ℂ) / w) := by ring
      _ = (ρ' : ℂ) * w ^ (τ : ℂ) * Complex.exp (((2 * ξ : ℝ) : ℂ) / w) := by rw [hcoeff]
  have hTe : ∀ Δ > 0,
      (fun w : ℂ ↦ ∑' m : ℕ, (fe m : ℂ) * (Complex.exp (-w)) ^ m)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun w : ℂ ↦ (ρ' : ℂ) * w ^ (τ : ℂ) * Complex.exp (((2 * ξ : ℝ) : ℂ) / w)) := by
    intro Δ hΔ
    have hcomb : (fun z : ℂ ↦ (F (Complex.exp (-z)) + F (-Complex.exp (-z))) / 2)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ ((ρ / 2 : ℝ) : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
      have ho : (fun z : ℂ ↦ F (-Complex.exp (-z))) =o[𝓝[Asymptotics.stolzSector Δ] 0]
          (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
        have hrew : (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) =
            fun z : ℂ ↦ (ρ : ℂ) * (z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
          ext z; ring
        rw [hrew]
        exact (hF_neg Δ hΔ).const_mul_right (Complex.ofReal_ne_zero.mpr hρ.ne')
      have hadd := (Asymptotics.IsEquivalent.refl (u := fun _ : ℂ ↦ (2 : ℂ)⁻¹)).mul
        ((hF_pos Δ hΔ).add_isLittleO ho)
      refine hadd.congr_left ?_ |>.trans (EventuallyEq.isEquivalent ?_)
      · filter_upwards with z; dsimp only [Pi.mul_apply, Pi.add_apply]; ring
      · filter_upwards with z; dsimp only [Pi.mul_apply]; push_cast; ring
    have hcomp := (hcomb.comp_tendsto (hhalf_tendsto hΔ)).trans (hscale hΔ).isEquivalent
    refine EventuallyEq.isEquivalent ?_ |>.trans hcomp
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hre : 0 < w.re := (Asymptotics.mem_stolzSector_iff Δ w).mp hw |>.1
    have hq : ‖Complex.exp (-(w / 2))‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, show (w / 2).re = w.re / 2 by simp,
        Real.exp_lt_one_iff]
      linarith
    have hsq : Complex.exp (-(w / 2)) ^ 2 = Complex.exp (-w) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hhe := hasSum_even_subseries (hF _ hq) (hF _ (by simpa using hq))
    rw [hsq] at hhe
    exact hhe.tsum_eq
  have hTo : ∀ Δ > 0,
      (fun w : ℂ ↦ ∑' m : ℕ, (fo m : ℂ) * (Complex.exp (-w)) ^ m)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun w : ℂ ↦ (ρ' : ℂ) * w ^ (τ : ℂ) * Complex.exp (((2 * ξ : ℝ) : ℂ) / w)) := by
    intro Δ hΔ
    have hcomb : (fun z : ℂ ↦ (F (Complex.exp (-z)) - F (-Complex.exp (-z))) / 2)
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ ((ρ / 2 : ℝ) : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
      have ho : (fun z : ℂ ↦ -F (-Complex.exp (-z))) =o[𝓝[Asymptotics.stolzSector Δ] 0]
          (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
        have hrew : (fun z : ℂ ↦ (ρ : ℂ) * z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) =
            fun z : ℂ ↦ (ρ : ℂ) * (z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
          ext z; ring
        rw [hrew]
        exact (hF_neg Δ hΔ).neg_left.const_mul_right (Complex.ofReal_ne_zero.mpr hρ.ne')
      have hadd := (Asymptotics.IsEquivalent.refl (u := fun _ : ℂ ↦ (2 : ℂ)⁻¹)).mul
        ((hF_pos Δ hΔ).add_isLittleO ho)
      refine hadd.congr_left ?_ |>.trans (EventuallyEq.isEquivalent ?_)
      · filter_upwards with z; dsimp only [Pi.mul_apply, Pi.add_apply]; ring
      · filter_upwards with z; dsimp only [Pi.mul_apply]; push_cast; ring
    have hexp_inv : (fun w : ℂ ↦ (Complex.exp (-(w / 2)))⁻¹)
        ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun _ ↦ (1 : ℂ)) := by
      refine (Asymptotics.isEquivalent_const_iff_tendsto (c := (1 : ℂ)) one_ne_zero).mpr ?_
      have hc : Continuous (fun w : ℂ ↦ (Complex.exp (-(w / 2)))⁻¹) :=
        (Complex.continuous_exp.comp (continuous_id.div_const 2).neg).inv₀ fun _ ↦
          Complex.exp_ne_zero _
      simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have hcomp := (((hcomb.comp_tendsto (hhalf_tendsto hΔ)).trans (hscale hΔ).isEquivalent).mul
      hexp_inv).trans (EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun _ ↦ mul_one _))
    refine EventuallyEq.isEquivalent ?_ |>.trans hcomp
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hre : 0 < w.re := (Asymptotics.mem_stolzSector_iff Δ w).mp hw |>.1
    have hq : ‖Complex.exp (-(w / 2))‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, show (w / 2).re = w.re / 2 by simp,
        Real.exp_lt_one_iff]
      linarith
    have hsq : Complex.exp (-(w / 2)) ^ 2 = Complex.exp (-w) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hho := hasSum_odd_subseries (Complex.exp_ne_zero _) (hF _ hq) (hF _ (by simpa using hq))
    rw [hsq] at hho
    rw [hho.tsum_eq]
    dsimp only [Pi.mul_apply, Function.comp_def]
    field_simp [Complex.exp_ne_zero _]
  have hae := ingham_tauberian (fun m ↦ hf_nonneg _) hfe_mono hfe_sum hρ' h2ξ hTe
  have hao := ingham_tauberian (fun m ↦ hf_nonneg _) hfo_mono hfo_sum hρ' h2ξ hTo
  let model : ℕ → ℝ := fun n ↦
    ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * τ + 3) / 4)) *
      Real.exp (2 * Real.sqrt (ξ * n))
  have hmodel_2m : (fun m : ℕ ↦
      ρ' * (2 * ξ) ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi * (m : ℝ) ^ ((2 * τ + 3) / 4)) *
        Real.exp (2 * Real.sqrt (2 * ξ * m)))
      =ᶠ[atTop] (fun m : ℕ ↦ model (2 * m)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [model]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow two_pos.le hξ.le,
      Real.mul_rpow two_pos.le hm0.le, show 2 * ξ * (m : ℝ) = ξ * (2 * (m : ℝ)) by ring]
    have h2ne2 : (2 : ℝ) ^ ((2 * τ + 3) / 4) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have h2ne3 : (2 : ℝ) ^ ((2 * τ + 1) / 4) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hmul2 : (2 : ℝ) ^ ((2 * τ + 1) / 4) * (2 : ℝ) ^ ((2 * τ + 3) / 4) =
        (2 : ℝ) ^ (τ + 1) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    simp only [ρ']
    have hsp : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
    have hmp : (m : ℝ) ^ ((2 * τ + 3) / 4) ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
    rw [← hmul2]
    field_simp [h2ne2, h2ne3, hsp, hmp]
  have hae' : fe ~[atTop] (fun m ↦ model (2 * m)) := hae.trans hmodel_2m.isEquivalent
  have hao_shift : (fun m ↦ model (2 * m)) ~[atTop] (fun m ↦ model (2 * m + 1)) := by
    have hsh := (isEquivalent_exp_sqrt_div_rpow_add ξ ((2 * τ + 3) / 4) hξ 1).symm.comp_tendsto
      (tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * m by omega) tendsto_id)
    have hcm := (Asymptotics.IsEquivalent.refl
      (u := fun _ : ℕ ↦ ρ * ξ ^ ((2 * τ + 1) / 4) / (2 * Real.sqrt Real.pi))).mul hsh
    refine hcm.congr_left ?_ |>.trans (EventuallyEq.isEquivalent ?_)
    · filter_upwards with m; dsimp only [model, Pi.mul_apply, Function.comp_def]; ring
    · filter_upwards with m; dsimp only [model, Pi.mul_apply, Function.comp_def]; ring
  have hao' : fo ~[atTop] (fun m ↦ model (2 * m + 1)) :=
    (hao.trans hmodel_2m.isEquivalent).trans hao_shift
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Asymptotics.isEquivalent_iff_tendsto_one] at hae' hao'
    · rw [Metric.tendsto_atTop] at hae' hao' ⊢
      intro ε hε
      obtain ⟨M₁, hM₁⟩ := hae' ε hε
      obtain ⟨M₂, hM₂⟩ := hao' ε hε
      refine ⟨2 * max M₁ M₂ + 1, fun n hn ↦ ?_⟩
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by omega]
        exact hM₁ m (by omega)
      · exact hM₂ m (by omega)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      dsimp [model]
      have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
      exact (mul_pos (div_pos (mul_pos hρ (Real.rpow_pos_of_pos hξ _))
        (mul_pos (by positivity) (Real.rpow_pos_of_pos hpos _))) (Real.exp_pos _)).ne'
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      dsimp [model]
      have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
      exact (mul_pos (div_pos (mul_pos hρ (Real.rpow_pos_of_pos hξ _))
        (mul_pos (by positivity) (Real.rpow_pos_of_pos hpos _))) (Real.exp_pos _)).ne'
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp [model]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (mul_pos (div_pos (mul_pos hρ (Real.rpow_pos_of_pos hξ _))
      (mul_pos (by positivity) (Real.rpow_pos_of_pos hpos _))) (Real.exp_pos _)).ne'

/-- General $\varepsilon$-sandwich criterion for asymptotic equivalence. -/
theorem isEquivalent_of_sandwich {a M : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hsand : ∀ ε > 0, ∃ (L₁ L₂ : ℝ) (lo hi : ℕ → ℝ),
      L - ε ≤ L₁ ∧ L₂ ≤ L + ε ∧
      (∀ᶠ n in atTop, lo n ≤ a n ∧ a n ≤ hi n) ∧
      Tendsto (fun n ↦ lo n / M n) atTop (𝓝 L₁) ∧
      Tendsto (fun n ↦ hi n / M n) atTop (𝓝 L₂)) :
    a ~[atTop] (fun n ↦ L * M n) := by
  have hlim : Tendsto (fun n ↦ a n / M n) atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨L₁, L₂, lo, hi, hL₁, hL₂, hbound, hlo, hhi⟩ := hsand (ε / 2) (by linarith)
    filter_upwards [hM, hbound,
      hlo.eventually (Ioi_mem_nhds (show L₁ - ε / 2 < L₁ by linarith)),
      hhi.eventually (Iio_mem_nhds (show L₂ < L₂ + ε / 2 by linarith))] with n hMn hb h1 h2
    have hle1 : lo n / M n ≤ a n / M n := div_le_div_of_nonneg_right hb.1 hMn.le
    have hle2 : a n / M n ≤ hi n / M n := div_le_div_of_nonneg_right hb.2 hMn.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv := hlim.div_const L
    rw [div_self hL.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards with n; dsimp only [Pi.div_apply]; rw [div_div, mul_comm (M n) L]
  · filter_upwards [hM] with n hMn
    exact (mul_pos hL hMn).ne'

/-! ### 2. Stolz-Sector Decay of $A_1(-e^{-z})$ and Asymptotic of $p_{od}(n, 2k)$ -/

/-- Stolz-sector asymptotic of $A_1(-e^{-z}) = (e^{-z}; e^{-2z})_\infty / (e^{-2z}; e^{-2z})_\infty
\sim \sqrt{2/\pi} \, z^{1/2}$ as $z \to 0$ in $\Sigma_\Delta$: the exponential factors cancel
identically. -/
theorem a1_neg_stolz_asymp {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦
      TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
        TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2))
    ~[𝓝[Asymptotics.stolzSector Δ] 0]
    (fun z : ℂ ↦ ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ)) := by
  have h1 := QSeries.isEquivalent_qPochhammerInf_cexp_neg_mul_stolz hΔ (c := 1) one_pos
  have h2 := QSeries.isEquivalent_inv_qPochhammerInf_cexp_neg_mul_stolz hΔ (c := 2) two_pos
  have hprod := (h1.mul h2).mul h2
  have hlhs : (fun z : ℂ ↦
      TauCeti.qPochhammerInf (Complex.exp (-((1 : ℝ) : ℂ) * z))
          (Complex.exp (-((1 : ℝ) : ℂ) * z)) *
        (TauCeti.qPochhammerInf (Complex.exp (-((2 : ℝ) : ℂ) * z))
          (Complex.exp (-((2 : ℝ) : ℂ) * z)))⁻¹ *
        (TauCeti.qPochhammerInf (Complex.exp (-((2 : ℝ) : ℂ) * z))
          (Complex.exp (-((2 : ℝ) : ℂ) * z)))⁻¹)
      =ᶠ[𝓝[Asymptotics.stolzSector Δ] (0 : ℂ)]
      (fun z : ℂ ↦
        TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
          TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
    have hq : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
    have hq2 : ‖Complex.exp (-z) ^ 2‖ < 1 := by
      rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (-z))]
    have h1eq : Complex.exp (-((1 : ℝ) : ℂ) * z) = Complex.exp (-z) := by
      congr 1; push_cast; ring
    have h2eq : Complex.exp (-((2 : ℝ) : ℂ) * z) = Complex.exp (-z) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hne2 : TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    rw [h1eq, h2eq, qPochhammerInf_odd_mul_even hq]
    field_simp [hne2]
  have hrhs : (fun z : ℂ ↦
      (((1 : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)))⁻¹ *
        (((2 : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z))) *
        (((2 : ℂ) * z / (2 * (Real.pi : ℂ))) ^ ((1 : ℂ) / 2) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z))))
      =ᶠ[𝓝[Asymptotics.stolzSector Δ] (0 : ℂ)]
      (fun z : ℂ ↦ ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
    have hzne : z ≠ 0 := fun h ↦ by simp [h] at hre
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hcpow_pos : ∀ c : ℝ, 0 < c →
        ((c : ℂ) * z) ^ ((1 : ℂ) / 2) = ((Real.sqrt c : ℝ) : ℂ) * z ^ ((1 : ℂ) / 2) := by
      intro c hc
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc' hzne), Complex.log_ofReal_mul hc hzne,
        Complex.ofReal_log hc.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hc',
        ← Complex.cpow_def_of_ne_zero hzne]
      congr 1; rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hc.le]; congr 1; push_cast; rfl
    have h1 : (1 : ℂ) * z / (2 * (Real.pi : ℂ)) = (((1 / (2 * Real.pi) : ℝ) : ℂ) * z) := by
      push_cast; field_simp [hpi.ne']
    have h2 : (2 : ℂ) * z / (2 * (Real.pi : ℂ)) = (((1 / Real.pi : ℝ) : ℂ) * z) := by
      push_cast; field_simp [hpi.ne']
    rw [h1, h2, hcpow_pos (1 / (2 * Real.pi)) (by positivity),
      hcpow_pos (1 / Real.pi) (by positivity)]
    have hzp_ne : z ^ ((1 : ℂ) / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hzne]; exact Complex.exp_ne_zero _
    have hexp_cancel :
        (Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)))⁻¹ *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)) *
          Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)) = 1 := by
      rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
      have : -((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)) +
          (Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z) +
          (Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z) = 0 := by field_simp [hzne]; ring
      rw [this, Complex.exp_zero]
    have hreal_coeff :
        (Real.sqrt (1 / (2 * Real.pi)))⁻¹ * Real.sqrt (1 / Real.pi) * Real.sqrt (1 / Real.pi) =
          Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hsp, hs2]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 : ℂ) / 2 := by push_cast; rfl
    rw [hhalf]
    calc (((Real.sqrt (1 / (2 * Real.pi)) : ℂ) * z ^ ((1 : ℂ) / 2)) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)))⁻¹ *
          ((Real.sqrt (1 / Real.pi) : ℂ) * z ^ ((1 : ℂ) / 2) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z))) *
          ((Real.sqrt (1 / Real.pi) : ℂ) * z ^ ((1 : ℂ) / 2) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)))
        = (((Real.sqrt (1 / (2 * Real.pi)) : ℂ)⁻¹ * (Real.sqrt (1 / Real.pi) : ℂ) *
              (Real.sqrt (1 / Real.pi) : ℂ)) *
            ((z ^ ((1 : ℂ) / 2))⁻¹ * z ^ ((1 : ℂ) / 2) * z ^ ((1 : ℂ) / 2))) *
          ((Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (1 : ℂ) * z)))⁻¹ *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z)) *
            Complex.exp ((Real.pi : ℂ) ^ 2 / (6 * (2 : ℂ) * z))) := by
          rw [mul_inv, mul_inv]; ring
      _ = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * z ^ ((1 : ℂ) / 2) := by
          rw [inv_mul_cancel₀ hzp_ne, one_mul, hexp_cancel, mul_one]
          have hc : ((Real.sqrt (1 / (2 * Real.pi)) : ℂ)⁻¹ * (Real.sqrt (1 / Real.pi) : ℂ) *
              (Real.sqrt (1 / Real.pi) : ℂ)) = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) := by
            exact_mod_cast hreal_coeff
          rw [hc]
  exact hlhs.symm.isEquivalent.trans (hprod.trans hrhs.isEquivalent)

/-- For any positive `a : ℝ`, `1 - exp (-a * z) ~ a * z` as `z → 0` in `𝓝[≠] 0`. -/
lemma one_sub_cexp_neg_mul_isEquivalent {a : ℝ} (ha : 0 < a) :
    (fun z : ℂ ↦ 1 - Complex.exp (-((a : ℂ) * z))) ~[𝓝[≠] (0 : ℂ)]
      (fun z : ℂ ↦ (a : ℂ) * z) := by
  have hderiv : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-((a : ℂ) * z))) (a : ℂ) 0 := by
    have h0 := ((((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).neg).cexp).const_sub (1 : ℂ)
    simpa only [Pi.neg_apply, id_eq, mul_one, mul_zero, neg_zero, Complex.exp_zero, one_mul,
      neg_neg] using h0
  have hsl := hderiv.tendsto_slope_zero
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun z : ℂ ↦ (1 - Complex.exp (-((a : ℂ) * z))) / ((a : ℂ) * z))
        (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
      have hdiv := hsl.div_const (a : ℂ)
      rw [div_self (Complex.ofReal_ne_zero.mpr ha.ne')] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [smul_eq_mul, zero_add, mul_zero, neg_zero, Complex.exp_zero, sub_self, sub_zero]
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne', hz]
    exact hlim
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hz

/-- For any fixed `k : ℕ`, `(-exp (-z); exp (-2z))_k → 2 ^ k` as `z → 0`. -/
lemma tendsto_qPochhammer_neg_cexp_neg (k : ℕ) :
    Tendsto (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) k)
      (𝓝 0) (𝓝 ((2 : ℂ) ^ k)) := by
  have hcont : Continuous
      (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) k) := by
    have hrew : (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) k) =
        fun z : ℂ ↦
          ∏ j ∈ Finset.range k, (1 - (-Complex.exp (-z)) * (Complex.exp (-z) ^ 2) ^ j) := by
      ext z; exact TauCeti.qPochhammer_def _ _ _
    rw [hrew]
    fun_prop
  have hval : TauCeti.qPochhammer (-Complex.exp (-(0 : ℂ))) (Complex.exp (-(0 : ℂ)) ^ 2) k =
      (2 : ℂ) ^ k := by
    rw [neg_zero, Complex.exp_zero, one_pow, TauCeti.qPochhammer_one_right]
    norm_num
  have ht := hcont.tendsto 0
  rwa [hval] at ht

/-- For every fixed `k : ℕ` and `Δ > 0`,
`A₁(-e^{-z}) / (e^{-z}; e^{-2z})_k = o(z ^ τ * exp(ξ / z))` as `z → 0` in $\Sigma_\Delta$. -/
theorem a1_neg_div_qPochhammer_isLittleO {Δ ξ : ℝ} (hΔ : 0 < Δ) (hξ : 0 < ξ) (k : ℕ) (τ : ℝ) :
    (fun z : ℂ ↦
      (TauCeti.qPochhammerInf (Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
        TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2)) /
      TauCeti.qPochhammer (Complex.exp (-z)) (Complex.exp (-z) ^ 2) k)
    =o[𝓝[Asymptotics.stolzSector Δ] 0]
    (fun z : ℂ ↦ z ^ (τ : ℂ) * Complex.exp ((ξ : ℂ) / z)) := by
  have hle : 𝓝[Asymptotics.stolzSector Δ] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_mono 0 fun z hz h0 ↦ by
      have hre := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
      rw [Set.mem_singleton_iff] at h0; subst h0; simp at hre
  have hqpoch : (fun z : ℂ ↦ TauCeti.qPochhammer (Complex.exp (-z)) (Complex.exp (-z) ^ 2) k)
      ~[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦ (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℂ)) * z ^ k) := by
    induction k with
    | zero =>
      simp only [TauCeti.qPochhammer_zero, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one]
      exact Asymptotics.IsEquivalent.refl
    | succ k ih =>
      have hfac : (fun z : ℂ ↦ 1 - Complex.exp (-z) * (Complex.exp (-z) ^ 2) ^ k)
          ~[𝓝[Asymptotics.stolzSector Δ] 0]
          (fun z : ℂ ↦ ((2 * k + 1 : ℕ) : ℂ) * z) := by
        have h1 := (one_sub_cexp_neg_mul_isEquivalent (a := ((2 * k + 1 : ℕ) : ℝ))
          (by positivity)).mono hle
        refine (h1.congr_left ?_).trans (EventuallyEq.isEquivalent ?_)
        · filter_upwards with z
          congr 1
          rw [← pow_mul, ← pow_succ', ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        · filter_upwards with z; simp
      have hmul := ih.mul hfac
      refine hmul.congr_left ?_ |>.trans (EventuallyEq.isEquivalent ?_)
      · filter_upwards with z
        dsimp only [Pi.mul_apply]
        exact (TauCeti.qPochhammer_succ _ _ _).symm
      · filter_upwards with z
        dsimp only [Pi.mul_apply]
        rw [Finset.prod_range_succ, pow_succ]
        ring
  have hprod_ne : (∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _; exact Nat.cast_ne_zero.mpr (by omega)
  have hdiv := (a1_neg_stolz_asymp hΔ).div hqpoch
  have hrew : (fun z : ℂ ↦
      ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) /
        ((∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℂ)) * z ^ k))
      =ᶠ[𝓝[Asymptotics.stolzSector Δ] 0]
      (fun z : ℂ ↦
        (((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) / ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℂ)) *
          z ^ (((1 / 2 - (k : ℝ) : ℝ) : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
    have hzne : z ≠ 0 := fun h ↦ by simp [h] at hre
    have hsub : z ^ (((1 / 2 - (k : ℝ) : ℝ) : ℂ)) = z ^ ((1 / 2 : ℝ) : ℂ) / z ^ k := by
      rw [show (((1 / 2 - (k : ℝ) : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) - (k : ℂ) by push_cast; rfl,
        Complex.cpow_sub _ _ hzne, Complex.cpow_natCast]
    rw [hsub]
    field_simp [hprod_ne, pow_ne_zero k hzne]
  have hmain := hdiv.trans hrew.isEquivalent
  have ho := (isLittleO_stolz_cpow_mul_exp_inv hΔ hξ (1 / 2 - (k : ℝ)) τ).const_mul_left
    (((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) / ∏ j ∈ Finset.range k, ((2 * j + 1 : ℕ) : ℂ))
  exact hmain.isBigO.trans_isLittleO ho

/-- `pOdFrom n (2 * k - 1) = pOdFrom n (2 * k)` for all `n k : ℕ` (since `2 * k` is even). -/
lemma pOdFrom_two_mul_sub_one_eq (n k : ℕ) : pOdFrom n (2 * k - 1) = pOdFrom n (2 * k) := by
  rw [pOdFrom_def, pOdFrom_def]
  congr 1; ext p
  simp only [mem_oddDistinctFrom, and_congr_right_iff]
  intro _; constructor <;> intro h i hi hodd
  · have := h i hi hodd; rcases hodd with ⟨m, rfl⟩; omega
  · have := h i hi hodd; omega

/-- Inserting an even part `2` gives `pOdFrom n m ≤ pOdFrom (n + 2) m` for all `n m : ℕ`. -/
lemma pOdFrom_le_add_two (n m : ℕ) : pOdFrom n m ≤ pOdFrom (n + 2) m := by
  rw [pOdFrom_def, pOdFrom_def]
  refine Finset.card_le_card_of_injOn
    (fun p : n.Partition ↦ (⟨2 ::ₘ p.parts, fun {x} hx ↦
        (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) p.parts_pos,
        by simp [p.parts_sum, add_comm]⟩ : (n + 2).Partition)) ?_ ?_
  · intro p hp
    have hp' := mem_oddDistinctFrom.mp (Finset.mem_coe.mp hp)
    rw [Finset.mem_coe, mem_oddDistinctFrom, mem_oddDistinct_iff_forall]
    refine ⟨fun i hi ↦ ?_, fun i hi hodd ↦ ?_⟩
    · change (2 ::ₘ p.parts).count i ≤ 1
      have hne : i ≠ 2 := by rcases hi with ⟨k, rfl⟩; omega
      rw [Multiset.count_cons_of_ne hne]
      exact mem_oddDistinct_iff_forall.mp hp'.1 i hi
    · rcases Multiset.mem_cons.mp hi with rfl | hip
      · exact absurd (by decide : ¬ Odd 2) (not_not.mpr hodd)
      · exact hp'.2 i hip hodd
  · intro p₁ _ p₂ _ h
    exact Nat.Partition.ext (Multiset.cons_inj_right 2 |>.mp (congrArg Nat.Partition.parts h))

/-- Analytic generating function of `pOdFrom n (2 * k)` written as `A₁(q) / (-q; q^2)_k`. -/
lemma hasSum_pOdFrom_div (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pOdFrom n (2 * k) : ℂ) * q ^ n)
      ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        TauCeti.qPochhammer (-q) (q ^ 2) k) := by
  have h := hasSum_pOdFrom k hq
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg q]
  have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (-q) k
  have hne : TauCeti.qPochhammer (-q) (q ^ 2) k ≠ 0 := by
    rw [TauCeti.qPochhammer_ne_zero_iff]
    intro j _ heq
    have hn := congrArg norm heq
    rw [norm_one, norm_mul, norm_neg, norm_pow] at hn
    have hle : ‖q‖ * ‖q ^ 2‖ ^ j < 1 :=
      calc ‖q‖ * ‖q ^ 2‖ ^ j ≤ ‖q‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hq2.le) (norm_nonneg _)
        _ < 1 := by linarith
    linarith
  have hpow : -q * (q ^ 2) ^ k = -q ^ (2 * k + 1) := by
    rw [← pow_mul, neg_mul, ← pow_succ']
  rw [hpow] at hsplit
  have heq : TauCeti.qPochhammerInf (-q ^ (2 * k + 1)) (q ^ 2) /
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        TauCeti.qPochhammer (-q) (q ^ 2) k := by
    rw [hsplit]; field_simp [hne]
  rwa [heq] at h

/-- **Asymptotic of `pOdFrom n (2 * k)` for every fixed `k : ℕ`**:
$p_{od}(n, 2k) \sim 2^{-k} \frac{e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$. -/
theorem pOdFrom_asymp (k : ℕ) :
    (fun n : ℕ ↦ (pOdFrom n (2 * k) : ℝ)) ~[atTop]
      fun n : ℕ ↦
        (1 / (2 : ℝ) ^ k) *
          (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ))) := by
  let F : ℂ → ℂ := fun q ↦
    (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
      TauCeti.qPochhammer (-q) (q ^ 2) k
  set ρ : ℝ := (1 / (2 : ℝ) ^ k) * (1 / Real.sqrt Real.pi)
  have hρ : 0 < ρ := by positivity
  have hξ : (0 : ℝ) < Real.pi ^ 2 / 8 := by positivity
  have hres := ingham_tauberian_step2 (f := fun n ↦ (pOdFrom n (2 * k) : ℝ)) (F := F)
    (fun n ↦ Nat.cast_nonneg _) (fun n ↦ by exact_mod_cast pOdFrom_le_add_two n (2 * k))
    (fun q hq ↦ by simpa only [Complex.ofReal_natCast] using hasSum_pOdFrom_div k hq)
    hρ hξ (τ := 1 / 2)
    (fun Δ hΔ ↦ by
      have ha := a1_stolz_asymp hΔ
      have hp : (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) k)
          ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun _ ↦ ((2 : ℂ) ^ k)) := by
        refine (Asymptotics.isEquivalent_const_iff_tendsto (c := ((2 : ℂ) ^ k))
          (pow_ne_zero k two_ne_zero)).mpr ?_
        exact (tendsto_qPochhammer_neg_cexp_neg k).mono_left nhdsWithin_le_nhds
      refine (ha.div hp).trans (EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun z ↦ ?_))
      dsimp [ρ]; push_cast; ring)
    (fun Δ hΔ ↦ by
      have ho := a1_neg_div_qPochhammer_isLittleO hΔ hξ k (1 / 2)
      refine ho.congr_left fun z ↦ ?_
      dsimp [F]
      rw [neg_neg, neg_sq])
  refine hres.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h2tau1 : (2 * (1 / 2 : ℝ) + 1) / 4 = 1 / 2 := by norm_num
  have h2tau3 : (2 * (1 / 2 : ℝ) + 3) / 4 = 1 := by norm_num
  rw [h2tau1, h2tau3, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq1 : Real.sqrt (Real.pi ^ 2 / 8) = Real.pi / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le,
      show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq two_pos.le]
  have hsq2 : 2 * Real.sqrt (Real.pi ^ 2 / 8 * (n : ℝ)) =
      Real.pi * Real.sqrt ((n : ℝ) / 2) := by
    rw [show Real.pi ^ 2 / 8 * (n : ℝ) = (Real.pi / 2) ^ 2 * ((n : ℝ) / 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hsq1, hsq2]
  dsimp [ρ]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  field_simp [hsp, hs2, hn0, h2k]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ### 3. Combinatorial Tail Bounds for `pOdFrom` and `noTwoFrom` -/

/-- Number of partitions in `oddDistinctFrom n m` containing no part equal to `2`. -/
def noTwoFrom (n m : ℕ) : ℕ :=
  ((oddDistinctFrom n m).filter fun p ↦ 2 ∉ p.parts).card

lemma noTwoFrom_def (n m : ℕ) :
    noTwoFrom n m = ((oddDistinctFrom n m).filter fun p ↦ 2 ∉ p.parts).card := by rfl

private lemma two_mul_card_le_of_add_parts {r k : ℕ} {P : Multiset ℕ → Prop} [DecidablePred P]
    (hP1 : ∀ m, P m → P ((2 * k + 1) ::ₘ (2 * k + 3) ::ₘ m))
    (hP2 : ∀ m, P m → P ((4 * k + 4) ::ₘ m)) :
    2 * ((oddDistinctFrom r (2 * (k + 2))).filter fun p ↦ P p.parts).card ≤
      ((oddDistinctFrom (r + (4 * k + 4)) (2 * k)).filter fun p ↦ P p.parts).card := by
  let S := (oddDistinctFrom r (2 * (k + 2))).filter fun p ↦ P p.parts
  let T := (oddDistinctFrom (r + (4 * k + 4)) (2 * k)).filter fun p ↦ P p.parts
  let f1 : r.Partition → (r + (4 * k + 4)).Partition := fun p ↦
    ⟨(2 * k + 1) ::ₘ (2 * k + 3) ::ₘ p.parts, fun {x} hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · exact p.parts_pos hx,
      by simp [p.parts_sum]; omega⟩
  let f2 : r.Partition → (r + (4 * k + 4)).Partition := fun p ↦
    ⟨(4 * k + 4) ::ₘ p.parts, fun {x} hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact p.parts_pos hx,
      by simp [p.parts_sum]; omega⟩
  have hf1_mem : ∀ p ∈ S, f1 p ∈ T := by
    intro p hp
    have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have ⟨hpod, hgt⟩ := mem_oddDistinctFrom.mp hp1
    rw [Finset.mem_filter, mem_oddDistinctFrom, mem_oddDistinct_iff_forall]
    refine ⟨⟨fun i hi ↦ ?_, fun i hi hodd ↦ ?_⟩, hP1 _ hp2⟩
    · change ((2 * k + 1) ::ₘ (2 * k + 3) ::ₘ p.parts).count i ≤ 1
      by_cases h1 : i = 2 * k + 1
      · subst h1
        rw [Multiset.count_cons_self, Multiset.count_cons_of_ne (by omega),
          Multiset.count_eq_zero_of_notMem fun hm ↦ by
            have := hgt _ hm ⟨k, rfl⟩; omega]
      · by_cases h3 : i = 2 * k + 3
        · subst h3
          rw [Multiset.count_cons_of_ne (by omega), Multiset.count_cons_self,
            Multiset.count_eq_zero_of_notMem fun hm ↦ by
              have := hgt _ hm ⟨k + 1, by omega⟩; omega]
        · rw [Multiset.count_cons_of_ne h1, Multiset.count_cons_of_ne h3]
          exact mem_oddDistinct_iff_forall.mp hpod i hi
    · rcases Multiset.mem_cons.mp hi with rfl | hi
      · omega
      · rcases Multiset.mem_cons.mp hi with rfl | hi
        · omega
        · have := hgt i hi hodd; omega
  have hf2_mem : ∀ p ∈ S, f2 p ∈ T := by
    intro p hp
    have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have ⟨hpod, hgt⟩ := mem_oddDistinctFrom.mp hp1
    rw [Finset.mem_filter, mem_oddDistinctFrom, mem_oddDistinct_iff_forall]
    refine ⟨⟨fun i hi ↦ ?_, fun i hi hodd ↦ ?_⟩, hP2 _ hp2⟩
    · change ((4 * k + 4) ::ₘ p.parts).count i ≤ 1
      have hne : i ≠ 4 * k + 4 := by rcases hi with ⟨m, rfl⟩; omega
      rw [Multiset.count_cons_of_ne hne]
      exact mem_oddDistinct_iff_forall.mp hpod i hi
    · rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact absurd (by exact ⟨2 * k + 2, by omega⟩ : Even (4 * k + 4))
          (Nat.not_even_iff_odd.mpr hodd)
      · have := hgt i hi hodd; omega
  have hf1_inj : Set.InjOn f1 ↑S := fun p₁ _ p₂ _ h ↦
    Nat.Partition.ext (Multiset.cons_inj_right _ |>.mp
      (Multiset.cons_inj_right _ |>.mp (congrArg Nat.Partition.parts h)))
  have hf2_inj : Set.InjOn f2 ↑S := fun p₁ _ p₂ _ h ↦
    Nat.Partition.ext (Multiset.cons_inj_right _ |>.mp (congrArg Nat.Partition.parts h))
  have hdisj : Disjoint (S.image f1) (S.image f2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨p₂, hp₂, heq⟩
    have hm : 2 * k + 1 ∈ (f2 p₂).parts := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.mp hm with h | h
    · omega
    · have hgt := (mem_oddDistinctFrom.mp (Finset.mem_filter.mp hp₂).1).2
      have := hgt _ h ⟨k, rfl⟩; omega
  have hsub : S.image f1 ∪ S.image f2 ⊆ T :=
    Finset.union_subset (Finset.image_subset_iff.mpr hf1_mem) (Finset.image_subset_iff.mpr hf2_mem)
  calc 2 * S.card = (S.image f1).card + (S.image f2).card := by
        rw [Finset.card_image_of_injOn hf1_inj, Finset.card_image_of_injOn hf2_inj]; omega
    _ = (S.image f1 ∪ S.image f2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- `2 * pOdFrom r (2 * (k + 2)) ≤ pOdFrom (r + (4 * k + 4)) (2 * k)`. -/
lemma two_mul_pOdFrom_le (r k : ℕ) :
    2 * pOdFrom r (2 * (k + 2)) ≤ pOdFrom (r + (4 * k + 4)) (2 * k) := by
  have h := two_mul_card_le_of_add_parts (r := r) (k := k) (P := fun _ ↦ True)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
  simpa [pOdFrom_def] using h

/-- `2 * noTwoFrom r (2 * (k + 2)) ≤ noTwoFrom (r + (4 * k + 4)) (2 * k)`. -/
lemma two_mul_noTwoFrom_le (r k : ℕ) :
    2 * noTwoFrom r (2 * (k + 2)) ≤ noTwoFrom (r + (4 * k + 4)) (2 * k) := by
  have h := two_mul_card_le_of_add_parts (r := r) (k := k) (P := fun m ↦ 2 ∉ m)
    (fun m hm h2 ↦ by
      rcases Multiset.mem_cons.mp h2 with h | h
      · omega
      · rcases Multiset.mem_cons.mp h with h | h
        · omega
        · exact hm h)
    (fun m hm h2 ↦ by
      rcases Multiset.mem_cons.mp h2 with h | h
      · omega
      · exact hm h)
  simpa [noTwoFrom_def] using h

private lemma add_one_card_le {r : ℕ} {P : Multiset ℕ → Prop} [DecidablePred P]
    (hP : ∀ m, P m → P (1 ::ₘ m)) :
    ((oddDistinctFrom r 2).filter fun p ↦ P p.parts).card ≤
      ((oddDistinctFrom (r + 1) 0).filter fun p ↦ P p.parts).card := by
  refine Finset.card_le_card_of_injOn
    (fun p : r.Partition ↦ (⟨1 ::ₘ p.parts, fun {x} hx ↦
        (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) p.parts_pos,
        by simp [p.parts_sum, add_comm]⟩ : (r + 1).Partition)) ?_ ?_
  · intro p hp
    have ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have ⟨hpod, hgt⟩ := mem_oddDistinctFrom.mp hp1
    rw [Finset.mem_coe, Finset.mem_filter, oddDistinctFrom_zero, mem_oddDistinct_iff_forall]
    refine ⟨fun i hi ↦ ?_, hP _ hp2⟩
    change (1 ::ₘ p.parts).count i ≤ 1
    by_cases h1 : i = 1
    · subst h1
      rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem fun hm ↦ by
        have := hgt _ hm ⟨0, rfl⟩; omega]
    · rw [Multiset.count_cons_of_ne h1]
      exact mem_oddDistinct_iff_forall.mp hpod i hi
  · intro p₁ _ p₂ _ h
    exact Nat.Partition.ext (Multiset.cons_inj_right 1 |>.mp (congrArg Nat.Partition.parts h))

/-- Uniform exponential combinatorial bound: `2 ^ (k / 2) * pOdFrom r (2 * k) ≤ pOd (r + k ^ 2)`. -/
theorem pow_two_mul_pOdFrom_le (r k : ℕ) :
    2 ^ (k / 2) * pOdFrom r (2 * k) ≤ pOd (r + k ^ 2) := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have h := add_one_card_le (r := r) (P := fun _ ↦ True) (fun _ _ ↦ trivial)
      simpa [pOdFrom_def, pOd_def] using h
    | k + 2 =>
      have hstep := two_mul_pOdFrom_le r k
      have hih := ih k (by omega) (r + (4 * k + 4))
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      have hsq : r + (4 * k + 4) + k ^ 2 = r + (k + 2) ^ 2 := by ring
      rw [hdiv, pow_succ, mul_assoc]
      calc 2 ^ (k / 2) * (2 * pOdFrom r (2 * (k + 2)))
          ≤ 2 ^ (k / 2) * pOdFrom (r + (4 * k + 4)) (2 * k) := Nat.mul_le_mul_left _ hstep
        _ ≤ pOd (r + (4 * k + 4) + k ^ 2) := hih
        _ = pOd (r + (k + 2) ^ 2) := by rw [hsq]

/-- Uniform exponential combinatorial bound for `noTwoFrom`:
`2 ^ (k / 2) * noTwoFrom r (2 * k) ≤ noTwoFrom (r + k ^ 2) 0`. -/
theorem pow_two_mul_noTwoFrom_le (r k : ℕ) :
    2 ^ (k / 2) * noTwoFrom r (2 * k) ≤ noTwoFrom (r + k ^ 2) 0 := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have h := add_one_card_le (r := r) (P := fun m ↦ 2 ∉ m) fun m hm h2 ↦
        (Multiset.mem_cons.mp h2).elim (by omega) hm
      simpa [noTwoFrom_def] using h
    | k + 2 =>
      have hstep := two_mul_noTwoFrom_le r k
      have hih := ih k (by omega) (r + (4 * k + 4))
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      have hsq : r + (4 * k + 4) + k ^ 2 = r + (k + 2) ^ 2 := by ring
      rw [hdiv, pow_succ, mul_assoc]
      calc 2 ^ (k / 2) * (2 * noTwoFrom r (2 * (k + 2)))
          ≤ 2 ^ (k / 2) * noTwoFrom (r + (4 * k + 4)) (2 * k) := Nat.mul_le_mul_left _ hstep
        _ ≤ noTwoFrom (r + (4 * k + 4) + k ^ 2) 0 := hih
        _ = noTwoFrom (r + (k + 2) ^ 2) 0 := by rw [hsq]

/-- Elementary geometric domination: `(1 / 2 : ℝ) ^ (k / 2) ≤ (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ k`. -/
lemma inv_two_pow_div_two_le (k : ℕ) :
    (1 / 2 : ℝ) ^ (k / 2) ≤ (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ k := by
  have hle : k ≤ 2 * (k / 2) + 1 := by omega
  have h1 : (3 / 4 : ℝ) ^ (2 * (k / 2) + 1) ≤ (3 / 4 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  have h2 : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k / 2) ≤ (3 / 4 : ℝ) ^ (2 * (k / 2) + 1) := by
    rw [pow_succ', pow_mul]
    have : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
    gcongr
  linarith

/-- Elementary geometric domination: `(k : ℝ) * (1 / 2 : ℝ) ^ (k / 2) ≤ 12 * (5 / 6 : ℝ) ^ k`. -/
lemma nat_mul_inv_two_pow_div_two_le (k : ℕ) :
    (k : ℝ) * (1 / 2 : ℝ) ^ (k / 2) ≤ 12 * (5 / 6 : ℝ) ^ k := by
  have hbern : 1 + (k : ℝ) * (1 / 9 : ℝ) ≤ (1 + 1 / 9 : ℝ) ^ k :=
    one_add_mul_le_pow (by norm_num) k
  have hk : (k : ℝ) ≤ 9 * (10 / 9 : ℝ) ^ k := by
    have : (1 + 1 / 9 : ℝ) = 10 / 9 := by norm_num
    rw [this] at hbern; linarith
  have h2 := inv_two_pow_div_two_le k
  calc (k : ℝ) * (1 / 2 : ℝ) ^ (k / 2)
      ≤ (9 * (10 / 9 : ℝ) ^ k) * ((4 / 3 : ℝ) * (3 / 4 : ℝ) ^ k) := by gcongr
    _ = 12 * ((10 / 9 : ℝ) * (3 / 4 : ℝ)) ^ k := by rw [mul_pow]; ring
    _ = 12 * (5 / 6 : ℝ) ^ k := by norm_num

/-- Finite tail geometric sum bound: `∑ k ∈ Finset.Icc (K + 1) n, r ^ k ≤ r ^ (K + 1) / (1 - r)`
for `0 ≤ r < 1`. -/
lemma sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K n : ℕ) :
    ∑ k ∈ Finset.Icc (K + 1) n, r ^ k ≤ r ^ (K + 1) / (1 - r) := by
  by_cases h : K + 1 ≤ n
  · have heq : ∑ k ∈ Finset.Icc (K + 1) n, r ^ k =
        r ^ (K + 1) * ∑ j ∈ Finset.range (n - K), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - (K + 1)) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ he ↦ ?_)
        (fun j hj ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hj
        exact ⟨K + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hk
        rw [← pow_add, Nat.add_sub_cancel' hk.1]
    rw [heq, geom_sum_eq hr1.ne]
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    rw [show (r ^ (n - K) - 1) / (r - 1) = (1 - r ^ (n - K)) / (1 - r) by
      field_simp [hpos.ne', sub_ne_zero.mpr hr1.ne]; ring]
    rw [mul_div_assoc']
    have hpow0 : 0 ≤ r ^ (n - K) := pow_nonneg hr0 _
    calc r ^ (K + 1) * (1 - r ^ (n - K)) / (1 - r)
        ≤ r ^ (K + 1) * 1 / (1 - r) := by gcongr; linarith
      _ = r ^ (K + 1) / (1 - r) := by rw [mul_one]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) (sub_pos.mpr hr1).le

end Papers.arxiv_2603_13915
