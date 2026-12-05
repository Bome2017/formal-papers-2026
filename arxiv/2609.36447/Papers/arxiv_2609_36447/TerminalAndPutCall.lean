module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ByoungSeon Choi, M. Y. Choi, "Derivation of
   the General Solution of the Black-Scholes Boundary-Value Problem", arXiv:2609.36447 (v1),
   https://arxiv.org/abs/2609.36447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36447.Basic
public import Papers.arxiv_2609_36447.Hermite
public import Papers.arxiv_2609_36447.HeatKernelSolution
public import Papers.arxiv_2609_36447.ExplicitFormulas
public import Papers.arxiv_2609_36447.CanonicalForm

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Terminal Boundary Conditions, Strike Behavior, and Put–Call Parity

This module formalizes Section 2 (Eqs. (29)–(30) and the strike analysis at `x_t = K`),
Section 3 (put–call parity Eqs. (31)–(32) and non-uniqueness / violation of the Law of One Price),
and Appendix E (Eq. (E.1)) of ByoungSeon Choi and M. Y. Choi, *Derivation of the General Solution
of the Black-Scholes Boundary-Value Problem* (`arXiv:2609.36447v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `tendsto_basisMode_maturity_zero`, `tendsto_basisMode_tau_zero`: vanishing of every canonical
  basis mode `c_m(x_t, t)` as `t ↑ T` for `x_t ≠ K` (Eq. (29) and Appendix E, Eq. (E.1)).
- `wZeta_hasCallTerminalCondition`, `wEta_hasCallTerminalCondition`: European call terminal
  condition for `w^{\pmb{\zeta}}` and `w^{\pmb{\eta}}` away from the strike (Eq. (30)).
- `basisMode_at_strike_of_odd`, `wZeta_hasAllSpotCallTerminalCondition_of_even_zero`: odd-mode
  vanishing at `x_t = K` and all-spot terminal condition when even coefficients vanish.
- `basisMode_zero_tendsto_top_at_strike`: blowup `c_0(K, t) → +∞` as `t ↑ T`.
- `pZeta`, `pZeta_eq`, `pZeta_isBlackScholesSolution`, `pZeta_hasPutTerminalCondition`:
  put–call parity and general European put option price `p^{\pmb{\zeta}}` (Eqs. (31)–(32)).
- `exists_distinct_bs_call_solutions`: non-uniqueness of classical Black–Scholes BVP solutions.
- `continuousOn_wZeta_interior`, `not_continuousAt_bs_plus_basisMode_one_at_strike_maturity`:
  joint continuity on `(0, ∞) × (-∞, T)` versus boundary discontinuity at `(K, T)` along
  parabolic rays `x = K exp(v √τ)` when extending odd-mode solutions up to maturity `t = T`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped Topology

namespace Papers.arxiv_2609_36447

/-! ### Appendix E: Terminal vanishing of basis modes `c_m(x_t, t)` for `x_t ≠ K` -/

private lemma abs_He_le_poly_bound (m : ℕ) (z : ℝ) :
    |He m z| ≤
      (∑ k ∈ Finset.range (m + 1), |((Polynomial.hermite m).coeff k : ℝ)|) * (1 + |z|) ^ m := by
  rw [He_def,
    Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_hermite (n := m)).le)]
  simp_rw [zsmul_eq_mul]
  calc
    |∑ k ∈ Finset.range (m + 1), ((Polynomial.hermite m).coeff k : ℝ) * z ^ k|
        ≤ ∑ k ∈ Finset.range (m + 1), |((Polynomial.hermite m).coeff k : ℝ) * z ^ k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), |((Polynomial.hermite m).coeff k : ℝ)| * (1 + |z|) ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_pow]
          have hbase : |z| ≤ 1 + |z| := le_add_of_nonneg_left zero_le_one
          have hnonneg : 0 ≤ 1 + |z| := by positivity
          calc
            |((Polynomial.hermite m).coeff k : ℝ)| * |z| ^ k
                ≤ |((Polynomial.hermite m).coeff k : ℝ)| * (1 + |z|) ^ k := by gcongr
            _ ≤ |((Polynomial.hermite m).coeff k : ℝ)| * (1 + |z|) ^ m := by
                  gcongr
                  linarith [abs_nonneg z]
    _ = (∑ k ∈ Finset.range (m + 1), |((Polynomial.hermite m).coeff k : ℝ)|) * (1 + |z|) ^ m :=
          (Finset.sum_mul _ _ _).symm

private lemma basisMode_abs_le_sqrt_tau {r v K T x : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x)
    (hxK : x ≠ K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, T - 1 < t → t < T →
      |basisMode m r v K T x t| ≤ C * Real.sqrt (T - t) := by
  let a : ℝ := |Real.log (x / K)|
  have ha : 0 < a := by
    dsimp [a]
    rw [abs_pos]
    intro hlog
    rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
    · linarith [div_pos hx hK]
    · exact hxK ((div_eq_one_iff_eq hK.ne').mp h1)
    · linarith [div_pos hx hK]
  let c0 : ℝ := a ^ 2 / 4
  have hc0 : 0 < c0 := by positivity
  let CHe : ℝ := ∑ k ∈ Finset.range (m + 1), |((Polynomial.hermite m).coeff k : ℝ)|
  have hCHe : 0 ≤ CHe := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let β : ℝ := r / v ^ 2 - 1 / 2
  let K0 : ℝ := ((2 * m + 2).factorial : ℝ) / (c0 / 2) ^ (2 * m + 2) * Real.exp c0
  have hK0 : 0 ≤ K0 := by positivity
  let C : ℝ :=
    CHe * (v + a) ^ m * Real.exp |r| *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2)) * K0 * v
  refine ⟨C, by positivity, fun t ht1 ht2 ↦ ?_⟩
  have hτ : 0 < T - t := sub_pos.2 ht2
  have hτ1 : T - t < 1 := by linarith
  let s : ℝ := v * Real.sqrt (T - t)
  have hs : 0 < s := by positivity
  have hs_lt_v : s < v := by
    dsimp [s]
    have hsqrt_lt : Real.sqrt (T - t) < 1 := by
      rw [← Real.sqrt_sq zero_le_one]
      exact Real.sqrt_lt_sqrt hτ.le (by linarith)
    nlinarith
  have hs_sq : s ^ 2 = v ^ 2 * (T - t) := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hτ.le]
  have h1z : 1 + |(1 / s) * Real.log (x / K)| ≤ (v + a) * s⁻¹ := by
    rw [abs_mul, abs_of_pos (div_pos zero_lt_one hs), one_div]
    calc
      1 + s⁻¹ * a = (s + a) * s⁻¹ := by field_simp [hs.ne']
      _ ≤ (v + a) * s⁻¹ := by gcongr
  have hHe_bound :
      (1 / s ^ (m + 1)) * |He m ((1 / s) * Real.log (x / K))| ≤
        CHe * (v + a) ^ m * s⁻¹ ^ (2 * m + 1) := by
    have hs_inv : (1 / s ^ (m + 1)) * s⁻¹ ^ m = s⁻¹ ^ (2 * m + 1) := by
      rw [one_div, ← inv_pow, ← pow_add]
      congr 1
      omega
    calc
      (1 / s ^ (m + 1)) * |He m ((1 / s) * Real.log (x / K))|
          ≤ (1 / s ^ (m + 1)) * (CHe * (1 + |(1 / s) * Real.log (x / K)|) ^ m) := by
            gcongr
            exact abs_He_le_poly_bound m _
      _ ≤ (1 / s ^ (m + 1)) * (CHe * ((v + a) * s⁻¹) ^ m) := by gcongr
      _ = CHe * (v + a) ^ m * ((1 / s ^ (m + 1)) * s⁻¹ ^ m) := by
            have hmp : ((v + a) * s⁻¹) ^ m = (v + a) ^ m * s⁻¹ ^ m := mul_pow _ _ _
            rw [hmp]
            ring
      _ = CHe * (v + a) ^ m * s⁻¹ ^ (2 * m + 1) := by rw [hs_inv]
  have hexp_bound : Real.exp (-r * (T - t)) ≤ Real.exp |r| := by
    rw [Real.exp_le_exp]
    have h1 : -r * (T - t) ≤ |-r * (T - t)| := le_abs_self _
    rw [abs_mul, abs_neg, abs_of_pos hτ] at h1
    nlinarith [abs_nonneg r]
  have hd2_eq : d2 r v K T x t = Real.log (x / K) * s⁻¹ + β * s := by
    rw [d2_eq]
    dsimp [s, β]
    field_simp [hv.ne', hs.ne']
    rw [Real.sq_sqrt hτ.le]
  have hd2_sq : a ^ 2 / (2 * v ^ 2 * (T - t)) - β ^ 2 * v ^ 2 ≤ d2 r v K T x t ^ 2 := by
    rw [hd2_eq]
    have hquad : 0 ≤ (1 / 2 : ℝ) * (Real.log (x / K) * s⁻¹ + 2 * (β * s)) ^ 2 := by positivity
    have hlog_sq : Real.log (x / K) ^ 2 = a ^ 2 := (sq_abs _).symm
    have hterm1 : (1 / 2 : ℝ) * (Real.log (x / K) * s⁻¹) ^ 2 = a ^ 2 / (2 * v ^ 2 * (T - t)) := by
      rw [mul_pow, inv_pow, hs_sq, hlog_sq]
      field_simp [hv.ne', hτ.ne']
    have hterm2 : (β * s) ^ 2 ≤ β ^ 2 * v ^ 2 := by
      calc
        (β * s) ^ 2 = β ^ 2 * s ^ 2 := mul_pow β s 2
        _ ≤ β ^ 2 * v ^ 2 := by gcongr
    nlinarith [hquad, hterm1, hterm2]
  have hpdf_bound :
      stdNormalPDF (d2 r v K T x t) ≤
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2)) *
          Real.exp (-(c0 * s⁻¹ ^ 2)) := by
    rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp_arg : -(d2 r v K T x t ^ 2 / 2) ≤ β ^ 2 * v ^ 2 / 2 - c0 * s⁻¹ ^ 2 := by
      have hc0_eq : c0 * s⁻¹ ^ 2 = a ^ 2 / (4 * v ^ 2 * (T - t)) := by
        dsimp [c0]
        rw [inv_pow, hs_sq]
        field_simp [hv.ne', hτ.ne']
      have ha_half : 2 * (a ^ 2 / (4 * v ^ 2 * (T - t))) = a ^ 2 / (2 * v ^ 2 * (T - t)) := by
        field_simp [hv.ne', hτ.ne']
        ring
      linarith
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(d2 r v K T x t ^ 2 / 2))
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2 - c0 * s⁻¹ ^ 2) := by
            gcongr
      _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2)) *
            Real.exp (-(c0 * s⁻¹ ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add]
            ring
  have hdecay : s⁻¹ ^ (2 * m + 1) * Real.exp (-(c0 * s⁻¹ ^ 2)) ≤ K0 * s := by
    have htau_bound :
        (1 + s⁻¹) ^ (2 * m + 2) * Real.exp (-c0 * s⁻¹ ^ 2) ≤
          ((2 * m + 2).factorial : ℝ) / (c0 / 2) ^ (2 * m + 2) * Real.exp c0 :=
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hc0 (2 * m + 2)
    have hpow_le : s⁻¹ ^ (2 * m + 2) ≤ (1 + s⁻¹) ^ (2 * m + 2) := by
      gcongr
      linarith [inv_nonneg.2 hs.le]
    have h1 : s⁻¹ ^ (2 * m + 2) * Real.exp (-(c0 * s⁻¹ ^ 2)) ≤ K0 := by
      calc
        s⁻¹ ^ (2 * m + 2) * Real.exp (-(c0 * s⁻¹ ^ 2))
            ≤ (1 + s⁻¹) ^ (2 * m + 2) * Real.exp (-(c0 * s⁻¹ ^ 2)) := by gcongr
        _ ≤ K0 := by simpa only [neg_mul] using htau_bound
    have hs_step : s⁻¹ ^ (2 * m + 1) = s⁻¹ ^ (2 * m + 2) * s := by
      rw [pow_succ s⁻¹ (2 * m + 1), mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
    calc
      s⁻¹ ^ (2 * m + 1) * Real.exp (-(c0 * s⁻¹ ^ 2))
          = (s⁻¹ ^ (2 * m + 2) * Real.exp (-(c0 * s⁻¹ ^ 2))) * s := by
            rw [hs_step]
            ring
      _ ≤ K0 * s := by gcongr
  have hpdf_nonneg : 0 ≤ stdNormalPDF (d2 r v K T x t) := (stdNormalPDF_pos _).le
  rw [basisMode_def, abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 (pow_pos hs (m + 1))),
    abs_of_pos (Real.exp_pos _), abs_of_pos (stdNormalPDF_pos _)]
  change (1 / s ^ (m + 1)) * |He m ((1 / s) * Real.log (x / K))| *
    Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) ≤ C * Real.sqrt (T - t)
  calc
    (1 / s ^ (m + 1)) * |He m ((1 / s) * Real.log (x / K))| *
        Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t)
        ≤ (CHe * (v + a) ^ m * s⁻¹ ^ (2 * m + 1)) * Real.exp |r| *
            (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2)) *
              Real.exp (-(c0 * s⁻¹ ^ 2))) := by gcongr
    _ = CHe * (v + a) ^ m * Real.exp |r| *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2)) *
          (s⁻¹ ^ (2 * m + 1) * Real.exp (-(c0 * s⁻¹ ^ 2))) := by ring
    _ ≤ CHe * (v + a) ^ m * Real.exp |r| *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (β ^ 2 * v ^ 2 / 2)) * (K0 * s) := by gcongr
    _ = C * Real.sqrt (T - t) := by
          dsimp [C, s]
          ring

/-- Every canonical basis mode `c_m(x_t, t)` vanishes as `t ↑ T` for `x_t ≠ K`
(Eq. (29) and Appendix E, Eq. (E.1)). -/
theorem tendsto_basisMode_maturity_zero {r v K T x : ℝ} (hK : 0 < K) (hv : 0 < v)
    (hx : 0 < x) (hxK : x ≠ K) (m : ℕ) :
    Tendsto (fun t ↦ basisMode m r v K T x t) (𝓝[<] T) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := basisMode_abs_le_sqrt_tau hK hv hx hxK m
  have hlim : Tendsto (fun t : ℝ ↦ C * Real.sqrt (T - t)) (𝓝[<] T) (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
        (continuous_const.sub continuous_id).continuousAt
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsub).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsLT (by linarith : T - 1 < T)] with t ht
  rw [Real.norm_eq_abs]
  exact hbound t ht.1 ht.2

/-- Time-to-maturity form `\lim_{\tau \downarrow 0} c_m(x_t, T - \tau) = 0` for `x_t ≠ K`
(Appendix E, Eq. (E.1)). -/
theorem tendsto_basisMode_tau_zero {r v K T x : ℝ} (hK : 0 < K) (hv : 0 < v)
    (hx : 0 < x) (hxK : x ≠ K) (m : ℕ) :
    Tendsto (fun τ ↦ basisMode m r v K T x (T - τ)) (𝓝[>] 0) (𝓝 0) := by
  have hmap : Tendsto (fun τ : ℝ ↦ T - τ) (𝓝[>] 0) (𝓝[<] T) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun τ : ℝ ↦ T - τ) (𝓝 0) (𝓝 (T - 0)) :=
        (continuous_const.sub continuous_id).continuousAt
      rw [sub_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_lt_self T hτ
  simpa only [Function.comp_def, sub_sub_cancel] using
    (tendsto_basisMode_maturity_zero hK hv hx hxK m).comp hmap

/-! ### Terminal conditions of `w^{\pmb{\zeta}}` and `w^{\pmb{\eta}}` (Eq. (30)) -/

private lemma tendsto_fin_sum {ι : Type*} (S : Finset ι) {l : Filter ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑ i ∈ S, f i t) l (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `w^{\pmb{\zeta}}(x_t, t)` satisfies the European call terminal condition at all `x_t ≠ K`
for every `M` and `\pmb{\zeta}` (Eq. (30)). -/
theorem wZeta_hasCallTerminalCondition (M : ℕ) (ζ : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    HasCallTerminalCondition K T (wZeta M ζ r v K T) := by
  intro x hx hxK
  have hsum :
      Tendsto (fun t ↦ ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t)
        (𝓝[<] T) (𝓝 0) :=
    tendsto_fin_sum Finset.univ fun m _ ↦ by
      simpa using (tendsto_basisMode_maturity_zero (x := x) hK hv hx hxK m.1).const_mul (ζ m)
  have hcall := wBS_hasCallTerminalCondition (r := r) (T := T) hv hK x hx hxK
  have heq :
      wZeta M ζ r v K T x =
        fun t ↦ wBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t := by
    ext t
    exact wZeta_def M ζ r v K T x t
  rw [heq]
  simpa using hcall.add hsum

/-- `w^{\pmb{\eta}}(x_t, t)` satisfies the European call terminal condition at all `x_t ≠ K`
for every `M` and `\pmb{\eta}` (Section 2, lines 328–329). -/
theorem wEta_hasCallTerminalCondition (M : ℕ) (η : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    HasCallTerminalCondition K T (wEta M η r v K T) := by
  intro x hx hxK
  have hev : wEta M η r v K T x =ᶠ[𝓝[<] T] wZeta M (zetaOfEta M η r v K) r v K T x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact wEta_eq_wZeta M η hv ht
  exact (wZeta_hasCallTerminalCondition M (zetaOfEta M η r v K) hK hv x hx hxK).congr' hev.symm

/-! ### Behavior at the strike `x_t = K` (Section 2, lines 330–335) -/

/-- Every odd canonical basis mode vanishes identically along the strike `x_t = K`
(Section 2, line 330). -/
theorem basisMode_at_strike_of_odd {r v K T t : ℝ} (hK : 0 < K) (k : ℕ) :
    basisMode (2 * k + 1) r v K T K t = 0 := by
  rw [basisMode_def, div_self hK.ne', Real.log_one, mul_zero, He_odd_at_zero ⟨k, rfl⟩, mul_zero,
    zero_mul, zero_mul]

/-- When all even coefficients vanish (`\zeta_{2l} = 0`), `w^{\pmb{\zeta}}(K, t) = w^{BS}(K, t)`
for all `t` (Section 2, lines 331–333). -/
theorem wZeta_at_strike_of_even_zero (M : ℕ) (ζ : Fin (M + 1) → ℝ) {r v K T t : ℝ}
    (hK : 0 < K) (heven : ∀ m : Fin (M + 1), Even m.1 → ζ m = 0) :
    wZeta M ζ r v K T K t = wBS r v K T K t := by
  rw [wZeta_def]
  have hsum : ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T K t = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases Nat.even_or_odd m.1 with hm | ⟨k, hk⟩
    · rw [heven m hm, zero_mul]
    · rw [hk, basisMode_at_strike_of_odd hK k, mul_zero]
  rw [hsum, add_zero]

/-- If all even coefficients vanish (`\zeta_{2l} = 0`), then `w^{\pmb{\zeta}}` satisfies the
European call terminal condition at every spot `x_t > 0`, including `x_t = K`
(Section 2, lines 331–333). -/
theorem wZeta_hasAllSpotCallTerminalCondition_of_even_zero (M : ℕ) (ζ : Fin (M + 1) → ℝ)
    {r v K T : ℝ} (hK : 0 < K) (hv : 0 < v)
    (heven : ∀ m : Fin (M + 1), Even m.1 → ζ m = 0) :
    HasAllSpotCallTerminalCondition K T (wZeta M ζ r v K T) := by
  intro x hx
  by_cases hxK : x = K
  · rw [hxK]
    have hfun : wZeta M ζ r v K T K = wBS r v K T K := by
      ext t
      exact wZeta_at_strike_of_even_zero M ζ hK heven
    rw [hfun]
    exact wBS_hasAllSpotCallTerminalCondition (r := r) (T := T) hv hK K hK
  · exact wZeta_hasCallTerminalCondition M ζ hK hv x hx hxK

/-- At the strike `x_t = K`, the zeroth mode `c_0(K, t)` diverges to `+∞` as `t ↑ T`
(Section 2, lines 334–335). -/
theorem basisMode_zero_tendsto_top_at_strike {r v K T : ℝ} (hK : 0 < K) (hv : 0 < v) :
    Tendsto (fun t ↦ basisMode 0 r v K T K t) (𝓝[<] T) atTop := by
  let g : ℝ → ℝ :=
    fun t ↦ Real.exp (-r * (T - t)) * stdNormalPDF (((r - v ^ 2 / 2) / v) * Real.sqrt (T - t))
  have hpos_const : 0 < g T := by
    dsimp [g]
    positivity [stdNormalPDF_pos (((r - v ^ 2 / 2) / v) * Real.sqrt (T - T))]
  have hfactor :
      Tendsto (fun t : ℝ ↦ Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T K t))
        (𝓝[<] T) (𝓝 (g T)) := by
    have hg_cont : Continuous g := by
      dsimp [g]
      simp_rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]
      fun_prop
    have hev :
        (fun t : ℝ ↦ Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T K t)) =ᶠ[𝓝[<] T] g := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      dsimp [g]
      congr 2
      have hτ : 0 < T - t := sub_pos.2 ht
      have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
      rw [d2_eq, div_self hK.ne', Real.log_one]
      field_simp [hv.ne', hsne]
      rw [Real.sq_sqrt hτ.le]
      ring
    exact (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hinv : Tendsto (fun t : ℝ ↦ 1 / (v * Real.sqrt (T - t))) (𝓝[<] T) atTop := by
    have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) :=
          (continuous_const.sub continuous_id).continuousAt
        rw [sub_self] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 ht
    have hsqrt : Tendsto (fun t : ℝ ↦ v * Real.sqrt (T - t)) (𝓝[<] T) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp
          (hsub.mono_right nhdsWithin_le_nhds)).const_mul v
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Set.mem_Ioi]
        have hτ : 0 < T - t := sub_pos.2 ht
        positivity
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hsqrt
  have heq :
      (fun t ↦ basisMode 0 r v K T K t) =
        fun t ↦ (1 / (v * Real.sqrt (T - t))) *
          (Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T K t)) := by
    ext t
    rw [basisMode_def, div_self hK.ne', Real.log_one, mul_zero, He_zero, pow_one]
    ring
  rw [heq]
  exact Filter.Tendsto.atTop_mul_pos hpos_const hinv hfactor

/-! ### Put–call parity `p^{\pmb{\zeta}}` and non-uniqueness (Section 3, Eqs. (31)–32)) -/

/-- General European put option price `p^{\pmb{\zeta}}(x_t, t)` obtained via put–call parity
(Section 3, Eq. (31)). -/
noncomputable def pZeta (M : ℕ) (ζ : Fin (M + 1) → ℝ) (r v K T x t : ℝ) : ℝ :=
  wZeta M ζ r v K T x t - x + K * Real.exp (-r * (T - t))

/-- Unfolding lemma for `pZeta`. -/
theorem pZeta_def (M : ℕ) (ζ : Fin (M + 1) → ℝ) (r v K T x t : ℝ) :
    pZeta M ζ r v K T x t =
      wZeta M ζ r v K T x t - x + K * Real.exp (-r * (T - t)) :=
  rfl

/-- Put–call parity identity `w^{\pmb{\zeta}} - p^{\pmb{\zeta}} = x_t - K e^{-r \tau}`
(Section 3, Eq. (31)). -/
theorem wZeta_sub_pZeta (M : ℕ) (ζ : Fin (M + 1) → ℝ) (r v K T x t : ℝ) :
    wZeta M ζ r v K T x t - pZeta M ζ r v K T x t = x - K * Real.exp (-r * (T - t)) := by
  rw [pZeta_def]
  ring

/-- Canonical expansion of `p^{\pmb{\zeta}}(x_t, t)` in terms of `p^{BS}(x_t, t)`
(Section 3, Eq. (32)). -/
theorem pZeta_eq (M : ℕ) (ζ : Fin (M + 1) → ℝ) (r v K T x t : ℝ) :
    pZeta M ζ r v K T x t =
      pBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t := by
  rw [pZeta_def, wZeta_def]
  linarith [wBS_sub_pBS r v K T x t]

/-- `p^{\pmb{\zeta}}(x_t, t)` solves the Black–Scholes PDE on `(0, ∞) × (-∞, T)` for every `M`
and `\pmb{\zeta}` (Section 3, lines 348–360). -/
theorem pZeta_isBlackScholesSolution (M : ℕ) (ζ : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    IsBlackScholesSolution r v T (pZeta M ζ r v K T) := by
  have hsum :
      IsBlackScholesSolution r v T
        (fun x t ↦ pBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t) :=
    (pBS_isBlackScholesSolution hK hv.ne').add
      (IsBlackScholesSolution.sum fun m _ ↦
        (basisMode_isBlackScholesSolution hK hv m.1).const_mul (ζ m))
  have heq :
      pZeta M ζ r v K T =
        fun x t ↦ pBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t := by
    ext x t
    exact pZeta_eq M ζ r v K T x t
  rw [heq]
  exact hsum

/-- `p^{\pmb{\zeta}}(x_t, t)` satisfies the European put terminal condition at all `x_t ≠ K`
(Section 3, lines 348–360). -/
theorem pZeta_hasPutTerminalCondition (M : ℕ) (ζ : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    HasPutTerminalCondition K T (pZeta M ζ r v K T) := by
  intro x hx hxK
  have hsum :
      Tendsto (fun t ↦ ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t)
        (𝓝[<] T) (𝓝 0) :=
    tendsto_fin_sum Finset.univ fun m _ ↦ by
      simpa using (tendsto_basisMode_maturity_zero (x := x) hK hv hx hxK m.1).const_mul (ζ m)
  have hput := pBS_hasPutTerminalCondition (r := r) (T := T) hv hK x hx hxK
  have heq :
      pZeta M ζ r v K T x =
        fun t ↦ pBS r v K T x t + ∑ m : Fin (M + 1), ζ m * basisMode m.1 r v K T x t := by
    ext t
    exact pZeta_eq M ζ r v K T x t
  rw [heq]
  simpa using hput.add hsum

/-- Non-uniqueness of solutions to the Black–Scholes boundary-value problem (Section 3, lines
342–345): there exist two distinct classical Black–Scholes solutions `w_1 ≠ w_2` on
`(0, ∞) × (-∞, T)` that both satisfy the European call terminal condition at **every** spot
`x_t > 0` (including `x_t = K`). -/
theorem exists_distinct_bs_call_solutions {r v K T : ℝ} (hK : 0 < K) (hv : 0 < v) :
    ∃ w₁ w₂ : ℝ → ℝ → ℝ,
      IsBlackScholesSolution r v T w₁ ∧
      IsBlackScholesSolution r v T w₂ ∧
      HasAllSpotCallTerminalCondition K T w₁ ∧
      HasAllSpotCallTerminalCondition K T w₂ ∧
      ∀ x t : ℝ, 0 < x → x ≠ K → t < T → w₁ x t ≠ w₂ x t := by
  refine ⟨wBS r v K T, fun x t ↦ wBS r v K T x t + basisMode 1 r v K T x t,
    wBS_isBlackScholesSolution hK hv.ne',
    (wBS_isBlackScholesSolution hK hv.ne').add (basisMode_isBlackScholesSolution hK hv 1),
    wBS_hasAllSpotCallTerminalCondition (r := r) (T := T) hv hK, ?_, ?_⟩
  · intro x hx
    by_cases hxK : x = K
    · rw [hxK]
      have hfun : (fun t ↦ wBS r v K T K t + basisMode 1 r v K T K t) = wBS r v K T K := by
        ext t
        have h1 : basisMode (2 * 0 + 1) r v K T K t = 0 := basisMode_at_strike_of_odd hK 0
        simpa using h1
      rw [hfun]
      exact wBS_hasAllSpotCallTerminalCondition (r := r) (T := T) hv hK K hK
    · simpa using (wBS_hasCallTerminalCondition (r := r) (T := T) hv hK x hx hxK).add
        (tendsto_basisMode_maturity_zero (x := x) hK hv hx hxK 1)
  · intro x t hx hxK ht heq
    have hzero : basisMode 1 r v K T x t = 0 := by linarith
    have hτ : 0 < T - t := sub_pos.2 ht
    have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
    rw [basisMode_def, He_one] at hzero
    have hlog_ne : Real.log (x / K) ≠ 0 := by
      intro hlog
      rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
      · linarith [div_pos hx hK]
      · exact hxK ((div_eq_one_iff_eq hK.ne').mp h1)
      · linarith [div_pos hx hK]
    have hprod_ne :
        (1 / (v * Real.sqrt (T - t)) ^ 2) *
          ((1 / (v * Real.sqrt (T - t))) * Real.log (x / K)) *
          Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (one_div_ne_zero (pow_ne_zero 2 hsne))
            (mul_ne_zero (one_div_ne_zero hsne) hlog_ne))
          (Real.exp_ne_zero _))
        (stdNormalPDF_pos _).ne'
    exact hprod_ne hzero

/-! ### Joint continuity on `(0, ∞) × (-∞, T)` versus maturity-boundary behavior at `(K, T)` -/

/-- On the open pricing domain `(0, ∞) × (-∞, T)`, `w^{\pmb{\zeta}}` is jointly continuous
for every `M` and `\pmb{\zeta}`. -/
theorem continuousOn_wZeta_interior (M : ℕ) (ζ : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    ContinuousOn (fun p : ℝ × ℝ ↦ wZeta M ζ r v K T p.1 p.2) (Set.Ioi 0 ×ˢ Set.Iio T) := by
  intro p hp
  rcases hp with ⟨hx, ht⟩
  have hdiv : p.1 / K ≠ 0 := (div_pos hx hK).ne'
  have hτ : 0 < T - p.2 := sub_pos.2 ht
  have hsne : v * Real.sqrt (T - p.2) ≠ 0 := by positivity
  have hd1_cont : ContinuousAt (fun q : ℝ × ℝ ↦ d1 r v K T q.1 q.2) p := by
    simp_rw [d1_eq]
    fun_prop (disch := first | exact hdiv | exact hsne)
  have hd2_cont : ContinuousAt (fun q : ℝ × ℝ ↦ d2 r v K T q.1 q.2) p := by
    simp_rw [d2_eq]
    fun_prop (disch := first | exact hdiv | exact hsne)
  have hmode_cont : ∀ m : ℕ, ContinuousAt (fun q : ℝ × ℝ ↦ basisMode m r v K T q.1 q.2) p := by
    intro m
    simp_rw [basisMode_def, stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one, He_def]
    fun_prop (disch := first | exact hdiv | exact hsne | exact pow_ne_zero _ hsne)
  have hwBS_cont : ContinuousAt (fun q : ℝ × ℝ ↦ wBS r v K T q.1 q.2) p := by
    have heq :
        (fun q : ℝ × ℝ ↦ wBS r v K T q.1 q.2) =
          fun q : ℝ × ℝ ↦ q.1 * stdNormalCDF (d1 r v K T q.1 q.2) -
            K * Real.exp (-r * (T - q.2)) * stdNormalCDF (d2 r v K T q.1 q.2) := by
      ext q
      exact wBS_eq r v K T q.1 q.2
    rw [heq]
    have hcdf1 : ContinuousAt (fun q : ℝ × ℝ ↦ stdNormalCDF (d1 r v K T q.1 q.2)) p :=
      ContinuousAt.comp (g := stdNormalCDF) (f := fun q : ℝ × ℝ ↦ d1 r v K T q.1 q.2)
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).continuousAt hd1_cont
    have hcdf2 : ContinuousAt (fun q : ℝ × ℝ ↦ stdNormalCDF (d2 r v K T q.1 q.2)) p :=
      ContinuousAt.comp (g := stdNormalCDF) (f := fun q : ℝ × ℝ ↦ d2 r v K T q.1 q.2)
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).continuousAt hd2_cont
    fun_prop
  have hsum_cont :
      ∀ S : Finset (Fin (M + 1)),
        ContinuousAt (fun q : ℝ × ℝ ↦ ∑ m ∈ S, ζ m * basisMode m.1 r v K T q.1 q.2) p := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((hmode_cont a.1).const_mul (ζ a)).add ih
  exact (hwBS_cont.add (hsum_cont Finset.univ)).continuousWithinAt

/-- Extending the odd-mode solution `w^{BS} + c_1` up to maturity `t = T` by its terminal payoff
`\max(x - K, 0)` yields a function that is **not** jointly continuous at `(K, T)`: along the
parabolic ray `x_n = K \exp(v / (n + 1))`, `t_n = T - 1 / (n + 1)^2`, we have `(x_n, t_n) → (K, T)`
while `(w^{BS} + c_1)(x_n, t_n) → +∞` (whereas the value at `(K, T)` is `0`). -/
theorem not_continuousAt_bs_plus_basisMode_one_at_strike_maturity {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    ¬ ContinuousAt
      (fun p : ℝ × ℝ ↦
        if p.2 < T then wBS r v K T p.1 p.2 + basisMode 1 r v K T p.1 p.2
        else max (p.1 - K) 0)
      (K, T) := by
  intro hcont
  let xSeq : ℕ → ℝ := fun n ↦ K * Real.exp (v / ((n : ℝ) + 1))
  let tSeq : ℕ → ℝ := fun n ↦ T - 1 / ((n : ℝ) + 1) ^ 2
  have hp_tendsto : Tendsto (fun n : ℕ ↦ (xSeq n, tSeq n)) atTop (𝓝 (K, T)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · have h1 : Tendsto (fun n : ℕ ↦ v / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [xSeq] using (Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul K
    · have h2 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [tSeq] using tendsto_const_nhds.sub h2
  have hval_tendsto := Filter.Tendsto.comp hcont.tendsto hp_tendsto
  simp only [Function.comp_def, lt_irrefl, ↓reduceIte, sub_self, max_self] at hval_tendsto
  let β : ℝ := r / v ^ 2 - 1 / 2
  let cMin : ℝ :=
    (1 / v ^ 2) * Real.exp (-|r|) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + |β| * v) ^ 2 / 2)))
  have hcMin : 0 < cMin := by positivity
  have hlarge : ∀ n : ℕ,
      cMin * ((n : ℝ) + 1) ^ 2 - K * Real.exp |r| ≤
        if tSeq n < T then wBS r v K T (xSeq n) (tSeq n) + basisMode 1 r v K T (xSeq n) (tSeq n)
        else max (xSeq n - K) 0 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have htn : tSeq n < T := by
      dsimp [tSeq]
      have : 0 < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
      linarith
    simp only [htn, ↓reduceIte]
    have hτ : T - tSeq n = 1 / ((n : ℝ) + 1) ^ 2 := by
      dsimp [tSeq]
      ring
    have hsqrt : Real.sqrt (T - tSeq n) = 1 / ((n : ℝ) + 1) := by
      rw [hτ, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hn.le]
    have hs : v * Real.sqrt (T - tSeq n) = v / ((n : ℝ) + 1) := by
      rw [hsqrt]
      ring
    have hx_pos : 0 < xSeq n := by
      dsimp [xSeq]
      positivity
    have hlog : Real.log (xSeq n / K) = v / ((n : ℝ) + 1) := by
      dsimp [xSeq]
      rw [mul_div_cancel_left₀ _ hK.ne', Real.log_exp]
    have hwBS_ge : -K * Real.exp |r| ≤ wBS r v K T (xSeq n) (tSeq n) := by
      rw [wBS_eq]
      have h1 : 0 ≤ xSeq n * stdNormalCDF (d1 r v K T (xSeq n) (tSeq n)) := by
        have hcdf : 0 ≤ stdNormalCDF (d1 r v K T (xSeq n) (tSeq n)) := by
          rw [stdNormalCDF_def]
          exact ProbabilityTheory.cdf_nonneg _ _
        positivity
      have h2 : K * Real.exp (-r * (T - tSeq n)) * stdNormalCDF (d2 r v K T (xSeq n) (tSeq n)) ≤
          K * Real.exp |r| := by
        have hcdf_nonneg : 0 ≤ stdNormalCDF (d2 r v K T (xSeq n) (tSeq n)) := by
          rw [stdNormalCDF_def]
          exact ProbabilityTheory.cdf_nonneg _ _
        have hcdf_le : stdNormalCDF (d2 r v K T (xSeq n) (tSeq n)) ≤ 1 := by
          rw [stdNormalCDF_def]
          exact ProbabilityTheory.cdf_le_one _ _
        have hexp_le : Real.exp (-r * (T - tSeq n)) ≤ Real.exp |r| := by
          rw [Real.exp_le_exp]
          have hτ_le : T - tSeq n ≤ 1 := by
            rw [hτ, div_le_one (pow_pos hn 2)]
            nlinarith
          have hpos_τ : 0 < T - tSeq n := by rw [hτ]; positivity
          have habs : -r * (T - tSeq n) ≤ |-r * (T - tSeq n)| := le_abs_self _
          rw [abs_mul, abs_neg, abs_of_pos hpos_τ] at habs
          nlinarith [abs_nonneg r]
        calc
          K * Real.exp (-r * (T - tSeq n)) * stdNormalCDF (d2 r v K T (xSeq n) (tSeq n))
              ≤ K * Real.exp |r| * 1 := by gcongr
          _ = K * Real.exp |r| := mul_one _
      linarith
    have hc1_ge : cMin * ((n : ℝ) + 1) ^ 2 ≤ basisMode 1 r v K T (xSeq n) (tSeq n) := by
      rw [basisMode_def, hs, hlog, He_one]
      have harg_one : (1 / (v / ((n : ℝ) + 1))) * (v / ((n : ℝ) + 1)) = 1 :=
        one_div_mul_cancel (div_ne_zero hv.ne' hn.ne')
      rw [harg_one, mul_one]
      have hd2_abs : |d2 r v K T (xSeq n) (tSeq n)| ≤ 1 + |β| * v := by
        have hd2_val : d2 r v K T (xSeq n) (tSeq n) = 1 + β * (v / ((n : ℝ) + 1)) := by
          rw [d2_eq, hlog, hsqrt, hτ]
          dsimp [β]
          field_simp [hv.ne', hn.ne']
        rw [hd2_val]
        calc
          |1 + β * (v / ((n : ℝ) + 1))| ≤ |1| + |β * (v / ((n : ℝ) + 1))| := abs_add_le _ _
          _ = 1 + |β| * (v / ((n : ℝ) + 1)) := by
                rw [abs_one, abs_mul, abs_of_pos (div_pos hv hn)]
          _ ≤ 1 + |β| * v := by
                gcongr
                exact div_le_self hv.le (by linarith)
      have hpdf_ge :
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + |β| * v) ^ 2 / 2)) ≤
            stdNormalPDF (d2 r v K T (xSeq n) (tSeq n)) := by
        rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]
        have hsq : d2 r v K T (xSeq n) (tSeq n) ^ 2 ≤ (1 + |β| * v) ^ 2 := by
          rw [← sq_abs (d2 r v K T (xSeq n) (tSeq n))]
          gcongr
        gcongr
      have hexp_ge : Real.exp (-|r|) ≤ Real.exp (-r * (T - tSeq n)) := by
        rw [Real.exp_le_exp]
        have hτ_le : T - tSeq n ≤ 1 := by
          rw [hτ, div_le_one (pow_pos hn 2)]
          nlinarith
        have hpos_τ : 0 < T - tSeq n := by rw [hτ]; positivity
        have habs : -(-r * (T - tSeq n)) ≤ |-r * (T - tSeq n)| := neg_le_abs _
        rw [abs_mul, abs_neg, abs_of_pos hpos_τ] at habs
        nlinarith [abs_nonneg r]
      have hpref :
          1 / (v / ((n : ℝ) + 1)) ^ 2 = (1 / v ^ 2) * ((n : ℝ) + 1) ^ 2 := by
        field_simp [hv.ne', hn.ne']
      rw [hpref]
      calc
        cMin * ((n : ℝ) + 1) ^ 2
            = (1 / v ^ 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (-|r|) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + |β| * v) ^ 2 / 2))) := by
              dsimp [cMin]
              ring
        _ ≤ (1 / v ^ 2) * ((n : ℝ) + 1) ^ 2 * Real.exp (-r * (T - tSeq n)) *
              stdNormalPDF (d2 r v K T (xSeq n) (tSeq n)) := by gcongr
    linarith
  have hdiv_top :
      Tendsto
        (fun n : ℕ ↦
          if tSeq n < T then wBS r v K T (xSeq n) (tSeq n) + basisMode 1 r v K T (xSeq n) (tSeq n)
          else max (xSeq n - K) 0)
        atTop atTop := by
    have hsq_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlower :
        Tendsto (fun n : ℕ ↦ cMin * ((n : ℝ) + 1) ^ 2 - K * Real.exp |r|) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (hsq_top.const_mul_atTop hcMin).atTop_add tendsto_const_nhds
    exact tendsto_atTop_mono hlarge hlower
  exact not_tendsto_atTop_of_tendsto_nhds hval_tendsto hdiv_top

end Papers.arxiv_2609_36447
