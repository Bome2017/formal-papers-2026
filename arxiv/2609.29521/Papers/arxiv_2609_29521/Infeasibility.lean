/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.GammaMoreau
public import Papers.arxiv_2609_29521.Convergence

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Epi-Convergence of Rescaled Moreau Envelopes and Infeasibility Detection

Epi-convergence (sequential `Γ`-convergence) results and infeasibility detection criteria for
*Envelopt: Constrained Convex Composite Optimization* (`arXiv:2609.29521`, §4.2):

* `Papers.arxiv_2609_29521.tendstoGamma_smul_tendsto_zero`: for proper, lower semicontinuous,
  convex `h : E → EReal` and any positive sequence `μ_k → 0`, the rescaled functionals
  `((μ_k : ℝ) : EReal) * h` `Γ`-converge to `TauCeti.erealIndicator (closure {y | h y ≠ ⊤})`.
* `Papers.arxiv_2609_29521.tendstoGamma_infimalConv_half_norm_sq`: `Γ`-convergence is preserved
  under infimal convolution with `‖·‖² / 2` in finite-dimensional inner product spaces.
* `Papers.arxiv_2609_29521.coe_mul_moreauYosida_eq_infimalConv`: scaling identity
  `((μ : ℝ) : EReal) * moreauYosida h μ y = infimalConv (μ * h) (‖·‖² / 2) y` for `0 < μ`.
* `Papers.arxiv_2609_29521.tendstoGamma_smul_moreauYosida` and
  `Papers.arxiv_2609_29521.tendstoGamma_smul_moreauEnvelope`: for proper, lower semicontinuous,
  convex `h` and positive `μ_k → 0`, the rescaled Moreau envelopes `μ_k * h_{μ_k}` `Γ`-converge
  to `(1 / 2) * infDist · (closure {y | h y ≠ ⊤}) ^ 2`.
* `Papers.arxiv_2609_29521.Problem.feasibilityObj`,
  `Papers.arxiv_2609_29521.Problem.proxyFeasibilityObj`,
  `Papers.arxiv_2609_29521.Problem.hasGradientAt_proxyFeasibilityObj`: ideal and smooth proxy
  feasibility objectives and the Fréchet gradient of `μ * h_μ(F(x))`.
* `Papers.arxiv_2609_29521.Problem.IsInfeasibilityProxyKKT`,
  `Papers.arxiv_2609_29521.Problem.IsProxyFeasibilityEpsKKT`,
  `Papers.arxiv_2609_29521.Problem.IsProxyInfeasible`: exact and approximate proxy feasibility
  stationarity and local infeasibility termination criteria (`\eqref{eq:KKT_proxy_feasibility}`,
  `\eqref{eq:proxy-infeasibility-kkt}`).
* `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.proxyFeasibility_residual_bound`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.eventually_isProxyFeasibilityEpsKKT_of_subseq`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.eventually_isProxyInfeasible_of_subseq`:
  rescaled stationarity residual bound (`\eqref{eq:proxy-infeasibility-mu}`) and eventual
  satisfaction of the proxy infeasibility criteria along bounded-gradient vanishing-`μ`
  subsequences.

## Main declarations

* `Papers.arxiv_2609_29521.tendstoGamma_smul_tendsto_zero`: Lemma `lem:epi-muh`.
* `Papers.arxiv_2609_29521.tendstoGamma_infimalConv_half_norm_sq`: Lemma `lem:inf-convolution`.
* `Papers.arxiv_2609_29521.coe_mul_moreauYosida_eq_infimalConv`: Moreau–Yosida scaling identity.
* `Papers.arxiv_2609_29521.tendstoGamma_smul_moreauYosida`,
  `Papers.arxiv_2609_29521.tendstoGamma_smul_moreauEnvelope`: Theorem `thm:elim-moreau-envelope`.
* `Papers.arxiv_2609_29521.Problem.feasibilityObj`,
  `Papers.arxiv_2609_29521.Problem.proxyFeasibilityObj`,
  `Papers.arxiv_2609_29521.Problem.hasGradientAt_proxyFeasibilityObj`.
* `Papers.arxiv_2609_29521.Problem.IsInfeasibilityProxyKKT`,
  `Papers.arxiv_2609_29521.Problem.IsProxyFeasibilityEpsKKT`,
  `Papers.arxiv_2609_29521.Problem.IsProxyInfeasible`.
* `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.proxyFeasibility_residual_bound`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.eventually_isProxyFeasibilityEpsKKT_of_subseq`,
  `Papers.arxiv_2609_29521.Problem.AlgEnvelopt.eventually_isProxyInfeasible_of_subseq`.

## Source correspondence

* `envelopt.tex`: `\eqref{eq:feasibility-problem}`,
  `\eqref{eq:proxy-feasibility-problem}`, Lemma `lem:epi-muh`, Lemma `lem:inf-convolution`,
  Theorem `thm:elim-moreau-envelope`, `\eqref{eq:KKT_proxy_feasibility}`,
  `\eqref{eq:proxy-infeasibility-kkt}`, `\eqref{eq:proxy-infeasibility-mu}`.

## Formalization Notes

None.
-/

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

public section

noncomputable section

namespace Papers.arxiv_2609_29521

section NormedEpiConvergence

variable {E : Type*} [NormedAddCommGroup E]

/-- Helper: given `x ∈ closure {y | h y ≠ ⊤}` and `(μ k : ℝ) → 0`, construct a recovery sequence
`u : ℕ → E` with `u k → x`, `h (u k) ≠ ⊤`, and `(μ k : ℝ) * (h (u k)).toReal → 0`. -/
private lemma exists_seq_tendsto_and_mul_tendsto_zero {h : E → EReal} {x : E}
    (hx_clos : x ∈ closure {y : E | h y ≠ ⊤})
    {μ : ℕ → ℝ≥0} (hμ_lim : Tendsto (fun k ↦ (μ k : ℝ)) atTop (𝓝 0)) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ (∀ k, h (u k) ≠ ⊤) ∧
      Tendsto (fun k ↦ (μ k : ℝ) * (h (u k)).toReal) atTop (𝓝 0) := by
  rw [Metric.mem_closure_iff] at hx_clos
  have hw_ex : ∀ m : ℕ, ∃ y : E, h y ≠ ⊤ ∧ dist x y < 1 / ((m : ℝ) + 1) :=
    fun m ↦ let ⟨y, hy, hd⟩ := hx_clos (1 / ((m : ℝ) + 1)) (by positivity); ⟨y, hy, hd⟩
  choose w hw_top hw_dist using hw_ex
  have hw_lim : Tendsto w atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]
    exact (hw_dist m).le
  have htail_ex : ∀ n a : ℕ, ∃ k > a, ∀ j ≥ k, (μ j : ℝ) * |(h (w (n + 1))).toReal| ≤
      1 / ((n : ℝ) + 2) := fun n a ↦ by
    have hmul : Tendsto (fun j ↦ (μ j : ℝ) * |(h (w (n + 1))).toReal|) atTop (𝓝 0) := by
      simpa only [zero_mul] using hμ_lim.mul_const |(h (w (n + 1))).toReal|
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hmul.eventually (gt_mem_nhds
      (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)))
    exact ⟨max M (a + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_right M (a + 1)),
      fun j hj ↦ (hM j ((le_max_left M (a + 1)).trans hj)).le⟩
  let K : ℕ → ℕ := Nat.rec 0 fun n kn ↦ (htail_ex n kn).choose
  have hK_succ (n : ℕ) : K n < K (n + 1) := (htail_ex n (K n)).choose_spec.1
  have hK_strict : StrictMono K := strictMono_nat_of_lt_succ hK_succ
  have hK_bound (n j : ℕ) (hj : K (n + 1) ≤ j) :
      (μ j : ℝ) * |(h (w (n + 1))).toReal| ≤ 1 / ((n : ℝ) + 2) :=
    (htail_ex n (K n)).choose_spec.2 j hj
  let idx : ℕ → ℕ → ℕ := fun k ↦ Nat.rec 0 fun n prev ↦ if K (n + 1) ≤ k then n + 1 else prev
  have hidx_K (k n : ℕ) (hk : K (n + 1) ≤ k) : idx k (n + 1) = n + 1 := by
    change (if K (n + 1) ≤ k then n + 1 else idx k n) = n + 1
    exact ite_eq_left hk
  have hidx_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) (hk : K a ≤ k) : a ≤ idx k b := by
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.le_zero.1 hab
      exact Nat.zero_le _
    | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_le_of_lt hab (Nat.lt_succ_self _)) with
        hlt | rfl
      · have hle : a ≤ b := Nat.lt_succ_iff.1 hlt
        change a ≤ (if K (b + 1) ≤ k then b + 1 else idx k b)
        split_ifs
        · exact hab
        · exact ih hle
      · rw [hidx_K k b hk]
  let q : ℕ → ℕ := fun k ↦ idx k k
  have hq_ge (n k : ℕ) (hk : K n ≤ k) : n ≤ q k :=
    hidx_mono k ((hK_strict.id_le n).trans hk) hk
  have hq_lim : Tendsto q atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨K N, fun k hk ↦ hq_ge N k hk⟩
  have hq_bound (k : ℕ) (hk : K 1 ≤ k) :
      (μ k : ℝ) * |(h (w (q k))).toReal| ≤ (1 : ℝ) / ((Nat.cast (q k) : ℝ) + 1) := by
    have hq_pos : 0 < q k := hq_ge 1 k hk
    have hidx_pos : ∀ m, idx k m = 0 ∨ K (idx k m) ≤ k := by
      intro m
      induction m with
      | zero => exact .inl rfl
      | succ m ih =>
        by_cases hKm : K (m + 1) ≤ k
        · simp [idx, hKm]
        · simp [idx, hKm, ih]
    have hKqk : K (q k) ≤ k := (hidx_pos k).resolve_left hq_pos.ne'
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
    rw [hm] at hKqk ⊢
    have hb := hK_bound m k hKqk
    simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using hb
  refine ⟨fun k ↦ w (q k), hw_lim.comp hq_lim, fun k ↦ hw_top (q k), ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hinv_lim : Tendsto (fun k ↦ (1 : ℝ) / ((Nat.cast (q k) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hq_lim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv_lim
  filter_upwards [eventually_ge_atTop (K 1)] with k hk
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (μ k).coe_nonneg]
  exact hq_bound k hk

variable [NormedSpace ℝ E]

/-- **Rescaled epi-convergence to the indicator of the closure of the effective domain.**
Let `h : E → EReal` be proper, lower semicontinuous, and convex on a real normed space `E`, and
let `μ : ℕ → ℝ≥0` be positive with `(μ k : ℝ) → 0`. Then `fun k y ↦ ((μ k : ℝ) : EReal) * h y`
`Γ`-converges to `TauCeti.erealIndicator (closure {y | h y ≠ ⊤})`, without requiring `μ` to be
antitone. -/
theorem tendstoGamma_smul_tendsto_zero {h : E → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {μ : ℕ → ℝ≥0} (hμ_pos : ∀ k, 0 < μ k)
    (hμ_lim : Tendsto (fun k ↦ (μ k : ℝ)) atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k y ↦ ((μ k : ℝ) : EReal) * h y)
      (TauCeti.erealIndicator (closure {y | h y ≠ ⊤})) := by
  obtain ⟨y₀, hy₀⟩ := hh_prop.exists_ne_top
  have ht_lt : (((h y₀).toReal - 1 : ℝ) : EReal) < h y₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hy₀ (hh_prop.ne_bot _))
  obtain ⟨ℓ₀, c₀, hℓ₀, -⟩ :=
    TauCeti.exists_affine_le_of_lt hh_conv hh_lsc hh_prop.ne_bot ht_lt
  refine ⟨fun x u hu ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ closure {y | h y ≠ ⊤}
    · rw [TauCeti.erealIndicator_of_mem hx]
      have hℓ_lim : Tendsto (fun k ↦ ((μ k : ℝ) * (ℓ₀ (u k) + c₀) : ℝ)) atTop (𝓝 0) := by
        have huc : Tendsto (fun k ↦ ℓ₀ (u k) + c₀) atTop (𝓝 (ℓ₀ x + c₀)) :=
          (ℓ₀.continuous.tendsto x).comp hu |>.add tendsto_const_nhds
        simpa only [zero_mul] using hμ_lim.mul huc
      have hlow : liminf (fun k ↦ ((μ k : ℝ) * (ℓ₀ (u k) + c₀) : EReal)) atTop = 0 :=
        (EReal.tendsto_coe.2 hℓ_lim).liminf_eq
      rw [← hlow]
      refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
      have hμk : (0 : ℝ) ≤ (μ k : ℝ) := (μ k).coe_nonneg
      rw [← EReal.coe_add, ← EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left (hℓ₀ (u k)) (EReal.coe_nonneg.2 hμk)
    · rw [TauCeti.erealIndicator_of_notMem hx]
      have hopen : IsOpen (closure {y | h y ≠ ⊤})ᶜ := isClosed_closure.isOpen_compl
      have hev_out : ∀ᶠ k in atTop, u k ∉ closure {y | h y ≠ ⊤} :=
        hu.eventually (hopen.mem_nhds hx)
      have hev_top : ∀ᶠ k in atTop, ((μ k : ℝ) : EReal) * h (u k) = ⊤ :=
        hev_out.mono fun k hk ↦ by
          have hnot : h (u k) = ⊤ := by_contra fun hne ↦ hk (subset_closure hne)
          rw [hnot, EReal.coe_mul_top_of_pos (NNReal.coe_pos.2 (hμ_pos k))]
      exact ((Filter.liminf_congr hev_top).trans (liminf_const ⊤)).ge
  · by_cases hx : x ∈ closure {y | h y ≠ ⊤}
    · rw [TauCeti.erealIndicator_of_mem hx]
      obtain ⟨u, hu_lim, hu_top, hu_mul⟩ :=
        exists_seq_tendsto_and_mul_tendsto_zero hx hμ_lim
      refine ⟨u, hu_lim, ?_⟩
      have heq : (fun k ↦ ((μ k : ℝ) : EReal) * h (u k)) =
          fun k ↦ (((μ k : ℝ) * (h (u k)).toReal : ℝ) : EReal) := by
        funext k
        rw [EReal.coe_mul, EReal.coe_toReal (hu_top k) (hh_prop.ne_bot _)]
      rw [heq]
      exact (EReal.tendsto_coe.2 hu_mul).limsup_eq.le
    · rw [TauCeti.erealIndicator_of_notMem hx]
      exact ⟨fun _ ↦ x, tendsto_const_nhds, le_top⟩

end NormedEpiConvergence

section ScalingIdentity

/-- Scaling identity `((μ : ℝ) : EReal) * moreauYosida h μ y = infimalConv (μ * h) (‖·‖² / 2) y`
for `0 < μ`. -/
theorem coe_mul_moreauYosida_eq_infimalConv {E : Type*} [SeminormedAddCommGroup E]
    {h : E → EReal} (hh_bot : ∀ y, h y ≠ ⊥) {μ : ℝ≥0} (hμ : 0 < μ) (y : E) :
    ((μ : ℝ) : EReal) * TauCeti.moreauYosida h μ y =
      TauCeti.infimalConv (fun v ↦ ((μ : ℝ) : EReal) * h v)
        (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) y := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hμinv' : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.2 hμ'
  rw [TauCeti.moreauYosida_eq_infimalConv h hμ y, TauCeti.infimalConv_apply,
    TauCeti.infimalConv_apply]
  have hterm (z : E) :
      ((μ : ℝ) : EReal) * (h z + ((‖y - z‖ ^ 2 / (2 * (μ : ℝ)) : ℝ) : EReal)) =
        ((μ : ℝ) : EReal) * h z + ((‖y - z‖ ^ 2 / 2 : ℝ) : EReal) := by
    rcases eq_or_ne (h z) ⊤ with hz | hz
    · rw [hz, EReal.top_add_coe, EReal.coe_mul_top_of_pos hμ', EReal.top_add_coe]
    · rw [← EReal.coe_toReal hz (hh_bot z), ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      field_simp
  have hinv_cancel (A : EReal) :
      (((μ : ℝ)⁻¹ : ℝ) : EReal) * (((μ : ℝ) : EReal) * A) = A := by
    cases A with
    | bot => rw [EReal.coe_mul_bot_of_pos hμ', EReal.coe_mul_bot_of_pos hμinv']
    | top => rw [EReal.coe_mul_top_of_pos hμ', EReal.coe_mul_top_of_pos hμinv']
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hμ'.ne', one_mul]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun z ↦ ?_
    rw [← hterm z]
    exact mul_le_mul_of_nonneg_left (iInf_le _ z) (EReal.coe_nonneg.2 hμ'.le)
  · rw [← EReal.coe_mul_le_coe_mul_iff hμinv', hinv_cancel]
    refine le_iInf fun z ↦ ?_
    rw [← hinv_cancel (h z + ((‖y - z‖ ^ 2 / (2 * (μ : ℝ)) : ℝ) : EReal)),
      EReal.coe_mul_le_coe_mul_iff hμinv', hterm z]
    exact iInf_le _ z

end ScalingIdentity

section FiniteDimGammaMoreau

/-- Infimal convolution of `TauCeti.erealIndicator s` with `‖·‖² / 2` equals
`(1 / 2) * Metric.infDist · s ^ 2` when `s` is nonempty. -/
private lemma infimalConv_erealIndicator_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs : s.Nonempty) (y : E) :
    TauCeti.infimalConv (TauCeti.erealIndicator s) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((Metric.infDist y s ^ 2 / 2 : ℝ) : EReal) := by
  classical
  rw [TauCeti.infimalConv_apply]
  have hid (z : E) :
      TauCeti.erealIndicator s z + ((‖y - z‖ ^ 2 / 2 : ℝ) : EReal) =
        if z ∈ s then ((‖y - z‖ ^ 2 / 2 : ℝ) : EReal) else ⊤ := by
    by_cases hz : z ∈ s
    · simp [hz]
    · simp [hz]
  simp_rw [hid]
  refine le_antisymm ?_ ?_
  · rw [← EReal.le_of_forall_lt_iff_le]
    intro r hr
    rw [EReal.coe_lt_coe_iff] at hr
    have hr_pos : 0 ≤ Metric.infDist y s := Metric.infDist_nonneg
    have hsqrt : Metric.infDist y s < Real.sqrt (2 * r) := by
      have hsq : Metric.infDist y s ^ 2 < 2 * r := by linarith
      exact Real.lt_sqrt_of_sq_lt hsq
    obtain ⟨z, hzs, hdz⟩ := (Metric.infDist_lt_iff hs).1 hsqrt
    have hsq_z : ‖y - z‖ ^ 2 / 2 < r := by
      have hn : ‖y - z‖ < Real.sqrt (2 * r) := by simpa [dist_eq_norm] using hdz
      have hr2 : 0 ≤ 2 * r := by nlinarith [sq_nonneg (Metric.infDist y s)]
      have hsq' : ‖y - z‖ ^ 2 < (Real.sqrt (2 * r)) ^ 2 :=
        pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
      rw [Real.sq_sqrt hr2] at hsq'
      linarith
    have hle := iInf_le (fun z ↦ if z ∈ s then ((‖y - z‖ ^ 2 / 2 : ℝ) : EReal) else ⊤) z
    rw [ite_eq_left hzs] at hle
    exact hle.trans (EReal.coe_le_coe_iff.2 hsq_z.le)
  · refine le_iInf fun z ↦ ?_
    split_ifs with hz
    · rw [EReal.coe_le_coe_iff]
      have hdist : Metric.infDist y s ≤ ‖y - z‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hz
      have hsq : Metric.infDist y s ^ 2 ≤ ‖y - z‖ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
      linarith
    · exact le_top

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Epigraphical preservation under infimal convolution with `‖·‖² / 2`.**
If `F n` and `f` are proper, lower semicontinuous, and have convex real epigraphs on a
finite-dimensional real inner product space `H`, and `F n →^Γ f`, then
`F n □ (‖·‖² / 2) →^Γ f □ (‖·‖² / 2)`. -/
theorem tendstoGamma_infimalConv_half_norm_sq
    {F : ℕ → H → EReal} {f : H → EReal} (hG : TauCeti.TendstoGamma F f)
    (hF_prop : ∀ n, TauCeti.IsProper (F n)) (hf_prop : TauCeti.IsProper f)
    (hF_conv : ∀ n, Convex ℝ {p : H × ℝ | F n p.1 ≤ p.2})
    (hF_lsc : ∀ n, LowerSemicontinuous (F n)) :
    TauCeti.TendstoGamma (fun n ↦ TauCeti.infimalConv (F n) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)))
      (TauCeti.infimalConv f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) :=
  hG.infimalConv_half_norm_sq_of_finiteDimensional hF_prop hf_prop hF_conv hF_lsc

/-- **Epi-convergence of rescaled Moreau–Yosida approximations.**
For proper, lower semicontinuous `h : H → EReal` with convex real epigraph and any positive
sequence `μ_k → 0`, `fun k y ↦ ((μ k : ℝ) : EReal) * TauCeti.moreauYosida h (μ k) y` `Γ`-converges
to `fun y ↦ ((Metric.infDist y (closure {v | h v ≠ ⊤}) ^ 2 / 2 : ℝ) : EReal)`, without requiring
`μ` to be antitone. -/
theorem tendstoGamma_smul_moreauYosida {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {μ : ℕ → ℝ≥0} (hμ_pos : ∀ k, 0 < μ k)
    (hμ_lim : Tendsto (fun k ↦ (μ k : ℝ)) atTop (𝓝 0)) :
    TauCeti.TendstoGamma (fun k y ↦ ((μ k : ℝ) : EReal) * TauCeti.moreauYosida h (μ k) y)
      (fun y ↦ ((Metric.infDist y (closure {v | h v ≠ ⊤}) ^ 2 / 2 : ℝ) : EReal)) := by
  let F : ℕ → H → EReal := fun k y ↦ ((μ k : ℝ) : EReal) * h y
  let f : H → EReal := TauCeti.erealIndicator (closure {v | h v ≠ ⊤})
  have hG : TauCeti.TendstoGamma F f :=
    tendstoGamma_smul_tendsto_zero hh_prop hh_conv hh_lsc hμ_pos hμ_lim
  have hF_prop (k : ℕ) : TauCeti.IsProper (F k) := by
    refine TauCeti.isProper_iff.2 ⟨fun y ↦ ?_, ?_⟩
    · cases hy : h y with
      | bot => exact (hh_prop.ne_bot y hy).elim
      | top =>
        dsimp only [F]
        rw [hy, EReal.coe_mul_top_of_pos (NNReal.coe_pos.2 (hμ_pos k))]
        simp
      | coe r =>
        dsimp only [F]
        rw [hy, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
    · obtain ⟨y₀, hy₀⟩ := hh_prop.exists_ne_top
      refine ⟨y₀, ?_⟩
      dsimp only [F]
      rw [← EReal.coe_toReal hy₀ (hh_prop.ne_bot y₀), ← EReal.coe_mul]
      exact EReal.coe_ne_top _
  have hs_ne : (closure {v : H | h v ≠ ⊤}).Nonempty :=
    hh_prop.exists_ne_top.imp fun y₀ hy₀ ↦ subset_closure hy₀
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_erealIndicator_iff.2 hs_ne
  have hF_conv (k : ℕ) : Convex ℝ {p : H × ℝ | F k p.1 ≤ p.2} :=
    (TauCeti.convex_epigraph_coe_mul_iff (NNReal.coe_pos.2 (hμ_pos k)) h).2 hh_conv
  have hF_lsc (k : ℕ) : LowerSemicontinuous (F k) := by
    have hμk : (0 : ℝ) < μ k := NNReal.coe_pos.2 (hμ_pos k)
    have hμkinv : (0 : ℝ) < (μ k : ℝ)⁻¹ := inv_pos.2 hμk
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    cases a with
    | top => simp [isClosed_univ]
    | bot =>
      have hemp : F k ⁻¹' Iic ⊥ = ∅ := by
        ext y
        simp only [F, mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        cases hy : h y with
        | bot => exact (hh_prop.ne_bot y hy).elim
        | top =>
          rw [EReal.coe_mul_top_of_pos hμk]
          simp
        | coe r =>
          rw [← EReal.coe_mul]
          exact EReal.coe_ne_bot _
      rw [hemp]
      exact isClosed_empty
    | coe r =>
      have heq : F k ⁻¹' Iic (r : EReal) = h ⁻¹' Iic (((μ k : ℝ)⁻¹ * r : ℝ) : EReal) := by
        ext y
        simp only [F, mem_preimage, mem_Iic]
        rw [← EReal.coe_mul_le_coe_mul_iff hμkinv, EReal.coe_mul, ← mul_assoc, ← EReal.coe_mul,
          inv_mul_cancel₀ hμk.ne']
        norm_num
      rw [heq]
      exact hh_lsc.isClosed_preimage _
  have hconv_G := tendstoGamma_infimalConv_half_norm_sq hG hF_prop hf_prop hF_conv hF_lsc
  have hseq_eq :
      (fun k ↦ TauCeti.infimalConv (F k) (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal))) =
        fun k y ↦ ((μ k : ℝ) : EReal) * TauCeti.moreauYosida h (μ k) y := by
    funext k y
    exact (coe_mul_moreauYosida_eq_infimalConv hh_prop.ne_bot (hμ_pos k) y).symm
  have hlim_eq :
      TauCeti.infimalConv f (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) =
        fun y ↦ ((Metric.infDist y (closure {v | h v ≠ ⊤}) ^ 2 / 2 : ℝ) : EReal) := by
    funext y
    exact infimalConv_erealIndicator_half_norm_sq hs_ne y
  rwa [hseq_eq, hlim_eq] at hconv_G

/-- **Epi-convergence of real-valued rescaled Moreau envelopes.**
Under the hypotheses of `tendstoGamma_smul_moreauYosida`, the real-valued rescaled Moreau
envelopes `fun k y ↦ (((μ k : ℝ) * TauCeti.moreauEnvelope h (μ k) y : ℝ) : EReal)` `Γ`-converge
to `fun y ↦ ((Metric.infDist y (closure {v | h v ≠ ⊤}) ^ 2 / 2 : ℝ) : EReal)`, without requiring
`μ` to be antitone. -/
theorem tendstoGamma_smul_moreauEnvelope {h : H → EReal}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) {μ : ℕ → ℝ≥0} (hμ_pos : ∀ k, 0 < μ k)
    (hμ_lim : Tendsto (fun k ↦ (μ k : ℝ)) atTop (𝓝 0)) :
    TauCeti.TendstoGamma
      (fun k y ↦ (((μ k : ℝ) * TauCeti.moreauEnvelope h (μ k) y : ℝ) : EReal))
      (fun y ↦ ((Metric.infDist y (closure {v | h v ≠ ⊤}) ^ 2 / 2 : ℝ) : EReal)) := by
  have heq : (fun k y ↦ (((μ k : ℝ) * TauCeti.moreauEnvelope h (μ k) y : ℝ) : EReal)) =
      fun k y ↦ ((μ k : ℝ) : EReal) * TauCeti.moreauYosida h (μ k) y := by
    funext k y
    rw [EReal.coe_mul,
      TauCeti.coe_moreauEnvelope_eq_moreauYosida hh_prop hh_conv hh_lsc (hμ_pos k) y]
  rw [heq]
  exact tendstoGamma_smul_moreauYosida hh_prop hh_conv hh_lsc hμ_pos hμ_lim

end FiniteDimGammaMoreau

section InfeasibilityCriteria

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Ideal feasibility objective `(1 / 2) * dist(F(x) | closure(dom h))²`. -/
def Problem.feasibilityObj (P : Problem X Y Z) (x : X) : ℝ :=
  (1 / 2 : ℝ) * Metric.infDist (P.F x) (closure {y | P.h y ≠ ⊤}) ^ 2

/-- Definitional formula for `Problem.feasibilityObj`. -/
theorem Problem.feasibilityObj_def (P : Problem X Y Z) (x : X) :
    P.feasibilityObj x =
      (1 / 2 : ℝ) * Metric.infDist (P.F x) (closure {y | P.h y ≠ ⊤}) ^ 2 := (rfl)

/-- Smooth proxy feasibility objective `μ * h_μ(F(x))`. -/
def Problem.proxyFeasibilityObj (P : Problem X Y Z) (μ : ℝ≥0) (x : X) : ℝ :=
  (μ : ℝ) * TauCeti.moreauEnvelope P.h μ (P.F x)

/-- Definitional formula for `Problem.proxyFeasibilityObj`. -/
theorem Problem.proxyFeasibilityObj_def (P : Problem X Y Z) (μ : ℝ≥0) (x : X) :
    P.proxyFeasibilityObj μ x = (μ : ℝ) * TauCeti.moreauEnvelope P.h μ (P.F x) := (rfl)

/-- Fréchet gradient formula for the smooth proxy feasibility objective: for `0 < μ`,
`∇ (proxyFeasibilityObj μ) x = ∇F(x) (F(x) - prox_{μ h}(F(x)))`. -/
theorem Problem.hasGradientAt_proxyFeasibilityObj (P : Problem X Y Z) {μ : ℝ≥0} (hμ : 0 < μ)
    (x : X) :
    HasGradientAt (P.proxyFeasibilityObj μ)
      (P.adjF x (P.F x - TauCeti.proximalMap P.h μ (P.F x))) x := by
  have hμ' : (0 : ℝ) < μ := NNReal.coe_pos.2 hμ
  have hm := TauCeti.hasGradientAt_moreauEnvelope P.isProper_h P.convex_h P.lsc_h hμ (P.F x)
  have hmul : HasGradientAt (fun y : Y ↦ (μ : ℝ) * TauCeti.moreauEnvelope P.h μ y)
      (P.F x - TauCeti.proximalMap P.h μ (P.F x)) (P.F x) := by
    rw [hasGradientAt_iff_hasFDerivAt] at hm ⊢
    have heq : (μ : ℝ) • InnerProductSpace.toDual ℝ Y
          ((μ : ℝ)⁻¹ • (P.F x - TauCeti.proximalMap P.h μ (P.F x))) =
        InnerProductSpace.toDual ℝ Y (P.F x - TauCeti.proximalMap P.h μ (P.F x)) := by
      ext v
      simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_left]
      rw [← mul_assoc, mul_inv_cancel₀ hμ'.ne', one_mul]
    exact heq ▸ hm.const_mul (μ : ℝ)
  have hcomp := P.hasGradientAt_comp_F hmul
  have hfun : P.proxyFeasibilityObj μ =
      fun z ↦ (μ : ℝ) * TauCeti.moreauEnvelope P.h μ (P.F z) :=
    funext (P.proxyFeasibilityObj_def μ)
  rwa [hfun]

/-- Exact first-order optimality (KKT) condition for the smooth proxy feasibility problem. -/
def Problem.IsInfeasibilityProxyKKT (P : Problem X Y Z) (μ : ℝ≥0) (x : X) : Prop :=
  ∃ (w z : Z),
    w ∈ P.C ∧
    z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
    P.adjF x (P.F x - TauCeti.proximalMap P.h μ (P.F x)) + P.adjC x z = 0 ∧
    P.c x - w = 0

/-- Definitional characterization of `Problem.IsInfeasibilityProxyKKT`. -/
theorem Problem.isInfeasibilityProxyKKT_def (P : Problem X Y Z) (μ : ℝ≥0) (x : X) :
    P.IsInfeasibilityProxyKKT μ x ↔
      ∃ (w z : Z),
        w ∈ P.C ∧
        z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        P.adjF x (P.F x - TauCeti.proximalMap P.h μ (P.F x)) + P.adjC x z = 0 ∧
        P.c x - w = 0 := (Iff.rfl)

/-- Simp characterization of `Problem.IsInfeasibilityProxyKKT`. -/
@[simp, grind =]
theorem Problem.isInfeasibilityProxyKKT_iff (P : Problem X Y Z) {μ : ℝ≥0} {x : X} :
    P.IsInfeasibilityProxyKKT μ x ↔
      ∃ (w z : Z),
        w ∈ P.C ∧
        z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        P.adjF x (P.F x - TauCeti.proximalMap P.h μ (P.F x)) + P.adjC x z = 0 ∧
        P.c x - w = 0 := (Iff.rfl)

/-- Approximate `ε^inf`-stationarity of `(x, u)` for the proxy feasibility problem. -/
def Problem.IsProxyFeasibilityEpsKKT (P : Problem X Y Z) (εinf : ℝ) (u : Y) (x : X) : Prop :=
  ∃ (w z : Z),
    w ∈ P.C ∧
    z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
    ‖P.adjF x (P.F x - u) + P.adjC x z‖ ≤ εinf ∧
    ‖P.c x - w‖ ≤ εinf

/-- Definitional characterization of `Problem.IsProxyFeasibilityEpsKKT`. -/
theorem Problem.isProxyFeasibilityEpsKKT_def (P : Problem X Y Z) (εinf : ℝ) (u : Y) (x : X) :
    P.IsProxyFeasibilityEpsKKT εinf u x ↔
      ∃ (w z : Z),
        w ∈ P.C ∧
        z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        ‖P.adjF x (P.F x - u) + P.adjC x z‖ ≤ εinf ∧
        ‖P.c x - w‖ ≤ εinf := (Iff.rfl)

/-- Simp characterization of `Problem.IsProxyFeasibilityEpsKKT`. -/
@[simp, grind =]
theorem Problem.isProxyFeasibilityEpsKKT_iff (P : Problem X Y Z) {εinf : ℝ} {u : Y} {x : X} :
    P.IsProxyFeasibilityEpsKKT εinf u x ↔
      ∃ (w z : Z),
        w ∈ P.C ∧
        z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
        ‖P.adjF x (P.F x - u) + P.adjC x z‖ ≤ εinf ∧
        ‖P.c x - w‖ ≤ εinf := (Iff.rfl)

/-- Local infeasibility termination criterion: `(x, u)` is `ε^inf`-stationary for the proxy
feasibility problem and `ε < ‖F(x) - u‖`. -/
def Problem.IsProxyInfeasible (P : Problem X Y Z) (ε εinf : ℝ) (u : Y) (x : X) : Prop :=
  P.IsProxyFeasibilityEpsKKT εinf u x ∧ ε < ‖P.F x - u‖

/-- Definitional characterization of `Problem.IsProxyInfeasible`. -/
theorem Problem.isProxyInfeasible_def (P : Problem X Y Z) (ε εinf : ℝ) (u : Y) (x : X) :
    P.IsProxyInfeasible ε εinf u x ↔
      P.IsProxyFeasibilityEpsKKT εinf u x ∧ ε < ‖P.F x - u‖ := (Iff.rfl)

/-- Simp characterization of `Problem.IsProxyInfeasible`. -/
@[simp, grind =]
theorem Problem.isProxyInfeasible_iff (P : Problem X Y Z) {ε εinf : ℝ} {u : Y} {x : X} :
    P.IsProxyInfeasible ε εinf u x ↔
      P.IsProxyFeasibilityEpsKKT εinf u x ∧ ε < ‖P.F x - u‖ := (Iff.rfl)

/-- Rescaled subproblem stationarity residual bound:
at iteration `k` of `A : P.AlgEnvelopt`, there exist `w ∈ P.C` and `z ∈ N_C(w)` such that
`‖μ_k • ∇f(x_k) + ∇F(x_k)(μ_k • ŷ_k + F(x_k) - u_k) + ∇c(x_k) z‖ ≤ μ_k * ε_k` and
`‖c(x_k) - w‖ ≤ ε_k`. -/
theorem Problem.AlgEnvelopt.proxyFeasibility_residual_bound {P : Problem X Y Z}
    (A : P.AlgEnvelopt) (k : ℕ) :
    ∃ (w z : Z),
      w ∈ P.C ∧
      z ∈ VariationalAnalysis.convexNormalCone P.C w ∧
      ‖(A.μ k : ℝ) • P.gradF (A.x k) +
          P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) +
          P.adjC (A.x k) z‖ ≤
        (A.μ k : ℝ) * A.eps k ∧
      ‖P.c (A.x k) - w‖ ≤ A.eps k := by
  obtain ⟨w, z₀, hw, hz₀, hgrad, hc⟩ := P.isSubproblemEpsKKT_iff.1 (A.subproblem_epsKKT k)
  rw [← A.y_def k] at hgrad
  have hμ_pos : (0 : ℝ) < A.μ k := NNReal.coe_pos.2 (A.μ_pos k)
  have hμ_nn : (0 : ℝ) ≤ A.μ k := (A.μ k).coe_nonneg
  have hμy : (A.μ k : ℝ) • A.y k = (A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k) := by
    rw [A.y_def k, P.dualUpdate_def, A.u_def k, smul_add, smul_inv_smul₀ hμ_pos.ne']
  have hvec :
      (A.μ k : ℝ) • P.gradF (A.x k) +
          P.adjF (A.x k) ((A.μ k : ℝ) • A.yhat k + (P.F (A.x k) - A.u k)) +
          P.adjC (A.x k) ((A.μ k : ℝ) • z₀) =
        (A.μ k : ℝ) • (P.gradF (A.x k) + P.adjF (A.x k) (A.y k) + P.adjC (A.x k) z₀) := by
    rw [← hμy, map_smul, map_smul, smul_add, smul_add]
  refine ⟨w, (A.μ k : ℝ) • z₀, hw, VariationalAnalysis.smul_mem_convexNormalCone hμ_nn hz₀, ?_, hc⟩
  rw [hvec, norm_smul, Real.norm_of_nonneg hμ_nn]
  exact mul_le_mul_of_nonneg_left hgrad hμ_nn

/-- Along any subsequence `φ` with `μ (φ j) → 0`, `μ (φ j) • ŷ (φ j) → 0`, `eps (φ j) → 0`,
and bounded `‖P.gradF (A.x (φ j))‖ ≤ Cf` and `‖P.adjF (A.x (φ j))‖ ≤ CF`, `(A.x (φ j), A.u (φ j))`
eventually satisfies the `ε^inf`-proxy feasibility KKT criterion for every `0 < εinf`. -/
theorem Problem.AlgEnvelopt.eventually_isProxyFeasibilityEpsKKT_of_subseq {P : Problem X Y Z}
    (A : P.AlgEnvelopt) {εinf : ℝ} (hεinf : 0 < εinf) {φ : ℕ → ℕ}
    (hμ_lim : Tendsto (fun j ↦ (A.μ (φ j) : ℝ)) atTop (𝓝 0))
    (hμyhat_lim : Tendsto (fun j ↦ (A.μ (φ j) : ℝ) • A.yhat (φ j)) atTop (𝓝 0))
    (heps : Tendsto (fun j ↦ A.eps (φ j)) atTop (𝓝 0))
    {Cf CF : ℝ} (hCf : ∀ j, ‖P.gradF (A.x (φ j))‖ ≤ Cf)
    (hCF : ∀ j, ‖P.adjF (A.x (φ j))‖ ≤ CF) :
    ∀ᶠ j in atTop, P.IsProxyFeasibilityEpsKKT εinf (A.u (φ j)) (A.x (φ j)) := by
  have hbound_lim :
      Tendsto (fun j ↦ (A.μ (φ j) : ℝ) * A.eps (φ j) + (A.μ (φ j) : ℝ) * Cf +
        CF * ‖(A.μ (φ j) : ℝ) • A.yhat (φ j)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j ↦ (A.μ (φ j) : ℝ) * A.eps (φ j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hμ_lim.mul heps
    have h2 : Tendsto (fun j ↦ (A.μ (φ j) : ℝ) * Cf) atTop (𝓝 0) := by
      simpa only [zero_mul] using hμ_lim.mul_const Cf
    have h3 : Tendsto (fun j ↦ CF * ‖(A.μ (φ j) : ℝ) • A.yhat (φ j)‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hμyhat_lim.norm.const_mul CF
    simpa only [add_zero] using (h1.add h2).add h3
  filter_upwards [hbound_lim.eventually (gt_mem_nhds hεinf),
    heps.eventually (gt_mem_nhds hεinf)] with j hj_bd hj_eps
  obtain ⟨w, z, hw, hz, hres, hc⟩ := A.proxyFeasibility_residual_bound (φ j)
  have hsplit :
      P.adjF (A.x (φ j)) (P.F (A.x (φ j)) - A.u (φ j)) + P.adjC (A.x (φ j)) z =
        ((A.μ (φ j) : ℝ) • P.gradF (A.x (φ j)) +
          P.adjF (A.x (φ j)) ((A.μ (φ j) : ℝ) • A.yhat (φ j) + (P.F (A.x (φ j)) - A.u (φ j))) +
          P.adjC (A.x (φ j)) z) -
        (A.μ (φ j) : ℝ) • P.gradF (A.x (φ j)) -
        P.adjF (A.x (φ j)) ((A.μ (φ j) : ℝ) • A.yhat (φ j)) := by
    rw [map_add (P.adjF (A.x (φ j)))]
    abel
  have hnorm_le :
      ‖P.adjF (A.x (φ j)) (P.F (A.x (φ j)) - A.u (φ j)) + P.adjC (A.x (φ j)) z‖ ≤ εinf := by
    have h1 :
        ‖P.adjF (A.x (φ j)) (P.F (A.x (φ j)) - A.u (φ j)) + P.adjC (A.x (φ j)) z‖ ≤
          ‖(A.μ (φ j) : ℝ) • P.gradF (A.x (φ j)) +
            P.adjF (A.x (φ j)) ((A.μ (φ j) : ℝ) • A.yhat (φ j) + (P.F (A.x (φ j)) - A.u (φ j))) +
            P.adjC (A.x (φ j)) z‖ +
          ‖(A.μ (φ j) : ℝ) • P.gradF (A.x (φ j))‖ +
          ‖P.adjF (A.x (φ j)) ((A.μ (φ j) : ℝ) • A.yhat (φ j))‖ := by
      rw [hsplit]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    have h2 : ‖(A.μ (φ j) : ℝ) • P.gradF (A.x (φ j))‖ ≤ (A.μ (φ j) : ℝ) * Cf := by
      rw [norm_smul, Real.norm_of_nonneg (A.μ (φ j)).coe_nonneg]
      exact mul_le_mul_of_nonneg_left (hCf j) (A.μ (φ j)).coe_nonneg
    have h3 :
        ‖P.adjF (A.x (φ j)) ((A.μ (φ j) : ℝ) • A.yhat (φ j))‖ ≤
          CF * ‖(A.μ (φ j) : ℝ) • A.yhat (φ j)‖ :=
      ((P.adjF (A.x (φ j))).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hCF j) (norm_nonneg _))
    linarith [hj_bd]
  exact P.isProxyFeasibilityEpsKKT_iff.2 ⟨w, z, hw, hz, hnorm_le, hc.trans hj_eps.le⟩

/-- Along any subsequence `φ` satisfying the hypotheses of
`eventually_isProxyFeasibilityEpsKKT_of_subseq` together with `ε < ‖F(x_{φ j}) - u_{φ j}‖`,
`(A.x (φ j), A.u (φ j))` eventually satisfies the local infeasibility termination criterion
`P.IsProxyInfeasible ε εinf (A.u (φ j)) (A.x (φ j))`. -/
theorem Problem.AlgEnvelopt.eventually_isProxyInfeasible_of_subseq {P : Problem X Y Z}
    (A : P.AlgEnvelopt) {ε εinf : ℝ} (hεinf : 0 < εinf) {φ : ℕ → ℕ}
    (hμ_lim : Tendsto (fun j ↦ (A.μ (φ j) : ℝ)) atTop (𝓝 0))
    (hμyhat_lim : Tendsto (fun j ↦ (A.μ (φ j) : ℝ) • A.yhat (φ j)) atTop (𝓝 0))
    (heps : Tendsto (fun j ↦ A.eps (φ j)) atTop (𝓝 0))
    {Cf CF : ℝ} (hCf : ∀ j, ‖P.gradF (A.x (φ j))‖ ≤ Cf)
    (hCF : ∀ j, ‖P.adjF (A.x (φ j))‖ ≤ CF)
    (hF_inf : ∀ᶠ j in atTop, ε < ‖P.F (A.x (φ j)) - A.u (φ j)‖) :
    ∀ᶠ j in atTop, P.IsProxyInfeasible ε εinf (A.u (φ j)) (A.x (φ j)) :=
  ((A.eventually_isProxyFeasibilityEpsKKT_of_subseq hεinf hμ_lim hμyhat_lim heps hCf hCF).and
    hF_inf).mono fun _ ⟨hkkt, hdist⟩ ↦ P.isProxyInfeasible_iff.2 ⟨hkkt, hdist⟩

end InfeasibilityCriteria

end Papers.arxiv_2609_29521

end

end
