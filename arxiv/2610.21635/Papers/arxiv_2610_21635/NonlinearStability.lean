module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prashant M. Gade and Sachin Bhalekar, "Pantograph Difference Equations: Stability, Multistability,
and Chaos", arXiv:2610.21635, https://arxiv.org/abs/2610.21635. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Papers.arxiv_2610_21635.Defs

/-!
# Nonlinear Local Asymptotic Stability and the Delayed Logistic Map

Linearization and local asymptotic stability for the coupled nonlinear delayed map
$x_{n+1} = (1 - \varepsilon) f(x_n) + \varepsilon f(x_{h(n)})$, together with fixed-point,
derivative, and delay-independent asymptotic stability results for the delayed logistic map
$f(x) = \mu x (1 - x)$ and concrete proportional and sublinear delay witnesses.

## Main declarations

- **Linearization and local asymptotic stability for coupled nonlinear delayed maps**:
  - `Dynamics.Pantograph.abs_one_sub_mul_add_abs_mul_eq` and
    `Dynamics.Pantograph.abs_one_sub_mul_add_abs_mul_lt_one_iff`: coefficient simplification
    $|(1 - \varepsilon) d| + |\varepsilon d| = |d|$ for $0 \le \varepsilon \le 1$.
  - `Dynamics.Pantograph.coupledDelaySeq_sub_isFixedPt_linearPart` and
    `Dynamics.Pantograph.coupledDelaySeq_affine_sub_eq_linearDelaySeq`: linearization around a
    fixed point $x^* = f(x^*)$ separating the linear delay recurrence
    `linearDelaySeq ((1 - ε) * d) (ε * d) h` from the first-order remainder.
  - `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_of_linearized_cond`: local
    asymptotic stability under $h(n) \to \infty$ and $|(1 - \varepsilon) f'(x^*)| +
    |\varepsilon f'(x^*)| < 1$.
  - `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_of_hasDerivAt`: delay- and
    coupling-independent local asymptotic stability under $0 \le \varepsilon \le 1$,
    $h(n) \to \infty$, and $|f'(x^*)| < 1$.
- **Delayed logistic map**:
  - `Dynamics.Pantograph.hasDerivAt_logisticMap`,
    `Dynamics.Pantograph.hasDerivAt_logisticMap_zero`,
    `Dynamics.Pantograph.hasDerivAt_logisticMap_div`: derivative formulas for
    `Dynamics.logisticMap` and its values at $0$ and $(\mu - 1) / \mu$.
  - `Dynamics.Pantograph.isFixedPt_logisticMap_zero`,
    `Dynamics.Pantograph.isFixedPt_logisticMap_div`,
    `Dynamics.Pantograph.isFixedPt_logisticMap_iff`: equilibrium classification for
    `Dynamics.logisticMap`.
  - `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero` and
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero`: local
    asymptotic stability of $0$ for $-1 < \mu < 1$ and of $(\mu - 1) / \mu$ for $1 < \mu < 3$.
  - `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero_propDelay`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero_sublinear`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero_propDelay`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero_sublinear`:
    concrete non-vacuity witnesses for `propDelay (1 / 4)` and `sublinearPropDelay (1 / 2) (1 / 2)`.

## Source correspondence

- `NewPantographRevised2.tex` (`arXiv:2610.21635`):
  - Section 2.3 (`\label{nleq}`–`\label{sstc}`, lines 483–504):
    `Dynamics.Pantograph.abs_one_sub_mul_add_abs_mul_eq`,
    `Dynamics.Pantograph.abs_one_sub_mul_add_abs_mul_lt_one_iff`,
    `Dynamics.Pantograph.coupledDelaySeq_sub_isFixedPt_linearPart`,
    `Dynamics.Pantograph.coupledDelaySeq_affine_sub_eq_linearDelaySeq`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_of_linearized_cond`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_of_hasDerivAt`.
  - Section 2.4 (lines 505–522):
    `Dynamics.Pantograph.hasDerivAt_logisticMap`,
    `Dynamics.Pantograph.isFixedPt_logisticMap_zero`,
    `Dynamics.Pantograph.isFixedPt_logisticMap_div`,
    `Dynamics.Pantograph.isFixedPt_logisticMap_iff`,
    `Dynamics.Pantograph.hasDerivAt_logisticMap_zero`,
    `Dynamics.Pantograph.hasDerivAt_logisticMap_div`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero_propDelay`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero_sublinear`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero_propDelay`,
    `Dynamics.Pantograph.isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero_sublinear`.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Dynamics.Pantograph

/-! ### 1. Nonlinear Delayed Maps and Linearization Stability -/

section NonlinearDelayedMaps

/-- For `0 ≤ ε ≤ 1`, the convex-combination absolute-value sum `|(1 - ε) * d| + |ε * d|` equals
`|d|`. -/
theorem abs_one_sub_mul_add_abs_mul_eq {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (d : ℝ) :
    |(1 - ε) * d| + |ε * d| = |d| := by
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1), abs_of_nonneg hε0]
  ring

/-- For `0 ≤ ε ≤ 1`, the linearized stability condition `|(1 - ε) * d| + |ε * d| < 1` is
equivalent to `|d| < 1`. -/
theorem abs_one_sub_mul_add_abs_mul_lt_one_iff {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (d : ℝ) :
    |(1 - ε) * d| + |ε * d| < 1 ↔ |d| < 1 := by
  rw [abs_one_sub_mul_add_abs_mul_eq hε0 hε1 d]

/-- Decomposition of one update of `coupledDelaySeq f ε h` centered at a fixed point `xstar` into
the linearized recurrence step with slope `d` and the first-order Taylor remainder. -/
theorem coupledDelaySeq_sub_isFixedPt_linearPart {f : ℝ → ℝ} {ε : ℝ} (d : ℝ) {xstar : ℝ}
    {h : ℕ → ℕ} (hh : IsCausalDelay h) (hfix : Function.IsFixedPt f xstar)
    (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq f ε h x0 (n + 1) - xstar =
      ((1 - ε) * d) * (coupledDelaySeq f ε h x0 n - xstar) +
        (ε * d) * (coupledDelaySeq f ε h x0 (h n) - xstar) +
        ((1 - ε) * (f (coupledDelaySeq f ε h x0 n) - f xstar -
          d * (coupledDelaySeq f ε h x0 n - xstar)) +
        ε * (f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
          d * (coupledDelaySeq f ε h x0 (h n) - xstar))) := by
  rw [coupledDelaySeq_succ hh]
  have hfx : f xstar = xstar := hfix.eq
  linarith

/-- For the affine tangent map `x ↦ xstar + d * (x - xstar)`, the shifted orbit
`coupledDelaySeq _ ε h x0 n - xstar` equals `linearDelaySeq ((1 - ε) * d) (ε * d) h (x0 - xstar) n`.
-/
theorem coupledDelaySeq_affine_sub_eq_linearDelaySeq (d ε xstar : ℝ)
    (h : ℕ → ℕ) (x0 : ℝ) (n : ℕ) :
    coupledDelaySeq (fun x ↦ xstar + d * (x - xstar)) ε h x0 n - xstar =
      linearDelaySeq ((1 - ε) * d) (ε * d) h (x0 - xstar) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [coupledDelaySeq_zero, linearDelaySeq_zero]
    | succ k =>
      rw [coupledDelaySeq_succ_raw, linearDelaySeq_succ_raw,
        ← ih k (Nat.lt_succ_self k), ← ih (min (h k) k) (Nat.lt_succ_of_le (min_le_right _ _))]
      ring

private lemma tendsto_zero_of_delay_contraction {u : ℕ → ℝ} {h : ℕ → ℕ}
    {a₁ a₂ M : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hq : a₁ + a₂ < 1)
    (hu0 : ∀ n : ℕ, 0 ≤ u n) (huM : ∀ n : ℕ, u n ≤ M)
    (hrec : ∀ n : ℕ, u (n + 1) ≤ a₁ * u n + a₂ * u (h n))
    (hlim : Tendsto h atTop atTop) :
    Tendsto u atTop (𝓝 0) := by
  let q : ℝ := a₁ + a₂
  have hq0 : 0 ≤ q := add_nonneg ha₁ ha₂
  have hpow : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n ≤ q ^ k * M := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, fun n _ ↦ ?_⟩
      simpa using huM n
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hlim N
      refine ⟨max N N₁ + 1, fun n hn ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hmN : N ≤ m := (le_max_left N N₁).trans (Nat.succ_le_succ_iff.mp hn)
      have hmN₁ : N₁ ≤ m := (le_max_right N N₁).trans (Nat.succ_le_succ_iff.mp hn)
      have hhmN : N ≤ h m := hN₁ m hmN₁
      calc
        u (m + 1) ≤ a₁ * u m + a₂ * u (h m) := hrec m
        _ ≤ a₁ * (q ^ k * M) + a₂ * (q ^ k * M) :=
          add_le_add (mul_le_mul_of_nonneg_left (hN m hmN) ha₁)
            (mul_le_mul_of_nonneg_left (hN (h m) hhmN) ha₂)
        _ = q * (q ^ k * M) := by dsimp [q]; ring
        _ = q ^ (k + 1) * M := by rw [pow_succ']; ring
  have hpow_lim : Tendsto (fun k : ℕ ↦ q ^ k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const M
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hpow_lim).2 ε hε).exists
  obtain ⟨N, hN⟩ := hpow k
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 n)]
  exact (hN n hn).trans_lt hk

/-- Local asymptotic stability of a fixed point `xstar` of `coupledDelaySeq f ε h` under a causal
diverging delay `h` and the linearized condition `|(1 - ε) * d| + |ε * d| < 1`. -/
theorem isAsymptoticallyStable_coupledDelaySeq_of_linearized_cond
    {f : ℝ → ℝ} {ε d xstar : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hlim : Tendsto h atTop atTop)
    (hfix : Function.IsFixedPt f xstar) (hderiv : HasDerivAt f d xstar)
    (hcond : |(1 - ε) * d| + |ε * d| < 1) :
    IsAsymptoticallyStable (coupledDelaySeq f ε h) xstar := by
  let s : ℝ := |(1 - ε) * d| + |ε * d|
  let c : ℝ := |1 - ε| + |ε|
  have hc1 : 1 ≤ c := by
    calc
      (1 : ℝ) = |(1 - ε) + ε| := by norm_num
      _ ≤ |1 - ε| + |ε| := abs_add_le _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  let γ : ℝ := (1 - s) / (2 * c)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hcond) (mul_pos two_pos hc0)
  let a₁ : ℝ := |(1 - ε) * d| + γ * |1 - ε|
  let a₂ : ℝ := |ε * d| + γ * |ε|
  have ha₁ : 0 ≤ a₁ := add_nonneg (abs_nonneg _) (mul_nonneg hγ.le (abs_nonneg _))
  have ha₂ : 0 ≤ a₂ := add_nonneg (abs_nonneg _) (mul_nonneg hγ.le (abs_nonneg _))
  have hq_eq : a₁ + a₂ = (s + 1) / 2 := by
    calc
      a₁ + a₂ = s + γ * c := by dsimp [a₁, a₂, s, c]; ring
      _ = s + ((1 - s) / 2 / c) * c := by
        dsimp [γ]
        rw [div_mul_eq_div_div]
      _ = s + (1 - s) / 2 := by rw [div_mul_cancel₀ _ hc0.ne']
      _ = (s + 1) / 2 := by ring
  have hq_lt : a₁ + a₂ < 1 := by
    have hs1 : s < 1 := hcond
    linarith
  have ho := hderiv.isLittleO.bound hγ
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.eventually_nhds_iff.mp ho
  have hrem : ∀ x : ℝ, |x - xstar| < η₀ →
      |f x - f xstar - d * (x - xstar)| ≤ γ * |x - xstar| := by
    intro x hx
    have hbound := hη₀ (by simpa [Real.dist_eq] using hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (x - xstar) d] at hbound
    exact hbound
  have hstep : ∀ (x0 : ℝ) (n : ℕ),
      |coupledDelaySeq f ε h x0 n - xstar| < η₀ →
      |coupledDelaySeq f ε h x0 (h n) - xstar| < η₀ →
      |coupledDelaySeq f ε h x0 (n + 1) - xstar| ≤
        a₁ * |coupledDelaySeq f ε h x0 n - xstar| +
          a₂ * |coupledDelaySeq f ε h x0 (h n) - xstar| := by
    intro x0 n hxn hxhn
    rw [coupledDelaySeq_sub_isFixedPt_linearPart d hh hfix x0 n]
    have hr1 := hrem _ hxn
    have hr2 := hrem _ hxhn
    calc
      |((1 - ε) * d) * (coupledDelaySeq f ε h x0 n - xstar) +
          (ε * d) * (coupledDelaySeq f ε h x0 (h n) - xstar) +
          ((1 - ε) * (f (coupledDelaySeq f ε h x0 n) - f xstar -
            d * (coupledDelaySeq f ε h x0 n - xstar)) +
          ε * (f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
            d * (coupledDelaySeq f ε h x0 (h n) - xstar)))|
          ≤ |((1 - ε) * d) * (coupledDelaySeq f ε h x0 n - xstar) +
              (ε * d) * (coupledDelaySeq f ε h x0 (h n) - xstar)| +
            |(1 - ε) * (f (coupledDelaySeq f ε h x0 n) - f xstar -
              d * (coupledDelaySeq f ε h x0 n - xstar)) +
            ε * (f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
              d * (coupledDelaySeq f ε h x0 (h n) - xstar))| := abs_add_le _ _
      _ ≤ (|(1 - ε) * d| * |coupledDelaySeq f ε h x0 n - xstar| +
            |ε * d| * |coupledDelaySeq f ε h x0 (h n) - xstar|) +
          (|1 - ε| * |f (coupledDelaySeq f ε h x0 n) - f xstar -
            d * (coupledDelaySeq f ε h x0 n - xstar)| +
          |ε| * |f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
            d * (coupledDelaySeq f ε h x0 (h n) - xstar)|) := by
        refine add_le_add ?_ ?_
        · calc
            |((1 - ε) * d) * (coupledDelaySeq f ε h x0 n - xstar) +
                (ε * d) * (coupledDelaySeq f ε h x0 (h n) - xstar)|
                ≤ |((1 - ε) * d) * (coupledDelaySeq f ε h x0 n - xstar)| +
                  |(ε * d) * (coupledDelaySeq f ε h x0 (h n) - xstar)| := abs_add_le _ _
            _ = |(1 - ε) * d| * |coupledDelaySeq f ε h x0 n - xstar| +
                  |ε * d| * |coupledDelaySeq f ε h x0 (h n) - xstar| := by
              rw [abs_mul ((1 - ε) * d), abs_mul (ε * d)]
        · calc
            |(1 - ε) * (f (coupledDelaySeq f ε h x0 n) - f xstar -
                  d * (coupledDelaySeq f ε h x0 n - xstar)) +
                ε * (f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
                  d * (coupledDelaySeq f ε h x0 (h n) - xstar))|
                ≤ |(1 - ε) * (f (coupledDelaySeq f ε h x0 n) - f xstar -
                    d * (coupledDelaySeq f ε h x0 n - xstar))| +
                  |ε * (f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
                    d * (coupledDelaySeq f ε h x0 (h n) - xstar))| := abs_add_le _ _
            _ = |1 - ε| * |f (coupledDelaySeq f ε h x0 n) - f xstar -
                    d * (coupledDelaySeq f ε h x0 n - xstar)| +
                  |ε| * |f (coupledDelaySeq f ε h x0 (h n)) - f xstar -
                    d * (coupledDelaySeq f ε h x0 (h n) - xstar)| := by rw [abs_mul, abs_mul]
      _ ≤ (|(1 - ε) * d| * |coupledDelaySeq f ε h x0 n - xstar| +
            |ε * d| * |coupledDelaySeq f ε h x0 (h n) - xstar|) +
          (|1 - ε| * (γ * |coupledDelaySeq f ε h x0 n - xstar|) +
            |ε| * (γ * |coupledDelaySeq f ε h x0 (h n) - xstar|)) := by
        refine add_le_add le_rfl (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left hr2 (abs_nonneg _)
      _ = a₁ * |coupledDelaySeq f ε h x0 n - xstar| +
            a₂ * |coupledDelaySeq f ε h x0 (h n) - xstar| := by
        dsimp [a₁, a₂]
        ring
  have hle_init : ∀ {x0 : ℝ}, |x0 - xstar| < η₀ →
      ∀ n : ℕ, |coupledDelaySeq f ε h x0 n - xstar| ≤ |x0 - xstar| := by
    intro x0 hx0 n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [coupledDelaySeq_zero]
      | succ k =>
        have hk_le : |coupledDelaySeq f ε h x0 k - xstar| ≤ |x0 - xstar| :=
          ih k (Nat.lt_succ_self k)
        have hhk_le : |coupledDelaySeq f ε h x0 (h k) - xstar| ≤ |x0 - xstar| :=
          ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))
        have hstep_k := hstep x0 k (hk_le.trans_lt hx0) (hhk_le.trans_lt hx0)
        calc
          |coupledDelaySeq f ε h x0 (k + 1) - xstar|
              ≤ a₁ * |coupledDelaySeq f ε h x0 k - xstar| +
                a₂ * |coupledDelaySeq f ε h x0 (h k) - xstar| := hstep_k
          _ ≤ a₁ * |x0 - xstar| + a₂ * |x0 - xstar| :=
            add_le_add (mul_le_mul_of_nonneg_left hk_le ha₁)
              (mul_le_mul_of_nonneg_left hhk_le ha₂)
          _ = (a₁ + a₂) * |x0 - xstar| := by ring
          _ ≤ 1 * |x0 - xstar| := mul_le_mul_of_nonneg_right hq_lt.le (abs_nonneg _)
          _ = |x0 - xstar| := one_mul _
  rw [isAsymptoticallyStable_iff]
  constructor
  · rw [isLyapunovStable_iff]
    intro δ hδ
    refine ⟨min δ η₀, lt_min hδ hη₀_pos, fun x0 hx0 n ↦ ?_⟩
    have hx0_η : |x0 - xstar| < η₀ := hx0.trans_le (min_le_right _ _)
    have hx0_δ : |x0 - xstar| < δ := hx0.trans_le (min_le_left _ _)
    exact (hle_init hx0_η n).trans_lt hx0_δ
  · rw [isLocallyAttractive_iff]
    refine ⟨η₀, hη₀_pos, fun x0 hx0 ↦ ?_⟩
    have hnorm_lim : Tendsto (fun n : ℕ ↦ |coupledDelaySeq f ε h x0 n - xstar|) atTop (𝓝 0) :=
      tendsto_zero_of_delay_contraction ha₁ ha₂ hq_lt
        (fun n ↦ abs_nonneg _) (hle_init hx0)
        (fun n ↦ hstep x0 n ((hle_init hx0 n).trans_lt hx0)
          ((hle_init hx0 (h n)).trans_lt hx0))
        hlim
    have hnorm_eq :
        (fun n : ℕ ↦ ‖coupledDelaySeq f ε h x0 n - xstar‖) =
          fun n : ℕ ↦ |coupledDelaySeq f ε h x0 n - xstar| :=
      funext fun n ↦ Real.norm_eq_abs _
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm_eq ▸ hnorm_lim)

/-- Delay- and coupling-independent local asymptotic stability of a fixed point `xstar` of
`coupledDelaySeq f ε h` when `0 ≤ ε ≤ 1`, `h` is a causal diverging delay, and `|f'(xstar)| < 1`.
-/
theorem isAsymptoticallyStable_coupledDelaySeq_of_hasDerivAt
    {f : ℝ → ℝ} {ε d xstar : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hlim : Tendsto h atTop atTop)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hfix : Function.IsFixedPt f xstar) (hderiv : HasDerivAt f d xstar)
    (hd : |d| < 1) :
    IsAsymptoticallyStable (coupledDelaySeq f ε h) xstar :=
  isAsymptoticallyStable_coupledDelaySeq_of_linearized_cond hh hlim hfix hderiv
    ((abs_one_sub_mul_add_abs_mul_lt_one_iff hε0 hε1 d).mpr hd)

end NonlinearDelayedMaps

/-! ### 2. Delayed Logistic Map -/

section DelayedLogisticMap

/-- The derivative of `Dynamics.logisticMap μ` at `x` is `μ * (1 - 2 * x)`. -/
theorem hasDerivAt_logisticMap (μ x : ℝ) :
    HasDerivAt (Dynamics.logisticMap μ) (μ * (1 - 2 * x)) x := by
  rw [Dynamics.logisticMap_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ μ * y) μ x := by
    simpa using (hasDerivAt_id x).const_mul μ
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  exact (h1.fun_mul h2).congr_deriv (by ring)

/-- `0` is a fixed point of `Dynamics.logisticMap μ` for every `μ : ℝ`. -/
theorem isFixedPt_logisticMap_zero (μ : ℝ) :
    Function.IsFixedPt (Dynamics.logisticMap μ) 0 := by
  rw [Function.IsFixedPt, Dynamics.logisticMap_zero]

/-- For `μ ≠ 0`, `(μ - 1) / μ` is a fixed point of `Dynamics.logisticMap μ`. -/
theorem isFixedPt_logisticMap_div {μ : ℝ} (hμ : μ ≠ 0) :
    Function.IsFixedPt (Dynamics.logisticMap μ) ((μ - 1) / μ) := by
  rw [Function.IsFixedPt, Dynamics.logisticMap_apply]
  field_simp
  ring

/-- Classification of fixed points of `Dynamics.logisticMap μ`: `x` is a fixed point if and only
if `x = 0` or `μ ≠ 0 ∧ x = (μ - 1) / μ`. -/
theorem isFixedPt_logisticMap_iff {μ x : ℝ} :
    Function.IsFixedPt (Dynamics.logisticMap μ) x ↔ x = 0 ∨ (μ ≠ 0 ∧ x = (μ - 1) / μ) := by
  constructor
  · intro hfix
    rw [Function.IsFixedPt, Dynamics.logisticMap_apply] at hfix
    rcases eq_or_ne x 0 with rfl | hx
    · exact Or.inl rfl
    · have hμ : μ ≠ 0 := by
        intro hμ0
        rw [hμ0, zero_mul, zero_mul] at hfix
        exact hx hfix.symm
      refine Or.inr ⟨hμ, ?_⟩
      have hmul : μ * (1 - x) = 1 := mul_left_cancel₀ hx (by linarith)
      field_simp
      linarith
  · rintro (rfl | ⟨hμ, rfl⟩)
    · exact isFixedPt_logisticMap_zero μ
    · exact isFixedPt_logisticMap_div hμ

/-- The derivative of `Dynamics.logisticMap μ` at `0` is `μ`. -/
theorem hasDerivAt_logisticMap_zero (μ : ℝ) :
    HasDerivAt (Dynamics.logisticMap μ) μ 0 := by
  simpa using hasDerivAt_logisticMap μ 0

/-- For `μ ≠ 0`, the derivative of `Dynamics.logisticMap μ` at `(μ - 1) / μ` is `2 - μ`. -/
theorem hasDerivAt_logisticMap_div {μ : ℝ} (hμ : μ ≠ 0) :
    HasDerivAt (Dynamics.logisticMap μ) (2 - μ) ((μ - 1) / μ) := by
  refine (hasDerivAt_logisticMap μ ((μ - 1) / μ)).congr_deriv ?_
  field_simp
  ring

/-- Delay-independent local asymptotic stability of the zero equilibrium of the delayed logistic
map for `-1 < μ < 1`, `0 ≤ ε ≤ 1`, and any causal diverging delay `h`. -/
theorem isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero
    {μ ε : ℝ} {h : ℕ → ℕ}
    (hμ1 : -1 < μ) (hμ2 : μ < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hh : IsCausalDelay h) (hlim : Tendsto h atTop atTop) :
    IsAsymptoticallyStable (coupledDelaySeq (Dynamics.logisticMap μ) ε h) 0 :=
  isAsymptoticallyStable_coupledDelaySeq_of_hasDerivAt hh hlim hε0 hε1
    (isFixedPt_logisticMap_zero μ) (hasDerivAt_logisticMap_zero μ) (abs_lt.mpr ⟨hμ1, hμ2⟩)

/-- Delay-independent local asymptotic stability of the nonzero equilibrium `(μ - 1) / μ` of the
delayed logistic map for `1 < μ < 3`, `0 ≤ ε ≤ 1`, and any causal diverging delay `h`. -/
theorem isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero
    {μ ε : ℝ} {h : ℕ → ℕ}
    (hμ1 : 1 < μ) (hμ2 : μ < 3) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hh : IsCausalDelay h) (hlim : Tendsto h atTop atTop) :
    IsAsymptoticallyStable (coupledDelaySeq (Dynamics.logisticMap μ) ε h) ((μ - 1) / μ) := by
  have hμ0 : μ ≠ 0 := by linarith
  have hderiv : |2 - μ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact isAsymptoticallyStable_coupledDelaySeq_of_hasDerivAt hh hlim hε0 hε1
    (isFixedPt_logisticMap_div hμ0) (hasDerivAt_logisticMap_div hμ0) hderiv

/-- Concrete non-vacuity witness for asymptotic stability of `0` in the delayed logistic map with
`μ = 1 / 2`, `ε = 1 / 2`, and proportional delay `propDelay (1 / 4)`. -/
theorem isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero_propDelay :
    IsAsymptoticallyStable
      (coupledDelaySeq (Dynamics.logisticMap (1 / 2)) (1 / 2) (propDelay (1 / 4))) 0 :=
  isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isCausalDelay_propDelay (by norm_num) (by norm_num))
    (tendsto_propDelay_atTop (by norm_num))

/-- Concrete non-vacuity witness for asymptotic stability of `0` in the delayed logistic map with
`μ = 1 / 2`, `ε = 1 / 2`, and sublinear proportional delay `sublinearPropDelay (1 / 2) (1 / 2)`.
-/
theorem isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero_sublinear :
    IsAsymptoticallyStable
      (coupledDelaySeq (Dynamics.logisticMap (1 / 2)) (1 / 2) (sublinearPropDelay (1 / 2) (1 / 2)))
      0 :=
  isAsymptoticallyStable_coupledDelaySeq_logisticMap_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isCausalDelay_sublinearPropDelay (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (tendsto_sublinearPropDelay_atTop (by norm_num) (by norm_num))

/-- Concrete non-vacuity witness for asymptotic stability of `1 / 2` in the delayed logistic map
with `μ = 2`, `ε = 1 / 2`, and proportional delay `propDelay (1 / 4)`. -/
theorem isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero_propDelay :
    IsAsymptoticallyStable
      (coupledDelaySeq (Dynamics.logisticMap 2) (1 / 2) (propDelay (1 / 4))) (1 / 2) := by
  have hdiv : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  exact hdiv ▸ isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero
    (μ := 2) (ε := 1 / 2) (h := propDelay (1 / 4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isCausalDelay_propDelay (by norm_num) (by norm_num))
    (tendsto_propDelay_atTop (by norm_num))

/-- Concrete non-vacuity witness for asymptotic stability of `1 / 2` in the delayed logistic map
with `μ = 2`, `ε = 1 / 2`, and sublinear proportional delay `sublinearPropDelay (1 / 2) (1 / 2)`.
-/
theorem isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero_sublinear :
    IsAsymptoticallyStable
      (coupledDelaySeq (Dynamics.logisticMap 2) (1 / 2) (sublinearPropDelay (1 / 2) (1 / 2)))
      (1 / 2) := by
  have hdiv : ((2 : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  exact hdiv ▸ isAsymptoticallyStable_coupledDelaySeq_logisticMap_nonzero
    (μ := 2) (ε := 1 / 2) (h := sublinearPropDelay (1 / 2) (1 / 2))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isCausalDelay_sublinearPropDelay (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (tendsto_sublinearPropDelay_atTop (by norm_num) (by norm_num))

end DelayedLogisticMap

end Dynamics.Pantograph
