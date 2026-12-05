module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Prashant M. Gade and Sachin Bhalekar, "Pantograph Difference Equations: Stability, Multistability,
and Chaos", arXiv:2610.21635, https://arxiv.org/abs/2610.21635. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_21635.Defs

/-!
# Linear Stability Analysis for Pantograph Difference Equations

Delay-independent stability and instability criteria, Quadrant I trichotomy, proportional-delay
instability regions in Quadrants II and III, non-necessity and non-asymptotic-stability witnesses,
and trajectory regime classification for the linear delay difference equation
$x_{n+1} = \lambda x_n + \delta x_{h(n)}$.

## Main declarations

- **Delay-independent asymptotic stability**:
  - `Dynamics.Pantograph.abs_linearDelaySeq_le_init`
  - `Dynamics.Pantograph.isLyapunovStable_linearDelaySeq_zero_of_abs_add_le_one`
  - `Dynamics.Pantograph.tendsto_zero_linearDelaySeq_of_abs_add_lt_one`
  - `Dynamics.Pantograph.isGloballyAsymptoticallyStable_linearDelaySeq_zero`
  - `Dynamics.Pantograph.isAsymptoticallyStable_linearDelaySeq_zero`
- **Essentiality of $h(n) \to \infty$ and non-necessity of $|\lambda| + |\delta| < 1$**:
  - `Dynamics.Pantograph.tendsto_linearDelaySeq_const_zero_of_abs_lt_one`
  - `Dynamics.Pantograph.not_tendsto_zero_linearDelaySeq_const_zero`
  - `Dynamics.Pantograph.not_isAsymptoticallyStable_linearDelaySeq_const_zero`
  - `Dynamics.Pantograph.isGloballyAsymptoticallyStable_propDelay_one_fifth_witness`
- **Quadrant I instability, strict monotonicity, and trichotomy**:
  - `Dynamics.Pantograph.init_le_linearDelaySeq_of_nonneg`
  - `Dynamics.Pantograph.init_lt_linearDelaySeq_succ_of_nonneg`
  - `Dynamics.Pantograph.not_isAsymptoticallyStable_linearDelaySeq_zero`
  - `Dynamics.Pantograph.isLyapunovStable_linearDelaySeq_const_zero_witness`
  - `Dynamics.Pantograph.not_isAsymptoticallyStable_linearDelaySeq_const_zero_witness`
  - `Dynamics.Pantograph.strictMono_linearDelaySeq_of_pos`
  - `Dynamics.Pantograph.tendsto_atTop_linearDelaySeq_of_nonneg_of_tendsto`
  - `Dynamics.Pantograph.tendsto_atTop_linearDelaySeq_propDelay`
  - `Dynamics.Pantograph.quadrantOne_propDelay_trichotomy`
- **Dominance instability regions**:
  - `Dynamics.Pantograph.pow_mul_abs_le_linearDelaySeq`
  - `Dynamics.Pantograph.tendsto_atTop_abs_linearDelaySeq_of_abs_gt`
  - `Dynamics.Pantograph.not_bddAbove_abs_linearDelaySeq_of_abs_gt`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_of_abs_gt`
  - `Dynamics.Pantograph.exists_strictMono_unbounded_subseq_propDelay`
  - `Dynamics.Pantograph.not_bddAbove_abs_linearDelaySeq_propDelay`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_propDelay`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_quadII_upper`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_quadII_lower`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_quadIII_upper`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_quadIII_lower`
  - `Dynamics.Pantograph.isUnstable_linearDelaySeq_zero_quadIII_nonpos_propDelay`
- **Trajectory regime trichotomy**:
  - `Dynamics.Pantograph.linearDelaySeq_trichotomy`
  - `Dynamics.Pantograph.tendsto_zero_linearDelaySeq_iff_one`
  - `Dynamics.Pantograph.bddAbove_abs_linearDelaySeq_iff_one`
  - `Dynamics.Pantograph.linearDelaySeq_trichotomy_iff_one`

## Source correspondence

- `NewPantographRevised2.tex` (`arXiv:2610.21635`):
  - Section 2.2.1 (`\label{thm1}`, lines 128–141): delay-independent global asymptotic stability.
  - Note after `\label{thm1}` and Figure `\ref{fig02}` (lines 143–150, 421): counterexample at
    $h(n) = 0$ and analytical global asymptotic stability witness at
    $(\lambda, \delta, a) = (-1/2, 52/100, 1/5)$.
  - `\label{thm2}` (lines 153–161) and contrast witness: non-asymptotic-stability in Quadrant I
    and Lyapunov-stable non-convergent witness at $h(n) = 0$, $\lambda = 1/2$, $\delta = 3/5$.
  - `\label{thm5}` (lines 164–182) and lines 188, 356: strict monotonicity, unboundedness, and
    Quadrant I trichotomy.
  - `\label{thm3}` (lines 191–219): delay-independent instability for $|\lambda| > 1 + |\delta|$.
  - `\label{thm4}` (lines 223–267) and lines 270–282: proportional-delay instability for
    $|\delta| > 1 + |\lambda|$ and Quadrant II/III instability regions.
  - Section 2.2.2 (lines 331–337): three-way trajectory classification and reduction to $x_0 = 1$.

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Dynamics.Pantograph

/-! ### 1. Delay-Independent Stability (`|lam| + |delta| < 1`) -/

section DelayIndependentStability

/-- If `h` is causal and `|lam| + |delta| ≤ 1`, every iterate of `linearDelaySeq lam delta h x0`
is bounded in absolute value by `|x0|`. -/
theorem abs_linearDelaySeq_le_init {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (hq : |lam| + |delta| ≤ 1) (x0 : ℝ) (n : ℕ) :
    |linearDelaySeq lam delta h x0 n| ≤ |x0| := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [linearDelaySeq_zero]
    | succ k =>
      rw [linearDelaySeq_succ hh]
      have hk : |linearDelaySeq lam delta h x0 k| ≤ |x0| := ih k (Nat.lt_succ_self k)
      have hhle : |linearDelaySeq lam delta h x0 (h k)| ≤ |x0| :=
        ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))
      calc
        |lam * linearDelaySeq lam delta h x0 k + delta * linearDelaySeq lam delta h x0 (h k)|
          ≤ |lam * linearDelaySeq lam delta h x0 k| +
              |delta * linearDelaySeq lam delta h x0 (h k)| := abs_add_le _ _
        _ = |lam| * |linearDelaySeq lam delta h x0 k| +
              |delta| * |linearDelaySeq lam delta h x0 (h k)| := by rw [abs_mul, abs_mul]
        _ ≤ |lam| * |x0| + |delta| * |x0| := by
          gcongr
        _ = (|lam| + |delta|) * |x0| := by ring
        _ ≤ 1 * |x0| := mul_le_mul_of_nonneg_right hq (abs_nonneg x0)
        _ = |x0| := one_mul _

/-- If `h` is causal and `|lam| + |delta| ≤ 1`, then the zero equilibrium of `linearDelaySeq` is
Lyapunov stable. -/
theorem isLyapunovStable_linearDelaySeq_zero_of_abs_add_le_one {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hq : |lam| + |delta| ≤ 1) :
    IsLyapunovStable (linearDelaySeq lam delta h) 0 := by
  rw [isLyapunovStable_iff]
  intro ε hε
  refine ⟨ε, hε, fun x0 hx0 n ↦ ?_⟩
  rw [sub_zero] at hx0 ⊢
  exact (abs_linearDelaySeq_le_init hh hq x0 n).trans_lt hx0

/-- If `h` is causal, `h n → ∞`, and `|lam| + |delta| < 1`, then every orbit of
`linearDelaySeq lam delta h` converges to `0`. -/
theorem tendsto_zero_linearDelaySeq_of_abs_add_lt_one {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (htop : Tendsto h atTop atTop) (hq : |lam| + |delta| < 1)
    (x0 : ℝ) :
    Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ |linearDelaySeq lam delta h x0 n|
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of ⟨|x0|, fun n ↦ abs_linearDelaySeq_le_init hh hq.le x0 n⟩
  have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop (fun n ↦ abs_nonneg _)
  have hu_cobdd_ge : IsCoboundedUnder (· ≥ ·) atTop u := hu_bdd.isCoboundedUnder_ge
  let L : ℝ := limsup u atTop
  have h0_le_L : 0 ≤ L :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ abs_nonneg _) hu_bdd
  have hL_le_0 : L ≤ 0 := by
    by_contra! hL_pos
    let q : ℝ := |lam| + |delta|
    let M : ℝ := L + (1 - q) * L / 2
    have hL_lt_M : L < M := by
      dsimp only [M]
      nlinarith
    have hev_M : ∀ᶠ n : ℕ in atTop, u n < M :=
      eventually_lt_of_limsup_lt hL_lt_M hu_bdd
    rw [eventually_atTop] at hev_M
    obtain ⟨N₁, hN₁⟩ := hev_M
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp htop N₁
    have hev_qM : ∀ᶠ m : ℕ in atTop, u m ≤ q * M := by
      rw [eventually_atTop]
      refine ⟨max N₁ N₂ + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans (Nat.succ_le_succ_iff.mp hm)
      have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans (Nat.succ_le_succ_iff.mp hm)
      have h_un : u n < M := hN₁ n hn1
      have h_uhn : u (h n) < M := hN₁ (h n) (hN₂ n hn2)
      dsimp only [u]
      rw [linearDelaySeq_succ hh]
      calc
        |lam * linearDelaySeq lam delta h x0 n + delta * linearDelaySeq lam delta h x0 (h n)|
          ≤ |lam * linearDelaySeq lam delta h x0 n| +
              |delta * linearDelaySeq lam delta h x0 (h n)| := abs_add_le _ _
        _ = |lam| * u n + |delta| * u (h n) := by rw [abs_mul, abs_mul]
        _ ≤ |lam| * M + |delta| * M := by gcongr
        _ = q * M := by ring
    have hL_le_qM : L ≤ q * M := limsup_le_of_le hu_cobdd hev_qM
    have hqM_lt_L : q * M < L := by
      have hq_lt_one : q < 1 := hq
      have h1qL_pos : 0 < (1 - q) * L := mul_pos (sub_pos.mpr hq_lt_one) hL_pos
      calc
        q * M = q * L + q * ((1 - q) * L / 2) := by dsimp only [M]; ring
        _ ≤ q * L + 1 * ((1 - q) * L / 2) := by gcongr
        _ = L - (1 - q) * L / 2 := by ring
        _ < L := by linarith
    exact lt_irrefl L (hL_le_qM.trans_lt hqM_lt_L)
  have hL_eq_0 : L = 0 := le_antisymm hL_le_0 h0_le_L
  have h0_le_liminf : 0 ≤ liminf u atTop :=
    le_liminf_of_le hu_cobdd_ge (Eventually.of_forall fun _ ↦ show (0 : ℝ) ≤ _ from abs_nonneg _)
  have hu_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of ⟨0, fun n ↦ show (0 : ℝ) ≤ u n from abs_nonneg _⟩
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le h0_le_liminf hL_eq_0.le hu_bdd hu_ge
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact hu_tendsto

/-- If `h` is causal, `h n → ∞`, and `|lam| + |delta| < 1`, then the zero equilibrium of
`linearDelaySeq lam delta h` is globally asymptotically stable. -/
theorem isGloballyAsymptoticallyStable_linearDelaySeq_zero {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (htop : Tendsto h atTop atTop) (hq : |lam| + |delta| < 1) :
    IsGloballyAsymptoticallyStable (linearDelaySeq lam delta h) 0 := by
  rw [isGloballyAsymptoticallyStable_iff]
  refine ⟨isLyapunovStable_linearDelaySeq_zero_of_abs_add_le_one hh hq.le, ?_⟩
  rw [isGloballyAttractive_iff]
  exact fun x0 ↦ tendsto_zero_linearDelaySeq_of_abs_add_lt_one hh htop hq x0

/-- If `h` is causal, `h n → ∞`, and `|lam| + |delta| < 1`, then the zero equilibrium of
`linearDelaySeq lam delta h` is asymptotically stable. -/
theorem isAsymptoticallyStable_linearDelaySeq_zero {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (htop : Tendsto h atTop atTop) (hq : |lam| + |delta| < 1) :
    IsAsymptoticallyStable (linearDelaySeq lam delta h) 0 :=
  (isGloballyAsymptoticallyStable_linearDelaySeq_zero hh htop hq).isAsymptoticallyStable

end DelayIndependentStability

/-! ### 2. Essentiality of `h n → ∞` and Non-Necessity Witness -/

section NonNecessityAndCounterexamples

private lemma isCausalDelay_const_zero : IsCausalDelay (fun _ : ℕ ↦ 0) := by
  rw [isCausalDelay_iff]
  exact fun _ ↦ Nat.zero_le _

/-- For the constant delay `h n = 0` and `|lam| < 1`, the orbit `linearDelaySeq lam delta h x0`
converges to `delta * x0 / (1 - lam)`. -/
theorem tendsto_linearDelaySeq_const_zero_of_abs_lt_one {lam delta : ℝ} (hlam : |lam| < 1)
    (x0 : ℝ) :
    Tendsto (linearDelaySeq lam delta (fun _ ↦ 0) x0) atTop
      (𝓝 (delta * x0 / (1 - lam))) := by
  have h1_sub : 1 - lam ≠ 0 := by linarith [(abs_lt.mp hlam).2]
  let L : ℝ := delta * x0 / (1 - lam)
  have hL_eq : lam * L + delta * x0 = L := by
    dsimp only [L]
    field_simp
    ring
  have hdiff : ∀ n : ℕ,
      linearDelaySeq lam delta (fun _ ↦ 0) x0 n - L = lam ^ n * (x0 - L) := by
    intro n
    induction n with
    | zero =>
      rw [linearDelaySeq_zero, pow_zero, one_mul]
    | succ k ih =>
      rw [linearDelaySeq_succ isCausalDelay_const_zero, linearDelaySeq_zero]
      calc
        lam * linearDelaySeq lam delta (fun _ ↦ 0) x0 k + delta * x0 - L
          = lam * (linearDelaySeq lam delta (fun _ ↦ 0) x0 k - L) := by linarith [hL_eq]
        _ = lam * (lam ^ k * (x0 - L)) := by rw [ih]
        _ = lam ^ (k + 1) * (x0 - L) := by rw [pow_succ']; ring
  have hpow : Tendsto (fun n : ℕ ↦ lam ^ n * (x0 - L) + L) atTop (𝓝 (0 * (x0 - L) + L)) :=
    ((tendsto_pow_atTop_nhds_zero_iff.mpr hlam).mul_const (x0 - L)).add_const L
  rw [zero_mul, zero_add] at hpow
  refine hpow.congr (fun n ↦ ?_)
  linarith [hdiff n]

/-- The hypothesis `h n → ∞` cannot be omitted in general: for `h n = 0`, `|lam| + |delta| < 1`,
`delta ≠ 0`, and `x0 ≠ 0`, the orbit `linearDelaySeq lam delta (fun _ ↦ 0) x0` does not converge
to `0`. -/
theorem not_tendsto_zero_linearDelaySeq_const_zero {lam delta : ℝ} (hq : |lam| + |delta| < 1)
    (hdelta : delta ≠ 0) {x0 : ℝ} (hx0 : x0 ≠ 0) :
    ¬ Tendsto (linearDelaySeq lam delta (fun _ ↦ 0) x0) atTop (𝓝 0) := by
  have hlam : |lam| < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg delta)) hq
  have h1_sub : 1 - lam ≠ 0 := by linarith [(abs_lt.mp hlam).2]
  have hlim := tendsto_linearDelaySeq_const_zero_of_abs_lt_one (delta := delta) hlam x0
  intro hzero
  have h_eq : delta * x0 / (1 - lam) = 0 := tendsto_nhds_unique hlim hzero
  exact div_ne_zero (mul_ne_zero hdelta hx0) h1_sub h_eq

/-- For `h n = 0`, `|lam| + |delta| < 1`, and `delta ≠ 0`, the zero equilibrium of
`linearDelaySeq lam delta (fun _ ↦ 0)` is not asymptotically stable. -/
theorem not_isAsymptoticallyStable_linearDelaySeq_const_zero {lam delta : ℝ}
    (hq : |lam| + |delta| < 1) (hdelta : delta ≠ 0) :
    ¬ IsAsymptoticallyStable (linearDelaySeq lam delta (fun _ ↦ 0)) 0 := by
  intro has
  have hattr := has.isLocallyAttractive
  rw [isLocallyAttractive_iff] at hattr
  obtain ⟨η, hη, hconv⟩ := hattr
  have hx0_pos : 0 < η / 2 := half_pos hη
  have hx0_lt : |η / 2 - 0| < η := by
    rw [sub_zero, abs_of_pos hx0_pos]
    linarith
  exact not_tendsto_zero_linearDelaySeq_const_zero hq hdelta hx0_pos.ne' (hconv (η / 2) hx0_lt)

private lemma propDelay_one_fifth_eq_div (n : ℕ) : propDelay (1 / 5) n = n / 5 := by
  have hcast : (1 / 5 : ℝ) = 1 / ((5 : ℕ) : ℝ) := by norm_num
  rw [hcast, propDelay_inv_natCast_eq (m := 5) (by decide) n, natDivDelay_apply]

private lemma fig02_step_of_not_dvd {x0 : ℝ} {n : ℕ} (hn : 1 ≤ n) (hndvd : ¬ 5 ∣ n) :
    linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n + 1) =
      (1 / 4) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 1) +
        (26 / 100) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5) := by
  have hcaus : IsCausalDelay (propDelay (1 / 5)) :=
    isCausalDelay_propDelay (by norm_num) (by norm_num)
  have hdiv_eq : (n - 1) / 5 = n / 5 := by omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_eq : m = n - 1 := by omega
  rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div]
  nth_rw 1 [hm]
  rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div, hm_eq, hdiv_eq]
  ring

private lemma fig02_bound_from_tail {x0 M : ℝ} (hM : 0 ≤ M) {K n : ℕ} (hnK : 5 * K + 5 ≤ n)
    (hprev : ∀ k : ℕ, K ≤ k → k ≤ n →
      |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 k| ≤ M) :
    |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n + 1)| ≤
      (775 / 1000) * M := by
  have hcaus : IsCausalDelay (propDelay (1 / 5)) :=
    isCausalDelay_propDelay (by norm_num) (by norm_num)
  have hdiv_ge : K ≤ n / 5 := by omega
  have hdiv_le : n / 5 ≤ n := Nat.div_le_self n 5
  by_cases hdvd : 5 ∣ n
  · have hn1_ge : 1 ≤ n - 1 := by omega
    have hndvd1 : ¬ 5 ∣ (n - 1) := by omega
    have h_xn : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 n =
        (1 / 4) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 2) +
          (26 / 100) *
            linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 ((n - 1) / 5) := by
      have hsucc : (n - 1) + 1 = n := by omega
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      have hstep := fig02_step_of_not_dvd (x0 := x0) hn1_ge hndvd1
      rwa [hsucc, hsub2] at hstep
    have hn2_ge : K ≤ n - 2 := by omega
    have hn2_le : n - 2 ≤ n := Nat.sub_le n 2
    have hdiv1_ge : K ≤ (n - 1) / 5 := by omega
    have hdiv1_le : (n - 1) / 5 ≤ n := (Nat.div_le_self _ 5).trans (Nat.sub_le n 1)
    have h_abs_xn :
        |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 n| ≤ (51 / 100) * M := by
      rw [h_xn]
      calc
        |(1 / 4) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 2) +
            (26 / 100) *
              linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 ((n - 1) / 5)|
          ≤ |(1 / 4 : ℝ) *
                linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 2)| +
              |(26 / 100 : ℝ) *
                linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 ((n - 1) / 5)| :=
            abs_add_le _ _
        _ = (1 / 4) * |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 2)| +
              (26 / 100) *
                |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 ((n - 1) / 5)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 26 / 100)]
        _ ≤ (1 / 4) * M + (26 / 100) * M := by
          gcongr
          · exact hprev (n - 2) hn2_ge hn2_le
          · exact hprev ((n - 1) / 5) hdiv1_ge hdiv1_le
        _ = (51 / 100) * M := by ring
    rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div]
    calc
      |(-1 / 2) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 n +
          (52 / 100) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5)|
        ≤ |(-1 / 2 : ℝ) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 n| +
            |(52 / 100 : ℝ) *
              linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5)| :=
          abs_add_le _ _
      _ = (1 / 2) * |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 n| +
            (52 / 100) * |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5)| := by
        rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52 / 100)]
        ring
      _ ≤ (1 / 2) * ((51 / 100) * M) + (52 / 100) * M := by
        gcongr
        exact hprev (n / 5) hdiv_ge hdiv_le
      _ = (775 / 1000) * M := by ring
  · have hn1_ge : 1 ≤ n := by omega
    have hn1_K : K ≤ n - 1 := by omega
    have hn1_le : n - 1 ≤ n := Nat.sub_le n 1
    rw [fig02_step_of_not_dvd hn1_ge hdvd]
    calc
      |(1 / 4) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 1) +
          (26 / 100) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5)|
        ≤ |(1 / 4 : ℝ) * linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 1)| +
            |(26 / 100 : ℝ) *
              linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5)| :=
          abs_add_le _ _
      _ = (1 / 4) * |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n - 1)| +
            (26 / 100) * |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 (n / 5)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 26 / 100)]
      _ ≤ (1 / 4) * M + (26 / 100) * M := by
        gcongr
        · exact hprev (n - 1) hn1_K hn1_le
        · exact hprev (n / 5) hdiv_ge hdiv_le
      _ ≤ (775 / 1000) * M := by nlinarith

private lemma abs_fig02_le_init (x0 : ℝ) (n : ℕ) :
    |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 n| ≤ |x0| := by
  have hcaus : IsCausalDelay (propDelay (1 / 5)) :=
    isCausalDelay_propDelay (by norm_num) (by norm_num)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h0 : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 0 = x0 :=
      linearDelaySeq_zero _ _ _ _
    have h1 : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 1 = (2 / 100) * x0 := by
      rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div, h0]
      ring
    have h2 : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 2 =
        (51 / 100) * x0 := by
      rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div, h1, h0]
      ring
    have h3 : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 3 =
        (265 / 1000) * x0 := by
      rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div, h2, h0]
      ring
    have h4 : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 4 =
        (3875 / 10000) * x0 := by
      rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div, h3, h0]
      ring
    have h5 : linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 5 =
        (32625 / 100000) * x0 := by
      rw [linearDelaySeq_succ hcaus, propDelay_one_fifth_eq_div, h4, h0]
      ring
    match n with
    | 0 => rw [h0]
    | 1 =>
      rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 100)]
      linarith [abs_nonneg x0]
    | 2 =>
      rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 51 / 100)]
      linarith [abs_nonneg x0]
    | 3 =>
      rw [h3, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 265 / 1000)]
      linarith [abs_nonneg x0]
    | 4 =>
      rw [h4, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3875 / 10000)]
      linarith [abs_nonneg x0]
    | 5 =>
      rw [h5, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32625 / 100000)]
      linarith [abs_nonneg x0]
    | m + 6 =>
      have hbound := fig02_bound_from_tail (x0 := x0) (abs_nonneg x0) (K := 0) (by omega)
        (fun k _ hk ↦ ih k (Nat.lt_succ_of_le hk))
      exact hbound.trans (mul_le_of_le_one_left (abs_nonneg x0) (by norm_num))

/-- The condition `|lam| + |delta| < 1` is not necessary for proportional delays: at
`lam = -1 / 2`, `delta = 52 / 100`, and `h = propDelay (1 / 5)` (where
`|lam| + |delta| = 102 / 100 > 1`), the zero equilibrium is still globally asymptotically
stable. -/
theorem isGloballyAsymptoticallyStable_propDelay_one_fifth_witness :
    IsGloballyAsymptoticallyStable
      (linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5))) 0 := by
  rw [isGloballyAsymptoticallyStable_iff]
  constructor
  · rw [isLyapunovStable_iff]
    intro ε hε
    refine ⟨ε, hε, fun x0 hx0 n ↦ ?_⟩
    rw [sub_zero] at hx0 ⊢
    exact (abs_fig02_le_init x0 n).trans_lt hx0
  · rw [isGloballyAttractive_iff]
    intro x0
    let K : ℕ → ℕ := Nat.rec 0 (fun _ k ↦ 5 * k + 6)
    have hcontract : ∀ j m : ℕ, K j ≤ m →
        |linearDelaySeq (-1 / 2) (52 / 100) (propDelay (1 / 5)) x0 m| ≤
          (775 / 1000 : ℝ) ^ j * |x0| := by
      intro j
      induction j with
      | zero =>
        intro m _
        simpa [K] using abs_fig02_le_init x0 m
      | succ j ih =>
        intro m hm
        change 5 * K j + 6 ≤ m at hm
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hnK : 5 * K j + 5 ≤ n := by omega
        have hM : 0 ≤ (775 / 1000 : ℝ) ^ j * |x0| :=
          mul_nonneg (pow_nonneg (by norm_num) j) (abs_nonneg x0)
        have hstep := fig02_bound_from_tail (x0 := x0) hM hnK
          (fun k hk _ ↦ ih k hk)
        rw [pow_succ', mul_assoc]
        exact hstep
    rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun j : ℕ ↦ (775 / 1000 : ℝ) ^ j * |x0|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const |x0|
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨K J, fun m hm ↦ ?_⟩
    have hpow_lt : (775 / 1000 : ℝ) ^ J * |x0| < ε := by
      have hdist := hJ J le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) J) (abs_nonneg x0))] at hdist
    dsimp only [Function.comp_def]
    rw [Real.dist_eq, sub_zero, abs_abs]
    exact (hcontract J m hm).trans_lt hpow_lt

end NonNecessityAndCounterexamples

/-! ### 3. Quadrant I Instability, Strict Monotonicity, and Trichotomy -/

section QuadrantOne

/-- If `h` is causal, `lam ≥ 0`, `delta ≥ 0`, `1 < lam + delta`, and `0 < x0`, then every iterate
of `linearDelaySeq lam delta h x0` stays at or above `x0`. -/
theorem init_le_linearDelaySeq_of_nonneg {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hsum : 1 < lam + delta) {x0 : ℝ} (hx0 : 0 < x0)
    (n : ℕ) :
    x0 ≤ linearDelaySeq lam delta h x0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [linearDelaySeq_zero]
    | succ k =>
      rw [linearDelaySeq_succ hh]
      have hk : x0 ≤ linearDelaySeq lam delta h x0 k := ih k (Nat.lt_succ_self k)
      have hhk : x0 ≤ linearDelaySeq lam delta h x0 (h k) :=
        ih (h k) (Nat.lt_succ_of_le (hh.apply_le k))
      calc
        x0 ≤ (lam + delta) * x0 := le_mul_of_one_le_left hx0.le hsum.le
        _ = lam * x0 + delta * x0 := by ring
        _ ≤ lam * linearDelaySeq lam delta h x0 k + delta * linearDelaySeq lam delta h x0 (h k) :=
          by gcongr

/-- Under the hypotheses of `init_le_linearDelaySeq_of_nonneg`, every positive-index iterate
strictly exceeds `x0`. -/
theorem init_lt_linearDelaySeq_succ_of_nonneg {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hsum : 1 < lam + delta) {x0 : ℝ} (hx0 : 0 < x0)
    (n : ℕ) :
    x0 < linearDelaySeq lam delta h x0 (n + 1) := by
  rw [linearDelaySeq_succ hh]
  have hn := init_le_linearDelaySeq_of_nonneg hh hlam hdelta hsum hx0 n
  have hhn := init_le_linearDelaySeq_of_nonneg hh hlam hdelta hsum hx0 (h n)
  calc
    x0 < (lam + delta) * x0 := lt_mul_of_one_lt_left hx0 hsum
    _ = lam * x0 + delta * x0 := by ring
    _ ≤ lam * linearDelaySeq lam delta h x0 n + delta * linearDelaySeq lam delta h x0 (h n) := by
      gcongr

/-- If `h` is causal, `lam ≥ 0`, `delta ≥ 0`, and `1 < lam + delta`, then the zero equilibrium of
`linearDelaySeq lam delta h` is not asymptotically stable. -/
theorem not_isAsymptoticallyStable_linearDelaySeq_zero {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hsum : 1 < lam + delta) :
    ¬ IsAsymptoticallyStable (linearDelaySeq lam delta h) 0 := by
  intro has
  have hattr := has.isLocallyAttractive
  rw [isLocallyAttractive_iff] at hattr
  obtain ⟨η, hη, hconv⟩ := hattr
  have hx0_pos : 0 < η / 2 := half_pos hη
  have hx0_lt : |η / 2 - 0| < η := by
    rw [sub_zero, abs_of_pos hx0_pos]
    linarith
  have hlim : Tendsto (linearDelaySeq lam delta h (η / 2)) atTop (𝓝 0) :=
    hconv (η / 2) hx0_lt
  have hle : η / 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
      (init_le_linearDelaySeq_of_nonneg hh hlam hdelta hsum hx0_pos)
  linarith

/-- For the constant delay `h n = 0` with `lam = 1 / 2` and `delta = 3 / 5`
(`lam + delta = 11 / 10 > 1`), the zero equilibrium of `linearDelaySeq` is Lyapunov stable
(even though it is not asymptotically stable). -/
theorem isLyapunovStable_linearDelaySeq_const_zero_witness :
    IsLyapunovStable (linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0)) 0 := by
  have hbound : ∀ x0 : ℝ, ∀ n : ℕ,
      |linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0) x0 n| ≤ (6 / 5) * |x0| := by
    intro x0 n
    induction n with
    | zero =>
      rw [linearDelaySeq_zero]
      linarith [abs_nonneg x0]
    | succ k ih =>
      rw [linearDelaySeq_succ isCausalDelay_const_zero, linearDelaySeq_zero]
      calc
        |(1 / 2) * linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0) x0 k + (3 / 5) * x0|
          ≤ |(1 / 2 : ℝ) * linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0) x0 k| +
              |(3 / 5 : ℝ) * x0| := abs_add_le _ _
        _ = (1 / 2) * |linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0) x0 k| +
              (3 / 5) * |x0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
        _ ≤ (1 / 2) * ((6 / 5) * |x0|) + (3 / 5) * |x0| := by gcongr
        _ = (6 / 5) * |x0| := by ring
  rw [isLyapunovStable_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun x0 hx0 n ↦ ?_⟩
  rw [sub_zero] at hx0 ⊢
  calc
    |linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0) x0 n|
      ≤ (6 / 5) * |x0| := hbound x0 n
    _ < (6 / 5) * (ε / 2) := mul_lt_mul_of_pos_left hx0 (by norm_num)
    _ < ε := by linarith

/-- Complementing `isLyapunovStable_linearDelaySeq_const_zero_witness`, the zero equilibrium
for `h n = 0`, `lam = 1 / 2`, and `delta = 3 / 5` fails to be asymptotically stable. -/
theorem not_isAsymptoticallyStable_linearDelaySeq_const_zero_witness :
    ¬ IsAsymptoticallyStable (linearDelaySeq (1 / 2) (3 / 5) (fun _ ↦ 0)) 0 :=
  not_isAsymptoticallyStable_linearDelaySeq_zero isCausalDelay_const_zero
    (by norm_num) (by norm_num) (by norm_num)

/-- If `h` is causal and monotone non-decreasing, `0 < lam`, `0 < delta`, `1 < lam + delta`,
and `0 < x0`, then `linearDelaySeq lam delta h x0` is strictly increasing. -/
theorem strictMono_linearDelaySeq_of_pos {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (hm : Monotone h) (hlam : 0 < lam) (hdelta : 0 < delta) (hsum : 1 < lam + delta) {x0 : ℝ}
    (hx0 : 0 < x0) :
    StrictMono (linearDelaySeq lam delta h x0) := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [linearDelaySeq_zero, linearDelaySeq_succ hh, hh.apply_zero, linearDelaySeq_zero]
      calc
        x0 < (lam + delta) * x0 := lt_mul_of_one_lt_left hx0 hsum
        _ = lam * x0 + delta * x0 := by ring
    | succ k =>
      have hk : linearDelaySeq lam delta h x0 k < linearDelaySeq lam delta h x0 (k + 1) :=
        ih k (Nat.lt_succ_self k)
      have h_mono : ∀ i j : ℕ, i ≤ j → j ≤ k + 1 →
          linearDelaySeq lam delta h x0 i ≤ linearDelaySeq lam delta h x0 j := by
        intro i j hij hj
        induction j with
        | zero =>
          obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
          exact le_rfl
        | succ m ihm =>
          rcases Nat.eq_or_lt_of_le hij with rfl | him
          · exact le_rfl
          · have hm_lt : m < k + 1 := Nat.lt_of_succ_le hj
            exact (ihm (Nat.lt_succ_iff.mp him) hm_lt.le).trans (ih m hm_lt).le
      have hhk : linearDelaySeq lam delta h x0 (h k) ≤
          linearDelaySeq lam delta h x0 (h (k + 1)) :=
        h_mono (h k) (h (k + 1)) (hm (Nat.le_succ k)) (hh.apply_le (k + 1))
      rw [linearDelaySeq_succ hh, linearDelaySeq_succ hh]
      have h1 : lam * linearDelaySeq lam delta h x0 k <
          lam * linearDelaySeq lam delta h x0 (k + 1) := mul_lt_mul_of_pos_left hk hlam
      have h2 : delta * linearDelaySeq lam delta h x0 (h k) ≤
          delta * linearDelaySeq lam delta h x0 (h (k + 1)) :=
        mul_le_mul_of_nonneg_left hhk hdelta.le
      linarith

/-- If `h` is causal, `h n → ∞`, `lam ≥ 0`, `delta ≥ 0`, `1 < lam + delta`, and `0 < x0`, then
`linearDelaySeq lam delta h x0` tends to `+∞`. -/
theorem tendsto_atTop_linearDelaySeq_of_nonneg_of_tendsto {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (htop : Tendsto h atTop atTop) (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta)
    (hsum : 1 < lam + delta) {x0 : ℝ} (hx0 : 0 < x0) :
    Tendsto (linearDelaySeq lam delta h x0) atTop atTop := by
  have hlower : ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (lam + delta) ^ j * x0 ≤ linearDelaySeq lam delta h x0 n := by
    intro j
    induction j with
    | zero =>
      refine ⟨0, fun n _ ↦ ?_⟩
      simpa using init_le_linearDelaySeq_of_nonneg hh hlam hdelta hsum hx0 n
    | succ j ih =>
      obtain ⟨N₁, hN₁⟩ := ih
      obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp htop N₁
      refine ⟨max N₁ N₂ + 1, fun m hm ↦ ?_⟩
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans (Nat.succ_le_succ_iff.mp hm)
      have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans (Nat.succ_le_succ_iff.mp hm)
      rw [linearDelaySeq_succ hh, pow_succ', mul_assoc]
      calc
        (lam + delta) * ((lam + delta) ^ j * x0)
          = lam * ((lam + delta) ^ j * x0) + delta * ((lam + delta) ^ j * x0) := by ring
        _ ≤ lam * linearDelaySeq lam delta h x0 n +
              delta * linearDelaySeq lam delta h x0 (h n) := by
          gcongr
          · exact hN₁ n hn1
          · exact hN₁ (h n) (hN₂ n hn2)
  rw [tendsto_atTop_atTop]
  intro B
  have hpow : Tendsto (fun j : ℕ ↦ (lam + delta) ^ j * x0) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hsum).atTop_mul_const hx0
  obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hpow B
  obtain ⟨N, hN⟩ := hlower J
  exact ⟨N, fun n hn ↦ (hJ J le_rfl).trans (hN n hn)⟩

/-- Specialization of unbounded growth in Quadrant I to the proportional delay `propDelay a` with
`0 < a < 1`. -/
theorem tendsto_atTop_linearDelaySeq_propDelay {a lam delta : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hsum : 1 < lam + delta) {x0 : ℝ} (hx0 : 0 < x0) :
    Tendsto (linearDelaySeq lam delta (propDelay a) x0) atTop atTop :=
  tendsto_atTop_linearDelaySeq_of_nonneg_of_tendsto (isCausalDelay_propDelay ha0.le ha1.le)
    (tendsto_propDelay_atTop ha0) hlam hdelta hsum hx0

/-- Complete Quadrant I trichotomy for `propDelay a` (`0 < a < 1`) and `x0 > 0`:
`lam + delta < 1` gives global asymptotic stability and decay to `0`, `lam + delta = 1` gives
constant orbits `x_n = x0`, and `1 < lam + delta` gives divergence to `+∞`. -/
theorem quadrantOne_propDelay_trichotomy {a lam delta x0 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) (hx0 : 0 < x0) :
    (lam + delta < 1 ∧
        IsGloballyAsymptoticallyStable (linearDelaySeq lam delta (propDelay a)) 0 ∧
        Tendsto (linearDelaySeq lam delta (propDelay a) x0) atTop (𝓝 0)) ∨
      (lam + delta = 1 ∧
        ∀ n : ℕ, linearDelaySeq lam delta (propDelay a) x0 n = x0) ∨
      (1 < lam + delta ∧
        Tendsto (linearDelaySeq lam delta (propDelay a) x0) atTop atTop) := by
  have hcaus : IsCausalDelay (propDelay a) := isCausalDelay_propDelay ha0.le ha1.le
  have htop : Tendsto (propDelay a) atTop atTop := tendsto_propDelay_atTop ha0
  rcases lt_trichotomy (lam + delta) 1 with hlt | heq | hgt
  · have hq : |lam| + |delta| < 1 := by
      rwa [abs_of_nonneg hlam, abs_of_nonneg hdelta]
    exact Or.inl ⟨hlt, isGloballyAsymptoticallyStable_linearDelaySeq_zero hcaus htop hq,
      tendsto_zero_linearDelaySeq_of_abs_add_lt_one hcaus htop hq x0⟩
  · exact Or.inr (Or.inl ⟨heq, fun n ↦ linearDelaySeq_eq_const_of_add_eq_one heq hcaus x0 n⟩)
  · exact Or.inr (Or.inr ⟨hgt,
      tendsto_atTop_linearDelaySeq_propDelay ha0 ha1 hlam hdelta hgt hx0⟩)

end QuadrantOne

/-! ### 4. Dominance Instability Regions (`|lam| > 1 + |delta|` and `|delta| > 1 + |lam|`) -/

section DominanceInstability

/-- If `h` is causal and `1 + |delta| < |lam|`, then
`(|lam| - |delta|) ^ n * |x0| ≤ |linearDelaySeq lam delta h x0 n|` for all `n`. -/
theorem pow_mul_abs_le_linearDelaySeq {lam delta : ℝ} {h : ℕ → ℕ} (hh : IsCausalDelay h)
    (hq : 1 + |delta| < |lam|) (x0 : ℝ) (n : ℕ) :
    (|lam| - |delta|) ^ n * |x0| ≤ |linearDelaySeq lam delta h x0 n| := by
  have hq_gt_one : 1 < |lam| - |delta| := by linarith
  have hq_nonneg : 0 ≤ |lam| - |delta| := by linarith
  have hstep_and_mono : ∀ m : ℕ,
      (∀ k : ℕ, k ≤ m →
        |linearDelaySeq lam delta h x0 k| ≤ |linearDelaySeq lam delta h x0 m|) ∧
      (|lam| - |delta|) * |linearDelaySeq lam delta h x0 m| ≤
        |linearDelaySeq lam delta h x0 (m + 1)| := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
        exact le_rfl
      · rw [linearDelaySeq_succ hh, hh.apply_zero, linearDelaySeq_zero]
        have htri : |lam| ≤ |lam + delta| + |delta| := by
          simpa [sub_add_cancel] using abs_add_le (lam + delta) (-delta)
        have hsub : |lam| - |delta| ≤ |lam + delta| := by linarith
        calc
          (|lam| - |delta|) * |x0| ≤ |lam + delta| * |x0| :=
            mul_le_mul_of_nonneg_right hsub (abs_nonneg x0)
          _ = |(lam + delta) * x0| := (abs_mul _ _).symm
          _ = |lam * x0 + delta * x0| := by ring_nf
    | succ m ih =>
      obtain ⟨ih_mono, ih_step⟩ := ih
      have hm_le : |linearDelaySeq lam delta h x0 m| ≤
          |linearDelaySeq lam delta h x0 (m + 1)| :=
        calc
          |linearDelaySeq lam delta h x0 m|
            = 1 * |linearDelaySeq lam delta h x0 m| := (one_mul _).symm
          _ ≤ (|lam| - |delta|) * |linearDelaySeq lam delta h x0 m| :=
            mul_le_mul_of_nonneg_right hq_gt_one.le (abs_nonneg _)
          _ ≤ |linearDelaySeq lam delta h x0 (m + 1)| := ih_step
      have h_mono_succ : ∀ k : ℕ, k ≤ m + 1 →
          |linearDelaySeq lam delta h x0 k| ≤ |linearDelaySeq lam delta h x0 (m + 1)| := by
        intro k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact le_rfl
        · exact (ih_mono k (Nat.lt_succ_iff.mp hlt)).trans hm_le
      refine ⟨h_mono_succ, ?_⟩
      nth_rw 2 [linearDelaySeq_succ hh]
      have htri : |lam * linearDelaySeq lam delta h x0 (m + 1)| ≤
          |lam * linearDelaySeq lam delta h x0 (m + 1) +
              delta * linearDelaySeq lam delta h x0 (h (m + 1))| +
            |delta * linearDelaySeq lam delta h x0 (h (m + 1))| := by
        simpa [add_sub_cancel_right] using
          abs_add_le
            (lam * linearDelaySeq lam delta h x0 (m + 1) +
              delta * linearDelaySeq lam delta h x0 (h (m + 1)))
            (-(delta * linearDelaySeq lam delta h x0 (h (m + 1))))
      rw [abs_mul, abs_mul] at htri
      have h_del : |linearDelaySeq lam delta h x0 (h (m + 1))| ≤
          |linearDelaySeq lam delta h x0 (m + 1)| :=
        h_mono_succ (h (m + 1)) (hh.apply_le (m + 1))
      have h_del_mul : |delta| * |linearDelaySeq lam delta h x0 (h (m + 1))| ≤
          |delta| * |linearDelaySeq lam delta h x0 (m + 1)| :=
        mul_le_mul_of_nonneg_left h_del (abs_nonneg delta)
      nlinarith
  simpa [linearDelaySeq_zero] using
    geom_le hq_nonneg n (fun k _ ↦ (hstep_and_mono k).2)

/-- If `h` is causal, `1 + |delta| < |lam|`, and `x0 ≠ 0`, then `|linearDelaySeq lam delta h x0 n|`
tends to `+∞`. -/
theorem tendsto_atTop_abs_linearDelaySeq_of_abs_gt {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hq : 1 + |delta| < |lam|) {x0 : ℝ} (hx0 : x0 ≠ 0) :
    Tendsto (fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) atTop atTop := by
  have hpow : Tendsto (fun n : ℕ ↦ (|lam| - |delta|) ^ n * |x0|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_mul_const (abs_pos.mpr hx0)
  exact tendsto_atTop_mono (pow_mul_abs_le_linearDelaySeq hh hq x0) hpow

/-- If `h` is causal, `1 + |delta| < |lam|`, and `x0 ≠ 0`, then `|linearDelaySeq lam delta h x0 n|`
is unbounded above. -/
theorem not_bddAbove_abs_linearDelaySeq_of_abs_gt {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hq : 1 + |delta| < |lam|) {x0 : ℝ} (hx0 : x0 ≠ 0) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) := by
  intro hbdd
  exact not_isBoundedUnder_of_tendsto_atTop
    (tendsto_atTop_abs_linearDelaySeq_of_abs_gt hh hq hx0) hbdd.isBoundedUnder_of_range

/-- If `h` is causal and `1 + |delta| < |lam|`, then the zero equilibrium of
`linearDelaySeq lam delta h` is unstable. -/
theorem isUnstable_linearDelaySeq_zero_of_abs_gt {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hq : 1 + |delta| < |lam|) :
    IsUnstable (linearDelaySeq lam delta h) 0 :=
  isUnstable_linearDelaySeq_zero_of_not_bddAbove
    (not_bddAbove_abs_linearDelaySeq_of_abs_gt hh hq one_ne_zero)

private noncomputable def propDelayPreimage (a : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) / a) + 1

private lemma exists_gt_propDelay_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    k < propDelayPreimage a k ∧ propDelay a (propDelayPreimage a k) = k := by
  set n : ℕ := propDelayPreimage a k
  have hk_div : (k : ℝ) ≤ (k : ℝ) / a := by
    rw [le_div_iff₀ ha0]
    exact mul_le_of_le_one_right (Nat.cast_nonneg k) ha1.le
  have hk_lt_n : (k : ℝ) < (n : ℝ) := by
    have hfl : (k : ℝ) / a < (n : ℝ) := by
      simpa [n, propDelayPreimage] using Nat.lt_floor_add_one ((k : ℝ) / a)
    exact hk_div.trans_lt hfl
  have hk_nat : k < n := Nat.cast_lt.mp hk_lt_n
  refine ⟨hk_nat, ?_⟩
  rw [propDelay_apply, Nat.floor_eq_iff (mul_nonneg ha0.le (Nat.cast_nonneg n))]
  constructor
  · have hfl : (k : ℝ) / a < (n : ℝ) := by
      simpa [n, propDelayPreimage] using Nat.lt_floor_add_one ((k : ℝ) / a)
    have hmul := mul_lt_mul_of_pos_left hfl ha0
    rw [mul_div_cancel₀ _ ha0.ne'] at hmul
    exact hmul.le
  · have hfl_le : (Nat.floor ((k : ℝ) / a) : ℝ) ≤ (k : ℝ) / a :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg k) ha0.le)
    have hn_le : (n : ℝ) ≤ (k : ℝ) / a + 1 := by
      simpa [n, propDelayPreimage] using add_le_add_right hfl_le 1
    calc
      a * (n : ℝ) ≤ a * ((k : ℝ) / a + 1) := mul_le_mul_of_nonneg_left hn_le ha0.le
      _ = (k : ℝ) + a := by rw [mul_add, mul_div_cancel₀ _ ha0.ne', mul_one]
      _ < (k : ℝ) + 1 := by linarith

/-- For proportional delay `propDelay a` with `0 < a < 1`, if `1 + |lam| < |delta|` and `x0 ≠ 0`,
then the orbit `linearDelaySeq lam delta (propDelay a) x0` admits a strictly increasing
exponentially growing subsequence. -/
theorem exists_strictMono_unbounded_subseq_propDelay {a lam delta : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq : 1 + |lam| < |delta|) {x0 : ℝ} (hx0 : x0 ≠ 0) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ j : ℕ, (|delta| / (1 + |lam|)) ^ j * |x0| ≤
        |linearDelaySeq lam delta (propDelay a) x0 (k j)|) ∧
      Tendsto (fun j : ℕ ↦ |linearDelaySeq lam delta (propDelay a) x0 (k j)|) atTop atTop := by
  classical
  have hcaus : IsCausalDelay (propDelay a) := isCausalDelay_propDelay ha0.le ha1.le
  let x : ℕ → ℝ := linearDelaySeq lam delta (propDelay a) x0
  let step : ℕ → ℕ := fun m ↦
    let n : ℕ := propDelayPreimage a m
    if |x n| ≤ |x (n + 1)| then n + 1 else n
  let k : ℕ → ℕ := Nat.rec 0 (fun _ m ↦ step m)
  have hk_step : ∀ j : ℕ, k j < k (j + 1) := by
    intro j
    have hgt := (exists_gt_propDelay_eq ha0 ha1 (k j)).1
    change k j < step (k j)
    dsimp only [step]
    split_ifs <;> omega
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ hk_step
  have hden_pos : 0 < 1 + |lam| := by linarith [abs_nonneg lam]
  have hc_nonneg : 0 ≤ |delta| / (1 + |lam|) := div_nonneg (abs_nonneg delta) hden_pos.le
  have hgrowth_step : ∀ j : ℕ,
      (|delta| / (1 + |lam|)) * |x (k j)| ≤ |x (k (j + 1))| := by
    intro j
    let n : ℕ := propDelayPreimage a (k j)
    have hprop : propDelay a n = k j := (exists_gt_propDelay_eq ha0 ha1 (k j)).2
    have hrec : x (n + 1) = lam * x n + delta * x (k j) := by
      dsimp only [x]
      rw [linearDelaySeq_succ hcaus, hprop]
    have hmax : max |x n| |x (n + 1)| = |x (k (j + 1))| := by
      change max |x n| |x (n + 1)| = |x (step (k j))|
      dsimp only [step]
      split_ifs with hle
      · exact max_eq_right hle
      · exact max_eq_left (le_of_not_ge hle)
    have hdelta_eq : delta * x (k j) = x (n + 1) - lam * x n := by linarith
    have hineq : |delta| * |x (k j)| ≤ (1 + |lam|) * |x (k (j + 1))| := by
      calc
        |delta| * |x (k j)| = |delta * x (k j)| := (abs_mul _ _).symm
        _ = |x (n + 1) - lam * x n| := by rw [hdelta_eq]
        _ ≤ |x (n + 1)| + |lam * x n| := abs_sub _ _
        _ = |x (n + 1)| + |lam| * |x n| := by rw [abs_mul]
        _ ≤ max |x n| |x (n + 1)| + |lam| * max |x n| |x (n + 1)| := by
          gcongr
          · exact le_max_right _ _
          · exact le_max_left _ _
        _ = (1 + |lam|) * |x (k (j + 1))| := by rw [hmax]; ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    linarith
  have hgeom : ∀ j : ℕ, (|delta| / (1 + |lam|)) ^ j * |x0| ≤ |x (k j)| := by
    intro j
    simpa [k, x, linearDelaySeq_zero] using
      geom_le (u := fun i ↦ |x (k i)|) hc_nonneg j (fun i _ ↦ hgrowth_step i)
  have hc_gt_one : 1 < |delta| / (1 + |lam|) := (one_lt_div hden_pos).mpr hq
  have hpow : Tendsto (fun j : ℕ ↦ (|delta| / (1 + |lam|)) ^ j * |x0|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hc_gt_one).atTop_mul_const (abs_pos.mpr hx0)
  exact ⟨k, hk_strict, hgeom, tendsto_atTop_mono hgeom hpow⟩

/-- For proportional delay `propDelay a` with `0 < a < 1`, if `1 + |lam| < |delta|` and `x0 ≠ 0`,
then `|linearDelaySeq lam delta (propDelay a) x0 n|` is unbounded above. -/
theorem not_bddAbove_abs_linearDelaySeq_propDelay {a lam delta : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq : 1 + |lam| < |delta|) {x0 : ℝ} (hx0 : x0 ≠ 0) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta (propDelay a) x0 n|) := by
  intro ⟨M, hM⟩
  obtain ⟨k, _, _, hlim⟩ := exists_strictMono_unbounded_subseq_propDelay ha0 ha1 hq hx0
  have hsub_bdd :
      BddAbove (Set.range fun j : ℕ ↦ |linearDelaySeq lam delta (propDelay a) x0 (k j)|) :=
    ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨k j, rfl⟩⟩
  exact not_isBoundedUnder_of_tendsto_atTop hlim hsub_bdd.isBoundedUnder_of_range

/-- For proportional delay `propDelay a` with `0 < a < 1`, if `1 + |lam| < |delta|`, then the
zero equilibrium of `linearDelaySeq lam delta (propDelay a)` is unstable. -/
theorem isUnstable_linearDelaySeq_zero_propDelay {a lam delta : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq : 1 + |lam| < |delta|) :
    IsUnstable (linearDelaySeq lam delta (propDelay a)) 0 :=
  isUnstable_linearDelaySeq_zero_of_not_bddAbove
    (not_bddAbove_abs_linearDelaySeq_propDelay ha0 ha1 hq one_ne_zero)

end DominanceInstability

/-! ### 5. Quadrant II and III Instability Regions -/

section QuadrantTwoThree

/-- In Quadrant II (`lam < 0`, `0 < delta`), the upper region `1 - lam < delta` is unstable for
the proportional delay `propDelay a` (`0 < a < 1`). -/
theorem isUnstable_linearDelaySeq_zero_quadII_upper {a lam delta : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam < 0) (hdelta : 0 < delta) (hbound : 1 - lam < delta) :
    IsUnstable (linearDelaySeq lam delta (propDelay a)) 0 := by
  have hq : 1 + |lam| < |delta| := by
    rwa [abs_of_neg hlam, abs_of_pos hdelta, ← sub_eq_add_neg]
  exact isUnstable_linearDelaySeq_zero_propDelay ha0 ha1 hq

/-- In Quadrant II (`lam < 0`, `0 < delta`), the region `delta < -1 - lam` is unstable for every
causal delay `h`. -/
theorem isUnstable_linearDelaySeq_zero_quadII_lower {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hlam : lam < 0) (hdelta : 0 < delta) (hbound : delta < -1 - lam) :
    IsUnstable (linearDelaySeq lam delta h) 0 := by
  have hq : 1 + |delta| < |lam| := by
    rw [abs_of_pos hdelta, abs_of_neg hlam]
    linarith
  exact isUnstable_linearDelaySeq_zero_of_abs_gt hh hq

/-- In Quadrant III (`lam < 0`, `delta < 0`), the upper region `1 + lam < delta` is unstable for
every causal delay `h`. -/
theorem isUnstable_linearDelaySeq_zero_quadIII_upper {lam delta : ℝ} {h : ℕ → ℕ}
    (hh : IsCausalDelay h) (hlam : lam < 0) (hdelta : delta < 0) (hbound : 1 + lam < delta) :
    IsUnstable (linearDelaySeq lam delta h) 0 := by
  have hq : 1 + |delta| < |lam| := by
    rw [abs_of_neg hdelta, abs_of_neg hlam]
    linarith
  exact isUnstable_linearDelaySeq_zero_of_abs_gt hh hq

/-- In Quadrant III (`lam < 0`, `delta < 0`), the lower region `delta < lam - 1` is unstable for
the proportional delay `propDelay a` (`0 < a < 1`). -/
theorem isUnstable_linearDelaySeq_zero_quadIII_lower {a lam delta : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hlam : lam < 0) (hdelta : delta < 0) (hbound : delta < lam - 1) :
    IsUnstable (linearDelaySeq lam delta (propDelay a)) 0 := by
  have hq : 1 + |lam| < |delta| := by
    rw [abs_of_neg hlam, abs_of_neg hdelta]
    linarith
  exact isUnstable_linearDelaySeq_zero_propDelay ha0 ha1 hq

/-- For proportional delay `propDelay a` (`0 < a < 1`), instability holds throughout `lam ≤ 0` and
`delta < lam - 1`. -/
theorem isUnstable_linearDelaySeq_zero_quadIII_nonpos_propDelay {a lam delta : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hlam : lam ≤ 0) (hbound : delta < lam - 1) :
    IsUnstable (linearDelaySeq lam delta (propDelay a)) 0 := by
  have hdelta : delta < 0 := by linarith
  have hq : 1 + |lam| < |delta| := by
    rw [abs_of_nonpos hlam, abs_of_neg hdelta]
    linarith
  exact isUnstable_linearDelaySeq_zero_propDelay ha0 ha1 hq

end QuadrantTwoThree

/-! ### 6. Trajectory Regime Trichotomy and Reduction to `x0 = 1` -/

section TrajectoryClassification

/-- Every orbit of `linearDelaySeq lam delta h x0` falls into one of three regimes: asymptotic
decay to `0`, bounded nonconvergence, or unbounded magnitude. -/
theorem linearDelaySeq_trichotomy (lam delta : ℝ) (h : ℕ → ℕ) (x0 : ℝ) :
    Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0) ∨
      (BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) ∧
        ¬ Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0)) ∨
      ¬ BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) := by
  by_cases hlim : Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0)
  · exact Or.inl hlim
  · by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|)
    · exact Or.inr (Or.inl ⟨hbdd, hlim⟩)
    · exact Or.inr (Or.inr hbdd)

/-- For any nonzero initial value `x0`, convergence of `linearDelaySeq lam delta h x0` to `0` is
equivalent to convergence from `x0 = 1`. -/
theorem tendsto_zero_linearDelaySeq_iff_one (lam delta : ℝ) (h : ℕ → ℕ) {x0 : ℝ}
    (hx0 : x0 ≠ 0) :
    Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0) ↔
      Tendsto (linearDelaySeq lam delta h 1) atTop (𝓝 0) := by
  have hscale : linearDelaySeq lam delta h x0 =
      fun n : ℕ ↦ x0 * linearDelaySeq lam delta h 1 n := by
    ext n
    simpa only [mul_one] using linearDelaySeq_smul lam delta h x0 1 n
  rw [hscale]
  constructor
  · intro hlim
    have hinv := (tendsto_const_nhds (x := x0⁻¹)).mul hlim
    rw [mul_zero] at hinv
    refine hinv.congr (fun n ↦ ?_)
    rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · intro hlim
    have hmul := (tendsto_const_nhds (x := x0)).mul hlim
    rwa [mul_zero] at hmul

/-- For any nonzero initial value `x0`, boundedness in magnitude of `linearDelaySeq lam delta h x0`
is equivalent to boundedness from `x0 = 1`. -/
theorem bddAbove_abs_linearDelaySeq_iff_one (lam delta : ℝ) (h : ℕ → ℕ) {x0 : ℝ}
    (hx0 : x0 ≠ 0) :
    BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) ↔
      BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h 1 n|) := by
  have hscale : ∀ n : ℕ,
      |linearDelaySeq lam delta h x0 n| = |x0| * |linearDelaySeq lam delta h 1 n| := by
    intro n
    rw [← abs_mul, ← linearDelaySeq_smul lam delta h x0 1 n, mul_one]
  have hx0_pos : 0 < |x0| := abs_pos.mpr hx0
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M / |x0|, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [le_div_iff₀' hx0_pos, ← hscale n]
    exact hM ⟨n, rfl⟩
  · rintro ⟨M, hM⟩
    refine ⟨|x0| * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hscale n]
    exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) hx0_pos.le

/-- For any nonzero initial value `x0`, each of the three asymptotic regimes (decay to `0`,
bounded nonconvergence, and unboundedness) is equivalent to the corresponding regime for
`x0 = 1`. -/
theorem linearDelaySeq_trichotomy_iff_one (lam delta : ℝ) (h : ℕ → ℕ) {x0 : ℝ}
    (hx0 : x0 ≠ 0) :
    (Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0) ↔
        Tendsto (linearDelaySeq lam delta h 1) atTop (𝓝 0)) ∧
      ((BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) ∧
          ¬ Tendsto (linearDelaySeq lam delta h x0) atTop (𝓝 0)) ↔
        (BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h 1 n|) ∧
          ¬ Tendsto (linearDelaySeq lam delta h 1) atTop (𝓝 0))) ∧
      (¬ BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h x0 n|) ↔
        ¬ BddAbove (Set.range fun n : ℕ ↦ |linearDelaySeq lam delta h 1 n|)) := by
  have h1 := tendsto_zero_linearDelaySeq_iff_one lam delta h hx0
  have h2 := bddAbove_abs_linearDelaySeq_iff_one lam delta h hx0
  exact ⟨h1, and_congr h2 (not_congr h1), not_congr h2⟩

end TrajectoryClassification

end Dynamics.Pantograph
