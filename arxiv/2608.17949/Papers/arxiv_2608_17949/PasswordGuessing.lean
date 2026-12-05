module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adway Girish, Andreina Patrizia Motter, and Emre Telatar, "Tail Exponents of Conditional Guesswork
via the Method of Types", arXiv:2608.17949 (v1), https://arxiv.org/abs/2608.17949. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_17949.ConditionalExponent
public import Papers.arxiv_2608_17949.PasswordModel

import Mathlib.Topology.Order.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Application to Brute-Force Password Guessing with Side Information

Direct instantiation of Theorem 2 (`ConditionalExponent`) on the Zipf source and $m$-ary erasure
channel model (`PasswordModel`) from Section 4 ("Application to password guessing") of
Girish–Motter–Telatar (`arXiv:2608.17949v1`), proving:
1. Direct Theorem 2 asymptotic tail-exponent limits (`thm2_zipfErasureJointPMF_gt_tendsto_exp`,
   `thm2_zipfErasureJointPMF_lt_tendsto_exp`, and unique-$\lambda$ forms) on
   `zipfErasureJointPMF m s ε` for $m \ge 2$, $s > 0$, $\epsilon \in (0, 1)$, and
   $h \in (0, \log_2 m)$.
2. Operational lockout upper bounds for arbitrary sub-exponential attempt budgets
   $t_n \le 2^{(n + 1)\eta}$ (`condGuessworkProbLt`, `password_lockout_eventually_lt`,
   `zipfErasure_lockout_eventually_lt`), together with the concrete Section 4 benchmark
   ($m = 100$, $s = 4/5$, $\epsilon = 1/2$, $\delta = 10^{-6}$, $E \in (0.83, 0.84)$,
   $\lceil \log_2(10^6) / E \rceil = 24$) and a joint non-vacuity witness
   (`passwordGuessing_nonvacuous_witness`).
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_17949

/-! ### 1. General Sub-Exponential Lockout Bounds via Theorem 2 -/

section LockoutBounds

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite-$n$ conditional guessing probability $\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < t\}$
within an arbitrary attempt budget `t : ℝ`. -/
def condGuessworkProbLt {n : ℕ} (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (t : ℝ) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter
      (fun z : Fin n → α × β ↦
        (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ) < t),
    (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal

/-- Definitional unfolding of `condGuessworkProbLt`. -/
lemma condGuessworkProbLt_def {n : ℕ} (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (t : ℝ) :
    condGuessworkProbLt P_XY G t = by
      classical
      exact ∑ z ∈ Finset.univ.filter
          (fun z : Fin n → α × β ↦
            (G (fun i ↦ (z i).1) (fun i ↦ (z i).2) : ℝ) < t),
        (PMF.pi (fun _ : Fin n ↦ P_XY) z).toReal := by rfl

/-- Monotonicity of `condGuessworkProbLt` with respect to the attempt budget `t`. -/
theorem condGuessworkProbLt_mono {n : ℕ} (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    condGuessworkProbLt P_XY G t₁ ≤ condGuessworkProbLt P_XY G t₂ := by
  classical
  rw [condGuessworkProbLt_def, condGuessworkProbLt_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans_le ht⟩)
    fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- For $t \le 2^{n \eta}$, $\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < t\} \le
\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < 2^{n \eta}\}$. -/
theorem condGuessworkProbLt_le_condGuessworkTailLt {n : ℕ} (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) {t η : ℝ} (ht : t ≤ (2 : ℝ) ^ ((n : ℝ) * η)) :
    condGuessworkProbLt P_XY G t ≤ condGuessworkTailLt P_XY G η := by
  simpa only [condGuessworkProbLt_def, condGuessworkTailLt_def] using
    condGuessworkProbLt_mono P_XY G ht

/-- Nonnegativity of `condGuessworkProbLt`. -/
theorem condGuessworkProbLt_nonneg {n : ℕ} (P_XY : PMF (α × β))
    (G : (Fin n → α) → (Fin n → β) → ℕ) (t : ℝ) :
    0 ≤ condGuessworkProbLt P_XY G t := by
  classical
  rw [condGuessworkProbLt_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- **Asymptotic lockout bound via Theorem 2**: for any source `P_XY` with full $Y$-marginal
support and unique conditional maximizers, any rate
$\eta \in (0, \max_y \log_2 |\supp W(\cdot|y)|)$, any attempt budget sequence $t_n$ eventually
at most $2^{(n + 1)\eta}$, and any exponent $E' < e_{X \mid Y}^{<}(\eta)$, eventually
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < t_n\} < 2^{-(n + 1) E'}$. -/
theorem password_lockout_eventually_lt [Nonempty α] [Nonempty β]
    (P_XY : PMF (α × β)) (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
    (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
    {η E' : ℝ} (hη0 : 0 < η) (hη1 : η < maxFiberLogSupportCard (condXGivenYPMF P_XY))
    (hE' : E' < condGuessworkExpLt P_XY η)
    (t : ℕ → ℝ) (ht : ∀ᶠ n : ℕ in atTop, t n ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * η))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    ∀ᶠ n : ℕ in atTop,
      condGuessworkProbLt P_XY (G n) (t n) < (2 : ℝ) ^ (-((n + 1 : ℝ)) * E') := by
  have hlim := thm2_condGuesswork_lt_tendsto_exp P_XY hPY huniq hη0 hη1 G hG
  filter_upwards [ht, hlim.eventually (Ioi_mem_nhds hE')] with n htn hrate
  refine (condGuessworkProbLt_le_condGuessworkTailLt P_XY (G n) htn).trans_lt ?_
  set p := condGuessworkTailLt P_XY (G n) η
  rcases eq_or_lt_of_le (show 0 ≤ p from condGuessworkTailLt_nonneg P_XY (G n) η) with hp0 | hp_pos
  · rw [← hp0]; exact Real.rpow_pos_of_pos zero_lt_two _
  · have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hmul : (n + 1 : ℝ) * E' < -Real.logb 2 p := by
      have h1 := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hrate) hn_pos
      have h2 : (n + 1 : ℝ) * (-(1 / (n + 1 : ℝ)) * Real.logb 2 p) = -Real.logb 2 p := by
        field_simp [hn_pos.ne']
      linarith
    have hlog : Real.logb 2 p < -((n + 1 : ℝ)) * E' := by linarith
    have hrpow := (Real.rpow_lt_rpow_left_iff one_lt_two).mpr hlog
    rwa [Real.rpow_logb zero_lt_two one_lt_two.ne' hp_pos] at hrpow

/-- **Target-probability lockout bound**: under the hypotheses of `password_lockout_eventually_lt`
with $0 < E' < e_{X \mid Y}^{<}(\eta)$ and any target failure probability $\delta > 0$, eventually
for all sufficiently large blocklengths $n$ (in particular once $n + 1 > \log_2(1/\delta)/E'$),
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < t_n\} < \delta$. -/
theorem password_lockout_eventually_lt_delta [Nonempty α] [Nonempty β]
    (P_XY : PMF (α × β)) (hPY : ∀ y : β, P_XY.map Prod.snd y ≠ 0)
    (huniq : ∀ y : β, ∃ x₀ : α, ∀ x ≠ x₀, condXGivenYPMF P_XY y x < condXGivenYPMF P_XY y x₀)
    {η E' δ : ℝ} (hη0 : 0 < η) (hη1 : η < maxFiberLogSupportCard (condXGivenYPMF P_XY))
    (hE'0 : 0 < E') (hE' : E' < condGuessworkExpLt P_XY η) (hδ0 : 0 < δ)
    (t : ℕ → ℝ) (ht : ∀ᶠ n : ℕ in atTop, t n ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * η))
    (G : ∀ n : ℕ, (Fin (n + 1) → α) → (Fin (n + 1) → β) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) :
    ∀ᶠ n : ℕ in atTop, condGuessworkProbLt P_XY (G n) (t n) < δ := by
  have hlarge : ∀ᶠ n : ℕ in atTop, Real.logb 2 (1 / δ) / E' < (n + 1 : ℝ) := by
    have htend : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    exact htend.eventually (Ioi_mem_atTop _)
  filter_upwards [password_lockout_eventually_lt P_XY hPY huniq hη0 hη1 hE' t ht G hG,
    hlarge] with n hlt hdiv
  exact hlt.trans (rpow_neg_mul_lt_of_div_lt hδ0 hE'0 hdiv)

end LockoutBounds

/-! ### 2. Direct Theorem 2 Instantiation on the Zipf–Erasure Password Model -/

section ZipfErasureTheorem2

/-- **Theorem 2 (Upper tail) instantiated on the Zipf–erasure password model**: for alphabet size
$m \ge 2$, Zipf parameter $s > 0$, erasure probability $\epsilon \in (0, 1)$, and
$h \in (0, \log_2 m)$, there is a unique $\lambda > 0$ solving
$H_{Q_{Y,\lambda} P_{X \mid Y}^{(\lambda)}}(X \mid Y) = h$ and the upper-tail log-rate converges to
$D(Q_{Y,\lambda} P_{X \mid Y}^{(\lambda)} \Vert P_{XY}) \cdot \mathbf{1}\{H(X \mid Y) < h\}$. -/
theorem thm2_zipfErasureJointPMF_gt_existsUnique_tendsto (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    {s ε h : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1) (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 m)
    (G : ∀ n : ℕ, (Fin (n + 1) → Fin m) → (Fin (n + 1) → Option (Fin m)) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1)
      (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) (G n)) :
    let P_XY := zipfErasureJointPMF m s ε hε0.le hε1.le
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd)
      (condXGivenYPMF P_XY) lam) = h ∧ Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (condGuessworkTailGt P_XY (G n) h)) atTop (nhds (if condEntropy2 P_XY < h then
          pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0)) :=
  thm2_condGuesswork_gt_existsUnique_tendsto (zipfErasureJointPMF m s ε hε0.le hε1.le)
    (map_snd_zipfErasureJointPMF_ne_zero m s hε0 hε1)
    (fun y ↦ ⟨zipfErasureCondMax m y,
      fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩)
    hh0 (by rwa [maxFiberLogSupportCard_zipfErasureJointPMF m hm s hε0 hε1]) G hG

/-- **Theorem 2 (Lower tail) instantiated on the Zipf–erasure password model**: for $m \ge 2$,
$s > 0$, $\epsilon \in (0, 1)$, and $h \in (0, \log_2 m)$, there is a unique $\lambda > 0$ solving
$H_{Q_{Y,\lambda} P_{X \mid Y}^{(\lambda)}}(X \mid Y) = h$ and the lower-tail log-rate converges to
$D(Q_{Y,\lambda} P_{X \mid Y}^{(\lambda)} \Vert P_{XY}) \cdot \mathbf{1}\{h < H(X \mid Y)\}$. -/
theorem thm2_zipfErasureJointPMF_lt_existsUnique_tendsto (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    {s ε h : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1) (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 m)
    (G : ∀ n : ℕ, (Fin (n + 1) → Fin m) → (Fin (n + 1) → Option (Fin m)) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1)
      (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) (G n)) :
    let P_XY := zipfErasureJointPMF m s ε hε0.le hε1.le
    ∃! lam : ℝ, 0 < lam ∧ condEntropy2 (jointTiltedPMF (P_XY.map Prod.snd)
      (condXGivenYPMF P_XY) lam) = h ∧ Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (condGuessworkTailLt P_XY (G n) h)) atTop (nhds (if h < condEntropy2 P_XY then
          pmfKLDiv2 (jointTiltedPMF (P_XY.map Prod.snd) (condXGivenYPMF P_XY) lam) P_XY else 0)) :=
  thm2_condGuesswork_lt_existsUnique_tendsto (zipfErasureJointPMF m s ε hε0.le hε1.le)
    (map_snd_zipfErasureJointPMF_ne_zero m s hε0 hε1)
    (fun y ↦ ⟨zipfErasureCondMax m y,
      fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩)
    hh0 (by rwa [maxFiberLogSupportCard_zipfErasureJointPMF m hm s hε0 hε1]) G hG

/-- Direct Theorem 2 upper-tail variational exponent limit for `zipfErasureJointPMF`. -/
theorem thm2_zipfErasureJointPMF_gt_tendsto_exp (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    {s ε h : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1) (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 m)
    (G : ∀ n : ℕ, (Fin (n + 1) → Fin m) → (Fin (n + 1) → Option (Fin m)) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1)
      (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (condGuessworkTailGt (zipfErasureJointPMF m s ε hε0.le hε1.le) (G n) h))
      atTop (nhds (condGuessworkExpGt (zipfErasureJointPMF m s ε hε0.le hε1.le) h)) :=
  thm2_condGuesswork_gt_tendsto_exp (zipfErasureJointPMF m s ε hε0.le hε1.le)
    (map_snd_zipfErasureJointPMF_ne_zero m s hε0 hε1)
    (fun y ↦ ⟨zipfErasureCondMax m y,
      fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩)
    hh0 (by rwa [maxFiberLogSupportCard_zipfErasureJointPMF m hm s hε0 hε1]) G hG

/-- Direct Theorem 2 lower-tail variational exponent limit for `zipfErasureJointPMF`. -/
theorem thm2_zipfErasureJointPMF_lt_tendsto_exp (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    {s ε h : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1) (hh0 : 0 < h)
    (hh1 : h < Real.logb 2 m)
    (G : ∀ n : ℕ, (Fin (n + 1) → Fin m) → (Fin (n + 1) → Option (Fin m)) → ℕ)
    (hG : ∀ n, IsOptimalCondGuesswork (n + 1)
      (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) (G n)) :
    Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) *
        Real.logb 2 (condGuessworkTailLt (zipfErasureJointPMF m s ε hε0.le hε1.le) (G n) h))
      atTop (nhds (condGuessworkExpLt (zipfErasureJointPMF m s ε hε0.le hε1.le) h)) :=
  thm2_condGuesswork_lt_tendsto_exp (zipfErasureJointPMF m s ε hε0.le hε1.le)
    (map_snd_zipfErasureJointPMF_ne_zero m s hε0 hε1)
    (fun y ↦ ⟨zipfErasureCondMax m y,
      fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩)
    hh0 (by rwa [maxFiberLogSupportCard_zipfErasureJointPMF m hm s hε0 hε1]) G hG

/-- **Zipf–erasure small-rate lockout bound**: for any exponent $E'$ strictly below the closed-form
conditional min-entropy $-\log_2((1 - \epsilon) + \epsilon / \sum_{i=1}^m i^{-s})$, there exists
a positive threshold rate $\eta \in (0, \log_2 m)$ such that for every attempt budget $t_n$
eventually at most $2^{(n + 1)\eta}$ and every optimal conditional guesswork $G$, eventually
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < t_n\} < 2^{-(n + 1) E'}$. -/
theorem zipfErasure_lockout_eventually_lt (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    {s ε E' : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE' : E' < -Real.logb 2 ((1 - ε) + ε / zipfPartition m s)) :
    ∃ η : ℝ, 0 < η ∧ η < Real.logb 2 m ∧
      E' < condGuessworkExpLt (zipfErasureJointPMF m s ε hε0.le hε1.le) η ∧
      ∀ (t : ℕ → ℝ), (∀ᶠ n : ℕ in atTop, t n ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * η)) →
      ∀ (G : ∀ n : ℕ, (Fin (n + 1) → Fin m) → (Fin (n + 1) → Option (Fin m)) → ℕ),
        (∀ n, IsOptimalCondGuesswork (n + 1)
          (condXGivenYPMF (zipfErasureJointPMF m s ε hε0.le hε1.le)) (G n)) →
        ∀ᶠ n : ℕ in atTop,
          condGuessworkProbLt (zipfErasureJointPMF m s ε hε0.le hε1.le) (G n) (t n) <
            (2 : ℝ) ^ (-((n + 1 : ℝ)) * E') := by
  have hlim := tendsto_condGuessworkExpLt_zipfErasureJointPMF_nhdsWithin_zero m hm hs hε0 hε1
  have hlogm_pos : 0 < Real.logb 2 m :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < m))
  have hIio : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0), η < Real.logb 2 m :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hlogm_pos)
  have hev : ∀ᶠ η : ℝ in nhdsWithin 0 (Set.Ioi 0),
      η < Real.logb 2 m ∧ E' < condGuessworkExpLt (zipfErasureJointPMF m s ε hε0.le hε1.le) η :=
    hIio.and (hlim.eventually (Ioi_mem_nhds hE'))
  obtain ⟨η, ⟨hη_lt, hE'_lt⟩, hη_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨η, hη_pos, hη_lt, hE'_lt, fun t ht G hG ↦
    password_lockout_eventually_lt (zipfErasureJointPMF m s ε hε0.le hε1.le)
      (map_snd_zipfErasureJointPMF_ne_zero m s hε0 hε1)
      (fun y ↦ ⟨zipfErasureCondMax m y,
        fun _ hx ↦ condXGivenYPMF_zipfErasureJointPMF_lt_of_ne m hs hε0 hε1 y hx⟩)
      hη_pos (by rwa [maxFiberLogSupportCard_zipfErasureJointPMF m hm s hε0 hε1])
      hE'_lt t ht G hG⟩

/-- **Concrete Section 4 benchmark lockout theorem**: for $m = 100$, $s = 4/5$, $\epsilon = 1/2$,
the asymptotic small-rate exponent satisfies $0.83 < E < 0.84$, the lockout sample-complexity
ceiling is $\lceil \log_2(10^6) / E \rceil = 24$ with $2^{-24 E} < 10^{-6}$, and there is a rate
$\eta \in (0, \log_2 100)$ such that for any sub-exponential attempt budget
$t_n \le 2^{(n + 1)\eta}$ (in particular any constant budget $t_n = C$), eventually
$\Pr\{G(\boldsymbol{X} \mid \boldsymbol{Y}) < t_n\} < 2^{-(n + 1) \cdot 0.83}$. -/
theorem passwordBenchmark_lockout_theorem :
    let P_XY := zipfErasureJointPMF 100 (4 / 5 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (83 / 100 : ℝ) < passwordBenchmarkExp ∧
      passwordBenchmarkExp < (84 / 100 : ℝ) ∧
      Nat.ceil (Real.logb 2 ((10 : ℝ) ^ (6 : ℕ)) / passwordBenchmarkExp) = 24 ∧
      (2 : ℝ) ^ (-(24 : ℝ) * passwordBenchmarkExp) < (10 : ℝ) ^ (-6 : ℝ) ∧
      Tendsto (fun η : ℝ ↦ condGuessworkExpLt P_XY η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds passwordBenchmarkExp) ∧
      ∃ η : ℝ, 0 < η ∧ η < Real.logb 2 (100 : ℕ) ∧
        ∀ (t : ℕ → ℝ), (∀ᶠ n : ℕ in atTop, t n ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * η)) →
        ∀ (G : ∀ n : ℕ, (Fin (n + 1) → Fin 100) → (Fin (n + 1) → Option (Fin 100)) → ℕ),
          (∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) →
          ∀ᶠ n : ℕ in atTop,
            condGuessworkProbLt P_XY (G n) (t n) < (2 : ℝ) ^ (-((n + 1 : ℝ)) * (83 / 100 : ℝ)) := by
  dsimp only
  refine ⟨passwordBenchmarkExp_gt, passwordBenchmarkExp_lt, nat_ceil_passwordBenchmark_eq_24,
    rpow_neg_mul_24_passwordBenchmarkExp_lt, ?_, ?_⟩
  · rw [passwordBenchmarkExp_def]
    exact tendsto_condGuessworkExpLt_zipfErasureJointPMF_nhdsWithin_zero 100 (by norm_num)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  · obtain ⟨η, hη0, hη1, _, hlock⟩ := zipfErasure_lockout_eventually_lt 100 (by norm_num)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by
        rw [← passwordBenchmarkExp_def]; exact passwordBenchmarkExp_gt)
    exact ⟨η, hη0, hη1, hlock⟩

/-- **Non-vacuity witness for Section 4**: exhibits the concrete benchmark Zipf–erasure joint
distribution on `Fin 100 × Option (Fin 100)`, a canonical optimal conditional guesswork sequence
`G`, and a constant attempt budget $t_n = 10$ jointly satisfying all hypotheses and conclusions of
Theorem 2 and the benchmark lockout theorem. -/
theorem passwordGuessing_nonvacuous_witness :
    ∃ (G : ∀ n : ℕ, (Fin (n + 1) → Fin 100) → (Fin (n + 1) → Option (Fin 100)) → ℕ)
      (η : ℝ),
      let P_XY := zipfErasureJointPMF 100 (4 / 5 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
      (∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n)) ∧
      0 < η ∧ η < Real.logb 2 (100 : ℕ) ∧
      Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ)) * Real.logb 2 (condGuessworkTailLt P_XY (G n) η))
        atTop (nhds (condGuessworkExpLt P_XY η)) ∧
      ∀ᶠ n : ℕ in atTop,
        condGuessworkProbLt P_XY (G n) (10 : ℝ) < (2 : ℝ) ^ (-((n + 1 : ℝ)) * (83 / 100 : ℝ)) := by
  let P_XY := zipfErasureJointPMF 100 (4 / 5 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  let G : ∀ n : ℕ, (Fin (n + 1) → Fin 100) → (Fin (n + 1) → Option (Fin 100)) → ℕ :=
    fun n ↦ optimalCondGuesswork (n + 1) (condXGivenYPMF P_XY)
  have hG : ∀ n, IsOptimalCondGuesswork (n + 1) (condXGivenYPMF P_XY) (G n) :=
    fun n ↦ isOptimalCondGuesswork_optimalCondGuesswork (n + 1) (condXGivenYPMF P_XY)
  obtain ⟨_, _, _, _, _, η, hη0, hη1, hlock⟩ := passwordBenchmark_lockout_theorem
  have ht : ∀ᶠ n : ℕ in atTop, (10 : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * η) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * η)) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) one_lt_two).comp
        (((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).atTop_mul_const
          hη0)
    exact hpow.eventually (Ici_mem_atTop (10 : ℝ))
  exact ⟨G, η, hG, hη0, hη1,
    thm2_zipfErasureJointPMF_lt_tendsto_exp 100 (by norm_num)
      (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hη0 hη1 G hG,
    hlock (fun _ ↦ (10 : ℝ)) ht G hG⟩

end ZipfErasureTheorem2

end Papers.arxiv_2608_17949

end
