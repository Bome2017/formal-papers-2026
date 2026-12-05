module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Explicit Entropic
   Constructions for Coverage, Facility Location, and Graph Cuts", arXiv:2601.12724 (v1),
   https://arxiv.org/abs/2601.12724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12724.Truncation
public import Papers.arxiv_2601_12724.CoverageFacility
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Concave-over-Modular Functions and Saturated Coverage (Sections VI–VII)

This module formalizes Theorems 4 and 5 of Rishabh Iyer, *"Explicit Entropic Constructions for
Coverage, Facility Location, and Graph Cuts"* (`arXiv:2601.12724v1`):

* **Section VI, Theorem 4**:
  discrete differences `discreteFirstDiff`, `discreteSecondDiff`, finite-horizon truncation mixture
  coefficients `truncationMixtureCoeff`, the unconditional finite-horizon identity
  `eq_sum_truncationMixtureCoeff_mul_min` on $0 \le x \le T$, the exact partial-sum remainder
  `sum_Icc_discreteSecondDiff_mul_min`, the repaired infinite-series identity
  `eq_tsum_discreteSecondDiff_mul_min` under $\lim_{t \to \infty} \Delta g(t) = 0$, the
  unbounded-horizon counterexample `not_exists_nonneg_tsum_min_eq_id` for $g(x) = x$ together with
  its standing-hypothesis witness `id_satisfies_concaveOverModular_hypotheses`, and the entropic /
  almost-entropic / polymatroid realization of `concaveOverModularSetFn g w`
  (`isScaledEntropicRank_concaveOverModularSetFn_of_scale`,
  `isScaledEntropicRank_concaveOverModularSetFn_rat`,
  `isScaledEntropicRank_concaveOverModularSetFn_nat`,
  `isAlmostEntropic_concaveOverModularSetFn`,
  `isPolymatroidRank_concaveOverModularSetFn`).
* **Section VII, Theorem 5**:
  saturated coverage $f_{\mathrm{sat}}(A) = \min(\sum_{u \in \bigcup_{i \in A} U_i} w_u, \kappa)$
  (`saturatedCoverageSetFn`) built on `InformationTheory.setCoverFn`, its scaled entropic
  realization for integer and compatibly scaled weights
  (`exists_saturatedCoverageSetFn_nat_entropic`,
  `isScaledEntropicRank_saturatedCoverageSetFn_nat`,
  `isScaledEntropicRank_saturatedCoverageSetFn_of_scale`), its unconditional almost-entropic
  realization for arbitrary nonnegative real weights and threshold
  (`isAlmostEntropic_saturatedCoverageSetFn`), and its polymatroid rank property
  (`isPolymatroidRank_saturatedCoverageSetFn`).
-/

public section

namespace Papers.arxiv_2601_12724

open InformationTheory PaperLib.InformationTheory

/-! ### Section VI (continued): Concave-over-Modular Functions (Theorem 4) -/

section ConcaveOverModular

/-- Discrete first difference $\Delta g(t) := g(t) - g(t - 1)$ for $t \in \mathbb{N}$. -/
def discreteFirstDiff (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  g t - g (t - 1)

/-- Definitional unfolding of `discreteFirstDiff`. -/
lemma discreteFirstDiff_def (g : ℕ → ℝ) (t : ℕ) :
    discreteFirstDiff g t = g t - g (t - 1) := by rfl

/-- For `t = n + 1`, `discreteFirstDiff g (n + 1) = g (n + 1) - g n`. -/
@[simp] lemma discreteFirstDiff_succ (g : ℕ → ℝ) (n : ℕ) :
    discreteFirstDiff g (n + 1) = g (n + 1) - g n := by rfl

/-- A function $g : \mathbb{N} \to \mathbb{R}$ is *discrete-concave* if its first differences are
nonincreasing: $g(t + 1) - g(t) \le g(t) - g(t - 1)$ for all $t \ge 1$. -/
def IsDiscreteConcave (g : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → discreteFirstDiff g (t + 1) ≤ discreteFirstDiff g t

/-- Definitional unfolding of `IsDiscreteConcave`. -/
lemma isDiscreteConcave_def (g : ℕ → ℝ) :
    IsDiscreteConcave g =
      (∀ t : ℕ, 1 ≤ t → discreteFirstDiff g (t + 1) ≤ discreteFirstDiff g t) := by rfl

/-- When $g : \mathbb{N} \to \mathbb{R}$ is nondecreasing (`Monotone g`), every first difference
$\Delta g(t)$ is nonnegative. -/
theorem discreteFirstDiff_nonneg {g : ℕ → ℝ} (hg : Monotone g) (t : ℕ) :
    0 ≤ discreteFirstDiff g t :=
  sub_nonneg.mpr (hg (Nat.sub_le t 1))

/-- Discrete second difference $c_t := \Delta g(t) - \Delta g(t + 1)$. -/
def discreteSecondDiff (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  discreteFirstDiff g t - discreteFirstDiff g (t + 1)

/-- Definitional unfolding of `discreteSecondDiff`. -/
lemma discreteSecondDiff_def (g : ℕ → ℝ) (t : ℕ) :
    discreteSecondDiff g t = discreteFirstDiff g t - discreteFirstDiff g (t + 1) := by rfl

/-- For a discrete-concave function $g : \mathbb{N} \to \mathbb{R}$ and $t \ge 1$,
$c_t = \Delta g(t) - \Delta g(t + 1) \ge 0$. -/
theorem discreteSecondDiff_nonneg {g : ℕ → ℝ} (hconc : IsDiscreteConcave g) {t : ℕ}
    (ht : 1 ≤ t) :
    0 ≤ discreteSecondDiff g t :=
  sub_nonneg.mpr (hconc t ht)

/-- Horizon-$T$ truncation mixture coefficient $c^{(T)}_t$ setting $\Delta g(T + 1) = 0$ beyond the
maximum relevant horizon $T$ (`main.tex` line 426):
* $c^{(T)}_t = \Delta g(t) - \Delta g(t + 1)$ for $1 \le t < T$,
* $c^{(T)}_T = \Delta g(T)$ for $t = T \ge 1$,
* $c^{(T)}_t = 0$ otherwise. -/
def truncationMixtureCoeff (g : ℕ → ℝ) (T t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t < T then discreteSecondDiff g t
  else if 1 ≤ t ∧ t = T then discreteFirstDiff g T
  else 0

/-- Definitional unfolding of `truncationMixtureCoeff`. -/
lemma truncationMixtureCoeff_def (g : ℕ → ℝ) (T t : ℕ) :
    truncationMixtureCoeff g T t =
      if 1 ≤ t ∧ t < T then discreteSecondDiff g t
      else if 1 ≤ t ∧ t = T then discreteFirstDiff g T
      else 0 := by rfl

/-- When $g$ is nondecreasing (`Monotone g`) and discrete-concave (`IsDiscreteConcave g`), every
horizon-$T$ truncation mixture coefficient `truncationMixtureCoeff g T t` is nonnegative. -/
theorem truncationMixtureCoeff_nonneg {g : ℕ → ℝ} (hmono : Monotone g)
    (hconc : IsDiscreteConcave g) (T t : ℕ) :
    0 ≤ truncationMixtureCoeff g T t := by
  rw [truncationMixtureCoeff_def]
  split_ifs with h1 h2
  · exact discreteSecondDiff_nonneg hconc h1.1
  · exact discreteFirstDiff_nonneg hmono T
  · exact le_rfl

/-- Telescoping of `discreteFirstDiff` over `Finset.Icc 1 x`:
$\sum_{r=1}^x \Delta g(r) = g(x) - g(0)$. -/
theorem sum_Icc_discreteFirstDiff (g : ℕ → ℝ) (x : ℕ) :
    ∑ r ∈ Finset.Icc 1 x, discreteFirstDiff g r = g x - g 0 := by
  induction x with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, discreteFirstDiff_succ]
    ring

/-- Tail sum of `truncationMixtureCoeff g T` over `r ≤ t ≤ T` equals $\Delta g(r)$ whenever
$1 \le r \le T$. -/
theorem sum_Icc_truncationMixtureCoeff (g : ℕ → ℝ) {T r : ℕ} (hr1 : 1 ≤ r) (hrT : r ≤ T) :
    ∑ t ∈ Finset.Icc r T, truncationMixtureCoeff g T t = discreteFirstDiff g r := by
  have hsplit : Finset.Icc r T = insert T (Finset.Ico r T) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot : T ∉ Finset.Ico r T := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have hT : truncationMixtureCoeff g T T = discreteFirstDiff g T := by
    have h1T : 1 ≤ T := hr1.trans hrT
    simp [truncationMixtureCoeff_def, h1T]
  have hIco : ∑ t ∈ Finset.Ico r T, truncationMixtureCoeff g T t =
      ∑ t ∈ Finset.Ico r T, (discreteFirstDiff g t - discreteFirstDiff g (t + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    have h1t : 1 ≤ t := hr1.trans ht.1
    simp [truncationMixtureCoeff_def, h1t, ht.2, discreteSecondDiff_def]
  have htele : ∀ a b : ℕ, a ≤ b →
      ∑ t ∈ Finset.Ico a b, (discreteFirstDiff g t - discreteFirstDiff g (t + 1)) =
        discreteFirstDiff g a - discreteFirstDiff g b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring
  rw [hT, hIco, htele r T hrT]
  ring

/-- **Finite-horizon truncation mixture identity**:
for any $g : \mathbb{N} \to \mathbb{R}$ with $g(0) = 0$ and any integer $x$ with $0 \le x \le T$,
$$g(x) = \sum_{t=1}^T c^{(T)}_t \min(x, t).$$ -/
theorem eq_sum_truncationMixtureCoeff_mul_min {g : ℕ → ℝ} (hg0 : g 0 = 0) {T x : ℕ}
    (hxT : x ≤ T) :
    g x = ∑ t ∈ Finset.Icc 1 T, truncationMixtureCoeff g T t * (min x t : ℕ) := by
  have hmin : ∀ t : ℕ, ((min x t : ℕ) : ℝ) =
      ∑ r ∈ Finset.Icc 1 x, if r ≤ t then (1 : ℝ) else 0 :=
    fun t ↦ by
      have hfilt : (Finset.Icc 1 x).filter (· ≤ t) = Finset.Icc 1 (min x t) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]; omega
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  simp_rw [hmin, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.Icc 1 x,
      (∑ t ∈ Finset.Icc 1 T, truncationMixtureCoeff g T t * (if r ≤ t then (1 : ℝ) else 0)) =
        discreteFirstDiff g r := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    have hrT : r ≤ T := hr.2.trans hxT
    have hfilt : (Finset.Icc 1 T).filter (r ≤ ·) = Finset.Icc r T := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have h1 : (∑ t ∈ Finset.Icc 1 T,
        truncationMixtureCoeff g T t * (if r ≤ t then (1 : ℝ) else 0)) =
        ∑ t ∈ (Finset.Icc 1 T).filter (r ≤ ·), truncationMixtureCoeff g T t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    rw [h1, hfilt, sum_Icc_truncationMixtureCoeff g hr.1 hrT]
  rw [Finset.sum_congr rfl hinner, sum_Icc_discreteFirstDiff, hg0, sub_zero]

/-- Partial sum identity for raw second differences $c_t = \Delta g(t) - \Delta g(t + 1)$:
for any $x \le T$,
$\sum_{t=1}^T c_t \min(x, t) = (g(x) - g(0)) - x \cdot \Delta g(T + 1)$. -/
theorem sum_Icc_discreteSecondDiff_mul_min (g : ℕ → ℝ) {T x : ℕ} (hxT : x ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, discreteSecondDiff g t * (min x t : ℕ) =
      (g x - g 0) - (x : ℝ) * discreteFirstDiff g (T + 1) := by
  let gtilde : ℕ → ℝ := fun n ↦ (g n - g 0) - (n : ℝ) * discreteFirstDiff g (T + 1)
  have hgt0 : gtilde 0 = 0 := by simp [gtilde]
  have hcoeff : ∀ t ∈ Finset.Icc 1 T,
      truncationMixtureCoeff gtilde T t = discreteSecondDiff g t := fun t ht ↦ by
    rw [Finset.mem_Icc] at ht
    have hdiff : ∀ k : ℕ, 1 ≤ k →
        discreteFirstDiff gtilde k = discreteFirstDiff g k - discreteFirstDiff g (T + 1) :=
      fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        simp only [discreteFirstDiff_succ, gtilde, Nat.cast_add, Nat.cast_one]
        ring
    by_cases htT : t < T
    · simp only [truncationMixtureCoeff_def, ht.1, htT, and_self, ite_true, discreteSecondDiff_def,
        hdiff t ht.1, hdiff (t + 1) (by omega)]
      ring
    · have heqT : t = T := by omega
      subst heqT
      simp only [truncationMixtureCoeff_def, ht.1, lt_irrefl, and_false, and_self, ite_false,
        ite_true, discreteSecondDiff_def, hdiff t ht.1]
  have h1 := eq_sum_truncationMixtureCoeff_mul_min hgt0 hxT
  rw [Finset.sum_congr rfl fun t ht ↦ by rw [hcoeff t ht]] at h1
  exact h1.symm

/-- **Infinite-series truncation mixture identity**:
if $g : \mathbb{N} \to \mathbb{R}$ is discrete-concave with $g(0) = 0$ and
$\lim_{t \to \infty} \Delta g(t) = 0$, then for every integer $x \ge 0$,
$$g(x) = \sum'_{t : \mathbb{N}} c_{t+1} \min(x, t + 1).$$ -/
theorem eq_tsum_discreteSecondDiff_mul_min {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (hconc : IsDiscreteConcave g)
    (hlim : Filter.Tendsto (discreteFirstDiff g) Filter.atTop (nhds 0)) (x : ℕ) :
    g x = ∑' t : ℕ, discreteSecondDiff g (t + 1) * (min x (t + 1) : ℕ) := by
  suffices h : HasSum (fun t : ℕ ↦ discreteSecondDiff g (t + 1) * (min x (t + 1) : ℕ)) (g x) from
    h.tsum_eq.symm
  have hnonneg : ∀ t : ℕ, 0 ≤ discreteSecondDiff g (t + 1) * (min x (t + 1) : ℕ) := fun t ↦
    mul_nonneg (discreteSecondDiff_nonneg hconc (Nat.le_add_left 1 t)) (Nat.cast_nonneg _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hrange : ∀ N : ℕ, x ≤ N →
      (∑ t ∈ Finset.range N, discreteSecondDiff g (t + 1) * (min x (t + 1) : ℕ)) =
        g x - (x : ℝ) * discreteFirstDiff g (N + 1) := fun N hxN ↦ by
    have hbij : (∑ t ∈ Finset.range N, discreteSecondDiff g (t + 1) * (min x (t + 1) : ℕ)) =
        ∑ t ∈ Finset.Icc 1 N, discreteSecondDiff g t * (min x t : ℕ) := by
      refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
      · intro t₁ _ t₂ _ h; omega
      · intro t ht; rw [Finset.mem_Icc] at ht
        exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij, sum_Icc_discreteSecondDiff_mul_min g hxN, hg0, sub_zero]
  have htend : Filter.Tendsto
      (fun N : ℕ ↦ g x - (x : ℝ) * discreteFirstDiff g (N + 1))
      Filter.atTop (nhds (g x)) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (hlim.comp (Filter.tendsto_add_atTop_nat 1)))
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop x] with N hxN
  exact (hrange N hxN).symm

/-- Non-vacuity witness for `not_exists_nonneg_tsum_min_eq_id`: the linear function
$g(x) = x$ satisfies every standing hypothesis of Theorem 4 ($g(0) = 0$, $g \ge 0$, nondecreasing,
and discrete-concave). -/
theorem id_satisfies_concaveOverModular_hypotheses :
    ((0 : ℕ) : ℝ) = 0 ∧ (∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ)) ∧
      Monotone (fun n : ℕ ↦ (n : ℝ)) ∧ IsDiscreteConcave (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨Nat.cast_zero, fun n ↦ Nat.cast_nonneg n, fun _ _ h ↦ Nat.cast_le.mpr h, ?_⟩
  rw [isDiscreteConcave_def]
  intro t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [discreteFirstDiff_succ]

/-- **Unbounded-horizon counterexample for Theorem 4 without $\Delta g(t) \to 0$**: for the
nondecreasing discrete-concave function $g(x) = x$ (where $\Delta g(t) = 1 \not\to 0$), there is
no nonnegative sequence $(c_t)_{t \in \mathbb{N}}$ such that
$\sum'_{t : \mathbb{N}} c_t \min(x, t + 1) = x$ for every $x \in \mathbb{N}$. -/
theorem not_exists_nonneg_tsum_min_eq_id :
    ¬ ∃ c : ℕ → ℝ, (∀ t : ℕ, 0 ≤ c t) ∧
      ∀ x : ℕ, (∑' t : ℕ, c t * (min x (t + 1) : ℕ)) = (x : ℝ) := by
  rintro ⟨c, hc_nonneg, hsum⟩
  have h1 : (∑' t : ℕ, c t) = 1 := by
    have hx1 := hsum 1
    have hmin1 : ∀ t : ℕ, c t * (min 1 (t + 1) : ℕ) = c t := fun t ↦ by
      have hm : min 1 (t + 1) = 1 := Nat.min_eq_left (Nat.le_add_left 1 t)
      rw [hm]; simp
    simpa [hmin1] using hx1
  have hsummable_c : Summable c := by
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at h1
    norm_num at h1
  have hex_pos : ∃ t₀ : ℕ, 0 < c t₀ := by
    by_contra! hle
    have hzero : ∀ t : ℕ, c t = 0 := fun t ↦ le_antisymm (hle t) (hc_nonneg t)
    simp [hzero] at h1
  obtain ⟨t₀, ht₀_pos⟩ := hex_pos
  let x : ℕ := t₀ + 2
  have hle : ∀ t : ℕ, c t * (min x (t + 1) : ℕ) ≤ c t * (x : ℝ) := fun t ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.min_le_left x (t + 1)) (hc_nonneg t)
  have hlt_t₀ : c t₀ * (min x (t₀ + 1) : ℕ) < c t₀ * (x : ℝ) := by
    refine mul_lt_mul_of_pos_left ?_ ht₀_pos
    have hm : min x (t₀ + 1) = t₀ + 1 := by dsimp [x]; omega
    rw [hm]
    dsimp [x]
    push_cast
    linarith
  have hsummable_rhs : Summable (fun t : ℕ ↦ c t * (x : ℝ)) := hsummable_c.mul_right (x : ℝ)
  have hsummable_lhs : Summable (fun t : ℕ ↦ c t * (min x (t + 1) : ℕ)) :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hc_nonneg t) (Nat.cast_nonneg _))
      hle hsummable_rhs
  have htsum_lt :
      (∑' t : ℕ, c t * (min x (t + 1) : ℕ)) < ∑' t : ℕ, c t * (x : ℝ) :=
    hsummable_lhs.tsum_lt_tsum hle hlt_t₀ hsummable_rhs
  rw [tsum_mul_right, h1, one_mul, hsum x] at htsum_lt
  exact lt_irrefl _ htsum_lt

/-- **Concave-over-modular set function** $f(A) := g(w(A)) = g\big(\sum_{i \in A} w_i\big)$ for
nonnegative integer weights $w : I \to \mathbb{N}$ and $g : \mathbb{N} \to \mathbb{R}$. -/
def concaveOverModularSetFn {I : Type*} (g : ℕ → ℝ) (w : I → ℕ) (A : Finset I) : ℝ :=
  g (natModularWeight w A)

/-- Definitional unfolding of `concaveOverModularSetFn`. -/
lemma concaveOverModularSetFn_def {I : Type*} (g : ℕ → ℝ) (w : I → ℕ) (A : Finset I) :
    concaveOverModularSetFn g w A = g (natModularWeight w A) := by rfl

/-- When $g(0) = 0$, `concaveOverModularSetFn g w ∅ = 0`. -/
@[simp, grind =] lemma concaveOverModularSetFn_empty {I : Type*} {g : ℕ → ℝ} (hg0 : g 0 = 0)
    (w : I → ℕ) :
    concaveOverModularSetFn g w ∅ = 0 := by
  simp [concaveOverModularSetFn_def, hg0]

/-- **Conic truncation decomposition of `concaveOverModularSetFn`**: on any finite ground set
$I$ with total weight
$T = \sum_{i \in I} w_i$ and any $g : \mathbb{N} \to \mathbb{R}$ with $g(0) = 0$,
$$f(A) = g(w(A)) = \sum_{t=1}^T c^{(T)}_t \min(w(A), t).$$ -/
theorem concaveOverModularSetFn_eq_sum_weightedTruncSetFn {I : Type*} [Fintype I]
    {g : ℕ → ℝ} (hg0 : g 0 = 0) (w : I → ℕ) (A : Finset I) :
    concaveOverModularSetFn g w A =
      ∑ t ∈ Finset.Icc 1 (∑ i : I, w i),
        truncationMixtureCoeff g (∑ i : I, w i) t * weightedTruncSetFn w t A := by
  have hle : natModularWeight w A ≤ ∑ i : I, w i := by
    rw [natModularWeight_def]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  rw [concaveOverModularSetFn_def]
  simp_rw [weightedTruncSetFn_def]
  exact eq_sum_truncationMixtureCoeff_mul_min hg0 hle

/-- **Theorem 4 — Concave-over-modular from truncation
mixtures is entropic (up to a constant factor)**: for any finite ground set `I`, nonnegative integer
weights `w : I → ℕ`, and `g : ℕ → ℝ` with `g 0 = 0`, if the finite-horizon mixture coefficients
`truncationMixtureCoeff g (∑ i : I, w i) t` for `1 ≤ t ≤ ∑ i : I, w i` become nonnegative integers
after a common positive scaling `α > 0`, then `concaveOverModularSetFn g w` is entropic up to a
positive constant factor (`IsScaledEntropicRank`). -/
theorem isScaledEntropicRank_concaveOverModularSetFn_of_scale {I : Type*} [Fintype I]
    {g : ℕ → ℝ} (hg0 : g 0 = 0) (w : I → ℕ) {α : ℝ} (hα : 0 < α)
    (hm : ∀ t ∈ Finset.Icc 1 (∑ i : I, w i),
      ∃ m : ℕ, α * truncationMixtureCoeff g (∑ i : I, w i) t = (m : ℝ)) :
    IsScaledEntropicRank (concaveOverModularSetFn g w) := by
  let T : ℕ := ∑ i : I, w i
  have hmT : ∀ t : ℕ, ∃ m : ℕ, t ∈ Finset.Icc 1 T →
      α * truncationMixtureCoeff g T t = (m : ℝ) := fun t ↦ by
    by_cases ht : t ∈ Finset.Icc 1 T
    · obtain ⟨m, hm_eq⟩ := hm t ht
      exact ⟨m, fun _ ↦ hm_eq⟩
    · exact ⟨0, fun h ↦ False.elim (ht h)⟩
  choose m hm_eq using hmT
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max T 2)
  have hqT : T ≤ q := (le_max_left _ _).trans hq_ge
  have hq2 : 2 ≤ q := (le_max_right _ _).trans hq_ge
  have _ : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [isScaledEntropicRank_iff]
  refine ⟨α * Real.log q, mul_pos hα hlog_pos, ?_⟩
  have hblock : ∀ t ∈ Finset.Icc 1 T,
      IsEntropicRank (fun A : Finset I ↦
        (m t : ℝ) * (weightedTruncSetFn w t A * Real.log q)) := fun t _ ↦ by
    have h := (isEntropicRank_weightedTruncSetFn_mul_log w t hqT).nsmul (m t)
    rwa [show (m t • fun A : Finset I ↦ weightedTruncSetFn w t A * Real.log q) =
        fun A : Finset I ↦ (m t : ℝ) * (weightedTruncSetFn w t A * Real.log q) by
      ext A; simp [nsmul_eq_mul]] at h
  have hsum := isEntropicRank_sum (Finset.Icc 1 T) hblock
  have heq : (fun A : Finset I ↦
      ∑ t ∈ Finset.Icc 1 T, (m t : ℝ) * (weightedTruncSetFn w t A * Real.log q)) =
      (fun A : Finset I ↦ (α * Real.log q) * concaveOverModularSetFn g w A) := by
    ext A
    rw [concaveOverModularSetFn_eq_sum_weightedTruncSetFn hg0 w A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hmt := hm_eq t ht
    calc
      (m t : ℝ) * (weightedTruncSetFn w t A * Real.log q)
          = ((m t : ℝ) * weightedTruncSetFn w t A) * Real.log q := by ring
      _ = ((α * truncationMixtureCoeff g T t) * weightedTruncSetFn w t A) * Real.log q := by
          rw [← hmt]
      _ = (α * Real.log q) * (truncationMixtureCoeff g T t * weightedTruncSetFn w t A) := by ring
  rwa [heq] at hsum

/-- **Theorem 4 for rational-valued discrete-concave functions**: for any nondecreasing
discrete-concave function
$g : \mathbb{N} \to \mathbb{Q}$ with $g(0) = 0$ and nonnegative integer weights
$w : I \to \mathbb{N}$ on a finite ground set $I$, the concave-over-modular set function
$A \mapsto (g(w(A)) : \mathbb{R})$ is entropic up to a positive constant factor. -/
theorem isScaledEntropicRank_concaveOverModularSetFn_rat {I : Type*} [Finite I]
    {g : ℕ → ℚ} (hg0 : g 0 = 0) (hmono : Monotone g)
    (hconc : IsDiscreteConcave (fun n ↦ (g n : ℝ))) (w : I → ℕ) :
    IsScaledEntropicRank (concaveOverModularSetFn (fun n ↦ (g n : ℝ)) w) := by
  have _ : Fintype I := Fintype.ofFinite I
  let T : ℕ := ∑ i : I, w i
  let D : ℕ := ∏ r ∈ Finset.range (T + 2), (g r).den
  have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ (g r).pos
  have hD_mul_int : ∀ r ≤ T + 1, ∃ z : ℤ, (D : ℝ) * (g r : ℝ) = (z : ℝ) := fun r hr ↦ by
    have hdvd : (g r).den ∣ D :=
      Finset.dvd_prod_of_mem (fun k ↦ (g k).den) (Finset.mem_range.mpr (by omega))
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(k : ℤ) * (g r).num, ?_⟩
    have hq : ((g r).den : ℝ) * (g r : ℝ) = ((g r).num : ℝ) := by
      exact_mod_cast Rat.den_mul_eq_num (g r)
    calc
      (D : ℝ) * (g r : ℝ) = (k : ℝ) * (((g r).den : ℝ) * (g r : ℝ)) := by
        rw [hk]; push_cast; ring
      _ = (k : ℝ) * ((g r).num : ℝ) := by rw [hq]
      _ = (((k : ℤ) * (g r).num : ℤ) : ℝ) := by push_cast; ring
  have hmono_real : Monotone (fun n ↦ (g n : ℝ)) := fun _ _ h ↦ Rat.cast_le.mpr (hmono h)
  refine isScaledEntropicRank_concaveOverModularSetFn_of_scale (by simp [hg0]) w
    (α := (D : ℝ)) (Nat.cast_pos.mpr hD_pos) fun t ht ↦ ?_
  have hnonneg : 0 ≤ (D : ℝ) * truncationMixtureCoeff (fun n ↦ (g n : ℝ)) T t :=
    mul_nonneg (Nat.cast_nonneg D) (truncationMixtureCoeff_nonneg hmono_real hconc T t)
  rw [Finset.mem_Icc] at ht
  have hex_int : ∃ z : ℤ, (D : ℝ) * truncationMixtureCoeff (fun n ↦ (g n : ℝ)) T t = (z : ℝ) := by
    rw [truncationMixtureCoeff_def]
    split_ifs with h1 h2
    · obtain ⟨z₁, hz₁⟩ := hD_mul_int t (by omega)
      obtain ⟨z₀, hz₀⟩ := hD_mul_int (t - 1) (by omega)
      obtain ⟨z₂, hz₂⟩ := hD_mul_int (t + 1) (by omega)
      refine ⟨2 * z₁ - z₀ - z₂, ?_⟩
      simp only [discreteSecondDiff_def, discreteFirstDiff_def, Nat.add_sub_cancel]
      push_cast
      linarith
    · obtain ⟨z₁, hz₁⟩ := hD_mul_int T (by omega)
      obtain ⟨z₀, hz₀⟩ := hD_mul_int (T - 1) (by omega)
      refine ⟨z₁ - z₀, ?_⟩
      simp only [discreteFirstDiff_def]
      push_cast
      linarith
    · exact ⟨0, by simp⟩
  obtain ⟨z, hz⟩ := hex_int
  have hz_nonneg : 0 ≤ z := by
    have : (0 : ℝ) ≤ (z : ℝ) := hz ▸ hnonneg
    exact_mod_cast this
  refine ⟨z.toNat, ?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm

/-- **Theorem 4 for integer-valued discrete-concave functions**: for any nondecreasing
discrete-concave function
$g : \mathbb{N} \to \mathbb{N}$ with $g(0) = 0$ and nonnegative integer weights
$w : I \to \mathbb{N}$ on a finite ground set $I$, the concave-over-modular set function
$A \mapsto (g(w(A)) : \mathbb{R})$ is entropic up to a positive constant factor. -/
theorem isScaledEntropicRank_concaveOverModularSetFn_nat {I : Type*} [Finite I]
    {g : ℕ → ℕ} (hg0 : g 0 = 0) (hmono : Monotone g)
    (hconc : IsDiscreteConcave (fun n ↦ (g n : ℝ))) (w : I → ℕ) :
    IsScaledEntropicRank (concaveOverModularSetFn (fun n ↦ (g n : ℝ)) w) := by
  have hrat := isScaledEntropicRank_concaveOverModularSetFn_rat
    (g := fun n ↦ (g n : ℚ)) (by simp [hg0]) (fun _ _ h ↦ Nat.cast_le.mpr (hmono h))
    (by simpa using hconc) w
  simpa using hrat

/-- **Theorem 4 for arbitrary real-valued discrete-concave functions (almost-entropic closure)**:
for any nondecreasing discrete-concave function $g : \mathbb{N} \to \mathbb{R}$ with $g(0) = 0$
and nonnegative integer weights $w : I \to \mathbb{N}$ on a finite ground set $I$,
`concaveOverModularSetFn g w` lies in the almost-entropic cone $\overline{\Gamma}_n^*$
(`InformationTheory.IsAlmostEntropic`). -/
theorem isAlmostEntropic_concaveOverModularSetFn {I : Type*} [Finite I]
    {g : ℕ → ℝ} (hg0 : g 0 = 0) (hmono : Monotone g) (hconc : IsDiscreteConcave g)
    (w : I → ℕ) :
    IsAlmostEntropic (concaveOverModularSetFn g w) := by
  have _ : Fintype I := Fintype.ofFinite I
  let T : ℕ := ∑ i : I, w i
  have hsum : IsAlmostEntropic (fun A : Finset I ↦
      ∑ t ∈ Finset.Icc 1 T, (truncationMixtureCoeff g T t • weightedTruncSetFn w t) A) :=
    IsAlmostEntropic.sum (Finset.Icc 1 T)
      (fun t ↦ truncationMixtureCoeff g T t • weightedTruncSetFn w t) fun t _ ↦
        (isAlmostEntropic_weightedTruncSetFn w t).smul
          (truncationMixtureCoeff_nonneg hmono hconc T t)
  have heq : (fun A : Finset I ↦
      ∑ t ∈ Finset.Icc 1 T, (truncationMixtureCoeff g T t • weightedTruncSetFn w t) A) =
      concaveOverModularSetFn g w := by
    ext A
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (concaveOverModularSetFn_eq_sum_weightedTruncSetFn hg0 w A).symm
  rwa [heq] at hsum

/-- For every nondecreasing discrete-concave function $g : \mathbb{N} \to \mathbb{R}$ with
$g(0) = 0$ and nonnegative integer weights $w : I \to \mathbb{N}$ on a finite ground set $I$,
`concaveOverModularSetFn g w` is a polymatroid rank function
(`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_concaveOverModularSetFn {I : Type*} [Finite I] [DecidableEq I]
    {g : ℕ → ℝ} (hg0 : g 0 = 0) (hmono : Monotone g) (hconc : IsDiscreteConcave g)
    (w : I → ℕ) :
    IsPolymatroidRank (concaveOverModularSetFn g w) :=
  (isAlmostEntropic_concaveOverModularSetFn hg0 hmono hconc w).isPolymatroidRank

end ConcaveOverModular

/-! ### Section VII: Saturated Coverage (Theorem 5) -/

section SaturatedCoverage

/-- **Saturated coverage set function**
$f_{\mathrm{sat}}(A) := \min\big(\sum_{u \in \bigcup_{i \in A} U_i} w_u, \kappa\big)$, defined
on the canonical `InformationTheory.setCoverFn`
carrier. -/
def saturatedCoverageSetFn {I U : Type*} [DecidableEq U] (S : I → Finset U) (w : U → ℝ)
    (κ : ℝ) (A : Finset I) : ℝ :=
  min (setCoverFn S w A) κ

/-- Definitional unfolding of `saturatedCoverageSetFn`. -/
lemma saturatedCoverageSetFn_def {I U : Type*} [DecidableEq U] (S : I → Finset U) (w : U → ℝ)
    (κ : ℝ) (A : Finset I) :
    saturatedCoverageSetFn S w κ A = min (setCoverFn S w A) κ := by rfl

/-- When $\kappa \ge 0$, `saturatedCoverageSetFn S w κ ∅ = 0`. -/
@[simp, grind =] lemma saturatedCoverageSetFn_empty {I U : Type*} [DecidableEq U]
    (S : I → Finset U) (w : U → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    saturatedCoverageSetFn S w κ ∅ = 0 := by
  simp [saturatedCoverageSetFn_def, min_eq_left hκ]

/-- **Theorem 5 — Saturated coverage with integer
weights and integer saturation threshold is entropic up to a constant factor**: for any finite
ground set `I`, finite universe `U`, subsets `S : I → Finset U`, nonnegative integer weights
`w : U → ℕ`, and threshold `k : ℕ`, there exists a prime field size `q ≥ max (∑ u : U, w u) 2`
such that `fun A ↦ saturatedCoverageSetFn S (fun u ↦ (w u : ℝ)) (k : ℝ) A * Real.log q` is an
entropic rank function (`InformationTheory.IsEntropicRank`). -/
theorem exists_saturatedCoverageSetFn_nat_entropic {I U : Type*} [Finite I] [Fintype U]
    [DecidableEq U] (S : I → Finset U) (w : U → ℕ) (k : ℕ) :
    ∃ q : ℕ, ∑ u : U, w u ≤ q ∧ 2 ≤ q ∧
      IsEntropicRank (fun A : Finset I ↦
        saturatedCoverageSetFn S (fun u ↦ (w u : ℝ)) (k : ℝ) A * Real.log q) := by
  obtain ⟨q, hqW, hq2, hentU⟩ := exists_weightedTruncSetFn_entropic (I := U) w k
  have hpull := hentU.pullbackProfile S
  have heq : pullbackProfile S (fun B : Finset U ↦ weightedTruncSetFn w k B * Real.log q) =
      fun A : Finset I ↦ saturatedCoverageSetFn S (fun u ↦ (w u : ℝ)) (k : ℝ) A * Real.log q := by
    ext A
    simp only [pullbackProfile_def, weightedTruncSetFn_def, natModularWeight_def,
      saturatedCoverageSetFn_def, setCoverFn_def, Nat.cast_min, Nat.cast_sum]
  exact ⟨q, hqW, hq2, heq ▸ hpull⟩

/-- Saturated coverage with nonnegative integer weights is entropic up to a positive constant
factor (`IsScaledEntropicRank`). -/
theorem isScaledEntropicRank_saturatedCoverageSetFn_nat {I U : Type*} [Finite I] [Finite U]
    [DecidableEq U] (S : I → Finset U) (w : U → ℕ) (k : ℕ) :
    IsScaledEntropicRank
      (saturatedCoverageSetFn S (fun u ↦ (w u : ℝ)) (k : ℝ)) := by
  have _ : Fintype U := Fintype.ofFinite U
  obtain ⟨q, _, hq2, hent⟩ := exists_saturatedCoverageSetFn_nat_entropic S w k
  have hlog_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [isScaledEntropicRank_iff]
  refine ⟨Real.log q, hlog_pos, ?_⟩
  have heq : (fun A : Finset I ↦
      Real.log q * saturatedCoverageSetFn S (fun u ↦ (w u : ℝ)) (k : ℝ) A) =
      (fun A : Finset I ↦
        saturatedCoverageSetFn S (fun u ↦ (w u : ℝ)) (k : ℝ) A * Real.log q) := by
    ext A; ring
  rwa [heq]

/-- **Theorem 5 — Saturated coverage with compatible
weight scaling is entropic up to a constant factor**: if `(w u)_{u \in U}` and `κ` become
nonnegative integers `(w_nat u)` and `k` after a common positive scaling `α > 0`, then
`saturatedCoverageSetFn S w κ` is entropic up to a positive constant factor
(`IsScaledEntropicRank`). -/
theorem isScaledEntropicRank_saturatedCoverageSetFn_of_scale {I U : Type*} [Finite I] [Finite U]
    [DecidableEq U] (S : I → Finset U) {w : U → ℝ} {κ α : ℝ} (hα : 0 < α)
    {w_nat : U → ℕ} {k : ℕ} (hw : ∀ u : U, α * w u = (w_nat u : ℝ))
    (hκ : α * κ = (k : ℝ)) :
    IsScaledEntropicRank (saturatedCoverageSetFn S w κ) := by
  obtain ⟨c, hc_pos, hent⟩ :=
    isScaledEntropicRank_iff.mp (isScaledEntropicRank_saturatedCoverageSetFn_nat S w_nat k)
  rw [isScaledEntropicRank_iff]
  refine ⟨c * α, mul_pos hc_pos hα, ?_⟩
  have heq : (fun A : Finset I ↦
      c * saturatedCoverageSetFn S (fun u ↦ (w_nat u : ℝ)) (k : ℝ) A) =
      (fun A : Finset I ↦ (c * α) * saturatedCoverageSetFn S w κ A) := by
    ext A
    have hcov : setCoverFn S (fun u ↦ (w_nat u : ℝ)) A = α * setCoverFn S w A := by
      rw [setCoverFn_def, setCoverFn_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ (hw u).symm
    rw [saturatedCoverageSetFn_def, saturatedCoverageSetFn_def, hcov, ← hκ,
      ← mul_min_of_nonneg _ _ hα.le, mul_assoc]
  rwa [heq] at hent

private lemma tendsto_floor_div_succ {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ ↦ (⌊((n : ℝ) + 1) * x⌋₊ : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds x) := by
  have hlow : ∀ n : ℕ, x - 1 / ((n : ℝ) + 1) ≤ (⌊((n : ℝ) + 1) * x⌋₊ : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) * x)
    rw [le_div_iff₀ hn]
    have hsub : (x - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * x - 1 := by
      field_simp
    linarith
  have hhigh : ∀ n : ℕ, (⌊((n : ℝ) + 1) * x⌋₊ : ℝ) / ((n : ℝ) + 1) ≤ x := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hn]
    have hle := Nat.floor_le (mul_nonneg hn.le hx)
    linarith
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow_t : Filter.Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds x) := by
    simpa using tendsto_const_nhds.sub hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t tendsto_const_nhds hlow hhigh

/-- **Theorem 5 for arbitrary nonnegative real weights and threshold (almost-entropic closure)**:
for any finite ground set `I`, finite universe `U`, subsets `S : I → Finset U`, nonnegative real
weights `w : U → ℝ`, and threshold `κ ≥ 0`, `saturatedCoverageSetFn S w κ` lies in the
almost-entropic cone $\overline{\Gamma}_n^*$ (`InformationTheory.IsAlmostEntropic`). -/
theorem isAlmostEntropic_saturatedCoverageSetFn {I U : Type*} [Finite I] [Finite U] [DecidableEq U]
    (S : I → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsAlmostEntropic (saturatedCoverageSetFn S w κ) := by
  let fseq : ℕ → Finset I → ℝ := fun n ↦
    ((n : ℝ) + 1)⁻¹ •
      saturatedCoverageSetFn S (fun u ↦ (⌊((n : ℝ) + 1) * w u⌋₊ : ℝ))
        (⌊((n : ℝ) + 1) * κ⌋₊ : ℝ)
  have hmem : ∀ n : ℕ, fseq n ∈ almostEntropicRegion I := fun n ↦ by
    have hae := (isScaledEntropicRank_saturatedCoverageSetFn_nat S
      (fun u ↦ ⌊((n : ℝ) + 1) * w u⌋₊) ⌊((n : ℝ) + 1) * κ⌋₊).isAlmostEntropic
    have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    exact (isAlmostEntropic_def _).mp (hae.smul hpos)
  have htend : Filter.Tendsto fseq Filter.atTop (nhds (saturatedCoverageSetFn S w κ)) := by
    rw [tendsto_pi_nhds]
    intro A
    have hEq : ∀ n : ℕ, fseq n A =
        min (∑ u ∈ A.biUnion S, (⌊((n : ℝ) + 1) * w u⌋₊ : ℝ) / ((n : ℝ) + 1))
          ((⌊((n : ℝ) + 1) * κ⌋₊ : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
      have hpos : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      simp only [fseq, Pi.smul_apply, smul_eq_mul, saturatedCoverageSetFn_def, setCoverFn_def]
      rw [mul_min_of_nonneg _ _ hpos, Finset.mul_sum]
      simp only [div_eq_inv_mul]
    simp_rw [hEq]
    rw [saturatedCoverageSetFn_def, setCoverFn_def]
    refine Filter.Tendsto.min ?_ (tendsto_floor_div_succ hκ)
    induction (A.biUnion S) using Finset.induction_on with
    | empty => simp
    | insert u s hu ih =>
      simp only [Finset.sum_insert hu]
      exact (tendsto_floor_div_succ (hw u)).add ih
  exact (isAlmostEntropic_def _).mpr
    ((isClosed_almostEntropicRegion I).mem_of_tendsto htend (Filter.Eventually.of_forall hmem))

/-- For any universe `U`, subsets `S : I → Finset U`, nonnegative real weights `w : U → ℝ`
(`∀ u, 0 ≤ w u`), and saturation threshold `κ ≥ 0`, `saturatedCoverageSetFn S w κ` is a
polymatroid rank function (`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_saturatedCoverageSetFn {I U : Type*} [DecidableEq I] [DecidableEq U]
    (S : I → Finset U) {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsPolymatroidRank (saturatedCoverageSetFn S w κ) := by
  have hcov_mono : Monotone (setCoverFn S w) := fun A B hAB ↦ by
    rw [setCoverFn_def, setCoverFn_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset_biUnion_of_subset_left S hAB) (fun u _ _ ↦ hw u)
  have hcov_submod : ∀ A B : Finset I,
      setCoverFn S w (A ∪ B) + setCoverFn S w (A ∩ B) ≤
        setCoverFn S w A + setCoverFn S w B := fun A B ↦ by
    have h1 := condRank_setCoverFn S w A B
    have h2 := condRank_setCoverFn S w A (A ∩ B)
    have hle : ∑ u ∈ A.biUnion S \ B.biUnion S, w u ≤
        ∑ u ∈ A.biUnion S \ (A ∩ B).biUnion S, w u := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦ hw u)
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl
        (Finset.biUnion_subset_biUnion_of_subset_left S Finset.inter_subset_right)
    rw [condRank_def] at h1 h2
    have hcap : A ∪ (A ∩ B) = A := Finset.union_eq_left.mpr Finset.inter_subset_left
    rw [hcap] at h2
    linarith
  refine ⟨saturatedCoverageSetFn_empty S w hκ, ?_, ?_⟩
  · intro A B hAB
    exact min_le_min_right κ (hcov_mono hAB)
  · intro A B
    rw [saturatedCoverageSetFn_def, saturatedCoverageSetFn_def, saturatedCoverageSetFn_def,
      saturatedCoverageSetFn_def]
    have h1 : setCoverFn S w (A ∩ B) ≤ setCoverFn S w A := hcov_mono Finset.inter_subset_left
    have h2 : setCoverFn S w (A ∩ B) ≤ setCoverFn S w B := hcov_mono Finset.inter_subset_right
    have hsub := hcov_submod A B
    rcases le_total (setCoverFn S w A) κ with hA | hA <;>
      rcases le_total (setCoverFn S w B) κ with hB | hB
    · have hAB_inter : setCoverFn S w (A ∩ B) ≤ κ := h1.trans hA
      rw [min_eq_left hA, min_eq_left hB, min_eq_left hAB_inter]
      linarith [min_le_left (setCoverFn S w (A ∪ B)) κ]
    · have hAB_inter : setCoverFn S w (A ∩ B) ≤ κ := h1.trans hA
      rw [min_eq_left hA, min_eq_right hB, min_eq_left hAB_inter]
      linarith [min_le_right (setCoverFn S w (A ∪ B)) κ]
    · have hAB_inter : setCoverFn S w (A ∩ B) ≤ κ := h2.trans hB
      rw [min_eq_right hA, min_eq_left hB, min_eq_left hAB_inter]
      linarith [min_le_right (setCoverFn S w (A ∪ B)) κ]
    · rw [min_eq_right hA, min_eq_right hB]
      linarith [min_le_right (setCoverFn S w (A ∪ B)) κ,
        min_le_right (setCoverFn S w (A ∩ B)) κ]

end SaturatedCoverage

end Papers.arxiv_2601_12724

end
