module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
import all Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.AlphaConnected
public import Papers.arxiv_2606_12202.SparseEnds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Pairing

/-!
# Section 5 Example 5.1: General Power-Ray Spaces $X_q = \{n^q\}$

This module formalizes the general-$q$ existence and uniqueness half of **Example 5.1**
(`\label{ex1}`, `sparse.tex:1005–1031`) of William Geller and Michał Misiurewicz,
*Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`), complementing the emptiness result
`isEmpty_alphaEnd_powerRaySet_of_lt` in `Papers.arxiv_2606_12202.SparseEnds`:

* `isAlphaKClose_powerRaySet_succ_of_le`, `isAlphaKConnected_powerRaySet_of_le`,
  `isAlphaConnected_powerRaySet_of_le`: for $q \ge 1$ and $(q - 1) / q \le \alpha \le 1$,
  $X_q = \{n^q : n \in \mathbb{N}\}$ is $(\alpha, K)$-connected for large $K$ and hence
  $\alpha$-connected.
* `nonempty_unique_alphaEnd_powerRaySet_of_le`: for $q \ge 1$ and $(q - 1) / q \le \alpha \le 1$,
  $X_q$ has a unique $\alpha$-end (`Nonempty (Unique (AlphaEnd 0 α (powerRaySet q)))`).
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Part 1: Example 5.1 (`\label{ex1}`, General $q \ge 1$) -/

private theorem isAlphaKChained_of_le_aux {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {a : ℕ → X} {m n : ℕ} (hmn : m ≤ n)
    (hmem : ∀ k, m ≤ k → k ≤ n → a k ∈ S)
    (hstep : ∀ k, m ≤ k → k < n → IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKChained x₀ α K S (a m) (a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem m le_rfl le_rfl)
  | succ k hmk ih =>
    have ih' : IsAlphaKChained x₀ α K S (a m) (a k) :=
      ih (fun j hmj hjk ↦ hmem j hmj (hjk.trans (Nat.le_succ k)))
        (fun j hmj hjk ↦ hstep j hmj (lt_of_lt_of_le hjk (Nat.le_succ k)))
    have hlast : IsAlphaKChained x₀ α K S (a k) (a (k + 1)) := by
      rw [isAlphaKChained_iff]
      exact ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
        Relation.ReflTransGen.single
          ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
            hstep k hmk (Nat.lt_succ_self k)⟩⟩
    exact ih'.trans hlast

private theorem isAlphaKConnected_range_of_forall_succ_aux {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {a : ℕ → X}
    (hstep : ∀ k, IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKConnected x₀ α K (range a) := by
  rw [isAlphaKConnected_iff]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  rcases le_total m n with hmn | hnm
  · exact isAlphaKChained_of_le_aux hmn (fun k _ _ ↦ mem_range_self k) (fun k _ _ ↦ hstep k)
  · exact (isAlphaKChained_of_le_aux hnm (fun k _ _ ↦ mem_range_self k)
      (fun k _ _ ↦ hstep k)).symm

private theorem rpow_le_of_le_linear_aux {a m L M α : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hL : 1 ≤ L) (hM : 1 ≤ M) (hα : 0 ≤ α)
    (hle : a ≤ L * m + M) :
    a ^ α ≤ (L + M) ^ α * m ^ α + (L + M) ^ α := by
  have hLM : 0 ≤ L + M := by linarith
  rcases le_total m 1 with hm1 | hm1
  · have h1 : a ≤ L + M := by
      have : L * m ≤ L * 1 := mul_le_mul_of_nonneg_left hm1 (zero_le_one.trans hL)
      linarith
    have h2 : a ^ α ≤ (L + M) ^ α := Real.rpow_le_rpow ha h1 hα
    have h3 : 0 ≤ (L + M) ^ α * m ^ α :=
      mul_nonneg (Real.rpow_nonneg hLM α) (Real.rpow_nonneg hm α)
    linarith
  · have h1 : a ≤ (L + M) * m := by
      have : M * 1 ≤ M * m := mul_le_mul_of_nonneg_left hm1 (zero_le_one.trans hM)
      linarith
    have h2 : a ^ α ≤ ((L + M) * m) ^ α := Real.rpow_le_rpow ha h1 hα
    rw [Real.mul_rpow hLM hm] at h2
    have h3 : 0 ≤ (L + M) ^ α := Real.rpow_nonneg hLM α
    linarith

private theorem succ_rpow_sub_le_mul_rpow_sub_one {q x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) :
    (x + 1) ^ q - x ^ q ≤ q * (x + 1) ^ (q - 1) := by
  have hlt : x < x + 1 := lt_add_one x
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc x (x + 1)) := by
    intro t _
    exact (Real.continuousAt_rpow_const t q (Or.inr (zero_le_one.trans hq))).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo x (x + 1),
      HasDerivAt (fun u : ℝ ↦ u ^ q) (q * t ^ (q - 1)) t :=
    fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t : ℝ ↦ q * t ^ (q - 1)) hlt hcont hderiv
  rw [add_sub_cancel_left, div_one] at hslope
  rw [← hslope]
  have hc0 : 0 ≤ c := hx.trans hc.1.le
  have hpow : c ^ (q - 1) ≤ (x + 1) ^ (q - 1) :=
    Real.rpow_le_rpow hc0 hc.2.le (sub_nonneg.mpr hq)
  exact mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hq)

private theorem succ_rpow_sub_le_powerRayStepConst {q x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) :
    (x + 1) ^ q - x ^ q ≤ (q * 2 ^ q) * x ^ (q - 1) + q * 2 ^ q := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hmvt := succ_rpow_sub_le_mul_rpow_sub_one hq hx
  have h2pow_le : (2 : ℝ) ^ (q - 1) ≤ 2 ^ q :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rcases le_total x 1 with hx1 | hx1
  · have h1 : (x + 1) ^ (q - 1) ≤ 2 ^ (q - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hq1
    have h2 : q * (x + 1) ^ (q - 1) ≤ q * 2 ^ q :=
      mul_le_mul_of_nonneg_left (h1.trans h2pow_le) hq0
    have h3 : 0 ≤ (q * 2 ^ q) * x ^ (q - 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx (q - 1))
    linarith
  · have h1 : (x + 1) ^ (q - 1) ≤ (2 * x) ^ (q - 1) :=
      Real.rpow_le_rpow (by linarith) (by linarith) hq1
    rw [Real.mul_rpow (by positivity) hx] at h1
    have h2 : 2 ^ (q - 1) * x ^ (q - 1) ≤ 2 ^ q * x ^ (q - 1) :=
      mul_le_mul_of_nonneg_right h2pow_le (Real.rpow_nonneg hx (q - 1))
    have h3 : q * (x + 1) ^ (q - 1) ≤ (q * 2 ^ q) * x ^ (q - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hq0
    have h4 : 0 ≤ q * 2 ^ q := by positivity
    linarith

private theorem rpow_le_rpow_add_one_of_nonneg_of_le {u p α : ℝ}
    (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hpα : p ≤ α) :
    u ^ p ≤ u ^ α + 1 := by
  rcases le_total u 1 with hu1 | hu1
  · have h1 : u ^ p ≤ 1 := Real.rpow_le_one hu hu1 hp0
    have h2 : 0 ≤ u ^ α := Real.rpow_nonneg hu α
    linarith
  · have h1 : u ^ p ≤ u ^ α := Real.rpow_le_rpow_of_exponent_le hu1 hpα
    linarith

private theorem rpow_le_self_add_one_of_le_one {u α : ℝ}
    (hu : 0 ≤ u) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    u ^ α ≤ u + 1 := by
  have h := rpow_le_rpow_add_one_of_nonneg_of_le hu hα0 hα1
  rwa [Real.rpow_one] at h

/-- Consecutive points $n^q$ and $(n + 1)^q$ of `powerRaySet q` are $(\alpha, q 2^q)$-close
whenever $q \ge 1$ and $(q - 1) / q \le \alpha$ (`\label{ex1}`, `sparse.tex:1008–1025`). -/
theorem isAlphaKClose_powerRaySet_succ_of_le {q α : ℝ}
    (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α) (n : ℕ) :
    IsAlphaKClose (0 : ℝ) α (q * 2 ^ q) ((n : ℝ) ^ q) (((n + 1 : ℕ) : ℝ) ^ q) := by
  rw [isAlphaKClose_powerRaySet_succ_iff hq n]
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hq1_le : q - 1 ≤ q * α := by
    have := (div_le_iff₀ hq_pos).mp hα
    linarith
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hstep : ((n : ℝ) + 1) ^ q - (n : ℝ) ^ q ≤ (q * 2 ^ q) * (n : ℝ) ^ (q - 1) + q * 2 ^ q :=
    succ_rpow_sub_le_powerRayStepConst hq hn0
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h1 : ((0 : ℝ) + 1) ^ q - (0 : ℝ) ^ q ≤ q * 2 ^ q := by
      rw [zero_add, Real.one_rpow, Real.zero_rpow hq_pos.ne', sub_zero]
      have h2 : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow (by norm_num) hq_pos.le
      nlinarith
    have h2 : 0 ≤ (q * 2 ^ q) * (0 : ℝ) ^ (q * α) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl (q * α))
    push_cast
    linarith
  · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hpow : (n : ℝ) ^ (q - 1) ≤ (n : ℝ) ^ (q * α) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hq1_le
    have hmul : (q * 2 ^ q) * (n : ℝ) ^ (q - 1) ≤ (q * 2 ^ q) * (n : ℝ) ^ (q * α) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith

/-- For $q \ge 1$ and $(q - 1) / q \le \alpha$, the power-ray space
$X_q = \{n^q : n \in \mathbb{N}\}$ is $(\alpha, q 2^q)$-connected and hence $\alpha$-connected
(`\label{ex1}`, `sparse.tex:1008–1027`). -/
theorem isAlphaKConnected_powerRaySet_of_le {q α : ℝ}
    (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α) :
    IsAlphaKConnected (0 : ℝ) α (q * 2 ^ q) (powerRaySet q) := by
  rw [powerRaySet_def]
  exact isAlphaKConnected_range_of_forall_succ_aux (isAlphaKClose_powerRaySet_succ_of_le hq hα)

/-- For $q \ge 1$ and $(q - 1) / q \le \alpha$, the power-ray space $X_q$ is $\alpha$-connected
(`\label{ex1}`, `sparse.tex:1008–1027`). -/
theorem isAlphaConnected_powerRaySet_of_le {q α : ℝ}
    (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α) :
    IsAlphaConnected (0 : ℝ) α (powerRaySet q) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  exact isAlphaConnected_iff.mpr
    ⟨q * 2 ^ q, by positivity, isAlphaKConnected_powerRaySet_of_le hq hα⟩

private theorem subsingleton_alphaEnd_of_monotone_succ_close_aux
    {α K₀ : ℝ} {a : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n) (ha_mono : Monotone a)
    (hstep : ∀ n, IsAlphaKClose (0 : ℝ) α K₀ (a n) (a (n + 1))) :
    Subsingleton (AlphaEnd (0 : ℝ) α (range a)) := by
  refine Subsingleton.intro fun e₁ e₂ ↦ ?_
  refine Quotient.inductionOn₂ e₁ e₂ fun ⟨K₁, q₁⟩ ⟨K₂, q₂⟩ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  apply Quotient.sound
  set L : ℝ := max K₀ (max K₁.1 K₂.1)
  have hK₀L : K₀ ≤ L := le_max_left _ _
  have hK₁L : K₁.1 ≤ L := (le_max_left K₁.1 K₂.1).trans (le_max_right _ _)
  have hK₂L : K₂.1 ≤ L := (le_max_right K₁.1 K₂.1).trans (le_max_right _ _)
  refine ⟨L, hK₁L, hK₂L, ?_⟩
  rw [alphaKQuasiRayEquiv_iff]
  intro R hR
  rw [alphaKQuasiRaySameComponentAt_iff]
  obtain ⟨N₁, hN₁⟩ := x₁.2.2.2.2.1 R hR
  obtain ⟨N₂, hN₂⟩ := x₂.2.2.2.2.1 R hR
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨i, hi⟩ := x₁.2.2.1 (mem_range_self n)
  obtain ⟨j, hj⟩ := x₂.2.2.1 (mem_range_self n)
  have hi_out : a i ∉ Metric.ball (0 : ℝ) R := by rw [hi]; exact (hN₁ n hn₁).1
  have hj_out : a j ∉ Metric.ball (0 : ℝ) R := by rw [hj]; exact (hN₂ n hn₂).1
  have hR_le_i : R ≤ a i := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg i), not_lt] at hi_out
  have hR_le_j : R ≤ a j := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg j), not_lt] at hj_out
  have hmem_out : ∀ k, min i j ≤ k → a k ∈ range a \ Metric.ball (0 : ℝ) R := by
    intro k hk
    refine ⟨mem_range_self k, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg k), not_lt]
    rcases min_cases i j with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hk; exact hR_le_i.trans (ha_mono hk)
    · rw [hmin] at hk; exact hR_le_j.trans (ha_mono hk)
  rw [← hi, ← hj]
  rcases le_total i j with hij | hji
  · refine (isAlphaKChained_of_le_aux hij
      (fun k hik _ ↦ hmem_out k ((min_le_left i j).trans hik))
      (fun k _ _ ↦ hstep k)).mono_K hK₀L
  · refine ((isAlphaKChained_of_le_aux hji
      (fun k hjk _ ↦ hmem_out k ((min_le_right i j).trans hjk))
      (fun k _ _ ↦ hstep k)).symm).mono_K hK₀L

private theorem nonempty_unique_of_nonempty_subsingleton_aux {T : Type*}
    (hne : Nonempty T) (hsub : Subsingleton T) : Nonempty (Unique T) := by
  obtain ⟨x⟩ := hne
  exact ⟨⟨⟨x⟩, fun y ↦ hsub.elim y x⟩⟩

/-- **Example 5.1 (general $q \ge 1$, `sparse.tex:1005–1028`)**:
For $q \ge 1$ and $(q - 1) / q \le \alpha \le 1$, the power-ray space
$X_q = \{n^q : n \in \mathbb{N}\}$ has a unique $\alpha$-end. -/
theorem nonempty_unique_alphaEnd_powerRaySet_of_le {q α : ℝ}
    (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α) (hα1 : α ≤ 1) :
    Nonempty (Unique (AlphaEnd (0 : ℝ) α (powerRaySet q))) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hq0 : 0 ≤ q := hq_pos.le
  set p : ℝ := (q - 1) / q
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr hq) hq0
  have hα0 : 0 ≤ α := hp0.trans hα
  have ha_nonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ q :=
    fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) q
  have ha_mono : Monotone (fun n : ℕ ↦ (n : ℝ) ^ q) :=
    fun m n hmn ↦ Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hq0
  have hsub : Subsingleton (AlphaEnd (0 : ℝ) α (powerRaySet q)) := by
    rw [powerRaySet_def]
    exact subsingleton_alphaEnd_of_monotone_succ_close_aux ha_nonneg ha_mono
      (isAlphaKClose_powerRaySet_succ_of_le hq hα)
  refine nonempty_unique_of_nonempty_subsingleton_aux ?_ hsub
  set K₀ : ℝ := q * 2 ^ q
  have h2pow_ge2 : (2 : ℝ) ≤ 2 ^ q := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
    rwa [Real.rpow_one] at this
  have hK₀_ge2 : 2 ≤ K₀ := by
    dsimp [K₀]
    nlinarith
  set B : ℝ := 12 * K₀
  have hB_ge24 : 24 ≤ B := by dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hB_le_Bq : B ≤ B ^ q := by
    have h1 : B ^ (1 : ℝ) ≤ B ^ q :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hq
    rwa [Real.rpow_one] at h1
  set K' : ℝ := (B ^ q - 2) / 3
  have hK₀_le_K' : K₀ ≤ K' := by
    dsimp [K', B] at hB_le_Bq ⊢
    linarith
  have hK'_ge1 : 1 ≤ K' := by linarith
  have hK'_pos : 0 < K' := zero_lt_one.trans_le hK'_ge1
  have h3K'_eq : 3 * K' + 2 = B ^ q := by dsimp [K']; ring
  have hK₀_scale : K₀ * (3 * K' + 2) ^ p ≤ K' / 2 := by
    rw [h3K'_eq, ← Real.rpow_mul hB_pos.le]
    have hqp : q * p = q - 1 := mul_div_cancel₀ (q - 1) hq_pos.ne'
    rw [hqp]
    have hB_split : B * B ^ (q - 1) = B ^ q := by
      have h1 : B ^ (1 : ℝ) * B ^ (q - 1) = B ^ (1 + (q - 1)) :=
        (Real.rpow_add hB_pos 1 (q - 1)).symm
      rw [Real.rpow_one, add_sub_cancel] at h1
      exact h1
    have hKB : K₀ * B ^ (q - 1) = B ^ q / 12 := by
      have : K₀ = B / 12 := by dsimp [B]; ring
      rw [this, div_mul_eq_mul_div, hB_split]
    rw [hKB, ← h3K'_eq]
    linarith
  set a := realAlphaKRay α K'
  set k : ℕ → ℕ := fun m ↦ Nat.floor ((a m) ^ (1 / q))
  set x : ℕ → ℝ := fun m ↦ ((k m : ℕ) : ℝ) ^ q
  set K : ℝ := (K' + K₀) * ((2 : ℝ) ^ q) ^ α + 2 * K' + 2 * K₀
  have hK : 0 < K := by positivity
  have ha_nonneg' : ∀ m, 0 ≤ a m := realAlphaKRay_nonneg hK'_pos.le
  have ha_mono' : Monotone a := (realAlphaKRay_strictMono hK'_pos).monotone
  have hx_nonneg : ∀ m, 0 ≤ x m := fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg _) q
  have hk_mono : Monotone k := fun m n hmn ↦
    Nat.floor_mono (Real.rpow_le_rpow (ha_nonneg' m) (ha_mono' hmn) (by positivity))
  have hx_mono : Monotone x := fun m n hmn ↦
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hk_mono hmn)) hq0
  have hk_le_rpow : ∀ m, (k m : ℝ) ≤ (a m) ^ (1 / q) :=
    fun m ↦ Nat.floor_le (Real.rpow_nonneg (ha_nonneg' m) (1 / q))
  have hrpow_lt_k : ∀ m, (a m) ^ (1 / q) < (k m : ℝ) + 1 :=
    fun m ↦ Nat.lt_floor_add_one ((a m) ^ (1 / q))
  have hrpow_q_cancel : ∀ u ≥ (0 : ℝ), (u ^ (1 / q)) ^ q = u := by
    intro u hu
    rw [← Real.rpow_mul hu, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hx_le_a : ∀ m, x m ≤ a m := by
    intro m
    dsimp [x]
    have h1 : ((k m : ℝ) ^ q) ≤ ((a m) ^ (1 / q)) ^ q :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hk_le_rpow m) hq0
    rwa [hrpow_q_cancel (a m) (ha_nonneg' m)] at h1
  have ha_le_k_succ : ∀ m, a m ≤ ((k m : ℝ) + 1) ^ q := by
    intro m
    have h1 : ((a m) ^ (1 / q)) ^ q ≤ ((k m : ℝ) + 1) ^ q :=
      Real.rpow_le_rpow (Real.rpow_nonneg (ha_nonneg' m) (1 / q)) (hrpow_lt_k m).le hq0
    rwa [hrpow_q_cancel (a m) (ha_nonneg' m)] at h1
  have ha_sub_x_le_p : ∀ m, a m - x m ≤ K₀ * (a m) ^ p + K₀ := by
    intro m
    have h1 : a m - x m ≤ ((k m : ℝ) + 1) ^ q - (k m : ℝ) ^ q := by
      have := ha_le_k_succ m
      dsimp [x]
      linarith
    have h2 : ((k m : ℝ) + 1) ^ q - (k m : ℝ) ^ q ≤ K₀ * (k m : ℝ) ^ (q - 1) + K₀ :=
      succ_rpow_sub_le_powerRayStepConst hq (Nat.cast_nonneg (k m))
    have h3 : (k m : ℝ) ^ (q - 1) ≤ ((a m) ^ (1 / q)) ^ (q - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hk_le_rpow m) (sub_nonneg.mpr hq)
    have h4 : ((a m) ^ (1 / q)) ^ (q - 1) = (a m) ^ p := by
      rw [← Real.rpow_mul (ha_nonneg' m)]
      dsimp [p]
      rw [one_div_mul_eq_div]
    rw [h4] at h3
    have h5 : K₀ * (k m : ℝ) ^ (q - 1) ≤ K₀ * (a m) ^ p :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have ha_sub_x_le_α : ∀ m, a m - x m ≤ K₀ * (a m) ^ α + 2 * K₀ := by
    intro m
    have h1 := ha_sub_x_le_p m
    have h2 := rpow_le_rpow_add_one_of_nonneg_of_le (ha_nonneg' m) hp0 hα
    have h3 : K₀ * (a m) ^ p ≤ K₀ * ((a m) ^ α + 1) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have ha_succ_sub_x_le : ∀ m,
      a (m + 1) - x (m + 1) ≤ 2⁻¹ * (a (m + 1) - a m) + K' / 2 + K₀ := by
    intro m
    have hrec : a (m + 1) = a m + K' * (a m) ^ α + K' := by
      simpa [a] using realAlphaKRay_succ α K' m
    have h_am_α : (a m) ^ α ≤ a m + 1 :=
      rpow_le_self_add_one_of_le_one (ha_nonneg' m) hα0 hα1
    have h_am1_le : a (m + 1) ≤ (K' + 1) * a m + (2 * K' + 1) := by
      have : K' * (a m) ^ α ≤ K' * (a m + 1) :=
        mul_le_mul_of_nonneg_left h_am_α hK'_pos.le
      linarith
    have h_am1_p : (a (m + 1)) ^ p ≤
        ((K' + 1) + (2 * K' + 1)) ^ p * (a m) ^ p + ((K' + 1) + (2 * K' + 1)) ^ p :=
      rpow_le_of_le_linear_aux (ha_nonneg' (m + 1)) (ha_nonneg' m)
        (by linarith) (by linarith) hp0 h_am1_le
    have h_sum_eq : (K' + 1) + (2 * K' + 1) = 3 * K' + 2 := by ring
    rw [h_sum_eq] at h_am1_p
    have h_K0_am1_p : K₀ * (a (m + 1)) ^ p ≤
        (K' / 2) * (a m) ^ p + K' / 2 := by
      have h1 : K₀ * (a (m + 1)) ^ p ≤
          (K₀ * (3 * K' + 2) ^ p) * (a m) ^ p + K₀ * (3 * K' + 2) ^ p := by
        have := mul_le_mul_of_nonneg_left h_am1_p (by positivity : (0 : ℝ) ≤ K₀)
        linarith
      have h2 : (K₀ * (3 * K' + 2) ^ p) * (a m) ^ p ≤ (K' / 2) * (a m) ^ p :=
        mul_le_mul_of_nonneg_right hK₀_scale (Real.rpow_nonneg (ha_nonneg' m) p)
      linarith
    have h_p_le_α : (a m) ^ p ≤ (a m) ^ α + 1 :=
      rpow_le_rpow_add_one_of_nonneg_of_le (ha_nonneg' m) hp0 hα
    have h_K'_p : (K' / 2) * (a m) ^ p ≤ (K' / 2) * ((a m) ^ α + 1) :=
      mul_le_mul_of_nonneg_left h_p_le_α (by positivity)
    have h_sub := ha_sub_x_le_p (m + 1)
    linarith
  have hx_step : ∀ m, IsAlphaKClose (0 : ℝ) α K (x m) (x (m + 1)) := by
    intro m
    rw [isAlphaKClose_iff]
    have hle : x m ≤ x (m + 1) := hx_mono (Nat.le_succ m)
    have hd0 : dist (x m) 0 = x m := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg m)]
    have hd1 : dist (x (m + 1)) 0 = x (m + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg (m + 1))]
    have hd : dist (x m) (x (m + 1)) = x (m + 1) - x m := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [hd0, hd1, min_eq_left hle, hd]
    have hxm_pow : 0 ≤ (x m) ^ α := Real.rpow_nonneg (hx_nonneg m) α
    have h2q_pow : 0 ≤ ((2 : ℝ) ^ q) ^ α := Real.rpow_nonneg (by positivity) α
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have ha0 : a 0 = 0 := realAlphaKRay_zero α K'
      have h0pow : (0 : ℝ) ^ α ≤ 1 := by
        have := rpow_le_self_add_one_of_le_one le_rfl hα0 hα1
        linarith
      have ha1 : a 1 ≤ 2 * K' := by
        have hrec := realAlphaKRay_succ α K' 0
        change a 1 = a 0 + K' * (a 0) ^ α + K' at hrec
        rw [ha0] at hrec
        have : K' * (0 : ℝ) ^ α ≤ K' * 1 := mul_le_mul_of_nonneg_left h0pow hK'_pos.le
        linarith
      have hx1 : x 1 ≤ 2 * K' := (hx_le_a 1).trans ha1
      have hx0 : 0 ≤ x 0 := hx_nonneg 0
      have : 0 ≤ K * (x 0) ^ α := mul_nonneg hK.le hxm_pow
      dsimp [K] at this ⊢
      nlinarith
    · have ha_ge1 : 1 ≤ a m := by
        have h1 : (1 : ℝ) * K' ≤ (m : ℝ) * K' :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm_pos) hK'_pos.le
        have h2 : (m : ℝ) * K' ≤ a m := by
          simpa [a] using mul_le_realAlphaKRay hK'_pos.le m
        linarith
      have hk_ge1 : 1 ≤ (k m : ℝ) := by
        have h1 : (1 : ℕ) ≤ k m := by
          refine Nat.le_floor ?_
          push_cast
          exact Real.one_le_rpow ha_ge1 (by positivity)
        exact_mod_cast h1
      have ha_le_2qx : a m ≤ 2 ^ q * x m := by
        have h1 : a m ≤ ((k m : ℝ) + 1) ^ q := ha_le_k_succ m
        have h2 : ((k m : ℝ) + 1) ^ q ≤ (2 * (k m : ℝ)) ^ q :=
          Real.rpow_le_rpow (by positivity) (by linarith) hq0
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h2
        exact h1.trans h2
      have hpow_le : (a m) ^ α ≤ ((2 : ℝ) ^ q) ^ α * (x m) ^ α := by
        have h1 := Real.rpow_le_rpow (ha_nonneg' m) ha_le_2qx hα0
        rwa [Real.mul_rpow (by positivity) (hx_nonneg m)] at h1
      have hrec : a (m + 1) = a m + K' * (a m) ^ α + K' := by
        simpa [a] using realAlphaKRay_succ α K' m
      have hx1_le : x (m + 1) ≤ a (m + 1) := hx_le_a (m + 1)
      have ha_sub : a m - x m ≤ K₀ * (a m) ^ α + 2 * K₀ := ha_sub_x_le_α m
      have hmul_le : (K' + K₀) * (a m) ^ α ≤ (K' + K₀) * (((2 : ℝ) ^ q) ^ α * (x m) ^ α) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hextra1 : 0 ≤ (2 * K' + 2 * K₀) * (x m) ^ α :=
        mul_nonneg (by positivity) hxm_pow
      have hextra2 : 0 ≤ (K' + K₀) * ((2 : ℝ) ^ q) ^ α :=
        mul_nonneg (by positivity) h2q_pow
      dsimp [K]
      linarith
  set C : ℝ := K' + 2 * K₀
  have hC : 0 ≤ C := by positivity
  have hqi_le : ∀ {m n : ℕ}, m ≤ n →
      2⁻¹ * (a n - a m) - C ≤ x n - x m ∧ x n - x m ≤ 2 * (a n - a m) + C := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp [hC]
    · obtain ⟨n', rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le m).trans_lt hlt))
      have hmn' : m ≤ n' := Nat.lt_succ_iff.mp hlt
      have ham_le : a m ≤ a n' := ha_mono' hmn'
      have hstep_n : a (n' + 1) - x (n' + 1) ≤
          2⁻¹ * (a (n' + 1) - a n') + K' / 2 + K₀ := ha_succ_sub_x_le n'
      have hxm_le : x m ≤ a m := hx_le_a m
      have hxn_le : x (n' + 1) ≤ a (n' + 1) := hx_le_a (n' + 1)
      have hrec_m : a (m + 1) = a m + K' * (a m) ^ α + K' := by
        simpa [a] using realAlphaKRay_succ α K' m
      have hm1_le : a (m + 1) ≤ a (n' + 1) := ha_mono' (Nat.succ_le_succ hmn')
      have ham_sub : a m - x m ≤ K₀ * (a m) ^ α + 2 * K₀ := ha_sub_x_le_α m
      have hK0_le_K' : K₀ * (a m) ^ α ≤ K' * (a m) ^ α :=
        mul_le_mul_of_nonneg_right hK₀_le_K' (Real.rpow_nonneg (ha_nonneg' m) α)
      dsimp [C]
      constructor <;> linarith
  have hquasi : IsAlphaKQuasiRay (0 : ℝ) α K (powerRaySet q) x := by
    rw [isAlphaKQuasiRay_def]
    refine ⟨hK, ?_, isAlphaKConnected_range_of_forall_succ_aux hx_step, ?_, ?_⟩
    · rintro _ ⟨m, rfl⟩
      rw [mem_powerRaySet_iff]
      exact ⟨k m, rfl⟩
    · intro R hR
      obtain ⟨N, hN⟩ := exists_nat_ge (((R ^ (1 / q) + 1) ^ q) / K')
      have hout : ∀ j ≥ N, x j ∉ Metric.ball (0 : ℝ) R := by
        intro j hj
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hx_nonneg j), not_lt]
        have hj_a : (N : ℝ) * K' ≤ a j :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hK'_pos.le).trans
            (by simpa [a] using mul_le_realAlphaKRay hK'_pos.le j)
        have hR_le_aj : (R ^ (1 / q) + 1) ^ q ≤ a j :=
          ((div_le_iff₀ hK'_pos).mp hN).trans hj_a
        have h1 : ((R ^ (1 / q) + 1) ^ q) ^ (1 / q) ≤ (a j) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity) hR_le_aj (by positivity)
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne',
          Real.rpow_one] at h1
        have h2 : R ^ (1 / q) ≤ (k j : ℝ) := by
          have := (hrpow_lt_k j).le
          linarith
        have h3 : (R ^ (1 / q)) ^ q ≤ (k j : ℝ) ^ q :=
          Real.rpow_le_rpow (Real.rpow_nonneg hR.le (1 / q)) h2 hq0
        rw [hrpow_q_cancel R hR.le] at h3
        exact h3
      refine ⟨N, fun n hn ↦ ⟨hout n hn, ?_⟩⟩
      exact isAlphaKChained_of_le_aux hn
        (fun j hNj _ ↦ ⟨mem_range_self j, hout j hNj⟩)
        (fun j _ _ ↦ hx_step j)
    · refine ⟨K', 2, C, hK'_pos, by norm_num, hC, fun m n ↦ ?_⟩
      rw [Real.dist_eq, Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [abs_sub_comm (a m) (a n), abs_of_nonneg (sub_nonneg.mpr (ha_mono' hmn)),
          abs_sub_comm (x m) (x n), abs_of_nonneg (sub_nonneg.mpr (hx_mono hmn))]
        exact hqi_le hmn
      · rw [abs_of_nonneg (sub_nonneg.mpr (ha_mono' hnm)),
          abs_of_nonneg (sub_nonneg.mpr (hx_mono hnm))]
        exact hqi_le hnm
  exact ⟨alphaKEndToAlphaEnd (0 : ℝ) α (powerRaySet q) ⟨K, hK⟩
    (Quotient.mk (alphaKQuasiRaySetoid (0 : ℝ) α K (powerRaySet q)) ⟨x, hquasi⟩)⟩

end Papers.arxiv_2606_12202
