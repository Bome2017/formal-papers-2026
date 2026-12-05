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
public import Papers.arxiv_2606_12202.Section5Examples
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 5 Example 5.5: Products of Power-Ray Spaces $X_{q_1} \times X_{q_2}$

This module formalizes **Example 5.5** (`\label{ex5}`, `sparse.tex:1083–1093`) of William Geller
and Michał Misiurewicz, *Sparse metric spaces and sparse ends* (`arXiv:2606.12202v1`), studying
the product $X = X_{q_1} \times X_{q_2} \subset \mathbb{R} \times \mathbb{R}$ (with the canonical
$\ell^\infty$ product metric and basepoint $(0, 0)$) for $q_1, q_2 \ge 1$ and $0 \le \alpha \le 1$:

* **Regime 1 ($\alpha \ge (q_1 - 1)/q_1$ and $\alpha \ge (q_2 - 1)/q_2$)**:
  `example_5_5_isAlphaConnected_of_ge_both` and `example_5_5_unique_alphaEnd_of_ge_both` show that
  $X_{q_1} \times X_{q_2}$ is $\alpha$-connected and has a unique $\alpha$-end.
* **Regime 2 (intermediate: $(q_1 - 1)/q_1 \le \alpha < (q_2 - 1)/q_2$, or symmetrically)**:
  The source paper asserts that $X_{q_1} \times X_{q_2}$ has infinitely (countably) many
  $\alpha$-ends in this regime. In fact:
  * For $\alpha > 0$, `example_5_5_isAlphaConnected_of_pos_of_ge_left` shows that
    $X_{q_1} \times X_{q_2}$ is still $\alpha$-connected (and every complement of a ball is
    $(\alpha, K_1)$-connected).
  * For $\alpha = 0$ (which forces $q_1 = 1 < q_2$), `example_5_5_not_isAlphaConnected_zero_of_lt`
    and `example_5_5_infinite_alphaKEnd_zero_of_lt` show that $X_1 \times X_{q_2}$ is not
    $0$-connected and has infinitely many $(0, K)$-ends at every fixed $K \ge 1$.
  * Nevertheless, for **all** $\alpha \in [0, 1]$ with $(q_1 - 1)/q_1 \le \alpha$ (including
    $\alpha = 0$), `example_5_5_unique_alphaEnd_of_ge_left` (and its symmetric counterpart
    `example_5_5_unique_alphaEnd_of_ge_right`) proves that $X_{q_1} \times X_{q_2}$ has a
    **unique** $\alpha$-end in the direct limit $\mathcal{E}^\alpha_\infty$.
  * `not_infinite_alphaEnd_example_5_5_intermediate` records the disproof of the paper's claim of
    infinitely many $\alpha$-ends in the intermediate regime (under standard Lean axioms), together
    with the non-vacuity witness `example_5_5_intermediate_nonvacuous`.
* **Regime 3 ($0 \le \alpha < (q_1 - 1)/q_1$ and $\alpha < (q_2 - 1)/q_2$)**:
  `example_5_5_isEmpty_alphaEnd_of_lt_both` proves that $X_{q_1} \times X_{q_2}$ has no
  $\alpha$-ends.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Carrier Definition and Basic Product Metric Helpers -/

/-- The product space $X_{q_1} \times X_{q_2} \subseteq \mathbb{R} \times \mathbb{R}$ of two
power-ray spaces, equipped with the canonical product metric $d((a, b), (a', b')) =
\max(|a - a'|, |b - b'|)$. -/
noncomputable def powerProdSet (q₁ q₂ : ℝ) : Set (ℝ × ℝ) :=
  powerRaySet q₁ ×ˢ powerRaySet q₂

theorem powerProdSet_def (q₁ q₂ : ℝ) :
    powerProdSet q₁ q₂ = powerRaySet q₁ ×ˢ powerRaySet q₂ := by
  rfl

@[simp]
theorem mem_powerProdSet_iff {q₁ q₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ powerProdSet q₁ q₂ ↔
      (∃ m : ℕ, (m : ℝ) ^ q₁ = p.1) ∧ (∃ n : ℕ, (n : ℝ) ^ q₂ = p.2) := by
  simp only [powerProdSet, Set.mem_prod, mem_powerRaySet_iff]

private theorem zero_mem_powerRaySet {q : ℝ} (hq : 0 < q) : (0 : ℝ) ∈ powerRaySet q := by
  rw [mem_powerRaySet_iff]
  refine ⟨0, ?_⟩
  simp [Real.zero_rpow hq.ne']

private theorem dist_prod_zero_eq_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    dist (a, b) (0 : ℝ × ℝ) = max a b := by
  rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_nonneg ha, abs_of_nonneg hb]

private theorem rpow_sub_one_le_succ_rpow_sub_aux {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) :
    x ^ (q - 1) ≤ (x + 1) ^ q - x ^ q := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : x ^ (q - 1) ≤ (x + 1) ^ (q - 1) :=
    Real.rpow_le_rpow hx.le (by linarith) (sub_nonneg.mpr hq)
  have h2 : x ^ (q - 1) * (x + 1) ≤ (x + 1) ^ (q - 1) * (x + 1) :=
    mul_le_mul_of_nonneg_right h1 hx1.le
  have h3 : (x + 1) ^ (q - 1) * (x + 1) = (x + 1) ^ q := by
    conv_rhs => rw [← sub_add_cancel q 1, Real.rpow_add hx1, Real.rpow_one]
  have h4 : x ^ (q - 1) * (x + 1) = x ^ q + x ^ (q - 1) := by
    rw [mul_add, mul_one]
    have : x ^ (q - 1) * x = x ^ q := by
      conv_rhs => rw [← sub_add_cancel q 1, Real.rpow_add hx, Real.rpow_one]
    linarith
  linarith

private theorem isAlphaKChained_of_le_prod {α K : ℝ} {S : Set (ℝ × ℝ)} {a : ℕ → ℝ × ℝ}
    {m n : ℕ} (hmn : m ≤ n)
    (hmem : ∀ k, m ≤ k → k ≤ n → a k ∈ S)
    (hstep : ∀ k, m ≤ k → k < n → IsAlphaKClose (0 : ℝ × ℝ) α K (a k) (a (k + 1))) :
    IsAlphaKChained (0 : ℝ × ℝ) α K S (a m) (a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem m le_rfl le_rfl)
  | succ k hmk ih =>
    have ih' : IsAlphaKChained (0 : ℝ × ℝ) α K S (a m) (a k) :=
      ih (fun j hmj hjk ↦ hmem j hmj (hjk.trans (Nat.le_succ k)))
        (fun j hmj hjk ↦ hstep j hmj (lt_of_lt_of_le hjk (Nat.le_succ k)))
    have hlast : IsAlphaKChained (0 : ℝ × ℝ) α K S (a k) (a (k + 1)) :=
      (hstep k hmk (Nat.lt_succ_self k)).isAlphaKChained
        (hmem k hmk (Nat.le_succ k)) (hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl)
    exact ih'.trans hlast

private theorem isAlphaKClose_horiz_succ {q₁ α : ℝ}
    (hq₁ : 1 ≤ q₁) (h1 : (q₁ - 1) / q₁ ≤ α) {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    IsAlphaKClose (0 : ℝ × ℝ) α (q₁ * 2 ^ q₁)
      (((m : ℝ) ^ q₁), b) ((((m + 1 : ℕ) : ℝ) ^ q₁), b) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq₁) hq₁_pos.le).trans h1
  have hm0 : 0 ≤ (m : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg m) q₁
  have hm1 : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg (m + 1)) q₁
  have hle : (m : ℝ) ^ q₁ ≤ ((m + 1 : ℕ) : ℝ) ^ q₁ :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_succ m) hq₁_pos.le
  have hclose1 := isAlphaKClose_powerRaySet_succ_of_le hq₁ h1 m
  rw [isAlphaKClose_iff] at hclose1 ⊢
  have hd0 : dist ((m : ℝ) ^ q₁) 0 = (m : ℝ) ^ q₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hm0]
  have hd1 : dist (((m + 1 : ℕ) : ℝ) ^ q₁) 0 = ((m + 1 : ℕ) : ℝ) ^ q₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hm1]
  rw [hd0, hd1, min_eq_left hle] at hclose1
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
    dist_prod_zero_eq_max hm0 hb, dist_prod_zero_eq_max hm1 hb]
  have hmin_ge : (m : ℝ) ^ q₁ ≤ min (max ((m : ℝ) ^ q₁) b) (max (((m + 1 : ℕ) : ℝ) ^ q₁) b) :=
    le_min (le_max_left _ _) (hle.trans (le_max_left _ _))
  have hpow : ((m : ℝ) ^ q₁) ^ α ≤
      (min (max ((m : ℝ) ^ q₁) b) (max (((m + 1 : ℕ) : ℝ) ^ q₁) b)) ^ α :=
    Real.rpow_le_rpow hm0 hmin_ge hα0
  have hmul : (q₁ * 2 ^ q₁) * ((m : ℝ) ^ q₁) ^ α ≤
      (q₁ * 2 ^ q₁) * (min (max ((m : ℝ) ^ q₁) b) (max (((m + 1 : ℕ) : ℝ) ^ q₁) b)) ^ α :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

private theorem isAlphaKClose_vert_succ {q₂ α : ℝ}
    (hq₂ : 1 ≤ q₂) (h2 : (q₂ - 1) / q₂ ≤ α) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    IsAlphaKClose (0 : ℝ × ℝ) α (q₂ * 2 ^ q₂)
      (a, ((n : ℝ) ^ q₂)) (a, (((n + 1 : ℕ) : ℝ) ^ q₂)) := by
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq₂) hq₂_pos.le).trans h2
  have hn0 : 0 ≤ (n : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg n) q₂
  have hn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) q₂
  have hle : (n : ℝ) ^ q₂ ≤ ((n + 1 : ℕ) : ℝ) ^ q₂ :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) hq₂_pos.le
  have hclose2 := isAlphaKClose_powerRaySet_succ_of_le hq₂ h2 n
  rw [isAlphaKClose_iff] at hclose2 ⊢
  have hd0 : dist ((n : ℝ) ^ q₂) 0 = (n : ℝ) ^ q₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn0]
  have hd1 : dist (((n + 1 : ℕ) : ℝ) ^ q₂) 0 = ((n + 1 : ℕ) : ℝ) ^ q₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hn1]
  rw [hd0, hd1, min_eq_left hle] at hclose2
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
    dist_prod_zero_eq_max ha hn0, dist_prod_zero_eq_max ha hn1]
  have hmin_ge : (n : ℝ) ^ q₂ ≤ min (max a ((n : ℝ) ^ q₂)) (max a (((n + 1 : ℕ) : ℝ) ^ q₂)) :=
    le_min (le_max_right _ _) (hle.trans (le_max_right _ _))
  have hpow : ((n : ℝ) ^ q₂) ^ α ≤
      (min (max a ((n : ℝ) ^ q₂)) (max a (((n + 1 : ℕ) : ℝ) ^ q₂))) ^ α :=
    Real.rpow_le_rpow hn0 hmin_ge hα0
  have hmul : (q₂ * 2 ^ q₂) * ((n : ℝ) ^ q₂) ^ α ≤
      (q₂ * 2 ^ q₂) * (min (max a ((n : ℝ) ^ q₂)) (max a (((n + 1 : ℕ) : ℝ) ^ q₂))) ^ α :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

private theorem nonempty_alphaEnd_powerProdSet_of_ge_left {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα1 : α ≤ 1) (h1 : (q₁ - 1) / q₁ ≤ α) :
    Nonempty (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂)) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq₁) hq₁_pos.le).trans h1
  obtain ⟨u⟩ := nonempty_unique_alphaEnd_powerRaySet_of_le hq₁ h1 hα1
  let ι : ℝ → ℝ × ℝ := fun a ↦ (a, 0)
  have hι : Metric.IsQuasiIsometricEmbedding 1 0 ι := by
    rw [Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨le_rfl, le_rfl, fun a b ↦ ?_⟩
    simp [ι, Prod.dist_eq]
  have hsub : ι '' powerRaySet q₁ ⊆ powerProdSet q₁ q₂ := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨ha, zero_mem_powerRaySet hq₂_pos⟩
  exact ⟨alphaEndMapOfQuasiIsometricEmbedding (0 : ℝ) (0 : ℝ × ℝ) hι hα0 hsub u.default⟩

private theorem nonempty_unique_of_nonempty_subsingleton_prod {T : Type*}
    (hne : Nonempty T) (hsub : Subsingleton T) : Nonempty (Unique T) := by
  obtain ⟨x⟩ := hne
  exact ⟨⟨⟨x⟩, fun y ↦ hsub.elim y x⟩⟩

/-! ### Positive-$\alpha$ Connectedness Outside Every Ball (Left Threshold Met) -/

private theorem isAlphaKConnected_powerProdSet_diff_ball_of_pos_of_ge_left {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα : 0 < α) (h1 : (q₁ - 1) / q₁ ≤ α) (R : ℝ) :
    IsAlphaKConnected (0 : ℝ × ℝ) α (q₁ * 2 ^ q₁)
      (powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  set K₁ : ℝ := q₁ * 2 ^ q₁
  have hK₁_pos : 0 < K₁ := by positivity
  rw [isAlphaKConnected_iff]
  rintro ⟨a₁, b₁⟩ ⟨h1_mem, h1_ball⟩ ⟨a₂, b₂⟩ ⟨h2_mem, h2_ball⟩
  rw [mem_powerProdSet_iff] at h1_mem h2_mem
  rcases h1_mem with ⟨⟨m₁, rfl⟩, ⟨n₁, rfl⟩⟩
  rcases h2_mem with ⟨⟨m₂, rfl⟩, ⟨n₂, rfl⟩⟩
  have hb₁ : 0 ≤ (n₁ : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg n₁) q₂
  have hb₂ : 0 ≤ (n₂ : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg n₂) q₂
  have hqα_pos : 0 < q₁ * α := mul_pos hq₁_pos hα
  set B : ℝ := max ((n₁ : ℝ) ^ q₂) ((n₂ : ℝ) ^ q₂)
  have hB0 : 0 ≤ B := le_trans hb₁ (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (max R 0 ^ (1 / q₁)) ((B / K₁) ^ (1 / (q₁ * α))))
  set N : ℕ := max (max m₁ m₂) N₀
  have hN_m₁ : m₁ ≤ N := (le_max_left m₁ m₂).trans (le_max_left _ _)
  have hN_m₂ : m₂ ≤ N := (le_max_right m₁ m₂).trans (le_max_left _ _)
  have hN_N₀ : N₀ ≤ N := le_max_right _ _
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hRN : R ≤ (N : ℝ) ^ q₁ := by
    have h1' : max R 0 ^ (1 / q₁) ≤ (N : ℝ) :=
      (le_max_left _ _).trans (hN₀.trans (Nat.cast_le.mpr hN_N₀))
    have h2' : (max R 0 ^ (1 / q₁)) ^ q₁ ≤ (N : ℝ) ^ q₁ :=
      Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right R 0) _) h1' hq₁_pos.le
    rw [← Real.rpow_mul (le_max_right R 0), one_div_mul_cancel hq₁_pos.ne', Real.rpow_one] at h2'
    exact (le_max_left R 0).trans h2'
  have hBN : B ≤ K₁ * ((N : ℝ) ^ q₁) ^ α := by
    have h1' : (B / K₁) ^ (1 / (q₁ * α)) ≤ (N : ℝ) :=
      (le_max_right _ _).trans (hN₀.trans (Nat.cast_le.mpr hN_N₀))
    have h2' : ((B / K₁) ^ (1 / (q₁ * α))) ^ (q₁ * α) ≤ (N : ℝ) ^ (q₁ * α) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hB0 hK₁_pos.le) _) h1' hqα_pos.le
    rw [← Real.rpow_mul (div_nonneg hB0 hK₁_pos.le), one_div_mul_cancel hqα_pos.ne',
      Real.rpow_one] at h2'
    rw [← Real.rpow_mul hN0]
    exact (div_le_iff₀ hK₁_pos).mp h2' |>.trans_eq (mul_comm _ _)
  have hN_zero_mem : ((N : ℝ) ^ q₁, (0 : ℝ)) ∈
      powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R := by
    refine ⟨⟨mem_powerRaySet_iff.mpr ⟨N, rfl⟩, zero_mem_powerRaySet hq₂_pos⟩, ?_⟩
    rw [Metric.mem_ball, dist_prod_zero_eq_max (Real.rpow_nonneg hN0 q₁) le_rfl,
      max_eq_left (Real.rpow_nonneg hN0 q₁), not_lt]
    exact hRN
  have hchain_to_base : ∀ (m n : ℕ), m ≤ N → (n : ℝ) ^ q₂ ≤ B →
      (((m : ℝ) ^ q₁, (n : ℝ) ^ q₂) : ℝ × ℝ) ∉ Metric.ball (0 : ℝ × ℝ) R →
      IsAlphaKChained (0 : ℝ × ℝ) α K₁ (powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R)
        ((m : ℝ) ^ q₁, (n : ℝ) ^ q₂) ((N : ℝ) ^ q₁, 0) := by
    intro m n hmN hnB h_out
    have hn0 : 0 ≤ (n : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg n) q₂
    have hm0 : 0 ≤ (m : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg m) q₁
    rw [Metric.mem_ball, dist_prod_zero_eq_max hm0 hn0, not_lt] at h_out
    have hhoriz : IsAlphaKChained (0 : ℝ × ℝ) α K₁
        (powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R)
        ((m : ℝ) ^ q₁, (n : ℝ) ^ q₂) ((N : ℝ) ^ q₁, (n : ℝ) ^ q₂) := by
      refine isAlphaKChained_of_le_prod (a := fun k ↦ ((k : ℝ) ^ q₁, (n : ℝ) ^ q₂)) hmN ?_ ?_
      · intro k hmk _
        refine ⟨mem_powerProdSet_iff.mpr ⟨⟨k, rfl⟩, ⟨n, rfl⟩⟩, ?_⟩
        have hk0 : 0 ≤ (k : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg k) q₁
        rw [Metric.mem_ball, dist_prod_zero_eq_max hk0 hn0, not_lt]
        have hmk_pow : (m : ℝ) ^ q₁ ≤ (k : ℝ) ^ q₁ :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmk) hq₁_pos.le
        exact h_out.trans (max_le_max_right _ hmk_pow)
      · intro k _ _
        exact isAlphaKClose_horiz_succ hq₁ h1 hn0 k
    have hjump : IsAlphaKClose (0 : ℝ × ℝ) α K₁
        ((N : ℝ) ^ q₁, (n : ℝ) ^ q₂) ((N : ℝ) ^ q₁, 0) := by
      rw [isAlphaKClose_iff, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
        Real.dist_eq, sub_zero, abs_of_nonneg hn0,
        dist_prod_zero_eq_max (Real.rpow_nonneg hN0 q₁) hn0,
        dist_prod_zero_eq_max (Real.rpow_nonneg hN0 q₁) le_rfl,
        max_eq_left (Real.rpow_nonneg hN0 q₁),
        min_eq_right (le_max_left ((N : ℝ) ^ q₁) ((n : ℝ) ^ q₂))]
      linarith
    exact hhoriz.trans (hjump.isAlphaKChained hhoriz.right_mem hN_zero_mem)
  exact (hchain_to_base m₁ n₁ hN_m₁ (le_max_left _ _) h1_ball).trans
    (hchain_to_base m₂ n₂ hN_m₂ (le_max_right _ _) h2_ball).symm

/-- **Example 5.5 ($\alpha > 0$, left threshold met)**:
For $q_1, q_2 \ge 1$, $\alpha > 0$, and $(q_1 - 1) / q_1 \le \alpha$, the product
$X_{q_1} \times X_{q_2}$ is $\alpha$-connected regardless of whether $\alpha \ge (q_2 - 1) / q_2$.
In particular, this already covers the intermediate regime $(q_1 - 1)/q_1 \le \alpha <
(q_2 - 1)/q_2$ whenever $\alpha > 0$. -/
theorem example_5_5_isAlphaConnected_of_pos_of_ge_left {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα : 0 < α) (h1 : (q₁ - 1) / q₁ ≤ α) :
    IsAlphaConnected (0 : ℝ × ℝ) α (powerProdSet q₁ q₂) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hconn := isAlphaKConnected_powerProdSet_diff_ball_of_pos_of_ge_left hq₁ hq₂ hα h1 0
  rw [Metric.ball_zero, sdiff_empty] at hconn
  exact hconn.isAlphaConnected (by positivity)

/-! ### Regime 1: Both Thresholds Met -/

/-- **Example 5.5 (Regime 1, $\alpha$-connectedness)**:
For $q_1, q_2 \ge 1$ and $\alpha \ge \max((q_1 - 1)/q_1, (q_2 - 1)/q_2)$, the product
$X_{q_1} \times X_{q_2}$ is $\alpha$-connected. -/
theorem example_5_5_isAlphaConnected_of_ge_both {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (h1 : (q₁ - 1) / q₁ ≤ α) (h2 : (q₂ - 1) / q₂ ≤ α) :
    IsAlphaConnected (0 : ℝ × ℝ) α (powerProdSet q₁ q₂) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  set K : ℝ := max (q₁ * 2 ^ q₁) (q₂ * 2 ^ q₂)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK_pos, ?_⟩
  rw [isAlphaKConnected_iff]
  have hto_zero : ∀ p ∈ powerProdSet q₁ q₂,
      IsAlphaKChained (0 : ℝ × ℝ) α K (powerProdSet q₁ q₂) (0 : ℝ × ℝ) p := by
    rintro ⟨a, b⟩ hab
    rw [mem_powerProdSet_iff] at hab
    rcases hab with ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
    have h0_mem : (0 : ℝ) ∈ powerRaySet q₁ := zero_mem_powerRaySet hq₁_pos
    have h0_eq : ((0 : ℕ) : ℝ) ^ q₁ = 0 := by simp [Real.zero_rpow hq₁_pos.ne']
    have h0_eq2 : ((0 : ℕ) : ℝ) ^ q₂ = 0 := by simp [Real.zero_rpow hq₂_pos.ne']
    have hvert : IsAlphaKChained (0 : ℝ × ℝ) α K (powerProdSet q₁ q₂)
        ((0 : ℝ), ((0 : ℕ) : ℝ) ^ q₂) ((0 : ℝ), ((n : ℝ) ^ q₂)) := by
      refine (isAlphaKChained_of_le_prod (S := powerProdSet q₁ q₂)
        (a := fun k ↦ ((0 : ℝ), (k : ℝ) ^ q₂)) (Nat.zero_le n)
        (fun k _ _ ↦ ⟨h0_mem, mem_powerRaySet_iff.mpr ⟨k, rfl⟩⟩)
        (fun k _ _ ↦ isAlphaKClose_vert_succ hq₂ h2 le_rfl k)).mono_K (le_max_right _ _)
    have hhoriz : IsAlphaKChained (0 : ℝ × ℝ) α K (powerProdSet q₁ q₂)
        (((0 : ℕ) : ℝ) ^ q₁, (n : ℝ) ^ q₂) ((m : ℝ) ^ q₁, (n : ℝ) ^ q₂) := by
      refine (isAlphaKChained_of_le_prod (a := fun k ↦ ((k : ℝ) ^ q₁, (n : ℝ) ^ q₂)) (Nat.zero_le m)
        (fun k _ _ ↦ mem_powerProdSet_iff.mpr ⟨⟨k, rfl⟩, ⟨n, rfl⟩⟩)
        (fun k _ _ ↦ isAlphaKClose_horiz_succ hq₁ h1
          (Real.rpow_nonneg (Nat.cast_nonneg n) q₂) k)).mono_K (le_max_left _ _)
    rw [h0_eq2] at hvert
    rw [h0_eq] at hhoriz
    exact hvert.trans hhoriz
  intro x hx y hy
  exact (hto_zero x hx).symm.trans (hto_zero y hy)

/-! ### Regime 2 at $\alpha = 0$: Vertical Barrier, Non-Connectedness, and Infinite $(0, K)$-Ends -/

private theorem eq_snd_of_isAlphaKClose_zero_of_gt_barrier {q₂ K : ℝ} {M m₁ m₂ : ℕ} {a₁ a₂ : ℝ}
    (hq₂ : 1 < q₂) (hM1 : 1 ≤ M) (hM : 2 * K < (M : ℝ) ^ (q₂ - 1))
    (hmax : M + 1 ≤ max m₁ m₂)
    (hclose : IsAlphaKClose (0 : ℝ × ℝ) 0 K (a₁, (m₁ : ℝ) ^ q₂) (a₂, (m₂ : ℝ) ^ q₂)) :
    m₁ = m₂ := by
  rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, Prod.dist_eq] at hclose
  have hdist2 : dist ((m₁ : ℝ) ^ q₂) ((m₂ : ℝ) ^ q₂) ≤ 2 * K := by
    have := le_max_right (dist a₁ a₂) (dist ((m₁ : ℝ) ^ q₂) ((m₂ : ℝ) ^ q₂))
    linarith
  have hstep_gt : ∀ {u v : ℕ}, u < v → M + 1 ≤ v →
      2 * K < (v : ℝ) ^ q₂ - (u : ℝ) ^ q₂ := by
    intro u v huv hv
    have hv_ge1 : 1 ≤ v := by omega
    have hu_le : u ≤ v - 1 := by omega
    have hM_le : M ≤ v - 1 := by omega
    have hv1_pos : (0 : ℝ) < ((v - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v - 1)
    have hpow_u : (u : ℝ) ^ q₂ ≤ ((v - 1 : ℕ) : ℝ) ^ q₂ :=
      Real.rpow_le_rpow (Nat.cast_nonneg u) (Nat.cast_le.mpr hu_le) (zero_le_one.trans hq₂.le)
    have hpow_step : ((v - 1 : ℕ) : ℝ) ^ (q₂ - 1) ≤ (v : ℝ) ^ q₂ - ((v - 1 : ℕ) : ℝ) ^ q₂ := by
      have h := rpow_sub_one_le_succ_rpow_sub_aux hq₂.le hv1_pos
      have hv_cast : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by
        rw [Nat.cast_sub hv_ge1, Nat.cast_one, sub_add_cancel]
      rwa [hv_cast] at h
    have hpow_M : (M : ℝ) ^ (q₂ - 1) ≤ ((v - 1 : ℕ) : ℝ) ^ (q₂ - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) (Nat.cast_le.mpr hM_le) (sub_nonneg.mpr hq₂.le)
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm₂_ge : M + 1 ≤ m₂ := by rwa [max_eq_right hlt.le] at hmax
    have hgt_diff := hstep_gt hlt hm₂_ge
    have hle_pow : (m₁ : ℝ) ^ q₂ ≤ (m₂ : ℝ) ^ q₂ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m₁) (Nat.cast_le.mpr hlt.le) (zero_le_one.trans hq₂.le)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_pow)] at hdist2
    linarith
  · have hm₁_ge : M + 1 ≤ m₁ := by rwa [max_eq_left hgt.le] at hmax
    have hgt_diff := hstep_gt hgt hm₁_ge
    have hle_pow : (m₂ : ℝ) ^ q₂ ≤ (m₁ : ℝ) ^ q₂ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m₂) (Nat.cast_le.mpr hgt.le) (zero_le_one.trans hq₂.le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle_pow)] at hdist2
    linarith

private theorem exists_zero_barrier {q₂ K : ℝ} (hq₂ : 1 < q₂) (hK : 0 < K) :
    ∃ M : ℕ, 1 ≤ M ∧ 2 * K < (M : ℝ) ^ (q₂ - 1) := by
  have hq : 0 < q₂ - 1 := sub_pos.mpr hq₂
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * K + 1) ^ (1 / (q₂ - 1)))
  refine ⟨max M₀ 1, le_max_right _ _, ?_⟩
  have hlt : (2 * K + 1) ^ (1 / (q₂ - 1)) < ((max M₀ 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left _ _))
  have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hlt hq
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq.ne', Real.rpow_one] at h1
  linarith

private theorem snd_le_of_isAlphaKChained_zero {q₂ K : ℝ} {M m₀ : ℕ} {x y : ℝ × ℝ}
    (hq₂ : 1 < q₂) (hM1 : 1 ≤ M) (hM : 2 * K < (M : ℝ) ^ (q₂ - 1))
    (hx2 : x.2 = (m₀ : ℝ) ^ q₂)
    (hch : IsAlphaKChained (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂) x y) :
    y.2 ≤ ((max M m₀ : ℕ) : ℝ) ^ q₂ := by
  have hq₂0 : 0 < q₂ := zero_lt_one.trans hq₂
  rw [isAlphaKChained_iff] at hch
  rcases hch with ⟨-, -, hrel⟩
  have hinv : ∀ z : ℝ × ℝ,
      Relation.ReflTransGen
        (fun a b ↦ a ∈ powerProdSet 1 q₂ ∧ b ∈ powerProdSet 1 q₂ ∧
          IsAlphaKClose (0 : ℝ × ℝ) 0 K a b) x z →
      ∃ n : ℕ, z.2 = (n : ℝ) ^ q₂ ∧ n ≤ max M m₀ := by
    intro z hz
    induction hz with
    | refl => exact ⟨m₀, hx2, le_max_right M m₀⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨nb, hnb_eq, hnb_le⟩
      obtain ⟨nc, hnc_eq⟩ := (mem_powerProdSet_iff.mp hbc.2.1).2
      refine ⟨nc, hnc_eq.symm, ?_⟩
      by_contra hgt
      push Not at hgt
      have hmax : M + 1 ≤ max nb nc := by omega
      have hb_eq : b = (b.1, (nb : ℝ) ^ q₂) := Prod.ext rfl hnb_eq
      have hc_eq : c = (c.1, (nc : ℝ) ^ q₂) := Prod.ext rfl hnc_eq.symm
      have hclose : IsAlphaKClose (0 : ℝ × ℝ) 0 K (b.1, (nb : ℝ) ^ q₂) (c.1, (nc : ℝ) ^ q₂) := by
        rw [← hb_eq, ← hc_eq]
        exact hbc.2.2
      have heq := eq_snd_of_isAlphaKClose_zero_of_gt_barrier hq₂ hM1 hM hmax hclose
      omega
  obtain ⟨ny, hny_eq, hny_le⟩ := hinv y hrel
  rw [hny_eq]
  exact Real.rpow_le_rpow (Nat.cast_nonneg ny) (Nat.cast_le.mpr hny_le) hq₂0.le

private theorem snd_eq_of_isAlphaKChained_zero_above_barrier {q₂ K : ℝ} {M m₀ : ℕ} {x y : ℝ × ℝ}
    (hq₂ : 1 < q₂) (hM1 : 1 ≤ M) (hM : 2 * K < (M : ℝ) ^ (q₂ - 1))
    (hm₀ : M + 1 ≤ m₀) (hx2 : x.2 = (m₀ : ℝ) ^ q₂)
    (hch : IsAlphaKChained (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂) x y) :
    y.2 = (m₀ : ℝ) ^ q₂ := by
  rw [isAlphaKChained_iff] at hch
  rcases hch with ⟨-, -, hrel⟩
  induction hrel with
  | refl => exact hx2
  | @tail b c _ hbc ih =>
    obtain ⟨nc, hnc_eq⟩ := (mem_powerProdSet_iff.mp hbc.2.1).2
    have hb_eq : b = (b.1, (m₀ : ℝ) ^ q₂) := Prod.ext rfl ih
    have hc_eq : c = (c.1, (nc : ℝ) ^ q₂) := Prod.ext rfl hnc_eq.symm
    have hclose : IsAlphaKClose (0 : ℝ × ℝ) 0 K (b.1, (m₀ : ℝ) ^ q₂) (c.1, (nc : ℝ) ^ q₂) := by
      rw [← hb_eq, ← hc_eq]
      exact hbc.2.2
    have hmax : M + 1 ≤ max m₀ nc := hm₀.trans (le_max_left m₀ nc)
    have heq := eq_snd_of_isAlphaKClose_zero_of_gt_barrier hq₂ hM1 hM hmax hclose
    rw [← hnc_eq, ← heq]

/-- **Example 5.5 ($\alpha = 0$, $q_1 = 1 < q_2$, failure of $0$-connectedness)**:
For $q_2 > 1$, the product $X_1 \times X_{q_2}$ is not $0$-connected. -/
theorem example_5_5_not_isAlphaConnected_zero_of_lt {q₂ : ℝ} (hq₂ : 1 < q₂) :
    ¬ IsAlphaConnected (0 : ℝ × ℝ) 0 (powerProdSet 1 q₂) := by
  rw [isAlphaConnected_iff]
  rintro ⟨K, hK, hconn⟩
  obtain ⟨M, hM1, hM⟩ := exists_zero_barrier hq₂ hK
  rw [isAlphaKConnected_iff] at hconn
  have h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ powerProdSet 1 q₂ :=
    ⟨zero_mem_powerRaySet zero_lt_one, zero_mem_powerRaySet (zero_lt_one.trans hq₂)⟩
  have h1_mem : ((0 : ℝ), ((M + 1 : ℕ) : ℝ) ^ q₂) ∈ powerProdSet 1 q₂ :=
    ⟨zero_mem_powerRaySet zero_lt_one, mem_powerRaySet_iff.mpr ⟨M + 1, rfl⟩⟩
  have hch := hconn (0, 0) h0_mem (0, ((M + 1 : ℕ) : ℝ) ^ q₂) h1_mem
  have hle := snd_le_of_isAlphaKChained_zero (m₀ := 0) hq₂ hM1 hM
    (by simp [Real.zero_rpow (zero_lt_one.trans hq₂).ne']) hch
  rw [Nat.max_zero] at hle
  have hlt : (M : ℝ) ^ q₂ < ((M + 1 : ℕ) : ℝ) ^ q₂ :=
    Real.rpow_lt_rpow (Nat.cast_nonneg M) (by exact_mod_cast Nat.lt_succ_self M)
      (zero_lt_one.trans hq₂)
  dsimp only at hle
  linarith

private theorem realAlphaKRay_zero_half (n : ℕ) :
    realAlphaKRay (0 : ℝ) (1 / 2) n = (n : ℝ) := by
  induction n with
  | zero => simp [realAlphaKRay_zero]
  | succ k ih =>
    rw [realAlphaKRay_succ, ih, Real.rpow_zero]
    push_cast
    ring

/-- **Example 5.5 ($\alpha = 0$, $q_1 = 1 < q_2$, infinitely many $(0, K)$-ends at fixed $K$)**:
For every $q_2 > 1$ and every fixed $K \ge 1$, the horizontal slices $n \mapsto (n, m^{q_2})$ for
sufficiently large $m$ represent pairwise distinct $(0, K)$-ends of $X_1 \times X_{q_2}$, so
$\mathcal{E}^0_K(X_1 \times X_{q_2})$ is infinite. -/
theorem example_5_5_infinite_alphaKEnd_zero_of_lt {q₂ K : ℝ}
    (hq₂ : 1 < q₂) (hK : 1 ≤ K) :
    Infinite (AlphaKEnd (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂)) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂
  obtain ⟨M, hM1, hM⟩ := exists_zero_barrier hq₂ hK_pos
  let slice : ℕ → ℕ → ℝ × ℝ := fun j n ↦ ((n : ℝ), ((M + 1 + j : ℕ) : ℝ) ^ q₂)
  have hslice_step : ∀ j n, IsAlphaKClose (0 : ℝ × ℝ) 0 K (slice j n) (slice j (n + 1)) := by
    intro j n
    rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, Prod.dist_eq, dist_self,
      max_eq_left dist_nonneg, Real.dist_eq]
    have hdiff : |(n : ℝ) - ((n + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    linarith
  have hslice_ray : ∀ j, IsAlphaKQuasiRay (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂) (slice j) := by
    intro j
    rw [isAlphaKQuasiRay_def]
    refine ⟨hK_pos, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mem_powerProdSet_iff.mpr ⟨⟨n, by simp [slice]⟩, ⟨M + 1 + j, rfl⟩⟩
    · rw [isAlphaKConnected_iff]
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rcases le_total a b with hab | hba
      · exact isAlphaKChained_of_le_prod hab (fun k _ _ ↦ mem_range_self k)
          (fun k _ _ ↦ hslice_step j k)
      · exact (isAlphaKChained_of_le_prod hba (fun k _ _ ↦ mem_range_self k)
          (fun k _ _ ↦ hslice_step j k)).symm
    · intro R hR
      obtain ⟨N, hN⟩ := exists_nat_ge R
      have hout : ∀ k ≥ N, slice j k ∉ Metric.ball (0 : ℝ × ℝ) R := by
        intro k hk
        rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg k)
          (Real.rpow_nonneg (Nat.cast_nonneg _) q₂), not_lt]
        exact (hN.trans (Nat.cast_le.mpr hk)).trans (le_max_left _ _)
      refine ⟨N, fun n hn ↦ ⟨hout n hn, ?_⟩⟩
      exact isAlphaKChained_of_le_prod hn
        (fun k hNk _ ↦ ⟨mem_range_self k, hout k hNk⟩)
        (fun k _ _ ↦ hslice_step j k)
    · refine ⟨1 / 2, 1, 0, by norm_num, le_rfl, le_rfl, fun m n ↦ ?_⟩
      simp only [slice, realAlphaKRay_zero_half, inv_one, one_mul, sub_zero, add_zero,
        Prod.dist_eq, dist_self, max_eq_left dist_nonneg, le_rfl, and_self]
  let f : ℕ → AlphaKEnd (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂) :=
    fun j ↦ Quotient.mk (alphaKQuasiRaySetoid (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂))
      ⟨slice j, hslice_ray j⟩
  refine Infinite.of_injective f fun j₁ j₂ hjeq ↦ ?_
  have hequiv : AlphaKQuasiRayEquiv (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂) (slice j₁) (slice j₂) :=
    Quotient.exact hjeq
  obtain ⟨N, hN⟩ := hequiv 1 zero_lt_one
  have hch : IsAlphaKChained (0 : ℝ × ℝ) 0 K (powerProdSet 1 q₂) (slice j₁ N) (slice j₂ N) :=
    (hN N le_rfl).mono_set sdiff_subset
  have hpow_eq := snd_eq_of_isAlphaKChained_zero_above_barrier hq₂ hM1 hM
    (Nat.le_add_right (M + 1) j₁) rfl hch
  have hnat_eq : M + 1 + j₁ = M + 1 + j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Real.rpow_lt_rpow (Nat.cast_nonneg (M + 1 + j₁)) (Nat.cast_lt.mpr hlt) hq₂_pos
      dsimp [slice] at hpow_eq
      linarith
    · have := Real.rpow_lt_rpow (Nat.cast_nonneg (M + 1 + j₂)) (Nat.cast_lt.mpr hgt) hq₂_pos
      dsimp [slice] at hpow_eq
      linarith
  omega

/-! ### Uniqueness of the $\alpha$-End Whenever One Threshold Is Met -/

private theorem subsingleton_alphaEnd_powerProdSet_zero_one_one :
    Subsingleton (AlphaEnd (0 : ℝ × ℝ) 0 (powerProdSet 1 1)) := by
  refine Subsingleton.intro fun e₁ e₂ ↦ ?_
  refine Quotient.inductionOn₂ e₁ e₂ fun ⟨K₁, q₁⟩ ⟨K₂, q₂⟩ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  apply Quotient.sound
  set L : ℝ := max 1 (max K₁.1 K₂.1)
  have h1L : 1 ≤ L := le_max_left _ _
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
  have hx₁_mem : x₁.1 n ∈ powerProdSet 1 1 := x₁.2.2.1 (mem_range_self n)
  have hx₂_mem : x₂.1 n ∈ powerProdSet 1 1 := x₂.2.2.1 (mem_range_self n)
  rcases mem_powerProdSet_iff.mp hx₁_mem with ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁'⟩⟩
  rcases mem_powerProdSet_iff.mp hx₂_mem with ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂'⟩⟩
  rw [Real.rpow_one] at hm₁ hn₁' hm₂ hn₂'
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge R
  set N : ℕ := max (max m₁ m₂) N₀
  have hN_m₁ : m₁ ≤ N := (le_max_left m₁ m₂).trans (le_max_left _ _)
  have hN_m₂ : m₂ ≤ N := (le_max_right m₁ m₂).trans (le_max_left _ _)
  have hRN : R ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr (le_max_right _ _))
  have hclose_h : ∀ (k b : ℕ), IsAlphaKClose (0 : ℝ × ℝ) 0 L
      ((k : ℝ), (b : ℝ)) (((k + 1 : ℕ) : ℝ), (b : ℝ)) := by
    intro k b
    rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, Prod.dist_eq, dist_self,
      max_eq_left dist_nonneg, Real.dist_eq]
    have hdiff : |(k : ℝ) - ((k + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    linarith
  have hclose_v : ∀ (a k : ℕ), IsAlphaKClose (0 : ℝ × ℝ) 0 L
      ((a : ℝ), (k : ℝ)) ((a : ℝ), ((k + 1 : ℕ) : ℝ)) := by
    intro a k
    rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg, Real.dist_eq]
    have hdiff : |(k : ℝ) - ((k + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    linarith
  have hto_base : ∀ (m b : ℕ), m ≤ N →
      ((m : ℝ), (b : ℝ)) ∉ Metric.ball (0 : ℝ × ℝ) R →
      IsAlphaKChained (0 : ℝ × ℝ) 0 L (powerProdSet 1 1 \ Metric.ball (0 : ℝ × ℝ) R)
        ((m : ℝ), (b : ℝ)) ((N : ℝ), (0 : ℝ)) := by
    intro m b hmN h_out
    rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg m) (Nat.cast_nonneg b),
      not_lt] at h_out
    have hhoriz : IsAlphaKChained (0 : ℝ × ℝ) 0 L (powerProdSet 1 1 \ Metric.ball (0 : ℝ × ℝ) R)
        ((m : ℝ), (b : ℝ)) ((N : ℝ), (b : ℝ)) := by
      refine isAlphaKChained_of_le_prod (a := fun k ↦ ((k : ℝ), (b : ℝ))) hmN ?_
        (fun k _ _ ↦ hclose_h k b)
      intro k hmk _
      refine ⟨mem_powerProdSet_iff.mpr ⟨⟨k, by simp⟩, ⟨b, by simp⟩⟩, ?_⟩
      rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg k) (Nat.cast_nonneg b), not_lt]
      exact h_out.trans (max_le_max_right _ (Nat.cast_le.mpr hmk))
    have hvert : IsAlphaKChained (0 : ℝ × ℝ) 0 L (powerProdSet 1 1 \ Metric.ball (0 : ℝ × ℝ) R)
        ((N : ℝ), (0 : ℝ)) ((N : ℝ), (b : ℝ)) := by
      have hv := isAlphaKChained_of_le_prod (S := powerProdSet 1 1 \ Metric.ball (0 : ℝ × ℝ) R)
        (a := fun k ↦ ((N : ℝ), (k : ℝ))) (Nat.zero_le b)
        (fun k _ _ ↦ by
          refine ⟨mem_powerProdSet_iff.mpr ⟨⟨N, by simp⟩, ⟨k, by simp⟩⟩, ?_⟩
          rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg N) (Nat.cast_nonneg k),
            not_lt]
          exact hRN.trans (le_max_left _ _))
        (fun k _ _ ↦ hclose_v N k)
      simpa using hv
    exact hhoriz.trans hvert.symm
  have hx₁_eq : x₁.1 n = ((m₁ : ℝ), (n₁ : ℝ)) := Prod.ext hm₁.symm hn₁'.symm
  have hx₂_eq : x₂.1 n = ((m₂ : ℝ), (n₂ : ℝ)) := Prod.ext hm₂.symm hn₂'.symm
  have hx₁_out : ((m₁ : ℝ), (n₁ : ℝ)) ∉ Metric.ball (0 : ℝ × ℝ) R := by
    rw [← hx₁_eq]; exact (hN₁ n hn₁).1
  have hx₂_out : ((m₂ : ℝ), (n₂ : ℝ)) ∉ Metric.ball (0 : ℝ × ℝ) R := by
    rw [← hx₂_eq]; exact (hN₂ n hn₂).1
  rw [hx₁_eq, hx₂_eq]
  exact (hto_base m₁ n₁ hN_m₁ hx₁_out).trans (hto_base m₂ n₂ hN_m₂ hx₂_out).symm

private theorem subsingleton_alphaEnd_powerProdSet_zero_of_lt {q₂ : ℝ} (hq₂ : 1 < q₂) :
    Subsingleton (AlphaEnd (0 : ℝ × ℝ) 0 (powerProdSet 1 q₂)) := by
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans hq₂
  refine Subsingleton.intro fun e₁ e₂ ↦ ?_
  refine Quotient.inductionOn₂ e₁ e₂ fun ⟨K₁, q₁⟩ ⟨K₂, q₂'⟩ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂' fun x₁ x₂ ↦ ?_
  apply Quotient.sound
  obtain ⟨M₁, hM₁1, hM₁⟩ := exists_zero_barrier hq₂ K₁.2
  obtain ⟨M₂, hM₂1, hM₂⟩ := exists_zero_barrier hq₂ K₂.2
  obtain ⟨m₁0, hm₁0⟩ := (mem_powerProdSet_iff.mp (x₁.2.2.1 (mem_range_self 0))).2
  obtain ⟨m₂0, hm₂0⟩ := (mem_powerProdSet_iff.mp (x₂.2.2.1 (mem_range_self 0))).2
  set B₁ : ℝ := ((max M₁ m₁0 : ℕ) : ℝ) ^ q₂
  set B₂ : ℝ := ((max M₂ m₂0 : ℕ) : ℝ) ^ q₂
  have hB₁_bound : ∀ n : ℕ, (x₁.1 n).2 ≤ B₁ := by
    intro n
    have hch : IsAlphaKChained (0 : ℝ × ℝ) 0 K₁.1 (powerProdSet 1 q₂) (x₁.1 0) (x₁.1 n) :=
      ((isAlphaKConnected_iff.mp x₁.2.2.2.1) (x₁.1 0) (mem_range_self 0) (x₁.1 n)
        (mem_range_self n)).mono_set x₁.2.2.1
    exact snd_le_of_isAlphaKChained_zero hq₂ hM₁1 hM₁ hm₁0.symm hch
  have hB₂_bound : ∀ n : ℕ, (x₂.1 n).2 ≤ B₂ := by
    intro n
    have hch : IsAlphaKChained (0 : ℝ × ℝ) 0 K₂.1 (powerProdSet 1 q₂) (x₂.1 0) (x₂.1 n) :=
      ((isAlphaKConnected_iff.mp x₂.2.2.2.1) (x₂.1 0) (mem_range_self 0) (x₂.1 n)
        (mem_range_self n)).mono_set x₂.2.2.1
    exact snd_le_of_isAlphaKChained_zero hq₂ hM₂1 hM₂ hm₂0.symm hch
  set B : ℝ := max B₁ B₂
  set L : ℝ := max (max K₁.1 K₂.1) (max 1 B)
  have hK₁L : K₁.1 ≤ L := (le_max_left K₁.1 K₂.1).trans (le_max_left _ _)
  have hK₂L : K₂.1 ≤ L := (le_max_right K₁.1 K₂.1).trans (le_max_left _ _)
  have h1L : 1 ≤ L := (le_max_left 1 B).trans (le_max_right _ _)
  have hBL : B ≤ L := (le_max_right 1 B).trans (le_max_right _ _)
  refine ⟨L, hK₁L, hK₂L, ?_⟩
  rw [alphaKQuasiRayEquiv_iff]
  intro R hR
  rw [alphaKQuasiRaySameComponentAt_iff]
  set R' : ℝ := max R (B + 1)
  have hR' : 0 < R' := lt_of_lt_of_le hR (le_max_left R (B + 1))
  obtain ⟨N₁, hN₁⟩ := x₁.2.2.2.2.1 R' hR'
  obtain ⟨N₂, hN₂⟩ := x₂.2.2.2.2.1 R' hR'
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hx₁_mem : x₁.1 n ∈ powerProdSet 1 q₂ := x₁.2.2.1 (mem_range_self n)
  have hx₂_mem : x₂.1 n ∈ powerProdSet 1 q₂ := x₂.2.2.1 (mem_range_self n)
  rcases mem_powerProdSet_iff.mp hx₁_mem with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases mem_powerProdSet_iff.mp hx₂_mem with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  rw [Real.rpow_one] at ha₁ ha₂
  have hx₁_eq : x₁.1 n = ((a₁ : ℝ), (b₁ : ℝ) ^ q₂) := Prod.ext ha₁.symm hb₁.symm
  have hx₂_eq : x₂.1 n = ((a₂ : ℝ), (b₂ : ℝ) ^ q₂) := Prod.ext ha₂.symm hb₂.symm
  have hb₁_nonneg : 0 ≤ (b₁ : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg b₁) q₂
  have hb₂_nonneg : 0 ≤ (b₂ : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg b₂) q₂
  have hb₁_le_B : (b₁ : ℝ) ^ q₂ ≤ B := by
    have := hB₁_bound n
    rw [← hb₁] at this
    exact this.trans (le_max_left B₁ B₂)
  have hb₂_le_B : (b₂ : ℝ) ^ q₂ ≤ B := by
    have := hB₂_bound n
    rw [← hb₂] at this
    exact this.trans (le_max_right B₁ B₂)
  have ha₁_ge_R : R ≤ (a₁ : ℝ) := by
    have h_out := (hN₁ n hn₁).1
    rw [Metric.mem_ball, hx₁_eq,
      dist_prod_zero_eq_max (Nat.cast_nonneg a₁) hb₁_nonneg, not_lt] at h_out
    have hR'_gt : (b₁ : ℝ) ^ q₂ < R' := lt_of_le_of_lt hb₁_le_B (lt_of_lt_of_le (lt_add_one B)
      (le_max_right R (B + 1)))
    have ha₁_ge_R' : R' ≤ (a₁ : ℝ) := by
      rcases le_total (a₁ : ℝ) ((b₁ : ℝ) ^ q₂) with hle | hle
      · rw [max_eq_right hle] at h_out; linarith
      · rwa [max_eq_left hle] at h_out
    exact (le_max_left R (B + 1)).trans ha₁_ge_R'
  have ha₂_ge_R : R ≤ (a₂ : ℝ) := by
    have h_out := (hN₂ n hn₂).1
    rw [Metric.mem_ball, hx₂_eq,
      dist_prod_zero_eq_max (Nat.cast_nonneg a₂) hb₂_nonneg, not_lt] at h_out
    have hR'_gt : (b₂ : ℝ) ^ q₂ < R' := lt_of_le_of_lt hb₂_le_B (lt_of_lt_of_le (lt_add_one B)
      (le_max_right R (B + 1)))
    have ha₂_ge_R' : R' ≤ (a₂ : ℝ) := by
      rcases le_total (a₂ : ℝ) ((b₂ : ℝ) ^ q₂) with hle | hle
      · rw [max_eq_right hle] at h_out; linarith
      · rwa [max_eq_left hle] at h_out
    exact (le_max_left R (B + 1)).trans ha₂_ge_R'
  have hdrop : ∀ (a b : ℕ), R ≤ (a : ℝ) → (b : ℝ) ^ q₂ ≤ B →
      IsAlphaKChained (0 : ℝ × ℝ) 0 L (powerProdSet 1 q₂ \ Metric.ball (0 : ℝ × ℝ) R)
        ((a : ℝ), (b : ℝ) ^ q₂) ((a : ℝ), (0 : ℝ)) := by
    intro a b haR hbB
    have hb0 : 0 ≤ (b : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg b) q₂
    have hmem1 : ((a : ℝ), (b : ℝ) ^ q₂) ∈ powerProdSet 1 q₂ \ Metric.ball (0 : ℝ × ℝ) R := by
      refine ⟨mem_powerProdSet_iff.mpr ⟨⟨a, by simp⟩, ⟨b, rfl⟩⟩, ?_⟩
      rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg a) hb0, not_lt]
      exact haR.trans (le_max_left _ _)
    have hmem2 : ((a : ℝ), (0 : ℝ)) ∈ powerProdSet 1 q₂ \ Metric.ball (0 : ℝ × ℝ) R := by
      refine ⟨⟨mem_powerRaySet_iff.mpr ⟨a, by simp⟩, zero_mem_powerRaySet hq₂_pos⟩, ?_⟩
      rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg a) le_rfl, not_lt]
      exact haR.trans (le_max_left _ _)
    have hclose : IsAlphaKClose (0 : ℝ × ℝ) 0 L ((a : ℝ), (b : ℝ) ^ q₂) ((a : ℝ), (0 : ℝ)) := by
      rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, Prod.dist_eq, dist_self,
        max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg hb0]
      linarith
    exact hclose.isAlphaKChained hmem1 hmem2
  have hstep_axis : ∀ k : ℕ, IsAlphaKClose (0 : ℝ × ℝ) 0 L
      ((k : ℝ), (0 : ℝ)) (((k + 1 : ℕ) : ℝ), (0 : ℝ)) := by
    intro k
    rw [isAlphaKClose_iff, Real.rpow_zero, mul_one, Prod.dist_eq, dist_self,
      max_eq_left dist_nonneg, Real.dist_eq]
    have hdiff : |(k : ℝ) - ((k + 1 : ℕ) : ℝ)| = 1 := by
      push_cast
      rw [show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    linarith
  have haxis : IsAlphaKChained (0 : ℝ × ℝ) 0 L (powerProdSet 1 q₂ \ Metric.ball (0 : ℝ × ℝ) R)
      ((a₁ : ℝ), (0 : ℝ)) ((a₂ : ℝ), (0 : ℝ)) := by
    have hmem_axis : ∀ k : ℕ, R ≤ (k : ℝ) →
        ((k : ℝ), (0 : ℝ)) ∈ powerProdSet 1 q₂ \ Metric.ball (0 : ℝ × ℝ) R := by
      intro k hkR
      refine ⟨⟨mem_powerRaySet_iff.mpr ⟨k, by simp⟩, zero_mem_powerRaySet hq₂_pos⟩, ?_⟩
      rw [Metric.mem_ball, dist_prod_zero_eq_max (Nat.cast_nonneg k) le_rfl,
        max_eq_left (Nat.cast_nonneg k), not_lt]
      exact hkR
    rcases le_total a₁ a₂ with hle | hle
    · exact isAlphaKChained_of_le_prod (a := fun k ↦ ((k : ℝ), (0 : ℝ))) hle
        (fun k hk _ ↦ hmem_axis k (ha₁_ge_R.trans (Nat.cast_le.mpr hk)))
        (fun k _ _ ↦ hstep_axis k)
    · exact (isAlphaKChained_of_le_prod (a := fun k ↦ ((k : ℝ), (0 : ℝ))) hle
        (fun k hk _ ↦ hmem_axis k (ha₂_ge_R.trans (Nat.cast_le.mpr hk)))
        (fun k _ _ ↦ hstep_axis k)).symm
  rw [hx₁_eq, hx₂_eq]
  exact ((hdrop a₁ b₁ ha₁_ge_R hb₁_le_B).trans haxis).trans (hdrop a₂ b₂ ha₂_ge_R hb₂_le_B).symm

/-- **Example 5.5 (uniqueness of $\alpha$-end when left threshold is met)**:
For all $q_1, q_2 \ge 1$ and $\alpha \le 1$ satisfying $(q_1 - 1)/q_1 \le \alpha$ (covering both
$\alpha > 0$ and $\alpha = 0$, and **any** $q_2 \ge 1$), the product $X_{q_1} \times X_{q_2}$ has a
unique $\alpha$-end in $\mathcal{E}^\alpha_\infty$. -/
theorem example_5_5_unique_alphaEnd_of_ge_left {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα1 : α ≤ 1) (h1 : (q₁ - 1) / q₁ ≤ α) :
    Nonempty (Unique (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂))) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq₁) hq₁_pos.le).trans h1
  refine nonempty_unique_of_nonempty_subsingleton_prod
    (nonempty_alphaEnd_powerProdSet_of_ge_left hq₁ hq₂ hα1 h1) ?_
  rcases eq_or_lt_of_le hα0 with hα_zero | hα_pos
  · subst hα_zero
    have hq₁_eq : q₁ = 1 := by
      have hle : q₁ - 1 ≤ 0 * q₁ := (div_le_iff₀ hq₁_pos).mp h1
      linarith
    subst hq₁_eq
    rcases eq_or_lt_of_le hq₂ with rfl | hq₂_gt
    · exact subsingleton_alphaEnd_powerProdSet_zero_one_one
    · exact subsingleton_alphaEnd_powerProdSet_zero_of_lt hq₂_gt
  · refine Subsingleton.intro fun e₁ e₂ ↦ ?_
    refine Quotient.inductionOn₂ e₁ e₂ fun ⟨K₁, q₁'⟩ ⟨K₂, q₂'⟩ ↦ ?_
    refine Quotient.inductionOn₂ q₁' q₂' fun x₁ x₂ ↦ ?_
    apply Quotient.sound
    set L : ℝ := max (q₁ * 2 ^ q₁) (max K₁.1 K₂.1)
    refine ⟨L, (le_max_left K₁.1 K₂.1).trans (le_max_right _ _),
      (le_max_right K₁.1 K₂.1).trans (le_max_right _ _), ?_⟩
    rw [alphaKQuasiRayEquiv_iff]
    intro R hR
    rw [alphaKQuasiRaySameComponentAt_iff]
    obtain ⟨N₁, hN₁⟩ := x₁.2.2.2.2.1 R hR
    obtain ⟨N₂, hN₂⟩ := x₂.2.2.2.2.1 R hR
    have hconn := isAlphaKConnected_powerProdSet_diff_ball_of_pos_of_ge_left hq₁ hq₂ hα_pos h1 R
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    exact ((isAlphaKConnected_iff.mp hconn) (x₁.1 n)
      ⟨x₁.2.2.1 (mem_range_self n), (hN₁ n hn₁).1⟩ (x₂.1 n)
      ⟨x₂.2.2.1 (mem_range_self n), (hN₂ n hn₂).1⟩).mono_K (le_max_left _ _)

/-- **Example 5.5 (Regime 1, $\alpha$-connectedness and unique $\alpha$-end)**:
For $q_1, q_2 \ge 1$ and $\max((q_1 - 1)/q_1, (q_2 - 1)/q_2) \le \alpha \le 1$, the product
$X_{q_1} \times X_{q_2}$ is $\alpha$-connected and has a unique $\alpha$-end. -/
theorem example_5_5_unique_alphaEnd_of_ge_both {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα1 : α ≤ 1)
    (h1 : (q₁ - 1) / q₁ ≤ α) (h2 : (q₂ - 1) / q₂ ≤ α) :
    IsAlphaConnected (0 : ℝ × ℝ) α (powerProdSet q₁ q₂) ∧
      Nonempty (Unique (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂))) :=
  ⟨example_5_5_isAlphaConnected_of_ge_both hq₁ hq₂ h1 h2,
    example_5_5_unique_alphaEnd_of_ge_left hq₁ hq₂ hα1 h1⟩

/-- **Example 5.5 (uniqueness of $\alpha$-end when right threshold is met)**:
Symmetric counterpart of `example_5_5_unique_alphaEnd_of_ge_left` obtained via the coordinate-swap
isometry $(a, b) \mapsto (b, a)$. -/
theorem example_5_5_unique_alphaEnd_of_ge_right {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα1 : α ≤ 1) (h2 : (q₂ - 1) / q₂ ≤ α) :
    Nonempty (Unique (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂))) := by
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq₂) hq₂_pos.le).trans h2
  obtain ⟨u⟩ := example_5_5_unique_alphaEnd_of_ge_left hq₂ hq₁ hα1 h2
  have hswap_qi : Metric.IsQuasiIsometry 1 0 (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    refine ⟨?_, fun y ↦ ⟨Prod.swap y, by simp⟩⟩
    rw [Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨le_rfl, le_rfl, fun x y ↦ ?_⟩
    simp [Prod.dist_eq, max_comm]
  have himg : Prod.swap '' powerProdSet q₂ q₁ = powerProdSet q₁ q₂ := by
    ext ⟨a, b⟩
    simp only [mem_image, mem_powerProdSet_iff, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl, rfl⟩
      exact ⟨hy, hx⟩
    · rintro ⟨ha, hb⟩
      exact ⟨b, a, ⟨hb, ha⟩, rfl, rfl⟩
  have he := proposition_4_7_alphaEndHomeomorphOfQuasiIsometry (0 : ℝ × ℝ) (0 : ℝ × ℝ)
    (powerProdSet q₂ q₁) hswap_qi hα0
  rw [himg] at he
  exact ⟨he.toEquiv.symm.unique⟩

/-! ### Errata Disproof for the Intermediate Regime of Example 5.5 -/

/-- **Errata disproof for Example 5.5 (intermediate regime)**:
For all $q_1, q_2 \ge 1$ and $\alpha \le 1$ with $(q_1 - 1)/q_1 \le \alpha < (q_2 - 1)/q_2$,
the second factor $X_{q_2}$ has no $\alpha$-ends yet the product $X_{q_1} \times X_{q_2}$ does
**not** have infinitely many $\alpha$-ends (in fact it has a unique $\alpha$-end by
`example_5_5_unique_alphaEnd_of_ge_left`). -/
theorem not_infinite_alphaEnd_example_5_5_intermediate {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα1 : α ≤ 1)
    (h1 : (q₁ - 1) / q₁ ≤ α) (h2 : α < (q₂ - 1) / q₂) :
    IsEmpty (AlphaEnd (0 : ℝ) α (powerRaySet q₂)) ∧
      ¬ Infinite (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂)) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq₁) hq₁_pos.le).trans h1
  obtain ⟨u⟩ := example_5_5_unique_alphaEnd_of_ge_left hq₁ hq₂ hα1 h1
  exact ⟨isEmpty_alphaEnd_powerRaySet_of_lt hq₂ hα0 h2,
    not_infinite_iff_finite.mpr Finite.of_subsingleton⟩

/-- Non-vacuity witness for the hypotheses of `not_infinite_alphaEnd_example_5_5_intermediate` at
$(q_1, q_2, \alpha) = (1, 2, 1/4)$. -/
theorem example_5_5_intermediate_nonvacuous :
    ∃ q₁ q₂ α : ℝ,
      1 ≤ q₁ ∧ 1 ≤ q₂ ∧ α ≤ 1 ∧ (q₁ - 1) / q₁ ≤ α ∧ α < (q₂ - 1) / q₂ ∧
        ¬ Infinite (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂)) := by
  refine ⟨1, 2, 1 / 4, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (not_infinite_alphaEnd_example_5_5_intermediate le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2

/-! ### Regime 3: Both Thresholds Strictly Exceeded -/

private theorem exists_strict_step_barrier {q α K : ℝ}
    (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα : α < (q - 1) / q) (hK : 0 < K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ m : ℕ, N + 1 ≤ m →
      K * ((m : ℝ) ^ q) ^ α + K < (m : ℝ) ^ q - ((m - 1 : ℕ) : ℝ) ^ q := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hqα_lt : q * α < q - 1 := by
    have := (lt_div_iff₀ hq_pos).mp hα
    linarith
  set δ : ℝ := q - 1 - q * α
  have hδ : 0 < δ := sub_pos.mpr hqα_lt
  set C : ℝ := K * (2 ^ (q * α) + 1)
  have hC : 0 < C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max N₀ 1, le_max_right _ _, fun m hm ↦ ?_⟩
  set k : ℕ := m - 1
  have hm_eq : m = k + 1 := by omega
  have hk_ge_N : max N₀ 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hk_ge_N
  have hk_pos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
  have hk_gt : C ^ (1 / δ) < (k : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hk_ge_N))
  have hk_δ : C < (k : ℝ) ^ δ := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hk_gt hδ
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  have hstep_lower : (k : ℝ) ^ (q - 1) ≤ (m : ℝ) ^ q - (k : ℝ) ^ q := by
    rw [hm_eq, Nat.cast_add, Nat.cast_one]
    exact rpow_sub_one_le_succ_rpow_sub_aux hq hk_pos
  have hm_le_2k : (m : ℝ) ≤ 2 * (k : ℝ) := by
    rw [hm_eq, Nat.cast_add, Nat.cast_one]
    linarith
  have hm_pow : ((m : ℝ) ^ q) ^ α ≤ 2 ^ (q * α) * (k : ℝ) ^ (q * α) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg m)]
    have h1 : (m : ℝ) ^ (q * α) ≤ (2 * (k : ℝ)) ^ (q * α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_2k (mul_nonneg hq_pos.le hα0)
    rwa [Real.mul_rpow zero_le_two hk_pos.le] at h1
  have hk_qα_ge1 : 1 ≤ (k : ℝ) ^ (q * α) :=
    Real.one_le_rpow hk1 (mul_nonneg hq_pos.le hα0)
  have hsplit : (k : ℝ) ^ (q - 1) = (k : ℝ) ^ δ * (k : ℝ) ^ (q * α) := by
    rw [← Real.rpow_add hk_pos]
    congr 1
    dsimp [δ]
    ring
  have hmul_lt : C * (k : ℝ) ^ (q * α) < (k : ℝ) ^ δ * (k : ℝ) ^ (q * α) :=
    mul_lt_mul_of_pos_right hk_δ (zero_lt_one.trans_le hk_qα_ge1)
  have hK_pow : K * ((m : ℝ) ^ q) ^ α ≤ K * (2 ^ (q * α) * (k : ℝ) ^ (q * α)) :=
    mul_le_mul_of_nonneg_left hm_pow hK.le
  have hK_le : K ≤ K * (k : ℝ) ^ (q * α) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hk_qα_ge1 hK.le
  have hC_expand : C * (k : ℝ) ^ (q * α) =
      K * (2 ^ (q * α) * (k : ℝ) ^ (q * α)) + K * (k : ℝ) ^ (q * α) := by
    dsimp [C]; ring
  linarith

private theorem dist_zero_eq_of_isAlphaKClose_gt_both {q₁ q₂ α K : ℝ} {N₁ N₂ : ℕ}
    {u v : ℝ × ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα0 : 0 ≤ α) (hK : 0 < K)
    (hN₁ : ∀ m : ℕ, N₁ + 1 ≤ m →
      K * ((m : ℝ) ^ q₁) ^ α + K < (m : ℝ) ^ q₁ - ((m - 1 : ℕ) : ℝ) ^ q₁)
    (hN₂ : ∀ m : ℕ, N₂ + 1 ≤ m →
      K * ((m : ℝ) ^ q₂) ^ α + K < (m : ℝ) ^ q₂ - ((m - 1 : ℕ) : ℝ) ^ q₂)
    (hu : u ∈ powerProdSet q₁ q₂) (hv : v ∈ powerProdSet q₁ q₂)
    (huR : max ((N₁ : ℝ) ^ q₁) ((N₂ : ℝ) ^ q₂) ≤ dist u (0 : ℝ × ℝ))
    (huv_le : dist u (0 : ℝ × ℝ) ≤ dist v (0 : ℝ × ℝ))
    (hclose : IsAlphaKClose (0 : ℝ × ℝ) α K u v) :
    dist v (0 : ℝ × ℝ) = dist u (0 : ℝ × ℝ) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans_le hq₁
  have hq₂_pos : 0 < q₂ := zero_lt_one.trans_le hq₂
  by_contra hne
  have hlt : dist u (0 : ℝ × ℝ) < dist v (0 : ℝ × ℝ) := lt_of_le_of_ne huv_le (Ne.symm hne)
  rcases u with ⟨a₁, b₁⟩
  rcases v with ⟨a₂, b₂⟩
  rw [mem_powerProdSet_iff] at hu hv
  rcases hu with ⟨⟨m₁, rfl⟩, ⟨n₁, rfl⟩⟩
  rcases hv with ⟨⟨m₂, rfl⟩, ⟨n₂, rfl⟩⟩
  have hm₁0 : 0 ≤ (m₁ : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg m₁) q₁
  have hn₁0 : 0 ≤ (n₁ : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg n₁) q₂
  have hm₂0 : 0 ≤ (m₂ : ℝ) ^ q₁ := Real.rpow_nonneg (Nat.cast_nonneg m₂) q₁
  have hn₂0 : 0 ≤ (n₂ : ℝ) ^ q₂ := Real.rpow_nonneg (Nat.cast_nonneg n₂) q₂
  rw [isAlphaKClose_iff, min_eq_left huv_le, Prod.dist_eq] at hclose
  rw [dist_prod_zero_eq_max hm₁0 hn₁0] at huR hlt huv_le hclose
  rw [dist_prod_zero_eq_max hm₂0 hn₂0] at hlt huv_le
  rcases le_total ((n₂ : ℝ) ^ q₂) ((m₂ : ℝ) ^ q₁) with hmax | hmax
  · rw [max_eq_left hmax] at hlt huv_le
    have hm₁_lt : (m₁ : ℝ) ^ q₁ < (m₂ : ℝ) ^ q₁ :=
      lt_of_le_of_lt (le_max_left _ _) hlt
    have hN₁_lt : (N₁ : ℝ) ^ q₁ < (m₂ : ℝ) ^ q₁ :=
      lt_of_le_of_lt ((le_max_left _ _).trans huR) hlt
    have hm₁m₂ : m₁ < m₂ := by
      by_contra hle
      push Not at hle
      have := Real.rpow_le_rpow (Nat.cast_nonneg m₂) (Nat.cast_le.mpr hle) hq₁_pos.le
      linarith
    have hN₁m₂ : N₁ + 1 ≤ m₂ := by
      by_contra hle
      push Not at hle
      have hle' : m₂ ≤ N₁ := by omega
      have := Real.rpow_le_rpow (Nat.cast_nonneg m₂) (Nat.cast_le.mpr hle') hq₁_pos.le
      linarith
    have hm₁_le : (m₁ : ℝ) ^ q₁ ≤ ((m₂ - 1 : ℕ) : ℝ) ^ q₁ :=
      Real.rpow_le_rpow (Nat.cast_nonneg m₁) (Nat.cast_le.mpr (by omega)) hq₁_pos.le
    have hdist_ge : (m₂ : ℝ) ^ q₁ - ((m₂ - 1 : ℕ) : ℝ) ^ q₁ ≤
        dist ((m₁ : ℝ) ^ q₁) ((m₂ : ℝ) ^ q₁) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm₁_lt.le)]
      linarith
    have hpow_le : (max ((m₁ : ℝ) ^ q₁) ((n₁ : ℝ) ^ q₂)) ^ α ≤ ((m₂ : ℝ) ^ q₁) ^ α :=
      Real.rpow_le_rpow (le_trans hm₁0 (le_max_left _ _)) huv_le hα0
    have hmul_le : K * (max ((m₁ : ℝ) ^ q₁) ((n₁ : ℝ) ^ q₂)) ^ α ≤ K * ((m₂ : ℝ) ^ q₁) ^ α :=
      mul_le_mul_of_nonneg_left hpow_le hK.le
    have hmax_le : dist ((m₁ : ℝ) ^ q₁) ((m₂ : ℝ) ^ q₁) ≤
        max (dist ((m₁ : ℝ) ^ q₁) ((m₂ : ℝ) ^ q₁)) (dist ((n₁ : ℝ) ^ q₂) ((n₂ : ℝ) ^ q₂)) :=
      le_max_left _ _
    have hbar := hN₁ m₂ hN₁m₂
    linarith
  · rw [max_eq_right hmax] at hlt huv_le
    have hn₁_lt : (n₁ : ℝ) ^ q₂ < (n₂ : ℝ) ^ q₂ :=
      lt_of_le_of_lt (le_max_right _ _) hlt
    have hN₂_lt : (N₂ : ℝ) ^ q₂ < (n₂ : ℝ) ^ q₂ :=
      lt_of_le_of_lt ((le_max_right _ _).trans huR) hlt
    have hn₁n₂ : n₁ < n₂ := by
      by_contra hle
      push Not at hle
      have := Real.rpow_le_rpow (Nat.cast_nonneg n₂) (Nat.cast_le.mpr hle) hq₂_pos.le
      linarith
    have hN₂n₂ : N₂ + 1 ≤ n₂ := by
      by_contra hle
      push Not at hle
      have hle' : n₂ ≤ N₂ := by omega
      have := Real.rpow_le_rpow (Nat.cast_nonneg n₂) (Nat.cast_le.mpr hle') hq₂_pos.le
      linarith
    have hn₁_le : (n₁ : ℝ) ^ q₂ ≤ ((n₂ - 1 : ℕ) : ℝ) ^ q₂ :=
      Real.rpow_le_rpow (Nat.cast_nonneg n₁) (Nat.cast_le.mpr (by omega)) hq₂_pos.le
    have hdist_ge : (n₂ : ℝ) ^ q₂ - ((n₂ - 1 : ℕ) : ℝ) ^ q₂ ≤
        dist ((n₁ : ℝ) ^ q₂) ((n₂ : ℝ) ^ q₂) := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hn₁_lt.le)]
      linarith
    have hpow_le : (max ((m₁ : ℝ) ^ q₁) ((n₁ : ℝ) ^ q₂)) ^ α ≤ ((n₂ : ℝ) ^ q₂) ^ α :=
      Real.rpow_le_rpow (le_trans hm₁0 (le_max_left _ _)) huv_le hα0
    have hmul_le : K * (max ((m₁ : ℝ) ^ q₁) ((n₁ : ℝ) ^ q₂)) ^ α ≤ K * ((n₂ : ℝ) ^ q₂) ^ α :=
      mul_le_mul_of_nonneg_left hpow_le hK.le
    have hmax_le : dist ((n₁ : ℝ) ^ q₂) ((n₂ : ℝ) ^ q₂) ≤
        max (dist ((m₁ : ℝ) ^ q₁) ((m₂ : ℝ) ^ q₁)) (dist ((n₁ : ℝ) ^ q₂) ((n₂ : ℝ) ^ q₂)) :=
      le_max_right _ _
    have hbar := hN₂ n₂ hN₂n₂
    linarith

/-- **Example 5.5 (Regime 3, empty space of $\alpha$-ends)**:
For $q_1, q_2 \ge 1$ and $0 \le \alpha < \min((q_1 - 1)/q_1, (q_2 - 1)/q_2)$, the product
$X_{q_1} \times X_{q_2}$ has no $\alpha$-ends. -/
theorem example_5_5_isEmpty_alphaEnd_of_lt_both {q₁ q₂ α : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hα0 : 0 ≤ α)
    (h1 : α < (q₁ - 1) / q₁) (h2 : α < (q₂ - 1) / q₂) :
    IsEmpty (AlphaEnd (0 : ℝ × ℝ) α (powerProdSet q₁ q₂)) := by
  refine ⟨fun e ↦ ?_⟩
  refine Quotient.inductionOn e fun ⟨K, eK⟩ ↦ ?_
  refine Quotient.inductionOn eK fun ⟨x, hx⟩ ↦ ?_
  rw [isAlphaKQuasiRay_def] at hx
  rcases hx with ⟨hK, hrange, _, htail, K', L, C, hK', hL, hC, hqi⟩
  obtain ⟨N₁, hN₁1, hN₁⟩ := exists_strict_step_barrier hq₁ hα0 h1 hK
  obtain ⟨N₂, _, hN₂⟩ := exists_strict_step_barrier hq₂ hα0 h2 hK
  set R₀ : ℝ := max ((N₁ : ℝ) ^ q₁) ((N₂ : ℝ) ^ q₂)
  have hR₀ : 0 < R₀ := by
    have h1' : (0 : ℝ) < (N₁ : ℝ) ^ q₁ := Real.rpow_pos_of_pos (by exact_mod_cast hN₁1) q₁
    exact lt_of_lt_of_le h1' (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := htail R₀ hR₀
  have hstep_eq : ∀ a ∈ powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R₀,
      ∀ b ∈ powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R₀,
      IsAlphaKClose (0 : ℝ × ℝ) α K.1 a b →
      dist b (0 : ℝ × ℝ) = dist a (0 : ℝ × ℝ) := by
    intro a ha b hb hab
    have haR : R₀ ≤ dist a (0 : ℝ × ℝ) := not_lt.mp (Metric.mem_ball.not.mp ha.2)
    have hbR : R₀ ≤ dist b (0 : ℝ × ℝ) := not_lt.mp (Metric.mem_ball.not.mp hb.2)
    rcases le_total (dist a (0 : ℝ × ℝ)) (dist b (0 : ℝ × ℝ)) with hle | hle
    · exact dist_zero_eq_of_isAlphaKClose_gt_both hq₁ hq₂ hα0 hK hN₁ hN₂ ha.1 hb.1 haR hle hab
    · exact (dist_zero_eq_of_isAlphaKClose_gt_both hq₁ hq₂ hα0 hK hN₁ hN₂ hb.1 ha.1 hbR hle
        hab.symm).symm
  have hdist_const : ∀ n ≥ N₀, dist (x n) (0 : ℝ × ℝ) = dist (x N₀) (0 : ℝ × ℝ) := by
    have hgen : ∀ z : ℝ × ℝ,
        Relation.ReflTransGen
          (fun a b ↦ a ∈ powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R₀ ∧
            b ∈ powerProdSet q₁ q₂ \ Metric.ball (0 : ℝ × ℝ) R₀ ∧
            IsAlphaKClose (0 : ℝ × ℝ) α K.1 a b) (x N₀) z →
        dist z (0 : ℝ × ℝ) = dist (x N₀) (0 : ℝ × ℝ) := by
      intro z hz
      induction hz with
      | refl => rfl
      | @tail b c _ hbc ih =>
        exact (hstep_eq b hbc.1 c hbc.2.1 hbc.2.2).trans ih
    intro n hn
    have hch := ((hN₀ n hn).2).mono_set (sdiff_subset_sdiff_left hrange)
    exact hgen (x n) (isAlphaKChained_iff.mp hch).2.2
  have hbound : ∀ n ≥ N₀, dist (x N₀) (x n) ≤ 2 * dist (x N₀) (0 : ℝ × ℝ) := by
    intro n hn
    have htri : dist (x N₀) (x n) ≤ dist (x N₀) (0 : ℝ × ℝ) + dist (0 : ℝ × ℝ) (x n) :=
      dist_triangle (x N₀) 0 (x n)
    rw [dist_comm (0 : ℝ × ℝ) (x n), hdist_const n hn] at htri
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((realAlphaKRay α K' N₀ + L * (2 * dist (x N₀) (0 : ℝ × ℝ) + C + 1)) / K')
  set n : ℕ := max N₀ M
  have hnN₀ : N₀ ≤ n := le_max_left N₀ M
  have hnM : M ≤ n := le_max_right N₀ M
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hqi_n := (hqi N₀ n).1
  have h1' : L⁻¹ * dist (realAlphaKRay α K' N₀) (realAlphaKRay α K' n) ≤
      2 * dist (x N₀) (0 : ℝ × ℝ) + C := by
    have := hbound n hnN₀
    linarith
  have h2' : L * (L⁻¹ * dist (realAlphaKRay α K' N₀) (realAlphaKRay α K' n)) ≤
      L * (2 * dist (x N₀) (0 : ℝ × ℝ) + C) :=
    mul_le_mul_of_nonneg_left h1' hLpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at h2'
  have hle_ray : realAlphaKRay α K' N₀ ≤ realAlphaKRay α K' n :=
    (realAlphaKRay_strictMono hK').monotone hnN₀
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_ray)] at h2'
  have h3 : (M : ℝ) * K' ≤ realAlphaKRay α K' n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnM) hK'.le).trans
      (mul_le_realAlphaKRay hK'.le n)
  have h4 : realAlphaKRay α K' N₀ + L * (2 * dist (x N₀) (0 : ℝ × ℝ) + C + 1) < (M : ℝ) * K' :=
    (div_lt_iff₀ hK').mp hM
  linarith

end Papers.arxiv_2606_12202
