module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30808.Defs

/-!
# Affine Label Families, Asymptotic Scales, and Interval Covers

Definitions and analytical helpers supporting Section 3.1.4 and Section 3.1.7:
affine label families `(r_λ, c_λ(·))`, activity predicates, minimum-exponent functions on
coordinate cubes, `o(h^α)` decay at `0⁺`, and minimal overlapping interval covers of `[a, b]`.

## Main declarations

* `Papers.arxiv_2610_30808.AffineLabel`: affine branch `(r, c(·))` on `ℝ^m`.
* `Papers.arxiv_2610_30808.IsActiveLabel`: active-branch predicate at `(h, x)`.
* `Papers.arxiv_2610_30808.closedCube`: closed coordinate cube `[a, b]^m`.
* `Papers.arxiv_2610_30808.minExponent`: minimum coordinate `μ(u) = min_i u_i`.
* `Papers.arxiv_2610_30808.IsLittleOAtZero`: small-parameter asymptotic `c(h) = o(h^α)`.
* `Papers.arxiv_2610_30808.exists_glued_cover`: minimal finite overlapping open-interval cover
  of `[a, b]` with ordered centers and interior transition cuts.

## Source correspondence

* Section 3.1.4 (`main.tex:199-206`).
* Section 3.1.7, Notation and Stage 4 (`main.tex:293-296`, `main.tex:356-368`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset Filter Topology

public section

/-- An affine barrier branch `(r, c(·))` on `ℝ^m` with fixed slope `r` and intercept `c(h)`. -/
@[ext]
structure AffineLabel (m : ℕ) where
  /-- Fixed slope vector `r ∈ ℝ^m`. -/
  slope : Fin m → ℝ
  /-- Parameter-dependent intercept `c(h)`. -/
  intercept : ℝ → ℝ

/-- Evaluation `r · x + c(h)` of an affine branch at parameter `h` and state `x`. -/
@[expose] def affineEval {m : ℕ} (lam : AffineLabel m) (h : ℝ) (x : Fin m → ℝ) : ℝ :=
  dotProduct lam.slope x + lam.intercept h

@[simp]
lemma affineEval_apply {m : ℕ} (lam : AffineLabel m) (h : ℝ) (x : Fin m → ℝ) :
    affineEval lam h x = dotProduct lam.slope x + lam.intercept h := rfl

/-- Activity predicate: `lam ∈ Λ` minimizes `affineEval · h x` over `Λ` (including ties). -/
abbrev IsActiveLabel {m : ℕ} (Λ : Finset (AffineLabel m)) (lam : AffineLabel m)
    (h : ℝ) (x : Fin m → ℝ) : Prop :=
  lam ∈ Λ ∧ ∀ eta ∈ Λ, affineEval lam h x ≤ affineEval eta h x

lemma exists_activeLabel {m : ℕ} {Λ : Finset (AffineLabel m)} (hΛ : Λ.Nonempty)
    (h : ℝ) (x : Fin m → ℝ) :
    ∃ lam : AffineLabel m, IsActiveLabel Λ lam h x := by
  obtain ⟨lam, hmem, hmin⟩ := Finset.exists_min_image Λ (fun eta ↦ affineEval eta h x) hΛ
  exact ⟨lam, hmem, hmin⟩

/-- Closed coordinate cube `[a, b]^m` in `ℝ^m`. -/
abbrev closedCube {m : ℕ} (a b : ℝ) : Set (Fin m → ℝ) :=
  {u | ∀ i : Fin m, a ≤ u i ∧ u i ≤ b}

@[simp]
lemma mem_closedCube {m : ℕ} {a b : ℝ} {u : Fin m → ℝ} :
    u ∈ closedCube a b ↔ ∀ i : Fin m, a ≤ u i ∧ u i ≤ b := Iff.rfl

lemma isCompact_closedCube {m : ℕ} (a b : ℝ) : IsCompact (closedCube (m := m) a b) := by
  have heq : closedCube (m := m) a b = Set.pi Set.univ fun _ ↦ Set.Icc a b := by
    ext u
    simp [Pi.le_def, forall_and]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Minimum coordinate `μ(u) = min_i u_i` for `m ≥ 1`. -/
noncomputable def minExponent {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) u

lemma minExponent_def {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    minExponent hm u = Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) u := by
  unfold minExponent
  rfl

lemma minExponent_le {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) (i : Fin m) :
    minExponent hm u ≤ u i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma le_minExponent_iff {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) (c : ℝ) :
    c ≤ minExponent hm u ↔ ∀ i : Fin m, c ≤ u i := by
  unfold minExponent
  rw [Finset.le_inf'_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

lemma exists_eq_minExponent {m : ℕ} (hm : 1 ≤ m) (u : Fin m → ℝ) :
    ∃ i : Fin m, u i = minExponent hm u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩) u
  exact ⟨i, hi.symm⟩

lemma continuous_minExponent {m : ℕ} (hm : 1 ≤ m) : Continuous (minExponent hm) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun u v ↦ ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 : minExponent hm u - ‖u - v‖ ≤ minExponent hm v := by
    rw [le_minExponent_iff]
    intro i
    have hdiff : -‖u - v‖ ≤ u i - v i ∧ u i - v i ≤ ‖u - v‖ :=
      abs_le.1 (norm_le_pi_norm (u - v) i)
    linarith [minExponent_le hm u i, hdiff.2]
  have h2 : minExponent hm v - ‖u - v‖ ≤ minExponent hm u := by
    rw [le_minExponent_iff]
    intro i
    have hdiff : -‖u - v‖ ≤ u i - v i ∧ u i - v i ≤ ‖u - v‖ :=
      abs_le.1 (norm_le_pi_norm (u - v) i)
    linarith [minExponent_le hm v i, hdiff.1]
  exact ⟨by linarith, by linarith⟩

/-- Asymptotic decay `c(h) = o(h^α)` as `h → 0⁺`. -/
def IsLittleOAtZero (c : ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → |c h| ≤ ε * h ^ α

lemma isLittleOAtZero_zero (α : ℝ) : IsLittleOAtZero (fun _ ↦ 0) α := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun h hh0 _ ↦ ?_⟩
  simp only [abs_zero]
  exact mul_nonneg hε.le (Real.rpow_nonneg hh0.le α)

lemma isLittleOAtZero_add {c₁ c₂ : ℝ → ℝ} {α : ℝ}
    (h₁ : IsLittleOAtZero c₁ α) (h₂ : IsLittleOAtZero c₂ α) :
    IsLittleOAtZero (fun h ↦ c₁ h + c₂ h) α := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hc₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hc₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh0 hhδ ↦ ?_⟩
  have h1 := hc₁ h hh0 (lt_of_lt_of_le hhδ (min_le_left _ _))
  have h2 := hc₂ h hh0 (lt_of_lt_of_le hhδ (min_le_right _ _))
  calc |c₁ h + c₂ h| ≤ |c₁ h| + |c₂ h| := abs_add_le _ _
    _ ≤ (ε / 2) * h ^ α + (ε / 2) * h ^ α := add_le_add h1 h2
    _ = ε * h ^ α := by ring

lemma isLittleOAtZero_sub {c₁ c₂ : ℝ → ℝ} {α : ℝ}
    (h₁ : IsLittleOAtZero c₁ α) (h₂ : IsLittleOAtZero c₂ α) :
    IsLittleOAtZero (fun h ↦ c₁ h - c₂ h) α := by
  simpa [sub_eq_add_neg] using isLittleOAtZero_add h₁ (by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := h₂ ε hε
    exact ⟨δ, hδ, fun x hx0 hxδ ↦ by simpa [abs_neg] using h x hx0 hxδ⟩)

lemma isLittleOAtZero_rpow_of_lt {α β : ℝ} (hαβ : α < β) :
    IsLittleOAtZero (fun h ↦ h ^ β) α := by
  intro ε hε
  have hdiff : 0 < β - α := sub_pos.2 hαβ
  let δ := min 1 (ε ^ (1 / (β - α)))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos hε _)
  refine ⟨δ, hδ, fun h hh0 hhδ ↦ ?_⟩
  have hh_lt_eps : h < ε ^ (1 / (β - α)) := lt_of_lt_of_le hhδ (min_le_right _ _)
  have hpow_le : h ^ (β - α) ≤ ε := by
    have h1 := Real.rpow_le_rpow hh0.le hh_lt_eps.le hdiff.le
    rw [← Real.rpow_mul hε.le, one_div_mul_cancel hdiff.ne', Real.rpow_one] at h1
    exact h1
  rw [abs_of_pos (Real.rpow_pos_of_pos hh0 β)]
  calc h ^ β = h ^ (β - α + α) := by ring_nf
    _ = h ^ (β - α) * h ^ α := Real.rpow_add hh0 _ _
    _ ≤ ε * h ^ α := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hh0.le α)

lemma isLittleOAtZero_mono {c : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hc : IsLittleOAtZero c β) :
    IsLittleOAtZero c α := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hc ε hε
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun x hx0 hxδ ↦ ?_⟩
  have hx1 : x ≤ 1 := (lt_of_lt_of_le hxδ (min_le_left _ _)).le
  have hxδ' : x < δ := lt_of_lt_of_le hxδ (min_le_right _ _)
  calc |c x| ≤ ε * x ^ β := h x hx0 hxδ'
    _ ≤ ε * x ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hαβ) hε.le

lemma tendsto_rpow_zero_of_pos {h : ℕ → ℝ} (hh0 : ∀ ν, 0 < h ν)
    (hh : Tendsto h atTop (𝓝 0)) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun ν ↦ (h ν) ^ γ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hh ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hh (ε ^ (1 / γ)) (Real.rpow_pos_of_pos hε _)
  refine ⟨N, fun ν hν ↦ ?_⟩
  have h1 := hN ν hν
  rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 ν)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (hh0 ν) γ)]
  calc (h ν) ^ γ < (ε ^ (1 / γ)) ^ γ := Real.rpow_lt_rpow (hh0 ν).le h1 hγ
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

lemma isLittleOAtZero_tendsto_div {c : ℝ → ℝ} {α : ℝ} (hc : IsLittleOAtZero c α)
    {h : ℕ → ℝ} (hh0 : ∀ ν, 0 < h ν) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun ν ↦ c (h ν) / (h ν) ^ α) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hh ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := hh δ hδ
  refine ⟨N, fun ν hν ↦ ?_⟩
  have h1 := hN ν hν
  rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 ν)] at h1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (Real.rpow_pos_of_pos (hh0 ν) α)]
  have h2 := hbound (h ν) (hh0 ν) h1
  have hpow_pos : 0 < (h ν) ^ α := Real.rpow_pos_of_pos (hh0 ν) α
  calc |c (h ν)| / (h ν) ^ α ≤ ((ε / 2) * (h ν) ^ α) / (h ν) ^ α :=
      div_le_div_of_nonneg_right h2 hpow_pos.le
    _ = ε / 2 := by field_simp [hpow_pos.ne']
    _ < ε := half_lt_self hε

lemma tendsto_hPow_div_zero_of_gt {h : ℕ → ℝ} (hh0 : ∀ ν, 0 < h ν)
    (hh : Tendsto h atTop (𝓝 0)) {x : ℕ → ℝ} {a q : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (haq : q < a) :
    Tendsto (fun ν ↦ (h ν) ^ (x ν) / (h ν) ^ q) atTop (𝓝 0) := by
  let γ := (a - q) / 2
  have hγ : 0 < γ := half_pos (sub_pos.2 haq)
  have hγ_tendsto := tendsto_rpow_zero_of_pos hh0 hh hγ
  rw [Metric.tendsto_atTop] at hx hh hγ_tendsto ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hx γ hγ
  obtain ⟨N₂, hN₂⟩ := hh 1 zero_lt_one
  obtain ⟨N₃, hN₃⟩ := hγ_tendsto ε hε
  refine ⟨max N₁ (max N₂ N₃), fun ν hν ↦ ?_⟩
  have hx1 := hN₁ ν (le_trans (le_max_left _ _) hν)
  have hh1 := hN₂ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hg1 := hN₃ ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  rw [Real.dist_eq, abs_lt] at hx1
  rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 ν)] at hh1
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (hh0 ν) γ)] at hg1
  have hγ_eq : γ = (a - q) / 2 := rfl
  have hqγ : q + γ ≤ x ν := by linarith [hx1.1]
  have hdiv : (h ν) ^ (x ν) / (h ν) ^ q = (h ν) ^ (x ν - q) := by
    rw [← Real.rpow_sub (hh0 ν)]
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (Real.rpow_pos_of_pos (hh0 ν) _)
    (Real.rpow_pos_of_pos (hh0 ν) _)), hdiv]
  calc (h ν) ^ (x ν - q) ≤ (h ν) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (hh0 ν) hh1.le (by linarith)
    _ < ε := hg1

lemma eventually_hPow_div_ge_of_lt {h : ℕ → ℝ} (hh0 : ∀ ν, 0 < h ν)
    (hh : Tendsto h atTop (𝓝 0)) {x : ℕ → ℝ} {a q : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (haq : a < q) (M : ℝ) :
    ∀ᶠ ν in atTop, M ≤ (h ν) ^ (x ν) / (h ν) ^ q := by
  let γ := (q - a) / 2
  have hγ : 0 < γ := half_pos (sub_pos.2 haq)
  have hγ_tendsto := tendsto_rpow_zero_of_pos hh0 hh hγ
  rw [eventually_atTop]
  rw [Metric.tendsto_atTop] at hx hh hγ_tendsto
  let B := max 1 M
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N₁, hN₁⟩ := hx γ hγ
  obtain ⟨N₂, hN₂⟩ := hh 1 zero_lt_one
  obtain ⟨N₃, hN₃⟩ := hγ_tendsto (1 / B) (one_div_pos.2 hB)
  refine ⟨max N₁ (max N₂ N₃), fun ν hν ↦ ?_⟩
  have hx1 := hN₁ ν (le_trans (le_max_left _ _) hν)
  have hh1 := hN₂ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hg1 := hN₃ ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  rw [Real.dist_eq, abs_lt] at hx1
  rw [Real.dist_eq, sub_zero, abs_of_pos (hh0 ν)] at hh1
  rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos (hh0 ν) γ)] at hg1
  have hγ_eq : γ = (q - a) / 2 := rfl
  have hdiv : (h ν) ^ (x ν) / (h ν) ^ q = ((h ν) ^ (q - x ν))⁻¹ := by
    rw [← Real.rpow_sub (hh0 ν), ← Real.rpow_neg (hh0 ν).le]
    ring_nf
  have hpow_le : (h ν) ^ (q - x ν) ≤ (h ν) ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge (hh0 ν) hh1.le (by linarith [hx1.2])
  have hpow_pos : 0 < (h ν) ^ (q - x ν) := Real.rpow_pos_of_pos (hh0 ν) _
  have hinv_ge : B ≤ ((h ν) ^ (q - x ν))⁻¹ := by
    rw [le_inv_comm₀ hB hpow_pos]
    exact le_trans hpow_le (by simpa [one_div] using hg1.le)
  rw [hdiv]
  exact le_trans (le_max_right 1 M) hinv_ge

/-- Minimal finite overlapping open-interval cover of `[a, b]` with ordered centers
`a ≤ t_0 < ... < t_{N-1} ≤ b` (`N ≥ 1`) and transition cuts `a = q_0 < q_1 < ... < q_N = b`
satisfying `[q_j, q_{j+1}] ⊂ (t_j - ρ t_j, t_j + ρ t_j)`. -/
lemma exists_glued_cover {a b : ℝ} (hab : a < b) {ρ : ℝ → ℝ}
    (hρ : ∀ t ∈ Set.Icc a b, 0 < ρ t) :
    ∃ (N : ℕ) (t q : ℕ → ℝ),
      1 ≤ N ∧
      StrictMonoOn t (Set.Iio N) ∧
      (∀ j < N, t j ∈ Set.Icc a b) ∧
      q 0 = a ∧ q N = b ∧
      (∀ j, j + 1 < N → t j < q (j + 1) ∧ q (j + 1) < t (j + 1)) ∧
      (∀ j < N, Set.Icc (q j) (q (j + 1)) ⊆ Set.Ioo (t j - ρ (t j)) (t j + ρ (t j))) := by
  classical
  let I : ℝ → Set ℝ := fun t ↦ Set.Ioo (t - ρ t) (t + ρ t)
  have hcov : Set.Icc a b ⊆ ⋃ t ∈ Set.Icc a b, I t := by
    intro x hx
    refine Set.mem_biUnion hx ?_
    simp [I, hρ x hx]
  obtain ⟨S_set, hS₀_sub_set, hS_fin, hS₀_cov_set⟩ :=
    isCompact_Icc.elim_finite_subcover_image (fun _ _ ↦ isOpen_Ioo) hcov
  let S₀ : Finset ℝ := hS_fin.toFinset
  have hS₀_sub : ∀ t ∈ S₀, t ∈ Set.Icc a b := fun t ht ↦ hS₀_sub_set (hS_fin.mem_toFinset.1 ht)
  have hS₀_cov : Set.Icc a b ⊆ ⋃ t ∈ S₀, I t := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hS₀_cov_set hx)
    exact Set.mem_iUnion₂.2 ⟨t, hS_fin.mem_toFinset.2 ht, hxt⟩
  let S₁ : Finset ℝ := S₀.filter fun t ↦ ∀ s ∈ S₀, s < t → I s ≠ I t
  have hS₁_cov : Set.Icc a b ⊆ ⋃ t ∈ S₁, I t := by
    intro x hx
    obtain ⟨t, htS₀, hxt⟩ := Set.mem_iUnion₂.1 (hS₀_cov hx)
    let M := S₀.filter fun s ↦ I s = I t
    have hM_ne : M.Nonempty := ⟨t, Finset.mem_filter.2 ⟨htS₀, rfl⟩⟩
    let t' := M.min' hM_ne
    have ht'_mem : t' ∈ M := Finset.min'_mem M hM_ne
    have ht'_S₀ : t' ∈ S₀ := (Finset.mem_filter.1 ht'_mem).1
    have ht'_eq : I t' = I t := (Finset.mem_filter.1 ht'_mem).2
    refine Set.mem_iUnion₂.2 ⟨t', Finset.mem_filter.2 ⟨ht'_S₀, fun s hs hslt heq ↦ ?_⟩, ?_⟩
    · have hsM : s ∈ M := Finset.mem_filter.2 ⟨hs, heq.trans ht'_eq⟩
      have hle : t' ≤ s := Finset.min'_le M s hsM
      linarith
    · rwa [ht'_eq]
  let S : Finset ℝ := S₁.filter fun t ↦ ∀ s ∈ S₁, s ≠ t → ¬ (I t ⊆ I s)
  have hS_sub_S₁ : S ⊆ S₁ := Finset.filter_subset _ _
  have hS_sub_Icc : ∀ t ∈ S, t ∈ Set.Icc a b :=
    fun t ht ↦ hS₀_sub t (Finset.mem_filter.1 (hS_sub_S₁ ht)).1
  have hS_max : ∀ t ∈ S₁, ∃ u ∈ S, I t ⊆ I u := by
    have hcard : ∀ n : ℕ, ∀ t ∈ S₁, (S₁.filter fun s ↦ I t ⊂ I s).card = n →
        ∃ u ∈ S, I t ⊆ I u := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro t ht hn
        by_cases hmax : ∀ s ∈ S₁, s ≠ t → ¬ (I t ⊆ I s)
        · exact ⟨t, Finset.mem_filter.2 ⟨ht, hmax⟩, Set.Subset.rfl⟩
        · push Not at hmax
          obtain ⟨s, hs1, hsne, hsub⟩ := hmax
          have hstrict : I t ⊂ I s := by
            refine ⟨hsub, fun hsub2 ↦ hsne ?_⟩
            have heq : I s = I t := Set.Subset.antisymm hsub2 hsub
            rcases lt_trichotomy s t with hlt | rfl | hgt
            · exact absurd heq ((Finset.mem_filter.1 ht).2 s (Finset.mem_filter.1 hs1).1 hlt)
            · rfl
            · exact absurd heq.symm ((Finset.mem_filter.1 hs1).2 t (Finset.mem_filter.1 ht).1 hgt)
          have hsub_fin : (S₁.filter fun w ↦ I s ⊂ I w) ⊂ (S₁.filter fun w ↦ I t ⊂ I w) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
            · simp only [Finset.mem_filter] at hw ⊢
              exact ⟨hw.1, lt_trans hstrict hw.2⟩
            · have hs_in : s ∈ S₁.filter fun w ↦ I t ⊂ I w :=
                Finset.mem_filter.2 ⟨hs1, hstrict⟩
              rw [← heq] at hs_in
              exact lt_irrefl _ (Finset.mem_filter.1 hs_in).2
          have hlt_card : (S₁.filter fun w ↦ I s ⊂ I w).card < n := by
            rw [← hn]
            exact Finset.card_lt_card hsub_fin
          obtain ⟨u, huS, hsu⟩ := ih _ hlt_card s hs1 rfl
          exact ⟨u, huS, hsub.trans hsu⟩
    intro t ht
    exact hcard _ t ht rfl
  have hS_cov : Set.Icc a b ⊆ ⋃ t ∈ S, I t := by
    intro x hx
    obtain ⟨t, ht1, hxt⟩ := Set.mem_iUnion₂.1 (hS₁_cov hx)
    obtain ⟨u, huS, htu⟩ := hS_max t ht1
    exact Set.mem_iUnion₂.2 ⟨u, huS, htu hxt⟩
  let N := S.card
  have hN_pos : 1 ≤ N := by
    rw [Nat.one_le_iff_ne_zero]
    intro h0
    have hS_empty : S = ∅ := Finset.card_eq_zero.1 h0
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    obtain ⟨u, huS, _⟩ := Set.mem_iUnion₂.1 (hS_cov ha_mem)
    rw [hS_empty] at huS
    simp at huS
  let emb : Fin N ↪o ℝ := S.orderEmbOfFin rfl
  let t : ℕ → ℝ := fun j ↦ if hj : j < N then emb ⟨j, hj⟩ else b
  have ht_mem : ∀ j < N, t j ∈ S := by
    intro j hj
    simp [t, hj, emb]
  have ht_strict : StrictMonoOn t (Set.Iio N) := by
    intro j hj k hk hjk
    simp only [Set.mem_Iio] at hj hk
    simp only [t, hj, hk, ↓reduceDIte]
    exact emb.strictMono hjk
  have ht_Icc : ∀ j < N, t j ∈ Set.Icc a b := fun j hj ↦ hS_sub_Icc (t j) (ht_mem j hj)
  let L : ℕ → ℝ := fun j ↦ t j - ρ (t j)
  let R : ℕ → ℝ := fun j ↦ t j + ρ (t j)
  have hLR_order : ∀ j k, j < k → k < N → L j < L k ∧ R j < R k := by
    intro j k hjk hkN
    have hjN : j < N := lt_trans hjk hkN
    have htj_tk : t j < t k :=
      ht_strict (Set.mem_Iio.2 hjN) (Set.mem_Iio.2 hkN) hjk
    have hne : t j ≠ t k := htj_tk.ne
    have hnot1 : ¬ (I (t j) ⊆ I (t k)) :=
      (Finset.mem_filter.1 (ht_mem j hjN)).2 (t k) (hS_sub_S₁ (ht_mem k hkN)) hne.symm
    have hnot2 : ¬ (I (t k) ⊆ I (t j)) :=
      (Finset.mem_filter.1 (ht_mem k hkN)).2 (t j) (hS_sub_S₁ (ht_mem j hjN)) hne
    have hL : L j < L k := by
      by_contra hle
      push Not at hle
      apply hnot1
      intro x hx
      simp only [I, Set.mem_Ioo] at hx ⊢
      dsimp [L] at hle
      refine ⟨lt_of_le_of_lt hle hx.1, ?_⟩
      linarith
    have hR : R j < R k := by
      by_contra hle
      push Not at hle
      apply hnot2
      intro x hx
      simp only [I, Set.mem_Ioo] at hx ⊢
      dsimp [R] at hle
      refine ⟨?_, lt_of_lt_of_le hx.2 hle⟩
      linarith
    exact ⟨hL, hR⟩
  have hL_mono : ∀ j k, j ≤ k → k < N → L j ≤ L k := by
    intro j k hjk hkN
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (hLR_order j k hlt hkN).1.le
  have hR_mono : ∀ j k, j ≤ k → k < N → R j ≤ R k := by
    intro j k hjk hkN
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (hLR_order j k hlt hkN).2.le
  have hex_idx : ∀ u ∈ S, ∃ k : Fin N, t k.1 = u := by
    intro u huS
    let iso := S.orderIsoOfFin (rfl : S.card = N)
    refine ⟨iso.symm ⟨u, huS⟩, ?_⟩
    have hemb : emb (iso.symm ⟨u, huS⟩) = u :=
      congrArg Subtype.val (iso.apply_symm_apply ⟨u, huS⟩)
    simpa [t, (iso.symm ⟨u, huS⟩).2] using hemb
  have ha_in_0 : a ∈ I (t 0) := by
    obtain ⟨u, huS, hau⟩ := Set.mem_iUnion₂.1 (hS_cov ⟨le_rfl, hab.le⟩)
    obtain ⟨k, rfl⟩ := hex_idx u huS
    have hL0 : L 0 ≤ L k.1 := hL_mono 0 k.1 (Nat.zero_le _) k.2
    have ha_le_t0 : a ≤ t 0 := (ht_Icc 0 hN_pos).1
    have hρ0 : 0 < ρ (t 0) := hρ (t 0) (ht_Icc 0 hN_pos)
    simp only [I, Set.mem_Ioo] at hau ⊢
    dsimp [L] at hL0
    exact ⟨lt_of_le_of_lt hL0 hau.1, by linarith⟩
  have hb_in_last : b ∈ I (t (N - 1)) := by
    obtain ⟨u, huS, hbu⟩ := Set.mem_iUnion₂.1 (hS_cov ⟨hab.le, le_rfl⟩)
    obtain ⟨k, rfl⟩ := hex_idx u huS
    have hRk : R k.1 ≤ R (N - 1) := hR_mono k.1 (N - 1) (by omega) (by omega)
    have tlast_le_b : t (N - 1) ≤ b := (ht_Icc (N - 1) (by omega)).2
    have hρlast : 0 < ρ (t (N - 1)) := hρ (t (N - 1)) (ht_Icc (N - 1) (by omega))
    simp only [I, Set.mem_Ioo] at hbu ⊢
    dsimp [R] at hRk
    exact ⟨by linarith, lt_of_lt_of_le hbu.2 hRk⟩
  have hoverlap : ∀ j, j + 1 < N → L (j + 1) < R j := by
    intro j hj1
    by_contra hgap
    push Not at hgap
    have hmid_in : R j ∈ Set.Icc a b := by
      have ha_le_tj : a ≤ t j := (ht_Icc j (by omega)).1
      have hρj : 0 < ρ (t j) := hρ (t j) (ht_Icc j (by omega))
      have hLj1_le_b : L (j + 1) ≤ b := by
        have ht_le_b : t (j + 1) ≤ b := (ht_Icc (j + 1) hj1).2
        have hρj1 : 0 < ρ (t (j + 1)) := hρ (t (j + 1)) (ht_Icc (j + 1) hj1)
        dsimp [L]
        linarith
      dsimp [R] at hgap ⊢
      exact ⟨by linarith, le_trans hgap hLj1_le_b⟩
    obtain ⟨u, huS, hmid_cov⟩ := Set.mem_iUnion₂.1 (hS_cov hmid_in)
    obtain ⟨k, rfl⟩ := hex_idx u huS
    simp only [I, Set.mem_Ioo] at hmid_cov
    by_cases hkj : k.1 ≤ j
    · have hRk := hR_mono k.1 j hkj (by omega)
      dsimp [R] at hRk
      linarith [hmid_cov.2]
    · have hjk1 : j + 1 ≤ k.1 := by omega
      have hLk := hL_mono (j + 1) k.1 hjk1 k.2
      dsimp [L] at hLk
      linarith [hmid_cov.1]
  let q : ℕ → ℝ := fun j ↦
    if j = 0 then a
    else if j < N then (max (t (j - 1)) (L j) + min (t j) (R (j - 1))) / 2
    else b
  refine ⟨N, t, q, hN_pos, ht_strict, ht_Icc, rfl, ?_, ?_, ?_⟩
  · simp [q, Nat.ne_of_gt hN_pos]
  · intro j hj1
    have hq_eq : q (j + 1) = (max (t j) (L (j + 1)) + min (t (j + 1)) (R j)) / 2 := by
      simp [q, hj1]
    have hlt_bounds : max (t j) (L (j + 1)) < min (t (j + 1)) (R j) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      have htj_tk : t j < t (j + 1) :=
        ht_strict (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hj1) (Nat.lt_succ_self j)
      have hρj : 0 < ρ (t j) := hρ (t j) (ht_Icc j (by omega))
      have hρj1 : 0 < ρ (t (j + 1)) := hρ (t (j + 1)) (ht_Icc (j + 1) hj1)
      refine ⟨⟨htj_tk, ?_⟩, ?_, hoverlap j hj1⟩
      · dsimp [R]
        linarith
      · dsimp [L]
        linarith
    rw [hq_eq]
    have hle1 : t j ≤ max (t j) (L (j + 1)) := le_max_left _ _
    have hle2 : min (t (j + 1)) (R j) ≤ t (j + 1) := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  · intro j hjN x hx
    simp only [Set.mem_Icc] at hx
    simp only [Set.mem_Ioo]
    have hleft : L j < q j := by
      by_cases hj0 : j = 0
      · subst hj0
        simpa [q, L, I] using ha_in_0.1
      · have hj_sub : j - 1 + 1 = j := by omega
        have hq_eq : q j = (max (t (j - 1)) (L j) + min (t j) (R (j - 1))) / 2 := by
          simp [q, hj0, hjN]
        have hlt_bounds : max (t (j - 1)) (L j) < min (t j) (R (j - 1)) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          have htj_tk : t (j - 1) < t j :=
            ht_strict (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 hjN) (by omega)
          have hρ1 : 0 < ρ (t (j - 1)) := hρ (t (j - 1)) (ht_Icc (j - 1) (by omega))
          have hρ2 : 0 < ρ (t j) := hρ (t j) (ht_Icc j hjN)
          have hov := hoverlap (j - 1) (by omega)
          rw [hj_sub] at hov
          exact ⟨⟨htj_tk, by dsimp [R]; linarith⟩, by dsimp [L]; linarith, hov⟩
        rw [hq_eq]
        have hle : L j ≤ max (t (j - 1)) (L j) := le_max_right _ _
        linarith
    have hright : q (j + 1) < R j := by
      by_cases hj1 : j + 1 = N
      · have hq_eq : q (j + 1) = b := by simp [q, hj1, Nat.ne_of_gt hN_pos]
        have hj_last : j = N - 1 := by omega
        subst hj_last
        rw [hq_eq]
        simpa [R, I] using hb_in_last.2
      · have hj1_lt : j + 1 < N := by omega
        have hq_eq : q (j + 1) = (max (t j) (L (j + 1)) + min (t (j + 1)) (R j)) / 2 := by
          simp [q, hj1_lt]
        have hlt_bounds : max (t j) (L (j + 1)) < min (t (j + 1)) (R j) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          have htj_tk : t j < t (j + 1) :=
            ht_strict (Set.mem_Iio.2 hjN) (Set.mem_Iio.2 hj1_lt) (Nat.lt_succ_self j)
          have hρ1 : 0 < ρ (t j) := hρ (t j) (ht_Icc j hjN)
          have hρ2 : 0 < ρ (t (j + 1)) := hρ (t (j + 1)) (ht_Icc (j + 1) hj1_lt)
          exact ⟨⟨htj_tk, by dsimp [R]; linarith⟩, by dsimp [L]; linarith,
            hoverlap j hj1_lt⟩
        rw [hq_eq]
        have hle : min (t (j + 1)) (R j) ≤ R j := min_le_right _ _
        linarith
    exact ⟨lt_of_lt_of_le hleft hx.1, lt_of_le_of_lt hx.2 hright⟩

end

end Papers.arxiv_2610_30808
