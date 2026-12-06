module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19134.KnnSpectralParameters

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Big-Theta Order Calculus, Measurement-Time Bounds, and Error Asymptotics

Formalizes Sections 5.2 and 5.3 ("A brief review of Big-Theta notation" and "The order of the
measurement time $t^*$ and an asymptotic estimate of the success probability $p^*$") of Sho Kubota
and Kiyoto Yoshino, *Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`).

## Main declarations

- **Section 5.2 — Big-Theta asymptotic order calculus**:
  - `IsSameOrder`: positivity-preserving Big-Theta relation $f(n) = \Theta(g(n))$, with
    `IsSameOrder.refl`, `IsSameOrder.symm`, and `IsSameOrder.trans`.
  - `IsSameOrder.isTheta`, `isSameOrder_iff_isTheta_of_eventually_pos`: bridge and equivalence with
    Mathlib's `Asymptotics.IsTheta` (`f =Θ[Filter.atTop] g`).
  - `isSameOrder_of_tendsto_div` (Lemma 5.10): limit ratio criterion.
- **Section 5.3 — Measurement time $t^*$ and success probability error order**:
  - `inv_sqrt_two_mul_one_sub_sub_one_le_inv_arccos_and_le` (Lemma 5.11):
    two-sided bounds on $\frac{1}{\arccos x}$ for $x \in (0, 1)$.
  - `knnMeasurementTime_bounds`, `isSameOrder_knnMeasurementTime`, `isTheta_knnMeasurementTime`
    (Theorem 5.12): explicit bounds for all $n \ge 1$ and $\Theta(n)$ asymptotics for $t^*(n)$.
  - `exists_isSameOrder_sq_ge_half_sub`, `exists_isTheta_sq_ge_half_sub` (Lemma 5.13): transfer
    from $f(n) \ge \frac{1}{\sqrt{2}} - \Theta(n^{-1/2})$ to
    $f(n)^2 \ge \frac{1}{2} - \Theta(n^{-1/2})$.
  - `knnSqrtProbError`, `tendsto_knnSqrtProbError_div_inv_sqrt`, `isSameOrder_knnSqrtProbError`,
    `isTheta_knnSqrtProbError` (Theorem 5.14 error order).

## Source correspondence

- Section 5.2 (`main_02.tex`, lines 1096–1127): `IsSameOrder`, `IsSameOrder.isTheta`, and Lemma
  5.10.
- Section 5.3 (`main_02.tex`, lines 1128–1258): Lemma 5.11, Theorem 5.12
  (line 1136), Lemma 5.13, and Theorem 5.14 error analysis (lines 1238–1248).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Filter Topology Asymptotics

/-! ### 1. Section 5.2: Big-Theta Asymptotic Order Calculus -/

/-- Two sequences $f, g : \mathbb{N} \to \mathbb{R}$ are of the same asymptotic order, written
$f(n) = \Theta(g(n))$, if $f(n), g(n) > 0$ for all sufficiently large $n$ and there exist a
positive integer $N$ and constants $c_1, c_2 > 0$ such that $c_1 g(n) \le f(n) \le c_2 g(n)$ for
all $n \ge N$. -/
@[nolint defsWithUnderscore]
def IsSameOrder (f g : ℕ → ℝ) : Prop :=
  (∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) ∧
    ∃ N : ℕ, 0 < N ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ N, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n

/-- Definitional expansion of `IsSameOrder`. -/
theorem isSameOrder_def (f g : ℕ → ℝ) :
    IsSameOrder f g =
      ((∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) ∧
        ∃ N : ℕ, 0 < N ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ N, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n) := by
  rfl

@[simp, grind =]
theorem isSameOrder_iff {f g : ℕ → ℝ} :
    IsSameOrder f g ↔
      (∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) ∧
        ∃ N : ℕ, 0 < N ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ n ≥ N, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n := by
  rfl

/-- Reflexivity of `IsSameOrder` for sequences eventually strictly positive. -/
theorem IsSameOrder.refl {f : ℕ → ℝ} (hf : ∀ᶠ n in Filter.atTop, 0 < f n) :
    IsSameOrder f f :=
  ⟨hf.mono fun _ h ↦ ⟨h, h⟩, 1, Nat.one_pos, 1, zero_lt_one, 1, zero_lt_one,
    fun _ _ ↦ ⟨by rw [one_mul], by rw [one_mul]⟩⟩

/-- Symmetry of `IsSameOrder`. -/
theorem IsSameOrder.symm {f g : ℕ → ℝ} (h : IsSameOrder f g) : IsSameOrder g f := by
  rcases h with ⟨hpos, N, hN, c₁, hc₁, c₂, hc₂, hbd⟩
  refine ⟨hpos.mono fun _ ⟨hf, hg⟩ ↦ ⟨hg, hf⟩,
    N, hN, c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd n hn
  exact ⟨(inv_mul_le_iff₀ hc₂).mpr h2, (le_inv_mul_iff₀ hc₁).mpr h1⟩

/-- Transitivity of `IsSameOrder`. -/
theorem IsSameOrder.trans {f g h : ℕ → ℝ} (hfg : IsSameOrder f g) (hgh : IsSameOrder g h) :
    IsSameOrder f h := by
  rcases hfg with ⟨hpos1, N₁, hN₁, c₁, hc₁, c₂, hc₂, hbd1⟩
  rcases hgh with ⟨hpos2, N₂, _, d₁, hd₁, d₂, hd₂, hbd2⟩
  refine ⟨(hpos1.and hpos2).mono fun _ ⟨⟨hf, _⟩, ⟨_, hh⟩⟩ ↦ ⟨hf, hh⟩,
    max N₁ N₂, lt_of_lt_of_le hN₁ (le_max_left _ _),
    c₁ * d₁, mul_pos hc₁ hd₁, c₂ * d₂, mul_pos hc₂ hd₂, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd1 n (le_trans (le_max_left _ _) hn)
  obtain ⟨h3, h4⟩ := hbd2 n (le_trans (le_max_right _ _) hn)
  exact ⟨le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hc₁.le) h1,
    le_trans h2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 hc₂.le)⟩

/-- If $f$ and $g$ are of the same order in the sense of `IsSameOrder`, then
$f = \Theta(g)$ along `Filter.atTop` in Mathlib's `Asymptotics.IsTheta` sense. -/
theorem IsSameOrder.isTheta {f g : ℕ → ℝ} (h : IsSameOrder f g) :
    f =Θ[Filter.atTop] g := by
  rcases h with ⟨hpos, N, _, c₁, hc₁, c₂, _, hbd⟩
  have hbd_ev : ∀ᶠ n in Filter.atTop, c₁ * g n ≤ f n ∧ f n ≤ c₂ * g n :=
    Filter.eventually_atTop.mpr ⟨N, hbd⟩
  refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [hpos, hbd_ev] with n ⟨hf, hg⟩ ⟨_, hle⟩
    rw [Real.norm_of_nonneg hf.le, Real.norm_of_nonneg hg.le]
    exact hle
  · filter_upwards [hpos, hbd_ev] with n ⟨hf, hg⟩ ⟨hle, _⟩
    rw [Real.norm_of_nonneg hg.le, Real.norm_of_nonneg hf.le, inv_mul_eq_div, le_div_iff₀ hc₁,
      mul_comm]
    exact hle

/-- For eventually strictly positive sequences `f, g : ℕ → ℝ`, `IsSameOrder f g` is equivalent to
Mathlib's `f =Θ[Filter.atTop] g`. -/
theorem isSameOrder_iff_isTheta_of_eventually_pos {f g : ℕ → ℝ}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) :
    IsSameOrder f g ↔ f =Θ[Filter.atTop] g := by
  refine ⟨IsSameOrder.isTheta, fun ⟨hfg, hgf⟩ ↦ ?_⟩
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hfg.exists_pos
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hgf.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hc₂ hd₁
  have hev : ∀ᶠ n in Filter.atTop, d₁⁻¹ * g n ≤ f n ∧ f n ≤ c₂ * g n := by
    filter_upwards [hpos, hc₂, hd₁] with n ⟨hf, hg⟩ h2 h1
    rw [Real.norm_of_nonneg hf.le, Real.norm_of_nonneg hg.le] at h2 h1
    exact ⟨(inv_mul_le_iff₀ hd₁_pos).mpr h1, h2⟩
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  exact ⟨hpos, max M 1, by omega, d₁⁻¹, inv_pos.mpr hd₁_pos, c₂, hc₂_pos,
    fun n hn ↦ hM n (le_trans (le_max_left M 1) hn)⟩

/-- If $f(n), g(n) > 0$ for all sufficiently large $n$ and $\lim_{n \to \infty} \frac{f(n)}{g(n)}
= c > 0$, then $f$ and $g$ are of the same asymptotic order ($f(n) = \Theta(g(n))$). -/
theorem isSameOrder_of_tendsto_div {f g : ℕ → ℝ} {c : ℝ}
    (hpos : ∀ᶠ n in Filter.atTop, 0 < f n ∧ 0 < g n) (hc : 0 < c)
    (hlim : Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds c)) :
    IsSameOrder f g := by
  have hIoo : Set.Ioo (c / 2) (3 * c / 2) ∈ nhds c :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hev : ∀ᶠ n in Filter.atTop, (0 < f n ∧ 0 < g n) ∧
      f n / g n ∈ Set.Ioo (c / 2) (3 * c / 2) :=
    hpos.and (hlim.eventually hIoo)
  rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
  refine ⟨hpos, max M 1, by omega, c / 2, by linarith, 3 * c / 2, by linarith, fun n hn ↦ ?_⟩
  obtain ⟨⟨_, hg⟩, hlow, hhigh⟩ := hM n (le_trans (le_max_left M 1) hn)
  rw [div_lt_iff₀ hg] at hhigh
  rw [lt_div_iff₀ hg] at hlow
  exact ⟨hlow.le, hhigh.le⟩

/-! ### 2. Section 5.3: Measurement Time $t^*$ and Success Probability Error Asymptotics -/

/-- For every $x \in (0, 1)$,
$\frac{1}{\sqrt{2(1 - x)}} - 1 \le \frac{1}{\arccos x} \le \frac{1}{\sqrt{2(1 - x)}}$. -/
theorem inv_sqrt_two_mul_one_sub_sub_one_le_inv_arccos_and_le {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    1 / Real.sqrt (2 * (1 - x)) - 1 ≤ 1 / Real.arccos x ∧
      1 / Real.arccos x ≤ 1 / Real.sqrt (2 * (1 - x)) := by
  have harc_pos : 0 < Real.arccos x := Real.arccos_pos.mpr hx1
  have harc_lt : Real.arccos x < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hx0
  let u : ℝ := Real.arccos x / 2
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt_one : u < 1 := by dsimp [u]; linarith [Real.pi_le_four]
  have h2u : 2 * u = Real.arccos x := by dsimp [u]; ring
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hsqrt_eq : Real.sqrt (2 * (1 - x)) = 2 * Real.sin u := by
    have hcos : Real.cos (2 * u) = x := by
      rw [h2u]
      exact Real.cos_arccos (by linarith) hx1.le
    have hsin_sq : (2 * Real.sin u) ^ 2 = 2 * (1 - x) := by
      calc
        (2 * Real.sin u) ^ 2 = 4 * Real.sin u ^ 2 := by ring
        _ = 4 * (1 / 2 - Real.cos (2 * u) / 2) := by rw [Real.sin_sq_eq_half_sub]
        _ = 2 * (1 - x) := by rw [hcos]; ring
    rw [← hsin_sq, Real.sqrt_sq (by positivity)]
  rw [hsqrt_eq, ← h2u]
  constructor
  · have hcube := Real.sin_ge_sub_cube hu_pos.le
    have hpoly : u ≤ (2 * u + 1) * (u - u ^ 3 / 6) := by
      have hdiff : (2 * u + 1) * (u - u ^ 3 / 6) - u = u ^ 2 * (12 - u - 2 * u ^ 2) / 6 := by ring
      have hpos1 : 0 ≤ u ^ 2 := sq_nonneg u
      have hpos2 : 0 ≤ 12 - u - 2 * u ^ 2 := by nlinarith
      have hnonneg : 0 ≤ u ^ 2 * (12 - u - 2 * u ^ 2) / 6 := by positivity
      linarith
    have hsin_bound : u ≤ (2 * u + 1) * Real.sin u :=
      le_trans hpoly (mul_le_mul_of_nonneg_left hcube (by linarith))
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have hprod : (1 / (2 * u) + 1) * (2 * Real.sin u) = (1 + 2 * u) * Real.sin u / u := by
      have hu0 : u ≠ 0 := hu_pos.ne'
      field_simp
    rw [hprod, le_div_iff₀ hu_pos]
    linarith
  · exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.sin_le hu_pos.le])

private lemma add_two_sub_sqrt_knnDiscriminant_mul_add' {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) *
      ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n)) = 8 := by
  calc
    ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) *
        ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n))
        = ((n : ℝ) + 2) ^ 2 - Real.sqrt (knnDiscriminant n) ^ 2 := by ring
    _ = ((n : ℝ) + 2) ^ 2 - ((n : ℝ) ^ 2 + 4 * (n : ℝ) - 4) := by
        rw [Real.sq_sqrt (knnDiscriminant_pos hn).le, knnDiscriminant_def]
    _ = 8 := by ring

/-- For every positive integer $n \ge 1$, the measurement time $t^*(n)$ satisfies
$\frac{\pi}{2}\left(\sqrt{\frac{n(2n + 3)}{8}} - 2\right) \le t^*(n) \le
\frac{\pi}{4}\sqrt{n(n + 2)}$. -/
theorem knnMeasurementTime_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Real.pi / 2) * (Real.sqrt ((n : ℝ) * (2 * (n : ℝ) + 3) / 8) - 2) ≤
        (knnMeasurementTime n : ℝ) ∧
      (knnMeasurementTime n : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) := by
  by_cases hn2 : 2 ≤ n
  · have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hlt2 : Real.sqrt (knnDiscriminant n) < (n : ℝ) + 2 := sqrt_knnDiscriminant_lt_add_two n
    have hlam0 : 0 < knnLargestEigenvalue n := knnLargestEigenvalue_pos hn2
    have hlam1 : knnLargestEigenvalue n < 1 := knnLargestEigenvalue_lt_one hn2
    have hθ_pos : 0 < knnAngle n := knnAngle_pos hn2
    obtain ⟨harc_low, harc_high⟩ :=
      inv_sqrt_two_mul_one_sub_sub_one_le_inv_arccos_and_le hlam0 hlam1
    rw [← knnAngle_def] at harc_low harc_high
    have h2sub :
        2 * (1 - knnLargestEigenvalue n) =
          ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) / (n : ℝ) := by
      rw [knnLargestEigenvalue_def]
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hinv_eq :
        1 / (2 * (1 - knnLargestEigenvalue n)) =
          (n : ℝ) * ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n)) / 8 := by
      rw [h2sub, one_div_div]
      have hprod := add_two_sub_sqrt_knnDiscriminant_mul_add' hn2
      have hsub_ne : (n : ℝ) + 2 - Real.sqrt (knnDiscriminant n) ≠ 0 := by linarith
      rw [div_eq_div_iff hsub_ne (by norm_num)]
      calc
        (n : ℝ) * 8 = (n : ℝ) * (((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) *
            ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n))) := by rw [hprod]
        _ = (n : ℝ) * ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n)) *
              ((n : ℝ) + 2 - Real.sqrt (knnDiscriminant n)) := by ring
    have hsqrt_inv :
        1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n)) =
          Real.sqrt ((n : ℝ) * ((n : ℝ) + 2 + Real.sqrt (knnDiscriminant n)) / 8) := by
      rw [one_div, ← Real.sqrt_inv, ← one_div, hinv_eq]
    have hsqrt_high :
        1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n)) ≤
          Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) / 2 := by
      rw [hsqrt_inv]
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        symm
        exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
      rw [h4, ← Real.sqrt_div (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have hdiv_eq : Real.pi / (2 * knnAngle n) = (Real.pi / 2) * (1 / knnAngle n) := by ring
    constructor
    · by_cases hn3 : 3 ≤ n
      · have hgt : (n : ℝ) + 1 < Real.sqrt (knnDiscriminant n) :=
          add_one_lt_sqrt_knnDiscriminant hn3
        have hsqrt_low :
            Real.sqrt ((n : ℝ) * (2 * (n : ℝ) + 3) / 8) ≤
              1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n)) := by
          rw [hsqrt_inv]
          apply Real.sqrt_le_sqrt
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hlt_floor : Real.pi / (2 * knnAngle n) - 1 < (knnMeasurementTime n : ℝ) := by
          rw [knnMeasurementTime_def]
          exact Nat.sub_one_lt_floor _
        have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
        have h1 :
            (Real.pi / 2) * (1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n)) - 1) ≤
              Real.pi / (2 * knnAngle n) := by
          rw [hdiv_eq]
          exact mul_le_mul_of_nonneg_left harc_low (by positivity)
        have h2 :
            (Real.pi / 2) * (Real.sqrt ((n : ℝ) * (2 * (n : ℝ) + 3) / 8) - 2) ≤
              (Real.pi / 2) * (1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n)) - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · have hn_eq : n = 2 := by omega
        subst hn_eq
        have hlt2' : Real.sqrt ((2 : ℝ) * (2 * (2 : ℝ) + 3) / 8) < 2 :=
          (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        have hneg : (Real.pi / 2) * (Real.sqrt ((2 : ℝ) * (2 * (2 : ℝ) + 3) / 8) - 2) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (by linarith)
        exact le_trans hneg.le (Nat.cast_nonneg _)
    · have hfloor_le : (knnMeasurementTime n : ℝ) ≤ Real.pi / (2 * knnAngle n) := by
        rw [knnMeasurementTime_def]
        exact Nat.floor_le (by positivity)
      have h1 :
          Real.pi / (2 * knnAngle n) ≤
            (Real.pi / 2) * (1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n))) := by
        rw [hdiv_eq]
        exact mul_le_mul_of_nonneg_left harc_high (by positivity)
      have h2 :
          (Real.pi / 2) * (1 / Real.sqrt (2 * (1 - knnLargestEigenvalue n))) ≤
            (Real.pi / 2) * (Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) / 2) :=
        mul_le_mul_of_nonneg_left hsqrt_high (by positivity)
      linarith
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have ht1 : knnMeasurementTime 1 = 1 := by
      rw [knnMeasurementTime_def, knnAngle_def, knnLargestEigenvalue_def, knnDiscriminant_def]
      norm_num [Real.arccos_zero]
      have hdiv : Real.pi / (2 * (Real.pi / 2)) = 1 := by
        field_simp [Real.pi_ne_zero]
      rw [hdiv, Nat.floor_one]
    rw [ht1, Nat.cast_one]
    constructor
    · have hlt2' : Real.sqrt ((1 : ℝ) * (2 * (1 : ℝ) + 3) / 8) < 2 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hneg : (Real.pi / 2) * (Real.sqrt ((1 : ℝ) * (2 * (1 : ℝ) + 3) / 8) - 2) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      linarith
    · have hsqrt3 : (4 / 3 : ℝ) < Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 2)) :=
        Real.lt_sqrt_of_sq_lt (by norm_num)
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith

/-- The measurement time $t^*(n)$ has asymptotic order $\Theta(n)$ in the sense of
`IsSameOrder`. -/
theorem isSameOrder_knnMeasurementTime :
    IsSameOrder (fun n : ℕ ↦ (knnMeasurementTime n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  have hbd : ∀ n : ℕ, 8 ≤ n →
      (Real.pi / 8) * (n : ℝ) ≤ (knnMeasurementTime n : ℝ) ∧
        (knnMeasurementTime n : ℝ) ≤ (Real.pi / 2) * (n : ℝ) := by
    intro n hn
    have hn' : (8 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    obtain ⟨hlow, hhigh⟩ := knnMeasurementTime_bounds (by omega : 1 ≤ n)
    have hsqrt_low : (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * (2 * (n : ℝ) + 3) / 8) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (n : ℝ) / 2)]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hsqrt_high : Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) ≤ 2 * (n : ℝ) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * (n : ℝ))]
      apply Real.sqrt_le_sqrt
      nlinarith
    constructor
    · have h1 : (Real.pi / 8) * (n : ℝ) ≤ (Real.pi / 2) * ((n : ℝ) / 2 - 2) := by
        nlinarith [Real.pi_pos]
      have h2 :
          (Real.pi / 2) * ((n : ℝ) / 2 - 2) ≤
            (Real.pi / 2) * (Real.sqrt ((n : ℝ) * (2 * (n : ℝ) + 3) / 8) - 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact le_trans h1 (le_trans h2 hlow)
    · have h1 :
          (Real.pi / 4) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 2)) ≤
            (Real.pi / 4) * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_high (by positivity)
      linarith
  refine ⟨Filter.eventually_atTop.mpr ⟨8, fun n hn ↦ ?_⟩,
    8, by omega, Real.pi / 8, by positivity, Real.pi / 2, by positivity, hbd⟩
  have hn' : (8 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpi : 0 < (Real.pi / 8) * (n : ℝ) := mul_pos (by positivity) (by linarith)
  exact ⟨lt_of_lt_of_le hpi (hbd n hn).1, by linarith⟩

/-- The measurement time $t^*(n)$ satisfies $t^*(n) = \Theta(n)$ along `Filter.atTop`. -/
theorem isTheta_knnMeasurementTime :
    (fun n : ℕ ↦ (knnMeasurementTime n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isSameOrder_knnMeasurementTime.isTheta

/-- If $f(n) > 0$ and $f(n) \ge \frac{1}{\sqrt{2}} - g(n)$ for all sufficiently large $n$ with
$g(n) = \Theta(n^{-1/2})$ in the sense of `IsSameOrder`, then there exists $h(n) = \Theta(n^{-1/2})$
such that $f(n)^2 \ge \frac{1}{2} - h(n)$ for all sufficiently large $n$. -/
theorem exists_isSameOrder_sq_ge_half_sub {f : ℕ → ℝ}
    (hf : ∀ᶠ n in Filter.atTop, 0 < f n) {g : ℕ → ℝ}
    (hg : IsSameOrder g (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)))
    (hfg : ∀ᶠ n in Filter.atTop, 1 / Real.sqrt 2 - g n ≤ f n) :
    ∃ h : ℕ → ℝ,
      IsSameOrder h (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) ∧
        ∀ᶠ n in Filter.atTop, 1 / 2 - h n ≤ f n ^ 2 := by
  rcases hg with ⟨_, N, _, c₁, hc₁, c₂, hc₂, hg_bd⟩
  let h : ℕ → ℝ := fun n ↦ Real.sqrt 2 * g n - g n ^ 2
  let M : ℕ :=
    max N (max 1 (max (⌊2 * c₂ ^ 2⌋₊ + 1) (⌊(c₂ ^ 2 / c₁) ^ 2⌋₊ + 1)))
  have hM_pos : 0 < M := by dsimp [M]; omega
  have hc1' : 0 < (Real.sqrt 2 - 1) * c₁ := by
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact mul_pos (by linarith) hc₁
  have hc2' : 0 < Real.sqrt 2 * c₂ := mul_pos (by positivity) hc₂
  have hh_bd : ∀ n : ℕ, M ≤ n →
      ((Real.sqrt 2 - 1) * c₁) * (1 / Real.sqrt (n : ℝ)) ≤ h n ∧
        h n ≤ (Real.sqrt 2 * c₂) * (1 / Real.sqrt (n : ℝ)) ∧
        g n < 1 / Real.sqrt 2 := by
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_c2 : ⌊2 * c₂ ^ 2⌋₊ + 1 ≤ n :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hn_c1 : ⌊(c₂ ^ 2 / c₁) ^ 2⌋₊ + 1 ≤ n :=
      le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    obtain ⟨hg_low, hg_high⟩ := hg_bd n hnN
    have hg_nonneg : 0 ≤ g n := le_trans (by positivity) hg_low
    have hgt_c2 : 2 * c₂ ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn_c2)
    have hgt_c1 : (c₂ ^ 2 / c₁) ^ 2 < (n : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn_c1)
    have hgn_lt : g n < 1 / Real.sqrt 2 := by
      have hsqrt_gt : Real.sqrt 2 * c₂ < Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq hc2'.le]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        calc
          (Real.sqrt 2 * c₂) ^ 2 = Real.sqrt 2 ^ 2 * c₂ ^ 2 := by ring
          _ = 2 * c₂ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
          _ < (n : ℝ) := hgt_c2
      have hdiv_lt : c₂ * (1 / Real.sqrt (n : ℝ)) < 1 / Real.sqrt 2 := by
        rw [mul_one_div, div_lt_div_iff₀ hsqrtn_pos (by positivity)]
        linarith
      exact lt_of_le_of_lt hg_high hdiv_lt
    have hgn_sq_lt : g n ^ 2 ≤ c₁ * (1 / Real.sqrt (n : ℝ)) := by
      have hsq_le : g n ^ 2 ≤ c₂ ^ 2 / (n : ℝ) := by
        have h1 := pow_le_pow_left₀ hg_nonneg hg_high 2
        have h2 : (c₂ * (1 / Real.sqrt (n : ℝ))) ^ 2 = c₂ ^ 2 / (n : ℝ) := by
          rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div]
        rwa [h2] at h1
      have hsqrt_c1 : c₂ ^ 2 / c₁ < Real.sqrt (n : ℝ) :=
        Real.lt_sqrt_of_sq_lt hgt_c1
      have hdiv_le : c₂ ^ 2 / (n : ℝ) ≤ c₁ * (1 / Real.sqrt (n : ℝ)) := by
        have h1 : c₂ ^ 2 < Real.sqrt (n : ℝ) * c₁ := (div_lt_iff₀ hc₁).mp hsqrt_c1
        rw [mul_one_div, div_le_div_iff₀ hn_pos hsqrtn_pos]
        have h2 := mul_le_mul_of_nonneg_right h1.le hsqrtn_pos.le
        have h3 : (Real.sqrt (n : ℝ) * c₁) * Real.sqrt (n : ℝ) = c₁ * (n : ℝ) := by
          calc
            (Real.sqrt (n : ℝ) * c₁) * Real.sqrt (n : ℝ) =
                c₁ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
            _ = c₁ * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
        rwa [h3] at h2
      exact le_trans hsq_le hdiv_le
    refine ⟨?_, ?_, hgn_lt⟩
    · dsimp [h]
      have h1 := mul_le_mul_of_nonneg_left hg_low (by positivity : (0 : ℝ) ≤ Real.sqrt 2)
      linarith
    · dsimp [h]
      have h1 := mul_le_mul_of_nonneg_left hg_high (by positivity : (0 : ℝ) ≤ Real.sqrt 2)
      linarith [sq_nonneg (g n)]
  refine ⟨h, ?_, ?_⟩
  · refine ⟨Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩,
      M, hM_pos, (Real.sqrt 2 - 1) * c₁, hc1', Real.sqrt 2 * c₂, hc2',
      fun n hn ↦ ⟨(hh_bd n hn).1, (hh_bd n hn).2.1⟩⟩
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hinv_pos : 0 < 1 / Real.sqrt (n : ℝ) :=
      div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    exact ⟨lt_of_lt_of_le (mul_pos hc1' hinv_pos) (hh_bd n hn).1, hinv_pos⟩
  · filter_upwards [hf, hfg, Filter.eventually_ge_atTop M] with n _ hfg_n hnM
    have hgn_lt : g n < 1 / Real.sqrt 2 := (hh_bd n hnM).2.2
    have hsq_le : (1 / Real.sqrt 2 - g n) ^ 2 ≤ f n ^ 2 :=
      pow_le_pow_left₀ (by linarith) hfg_n 2
    have hsq_eq : (1 / Real.sqrt 2 - g n) ^ 2 = 1 / 2 - h n := by
      dsimp [h]
      have h2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hmul2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        field_simp
        exact (Real.sq_sqrt (by positivity)).symm
      calc
        (1 / Real.sqrt 2 - g n) ^ 2 =
            (1 / Real.sqrt 2) ^ 2 - 2 * (1 / Real.sqrt 2) * g n + g n ^ 2 := by ring
        _ = 1 / 2 - (Real.sqrt 2 * g n - g n ^ 2) := by rw [h2, hmul2]; ring
    rwa [hsq_eq] at hsq_le

/-- `Asymptotics.IsTheta` form of quadratic error transfer: if $f(n) > 0$ and
$f(n) \ge \frac{1}{\sqrt{2}} - g(n)$ eventually with $g(n) > 0$ eventually and
$g = \Theta(n^{-1/2})$ along `Filter.atTop`, then there exists an eventually positive sequence
$h = \Theta(n^{-1/2})$ such that $f(n)^2 \ge \frac{1}{2} - h(n)$ eventually. -/
theorem exists_isTheta_sq_ge_half_sub {f : ℕ → ℝ}
    (hf : ∀ᶠ n in Filter.atTop, 0 < f n) {g : ℕ → ℝ}
    (hg_pos : ∀ᶠ n in Filter.atTop, 0 < g n)
    (hg : g =Θ[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)))
    (hfg : ∀ᶠ n in Filter.atTop, 1 / Real.sqrt 2 - g n ≤ f n) :
    ∃ h : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop, 0 < h n) ∧
        (h =Θ[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ))) ∧
        ∀ᶠ n in Filter.atTop, 1 / 2 - h n ≤ f n ^ 2 := by
  have hg_order : IsSameOrder g (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
    refine (isSameOrder_iff_isTheta_of_eventually_pos ?_).mpr hg
    filter_upwards [hg_pos, Filter.eventually_ge_atTop 1] with n hgn hn1
    exact ⟨hgn, div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))⟩
  obtain ⟨h, hh_order, hh_ev⟩ := exists_isSameOrder_sq_ge_half_sub hf hg_order hfg
  exact ⟨h, hh_order.1.mono fun _ hp ↦ hp.1, hh_order.isTheta, hh_ev⟩

/-- The explicit combined error function
$f(n) = \frac{13\sqrt{2}\,n - \sqrt{2}}{8n(n + 2)} + \sqrt{\frac{8}{n(2n + 3)}} +
\sqrt{\frac{3n^2 + 2n + 1}{n^2(n + 2)}}$ bounding $\frac{1}{\sqrt{2}} - \sqrt{p^*}$ from above. -/
@[nolint defsWithUnderscore]
noncomputable def knnSqrtProbError (n : ℕ) : ℝ :=
  (13 * Real.sqrt 2 * (n : ℝ) - Real.sqrt 2) / (8 * (n : ℝ) * ((n : ℝ) + 2)) +
    Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) +
    Real.sqrt ((3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2)))

/-- Definitional expansion of `knnSqrtProbError`. -/
theorem knnSqrtProbError_def (n : ℕ) :
    knnSqrtProbError n =
      (13 * Real.sqrt 2 * (n : ℝ) - Real.sqrt 2) / (8 * (n : ℝ) * ((n : ℝ) + 2)) +
        Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) +
        Real.sqrt ((3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) := by
  rfl

@[simp, grind =]
theorem knnSqrtProbError_apply (n : ℕ) :
    knnSqrtProbError n =
      (13 * Real.sqrt 2 * (n : ℝ) - Real.sqrt 2) / (8 * (n : ℝ) * ((n : ℝ) + 2)) +
        Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) +
        Real.sqrt ((3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) := by
  rfl

/-- As $n \to \infty$, $\frac{\mathrm{knnSqrtProbError}(n)}{1 / \sqrt{n}} \to \sqrt{3}$. -/
theorem tendsto_knnSqrtProbError_div_inv_sqrt :
    Filter.Tendsto
      (fun n : ℕ ↦ knnSqrtProbError n / (1 / Real.sqrt (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt 3)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ))⁻¹)) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hinv
    rwa [Function.comp_def, Real.sqrt_zero] at h
  have hterm1 :
      Filter.Tendsto
        (fun n : ℕ ↦
          (13 * Real.sqrt 2 - Real.sqrt 2 * ((n : ℝ))⁻¹) * Real.sqrt (((n : ℝ))⁻¹) /
            (8 * (1 + 2 * ((n : ℝ))⁻¹)))
        Filter.atTop (nhds 0) := by
    have h :
        Filter.Tendsto
          (fun n : ℕ ↦
            (13 * Real.sqrt 2 - Real.sqrt 2 * ((n : ℝ))⁻¹) * Real.sqrt (((n : ℝ))⁻¹) /
              (8 * (1 + 2 * ((n : ℝ))⁻¹)))
          Filter.atTop
          (nhds ((13 * Real.sqrt 2 - Real.sqrt 2 * (0 : ℝ)) * 0 / (8 * (1 + 2 * 0)))) :=
      Filter.Tendsto.div
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).mul hu)
        (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)))
        (by norm_num)
    have h0 : (13 * Real.sqrt 2 - Real.sqrt 2 * (0 : ℝ)) * 0 / (8 * (1 + 2 * 0)) = 0 := by ring
    rwa [h0] at h
  have hterm2 :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (8 * ((n : ℝ))⁻¹ / (2 + 3 * ((n : ℝ))⁻¹)))
        Filter.atTop (nhds 0) := by
    have hinner :
        Filter.Tendsto
          (fun n : ℕ ↦ 8 * ((n : ℝ))⁻¹ / (2 + 3 * ((n : ℝ))⁻¹))
          Filter.atTop (nhds (8 * (0 : ℝ) / (2 + 3 * 0))) :=
      Filter.Tendsto.div (tendsto_const_nhds.mul hinv)
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)) (by norm_num)
    have h0 : 8 * (0 : ℝ) / (2 + 3 * 0) = 0 := by ring
    rw [h0] at hinner
    have h := (Real.continuous_sqrt.tendsto 0).comp hinner
    rwa [Function.comp_def, Real.sqrt_zero] at h
  have hterm3 :
      Filter.Tendsto
        (fun n : ℕ ↦
          Real.sqrt ((3 + 2 * ((n : ℝ))⁻¹ + (((n : ℝ))⁻¹) ^ 2) / (1 + 2 * ((n : ℝ))⁻¹)))
        Filter.atTop (nhds (Real.sqrt 3)) := by
    have hinner :
        Filter.Tendsto
          (fun n : ℕ ↦ (3 + 2 * ((n : ℝ))⁻¹ + (((n : ℝ))⁻¹) ^ 2) / (1 + 2 * ((n : ℝ))⁻¹))
          Filter.atTop (nhds ((3 + 2 * (0 : ℝ) + (0 : ℝ) ^ 2) / (1 + 2 * 0))) :=
      Filter.Tendsto.div
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add (hinv.pow 2))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)) (by norm_num)
    have h3 : (3 + 2 * (0 : ℝ) + (0 : ℝ) ^ 2) / (1 + 2 * 0) = 3 := by ring
    rw [h3] at hinner
    exact (Real.continuous_sqrt.tendsto 3).comp hinner
  have hsum := (hterm1.add hterm2).add hterm3
  have hval : 0 + 0 + Real.sqrt 3 = Real.sqrt 3 := by ring
  rw [hval] at hsum
  refine hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hns : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
  have hn2 : (n : ℝ) + 2 ≠ 0 := by linarith
  have hn23 : 2 * (n : ℝ) + 3 ≠ 0 := by linarith
  dsimp only [Function.comp_def]
  rw [knnSqrtProbError_def, one_div, div_inv_eq_mul, add_mul, add_mul]
  congr 1
  · congr 1
    · rw [Real.sqrt_inv]
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    · rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
  · rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp

/-- The error function `knnSqrtProbError` has asymptotic order $\Theta(n^{-1/2})$ in the sense
of `IsSameOrder`. -/
theorem isSameOrder_knnSqrtProbError :
    IsSameOrder knnSqrtProbError (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  refine isSameOrder_of_tendsto_div ?_ (by positivity) tendsto_knnSqrtProbError_div_inv_sqrt
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨?_, div_pos one_pos (Real.sqrt_pos.mpr hn_pos)⟩
  rw [knnSqrtProbError_def]
  have h1 : 0 < (13 * Real.sqrt 2 * (n : ℝ) - Real.sqrt 2) / (8 * (n : ℝ) * ((n : ℝ) + 2)) := by
    have hnum : 0 < 13 * Real.sqrt 2 * (n : ℝ) - Real.sqrt 2 := by
      have hs2 : 0 < Real.sqrt 2 := by positivity
      nlinarith
    exact div_pos hnum (by positivity)
  have h2 : 0 ≤ Real.sqrt (8 / ((n : ℝ) * (2 * (n : ℝ) + 3))) := Real.sqrt_nonneg _
  have h3 :
      0 ≤ Real.sqrt ((3 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / ((n : ℝ) ^ 2 * ((n : ℝ) + 2))) :=
    Real.sqrt_nonneg _
  linarith

/-- The error function `knnSqrtProbError` satisfies `knnSqrtProbError =Θ[Filter.atTop]
(fun n ↦ 1 / √n)` in Mathlib's `Asymptotics.IsTheta` sense. -/
theorem isTheta_knnSqrtProbError :
    knnSqrtProbError =Θ[Filter.atTop] (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) :=
  isSameOrder_knnSqrtProbError.isTheta

end Papers.arxiv_2604_19134
