module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Abstract Finite Drift and Limiting Displacement Map

This file formalizes the abstract non-autonomous finite-drift mechanism under summable cubic
transition defects, the resulting Lyapunov stability without local attractiveness, and the cubic
asymptotic expansion of the limiting displacement map.

## Main declarations

- `Papers.arxiv_2604_09872.nonautOrbit`: non-autonomous orbit `s_{k+1} = G_k(s_k)` with
  `nonautOrbit_def`, `nonautOrbit_zero`, `nonautOrbit_succ`, `nonautOrbit_zero_init`, and
  `nonautOrbit_add`.
- `Papers.arxiv_2604_09872.IsLyapunovStable` and `Papers.arxiv_2604_09872.IsLocallyAttractive`:
  local Lyapunov stability and local attractiveness of the fixed point `0`.
- `Papers.arxiv_2604_09872.nonneg_of_defect` and `Papers.arxiv_2604_09872.map_zero_of_defect`:
  automatic nonnegativity `a_k ≥ 0` and fixed-point property `G_k(0) = 0` from the cubic defect
  estimate on `(-r, r)`.
- `Papers.arxiv_2604_09872.finite_drift`: finite total variation, uniform drift, annulus
  trapping, sign preservation, and convergence to a nonzero limit under summable cubic defects
  (proved on the open domain `|s| < r` matching `(-r, r)`, deriving `a_k ≥ 0` and `G_k(0) = 0`
  directly from the defect bound).
- `Papers.arxiv_2604_09872.abstract_lyapunov_stable_not_attractive`: Lyapunov stability without
  local attractiveness for systems with summable cubic transition defects.
- `Papers.arxiv_2604_09872.limitingDisplacement`: limiting displacement map
  `ℒ(s) = lim_{k → ∞} s_k`, with `limitingDisplacement_def`, `limitingDisplacement_zero`,
  `tendsto_nonautOrbit_limitingDisplacement`, `tail_limitingDisplacement_bound`,
  `finite_composition_cubic_expansion`, and `abstract_limitingDisplacement_cubic`.

## Source correspondence

Formalizes the abstract finite-drift dynamics in
`cubic_Dynamics_v3.tex` (`arXiv:2604.09872v2`):
- `\label{thm:finite-drift}` (`finite_drift`)
- `\label{cor:stable-not-attractive}` (`abstract_lyapunov_stable_not_attractive`)
- `\label{eq:limiting-map}` (`limitingDisplacement`)
- `\label{cor:limiting-map-cubic}` (`finite_composition_cubic_expansion`,
  `abstract_limitingDisplacement_cubic`)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09872

open Filter

/-- Non-autonomous orbit `s_{k+1} = G k (s_k)` starting from `s₀`. -/
def nonautOrbit (G : ℕ → ℝ → ℝ) (s₀ : ℝ) : ℕ → ℝ :=
  Nat.rec s₀ (fun k x ↦ G k x)

lemma nonautOrbit_def (G : ℕ → ℝ → ℝ) (s₀ : ℝ) :
    nonautOrbit G s₀ = Nat.rec s₀ (fun k x ↦ G k x) := rfl

@[simp]
lemma nonautOrbit_zero (G : ℕ → ℝ → ℝ) (s₀ : ℝ) :
    nonautOrbit G s₀ 0 = s₀ := rfl

@[simp]
lemma nonautOrbit_succ (G : ℕ → ℝ → ℝ) (s₀ : ℝ) (k : ℕ) :
    nonautOrbit G s₀ (k + 1) = G k (nonautOrbit G s₀ k) := rfl

@[simp]
lemma nonautOrbit_zero_init {G : ℕ → ℝ → ℝ} (hG0 : ∀ k, G k 0 = 0) (k : ℕ) :
    nonautOrbit G 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nonautOrbit_succ, ih, hG0]

/-- Tail shift identity for non-autonomous orbits. -/
lemma nonautOrbit_add (G : ℕ → ℝ → ℝ) (s₀ : ℝ) (N k : ℕ) :
    nonautOrbit G s₀ (N + k) =
      nonautOrbit (fun j ↦ G (N + j)) (nonautOrbit G s₀ N) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, nonautOrbit_succ, nonautOrbit_succ, ih]

/-- Local Lyapunov stability of the fixed state `0` for the non-autonomous iteration
`s_{k+1} = G k (s_k)`. -/
def IsLyapunovStable (G : ℕ → ℝ → ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ s₀, |s₀| < δ → ∀ k, |nonautOrbit G s₀ k| < η

lemma isLyapunovStable_iff (G : ℕ → ℝ → ℝ) :
    IsLyapunovStable G ↔
      ∀ η > 0, ∃ δ > 0, ∀ s₀, |s₀| < δ → ∀ k, |nonautOrbit G s₀ k| < η := Iff.rfl

/-- Local attractiveness of the fixed state `0` for the non-autonomous iteration
`s_{k+1} = G k (s_k)`. -/
def IsLocallyAttractive (G : ℕ → ℝ → ℝ) : Prop :=
  ∃ δ > 0, ∀ s₀, |s₀| < δ → Filter.Tendsto (nonautOrbit G s₀) Filter.atTop (nhds 0)

lemma isLocallyAttractive_iff (G : ℕ → ℝ → ℝ) :
    IsLocallyAttractive G ↔
      ∃ δ > 0, ∀ s₀, |s₀| < δ → Filter.Tendsto (nonautOrbit G s₀) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- A cubic transition defect bound on `(-r, r)` with `0 < r` forces every coefficient `a k` to
be nonnegative. -/
theorem nonneg_of_defect {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hdefect : ∀ k s, |s| < r → |G k s - s| ≤ a k * |s| ^ 3) (k : ℕ) :
    0 ≤ a k := by
  have hr2 : |r / 2| < r := by
    rw [abs_of_pos (half_pos hr)]
    linarith
  have h := hdefect k (r / 2) hr2
  have hpos : 0 < |r / 2| ^ 3 := by positivity
  exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h) hpos

/-- A cubic transition defect bound on `(-r, r)` with `0 < r` forces `0` to be a common fixed
point `G k 0 = 0`. -/
theorem map_zero_of_defect {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r) (hdefect : ∀ k s, |s| < r → |G k s - s| ≤ a k * |s| ^ 3) (k : ℕ) :
    G k 0 = 0 := by
  have h := hdefect k 0 (by simpa using hr)
  simp only [sub_zero, abs_zero, zero_pow (by norm_num : 3 ≠ 0), mul_zero] at h
  exact abs_nonpos_iff.mp h

private lemma mul_pos_of_abs_sub_le_half {x y : ℝ}
    (hy : 0 < |y|) (h : |x - y| ≤ (1 / 2) * |y|) : 0 < x * y := by
  have h1 : |(x - y) * y| ≤ (1 / 2) * (y * y) := by
    rw [abs_mul, ← abs_mul_abs_self y]
    nlinarith [abs_nonneg y]
  have h2 : -|(x - y) * y| ≤ (x - y) * y := neg_abs_le _
  have h3 : 0 < y * y := by
    rw [← abs_mul_abs_self]
    positivity
  nlinarith

private lemma cube_le_eight_of_le_three_halves {x y : ℝ}
    (hx : |x| ≤ (3 / 2) * |y|) : |x| ^ 3 ≤ 8 * |y| ^ 3 := by
  have h2 : |x| ≤ 2 * |y| := by linarith [abs_nonneg y]
  have hpow : |x| ^ 3 ≤ (2 * |y|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
  linarith [show (2 * |y|) ^ 3 = 8 * |y| ^ 3 by ring]

/-- Finite drift under summable cubic transition defects: for any nonzero initial condition
`0 < |s₀| ≤ ρ` with `2 * ρ ≤ r` and `16 * (∑' k, a k) * ρ ^ 2 ≤ 1`, the non-autonomous orbit
remains in `(-r, r)` within the annulus `[(1 / 2) * |s₀|, (3 / 2) * |s₀|]`, has finite total
variation bounded by `8 * (∑' k, a k) * |s₀| ^ 3`, preserves the sign of `s₀`, and converges to
a nonzero limit `s_inf` with the same drift, lower bound, and sign. -/
theorem finite_drift {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r ρ s₀ : ℝ}
    (hr : 0 < r)
    (hdefect : ∀ k s, |s| < r → |G k s - s| ≤ a k * |s| ^ 3)
    (hsum : Summable a)
    (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ ≤ r) (hAρ : 16 * (∑' k, a k) * ρ ^ 2 ≤ 1)
    (hs₀_pos : 0 < |s₀|) (hs₀_le : |s₀| ≤ ρ) :
    (∀ k, |nonautOrbit G s₀ k| < r) ∧
    Summable (fun k ↦ |nonautOrbit G s₀ (k + 1) - nonautOrbit G s₀ k|) ∧
    (∑' k, |nonautOrbit G s₀ (k + 1) - nonautOrbit G s₀ k|) ≤ 8 * (∑' k, a k) * |s₀| ^ 3 ∧
    (∀ k, |nonautOrbit G s₀ k - s₀| ≤ 8 * (∑' k, a k) * |s₀| ^ 3) ∧
    8 * (∑' k, a k) * |s₀| ^ 3 ≤ (1 / 2) * |s₀| ∧
    (∀ k, (1 / 2) * |s₀| ≤ |nonautOrbit G s₀ k| ∧ |nonautOrbit G s₀ k| ≤ (3 / 2) * |s₀|) ∧
    (∀ k, 0 < nonautOrbit G s₀ k * s₀) ∧
    ∃ s_inf : ℝ,
      s_inf ≠ 0 ∧
      Filter.Tendsto (nonautOrbit G s₀) Filter.atTop (nhds s_inf) ∧
      |s_inf - s₀| ≤ 8 * (∑' k, a k) * |s₀| ^ 3 ∧
      (1 / 2) * |s₀| ≤ |s_inf| ∧
      0 < s_inf * s₀ := by
  set s := nonautOrbit G s₀
  set A := ∑' k, a k
  have ha : ∀ k, 0 ≤ a k := nonneg_of_defect hr hdefect
  have hA_nonneg : 0 ≤ A := tsum_nonneg ha
  have h8A : 8 * A * |s₀| ^ 3 ≤ (1 / 2) * |s₀| := by
    have hsq : |s₀| ^ 2 ≤ ρ ^ 2 := by nlinarith [abs_nonneg s₀]
    have h16 : 16 * A * |s₀| ^ 2 ≤ 1 := by nlinarith
    nlinarith [abs_nonneg s₀]
  have h32_lt_r : (3 / 2) * |s₀| < r := by linarith only [hs₀_le, hρ_pos, h2ρ]
  have htel : ∀ n, s n - s₀ = ∑ j ∈ Finset.range n, (s (j + 1) - s j) := fun n ↦ by
    simpa [s] using (Finset.sum_range_sub s n).symm
  have hbound : ∀ n, |s n| ≤ (3 / 2) * |s₀| := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hstep_sum :
          ∑ j ∈ Finset.range n, |s (j + 1) - s j| ≤
            ∑ j ∈ Finset.range n, (8 * |s₀| ^ 3 * a j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_bound : |s j| ≤ (3 / 2) * |s₀| := ih j (Finset.mem_range.mp hj)
        have hdef : |s (j + 1) - s j| ≤ a j * |s j| ^ 3 := by
          simpa [s] using hdefect j (s j) (lt_of_le_of_lt hj_bound h32_lt_r)
        calc
          |s (j + 1) - s j| ≤ a j * |s j| ^ 3 := hdef
          _ ≤ a j * (8 * |s₀| ^ 3) :=
            mul_le_mul_of_nonneg_left (cube_le_eight_of_le_three_halves hj_bound) (ha j)
          _ = 8 * |s₀| ^ 3 * a j := by ring
      have hdiff_le : |s n - s₀| ≤ 8 * A * |s₀| ^ 3 := by
        calc
          |s n - s₀| = |∑ j ∈ Finset.range n, (s (j + 1) - s j)| := by rw [htel n]
          _ ≤ ∑ j ∈ Finset.range n, |s (j + 1) - s j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, (8 * |s₀| ^ 3 * a j) := hstep_sum
          _ = 8 * |s₀| ^ 3 * ∑ j ∈ Finset.range n, a j := by rw [← Finset.mul_sum]
          _ ≤ 8 * |s₀| ^ 3 * A := mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum (Finset.range n) (fun k _ ↦ ha k)) (by positivity)
          _ = 8 * A * |s₀| ^ 3 := by ring
      have htri : |s n| ≤ |s n - s₀| + |s₀| := by
        simpa [sub_add_cancel] using abs_add_le (s n - s₀) s₀
      linarith
  have h_in_r : ∀ k, |s k| < r := fun k ↦ lt_of_le_of_lt (hbound k) h32_lt_r
  have hstep : ∀ k, |s (k + 1) - s k| ≤ 8 * |s₀| ^ 3 * a k := fun k ↦ by
    have hdef : |s (k + 1) - s k| ≤ a k * |s k| ^ 3 := by
      simpa [s] using hdefect k (s k) (h_in_r k)
    calc
      |s (k + 1) - s k| ≤ a k * |s k| ^ 3 := hdef
      _ ≤ a k * (8 * |s₀| ^ 3) :=
        mul_le_mul_of_nonneg_left (cube_le_eight_of_le_three_halves (hbound k)) (ha k)
      _ = 8 * |s₀| ^ 3 * a k := by ring
  have hsum_dom : Summable (fun k ↦ 8 * |s₀| ^ 3 * a k) := hsum.mul_left (8 * |s₀| ^ 3)
  have hsum_diff : Summable (fun k ↦ |s (k + 1) - s k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hstep hsum_dom
  have htv : ∑' k, |s (k + 1) - s k| ≤ 8 * A * |s₀| ^ 3 := by
    calc
      ∑' k, |s (k + 1) - s k| ≤ ∑' k, (8 * |s₀| ^ 3 * a k) :=
        hsum_diff.tsum_le_tsum hstep hsum_dom
      _ = 8 * |s₀| ^ 3 * A := tsum_mul_left
      _ = 8 * A * |s₀| ^ 3 := by ring
  have hdrift : ∀ k, |s k - s₀| ≤ 8 * A * |s₀| ^ 3 := fun k ↦ by
    calc
      |s k - s₀| = |∑ j ∈ Finset.range k, (s (j + 1) - s j)| := by rw [htel k]
      _ ≤ ∑ j ∈ Finset.range k, |s (j + 1) - s j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑' j, |s (j + 1) - s j| :=
        hsum_diff.sum_le_tsum (Finset.range k) (fun _ _ ↦ abs_nonneg _)
      _ ≤ 8 * A * |s₀| ^ 3 := htv
  have hannulus : ∀ k, (1 / 2) * |s₀| ≤ |s k| ∧ |s k| ≤ (3 / 2) * |s₀| := fun k ↦ by
    refine ⟨?_, hbound k⟩
    have hrev : |s₀| - |s k| ≤ |s k - s₀| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub s₀ (s k)
    linarith [hdrift k]
  have hsign : ∀ k, 0 < s k * s₀ := fun k ↦
    mul_pos_of_abs_sub_le_half hs₀_pos (le_trans (hdrift k) h8A)
  have hsum_tel : Summable (fun k ↦ s (k + 1) - s k) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hsum_diff)
  let s_inf : ℝ := s₀ + ∑' j, (s (j + 1) - s j)
  have htend : Filter.Tendsto s Filter.atTop (nhds s_inf) := by
    have h2 : Filter.Tendsto (fun n ↦ s₀ + ∑ j ∈ Finset.range n, (s (j + 1) - s j))
        Filter.atTop (nhds s_inf) := tendsto_const_nhds.add hsum_tel.hasSum.tendsto_sum_nat
    exact h2.congr fun n ↦ by rw [Finset.sum_range_sub s n]; simp [s]
  have hs_inf_drift : |s_inf - s₀| ≤ 8 * A * |s₀| ^ 3 :=
    le_of_tendsto (htend.sub_const s₀).abs (Eventually.of_forall hdrift)
  have hs_inf_lower : (1 / 2) * |s₀| ≤ |s_inf| :=
    ge_of_tendsto htend.abs (Eventually.of_forall fun k ↦ (hannulus k).1)
  have hs_inf_ne : s_inf ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs_inf_lower; linarith
  have hs_inf_sign : 0 < s_inf * s₀ :=
    mul_pos_of_abs_sub_le_half hs₀_pos (le_trans hs_inf_drift h8A)
  exact ⟨h_in_r, hsum_diff, htv, hdrift, h8A, hannulus, hsign,
    s_inf, hs_inf_ne, htend, hs_inf_drift, hs_inf_lower, hs_inf_sign⟩

private lemma abs_nonautOrbit_le_three_halves {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r ρ s : ℝ}
    (hr : 0 < r)
    (hdefect : ∀ k x, |x| < r → |G k x - x| ≤ a k * |x| ^ 3)
    (hsum : Summable a)
    (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ ≤ r) (hAρ : 16 * (∑' k, a k) * ρ ^ 2 ≤ 1)
    (hs_le : |s| ≤ ρ) (k : ℕ) :
    |nonautOrbit G s k| ≤ (3 / 2) * |s| := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [nonautOrbit_zero_init (map_zero_of_defect hr hdefect) k, abs_zero]
    norm_num
  · exact ((finite_drift hr hdefect hsum hρ_pos h2ρ hAρ (abs_pos.mpr hs) hs_le).2.2.2.2.2.1 k).2

/-- Under summable cubic transition defects on `(-r, r)`, the fixed point `0` is Lyapunov stable
but not locally attractive. -/
theorem abstract_lyapunov_stable_not_attractive {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r ρ : ℝ}
    (hr : 0 < r)
    (hdefect : ∀ k s, |s| < r → |G k s - s| ≤ a k * |s| ^ 3)
    (hsum : Summable a)
    (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ ≤ r) (hAρ : 16 * (∑' k, a k) * ρ ^ 2 ≤ 1) :
    IsLyapunovStable G ∧ ¬ IsLocallyAttractive G := by
  refine ⟨?_, ?_⟩
  · intro η hη
    refine ⟨min ρ ((2 / 3) * η), lt_min hρ_pos (by positivity), fun s₀ hs₀ k ↦ ?_⟩
    have hs₀_le : |s₀| ≤ ρ := le_of_lt (lt_of_lt_of_le hs₀ (min_le_left _ _))
    have hs₀_lt_η : |s₀| < (2 / 3) * η := lt_of_lt_of_le hs₀ (min_le_right _ _)
    have hup := abs_nonautOrbit_le_three_halves hr hdefect hsum hρ_pos h2ρ hAρ hs₀_le k
    linarith
  · rintro ⟨δ, hδ_pos, hδ⟩
    let s₀ : ℝ := min (δ / 2) ρ
    have hs₀_pos' : 0 < s₀ := lt_min (half_pos hδ_pos) hρ_pos
    have hs₀_abs : |s₀| = s₀ := abs_of_pos hs₀_pos'
    have hs₀_pos : 0 < |s₀| := by rw [hs₀_abs]; exact hs₀_pos'
    have hs₀_le : |s₀| ≤ ρ := by rw [hs₀_abs]; exact min_le_right _ _
    have hs₀_lt_δ : |s₀| < δ := by
      rw [hs₀_abs]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have htend0 : Filter.Tendsto (nonautOrbit G s₀) Filter.atTop (nhds 0) := hδ s₀ hs₀_lt_δ
    have hfd := finite_drift hr hdefect hsum hρ_pos h2ρ hAρ hs₀_pos hs₀_le
    rcases hfd.2.2.2.2.2.2.2 with ⟨s_inf, hs_inf_ne, htend_inf, -, -, -⟩
    exact hs_inf_ne (tendsto_nhds_unique htend_inf htend0)

/-- Limiting displacement map `ℒ(s) = lim_{k → ∞} G_{k-1} ∘ ⋯ ∘ G_0(s)` associated with the
non-autonomous iteration `G`. -/
noncomputable def limitingDisplacement (G : ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  limUnder Filter.atTop (nonautOrbit G s)

lemma limitingDisplacement_def (G : ℕ → ℝ → ℝ) (s : ℝ) :
    limitingDisplacement G s = limUnder Filter.atTop (nonautOrbit G s) := rfl

@[simp]
lemma limitingDisplacement_zero {G : ℕ → ℝ → ℝ} (hG0 : ∀ k, G k 0 = 0) :
    limitingDisplacement G 0 = 0 := by
  rw [limitingDisplacement_def]
  have h : nonautOrbit G 0 = fun _ ↦ (0 : ℝ) := funext (nonautOrbit_zero_init hG0)
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

/-- Under the finite-drift hypotheses, every orbit starting at `|s| ≤ ρ` converges to
`limitingDisplacement G s` with cubic drift bound `|ℒ(s) - s| ≤ 8 * (∑' k, a k) * |s| ^ 3`. -/
theorem tendsto_nonautOrbit_limitingDisplacement {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r ρ s : ℝ}
    (hr : 0 < r)
    (hdefect : ∀ k x, |x| < r → |G k x - x| ≤ a k * |x| ^ 3)
    (hsum : Summable a)
    (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ ≤ r) (hAρ : 16 * (∑' k, a k) * ρ ^ 2 ≤ 1)
    (hs_le : |s| ≤ ρ) :
    Filter.Tendsto (nonautOrbit G s) Filter.atTop (nhds (limitingDisplacement G s)) ∧
    |limitingDisplacement G s - s| ≤ 8 * (∑' k, a k) * |s| ^ 3 := by
  rcases eq_or_ne s 0 with rfl | hs
  · have hG0 : ∀ k, G k 0 = 0 := map_zero_of_defect hr hdefect
    rw [limitingDisplacement_zero hG0,
      show nonautOrbit G 0 = fun _ ↦ (0 : ℝ) from funext (nonautOrbit_zero_init hG0)]
    exact ⟨tendsto_const_nhds, by simp⟩
  · have hfd := finite_drift hr hdefect hsum hρ_pos h2ρ hAρ (abs_pos.mpr hs) hs_le
    rcases hfd.2.2.2.2.2.2.2 with ⟨s_inf, -, htend, hdrift, -, -⟩
    have hlim : limitingDisplacement G s = s_inf := by
      rw [limitingDisplacement_def]
      exact htend.limUnder_eq
    rw [hlim]
    exact ⟨htend, hdrift⟩

private lemma tsum_nat_add_left_eq {a : ℕ → ℝ} (hsum : Summable a) (N : ℕ) :
    ∑' j, a (N + j) = (∑' k, a k) - ∑ k ∈ Finset.range N, a k := by
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hcomm : (∑' j, a (N + j)) = ∑' j, a (j + N) := by
    congr 1; ext j; rw [Nat.add_comm]
  linarith

/-- Tail drift bound for the limiting displacement map: for `|s| ≤ (2 / 3) * ρ` and every `N : ℕ`,
`|ℒ(s) - s_N| ≤ 8 * (∑' j, a (N + j)) * |s_N| ^ 3`. -/
theorem tail_limitingDisplacement_bound {G : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {r ρ s : ℝ}
    (hr : 0 < r)
    (hdefect : ∀ k x, |x| < r → |G k x - x| ≤ a k * |x| ^ 3)
    (hsum : Summable a)
    (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ ≤ r) (hAρ : 16 * (∑' k, a k) * ρ ^ 2 ≤ 1)
    (hs_le : |s| ≤ (2 / 3) * ρ) (N : ℕ) :
    |limitingDisplacement G s - nonautOrbit G s N| ≤
      8 * (∑' j, a (N + j)) * |nonautOrbit G s N| ^ 3 := by
  have ha : ∀ k, 0 ≤ a k := nonneg_of_defect hr hdefect
  have hs_le_ρ : |s| ≤ ρ := by linarith only [hs_le, hρ_pos]
  have hmain := tendsto_nonautOrbit_limitingDisplacement hr hdefect hsum hρ_pos h2ρ hAρ hs_le_ρ
  have hsN_le_ρ : |nonautOrbit G s N| ≤ ρ := by
    have hup := abs_nonautOrbit_le_three_halves hr hdefect hsum hρ_pos h2ρ hAρ hs_le_ρ N
    linarith only [hup, hs_le]
  have hsum_tail : Summable (fun j ↦ a (N + j)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff N).mpr hsum
  have hA_tail_le : ∑' j, a (N + j) ≤ ∑' k, a k := by
    rw [tsum_nat_add_left_eq hsum N]
    have hpref : 0 ≤ ∑ k ∈ Finset.range N, a k := Finset.sum_nonneg fun k _ ↦ ha k
    linarith
  have hA_tail_ρ : 16 * (∑' j, a (N + j)) * ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have htail := tendsto_nonautOrbit_limitingDisplacement
    (G := fun j ↦ G (N + j)) (a := fun j ↦ a (N + j))
    hr (fun j x hx ↦ hdefect (N + j) x hx) hsum_tail hρ_pos h2ρ hA_tail_ρ hsN_le_ρ
  have hshift_tend :
      Filter.Tendsto (nonautOrbit (fun j ↦ G (N + j)) (nonautOrbit G s N)) Filter.atTop
        (nhds (limitingDisplacement G s)) := by
    have hcomp := hmain.1.comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k N) tendsto_id)
    exact hcomp.congr fun k ↦ nonautOrbit_add G s N k
  have hlim_eq :
      limitingDisplacement (fun j ↦ G (N + j)) (nonautOrbit G s N) = limitingDisplacement G s :=
    tendsto_nhds_unique htail.1 hshift_tend
  simpa [hlim_eq] using htail.2

private lemma isBigO_pow_le_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun s : ℝ ↦ s ^ n) =O[nhds 0] (fun s : ℝ ↦ s ^ m) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg s) (le_of_lt hs) hmn

private lemma isLittleO_pow_lt_of_lt {m n : ℕ} (hmn : m < n) :
    (fun s : ℝ ↦ s ^ n) =o[nhds 0] (fun s : ℝ ↦ s ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hs1 : |s| ≤ 1 := le_of_lt (lt_of_lt_of_le hs (min_le_left _ _))
  have hsc : |s| ≤ c := le_of_lt (lt_of_lt_of_le hs (min_le_right _ _))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  have hsplit : |s| ^ n = |s| ^ (n - m) * |s| ^ m := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hmn)]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (abs_nonneg s) m)
  have h1 : |s| ^ (n - m) ≤ |s| ^ 1 :=
    pow_le_pow_of_le_one (abs_nonneg s) hs1 (Nat.sub_pos_of_lt hmn)
  rw [pow_one] at h1
  exact le_trans h1 hsc

private lemma comp_cubic_expansion {f g : ℝ → ℝ} {b₁ b₂ : ℝ}
    (hf : (fun s ↦ f s - (s + b₁ * s ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4))
    (hg : (fun s ↦ g s - (s + b₂ * s ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4)) :
    (fun s ↦ g (f s) - (s + (b₁ + b₂) * s ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4) := by
  have hr1_tend : Filter.Tendsto (fun s ↦ f s - (s + b₁ * s ^ 3)) (nhds 0) (nhds 0) := by
    have h4 : (fun s : ℝ ↦ s ^ 4) =o[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa using isLittleO_pow_lt_of_lt (m := 0) (n := 4) (by norm_num)
    exact (Asymptotics.isLittleO_one_iff ℝ).mp (hf.trans_isLittleO h4)
  have hf_tend : Filter.Tendsto f (nhds 0) (nhds 0) := by
    have hpoly : Filter.Tendsto (fun s : ℝ ↦ s + b₁ * s ^ 3) (nhds 0) (nhds 0) := by
      have hcont : Continuous (fun s : ℝ ↦ s + b₁ * s ^ 3) := by fun_prop
      simpa using hcont.tendsto (0 : ℝ)
    simpa [sub_add_cancel] using hr1_tend.add hpoly
  have hf_sub_id : (fun s ↦ f s - s) =O[nhds 0] (fun s ↦ s ^ 3) := by
    have h1 := hf.trans (isBigO_pow_le_of_le (m := 3) (n := 4) (by norm_num))
    have h2 : (fun s : ℝ ↦ b₁ * s ^ 3) =O[nhds 0] (fun s ↦ s ^ 3) :=
      (Asymptotics.isBigO_refl _ _).const_mul_left b₁
    simpa [sub_add_eq_sub_sub, sub_add_cancel] using h1.add h2
  have hf_id : f =O[nhds 0] (fun s ↦ s) := by
    have h1 := hf_sub_id.trans (by simpa using isBigO_pow_le_of_le (m := 1) (n := 3) (by norm_num))
    simpa [sub_add_cancel] using h1.add (Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (nhds 0))
  have hg_comp : (fun s ↦ g (f s) - (f s + b₂ * (f s) ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4) :=
    (hg.comp_tendsto hf_tend).trans (hf_id.pow 4)
  have hquad : (fun s ↦ (f s) ^ 2 + f s * s + s ^ 2) =O[nhds 0] (fun s ↦ s ^ 2) := by
    have hmul : (fun s ↦ f s * s) =O[nhds 0] (fun s ↦ s ^ 2) := by
      simpa [sq] using hf_id.mul (Asymptotics.isBigO_refl (fun s : ℝ ↦ s) (nhds 0))
    exact ((hf_id.pow 2).add hmul).add (Asymptotics.isBigO_refl _ _)
  have hcube_diff : (fun s ↦ b₂ * ((f s) ^ 3 - s ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4) := by
    have h5 : (fun s : ℝ ↦ s ^ 3 * s ^ 2) =O[nhds 0] (fun s ↦ s ^ 4) := by
      simpa [show ∀ s : ℝ, s ^ 3 * s ^ 2 = s ^ 5 by intro s; ring] using
        isBigO_pow_le_of_le (m := 4) (n := 5) (by norm_num)
    have hfact : (fun s ↦ (f s) ^ 3 - s ^ 3) =O[nhds 0] (fun s ↦ s ^ 4) :=
      ((hf_sub_id.mul hquad).trans h5).congr'
        (Eventually.of_forall fun s ↦ by ring) EventuallyEq.rfl
    exact hfact.const_mul_left b₂
  exact ((hg_comp.add hf).add hcube_diff).congr'
    (Eventually.of_forall fun s ↦ by ring) EventuallyEq.rfl

/-- Additivity of cubic coefficients under finite non-autonomous composition: if each map `G k`
satisfies `G k s = s + β k * s ^ 3 + O(s ^ 4)` as `s → 0`, then the `N`-step composition
`s ↦ nonautOrbit G s N` satisfies `s + (∑ k ∈ Finset.range N, β k) * s ^ 3 + O(s ^ 4)`. -/
theorem finite_composition_cubic_expansion {G : ℕ → ℝ → ℝ} {β : ℕ → ℝ}
    (hG_exp : ∀ k, (fun s ↦ G k s - (s + β k * s ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4))
    (N : ℕ) :
    (fun s ↦ nonautOrbit G s N - (s + (∑ k ∈ Finset.range N, β k) * s ^ 3)) =O[nhds 0]
      (fun s ↦ s ^ 4) := by
  induction N with
  | zero =>
    simpa using (Asymptotics.isBigO_zero (fun s : ℝ ↦ s ^ 4) (nhds 0))
  | succ N ih =>
    simpa [nonautOrbit_succ, Finset.sum_range_succ] using comp_cubic_expansion ih (hG_exp N)

/-- Cubic asymptotics of the limiting displacement map: under summable cubic transition defects
and local `O(s ^ 4)` cubic expansions with summable cubic coefficients `β`, the limiting
displacement map satisfies `ℒ(0) = 0`, `ℒ'(0) = 1`, and
`ℒ(s) = s + (∑' k, β k) * s ^ 3 + o(s ^ 3)` as `s → 0`. -/
theorem abstract_limitingDisplacement_cubic {G : ℕ → ℝ → ℝ} {a β : ℕ → ℝ} {r : ℝ}
    (hr : 0 < r)
    (hdefect : ∀ k s, |s| < r → |G k s - s| ≤ a k * |s| ^ 3)
    (hsum : Summable a)
    (hβ_sum : Summable β)
    (hG_exp : ∀ k, (fun s ↦ G k s - (s + β k * s ^ 3)) =O[nhds 0] (fun s ↦ s ^ 4)) :
    limitingDisplacement G 0 = 0 ∧
    HasDerivAt (limitingDisplacement G) 1 0 ∧
    (fun s ↦ limitingDisplacement G s - (s + (∑' k, β k) * s ^ 3)) =o[nhds 0]
      (fun s ↦ s ^ 3) := by
  set A := ∑' k, a k
  set B := ∑' k, β k
  have ha : ∀ k, 0 ≤ a k := nonneg_of_defect hr hdefect
  have hA_nonneg : 0 ≤ A := tsum_nonneg ha
  let ρ : ℝ := min (r / 2) (1 / (16 * A + 1))
  have hρ_pos : 0 < ρ := lt_min (half_pos hr) (by positivity)
  have h2ρ : 2 * ρ ≤ r := by linarith [min_le_left (r / 2) (1 / (16 * A + 1))]
  have hAρ : 16 * A * ρ ^ 2 ≤ 1 := by
    have hle : ρ ≤ 1 / (16 * A + 1) := min_le_right _ _
    have hρ1 : ρ ≤ 1 := le_trans hle (div_le_one_of_le₀ (by linarith) (by positivity))
    have hsq : ρ ^ 2 ≤ ρ := by nlinarith
    have hmul : 16 * A * ρ ≤ 16 * A / (16 * A + 1) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hfrac : 16 * A / (16 * A + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith
  have hL0 : limitingDisplacement G 0 = 0 :=
    limitingDisplacement_zero (map_zero_of_defect hr hdefect)
  have hL_deriv : HasDerivAt (limitingDisplacement G) 1 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have hbig : (fun s ↦ limitingDisplacement G s - s) =O[nhds 0] (fun s ↦ s ^ 3) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨8 * A, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      exact (tendsto_nonautOrbit_limitingDisplacement hr hdefect hsum hρ_pos h2ρ hAρ
        (le_of_lt hs)).2
    have h31 : (fun s : ℝ ↦ s ^ 3) =o[nhds 0] (fun s ↦ s) := by
      simpa using isLittleO_pow_lt_of_lt (m := 1) (n := 3) (by norm_num)
    simpa [hL0] using hbig.trans_isLittleO h31
  have hL_cubic :
      (fun s ↦ limitingDisplacement G s - (s + B * s ^ 3)) =o[nhds 0] (fun s ↦ s ^ 3) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hB_ev : ∀ᶠ N in Filter.atTop, |∑ k ∈ Finset.range N, β k - B| < c / 3 := by
      have h := (Metric.tendsto_atTop.mp hβ_sum.hasSum.tendsto_sum_nat) (c / 3) (by positivity)
      rw [Filter.eventually_atTop]
      rcases h with ⟨N₁, hN₁⟩
      exact ⟨N₁, fun N hN ↦ by simpa [Real.dist_eq] using hN₁ N hN⟩
    have hAtail_tend : Filter.Tendsto (fun N ↦ ∑' j, a (N + j)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N ↦ A - ∑ k ∈ Finset.range N, a k) Filter.atTop (nhds 0) := by
        simpa [A, sub_self] using
          (tendsto_const_nhds (x := A)).sub hsum.hasSum.tendsto_sum_nat
      exact h1.congr fun N ↦ (tsum_nat_add_left_eq hsum N).symm
    have hAtail_ev : ∀ᶠ N in Filter.atTop, ∑' j, a (N + j) < c / 81 := by
      have h := (Metric.tendsto_atTop.mp hAtail_tend) (c / 81) (by positivity)
      rw [Filter.eventually_atTop]
      rcases h with ⟨N₂, hN₂⟩
      refine ⟨N₂, fun N hN ↦ ?_⟩
      have hnonneg : 0 ≤ ∑' j, a (N + j) := tsum_nonneg fun j ↦ ha (N + j)
      simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hN₂ N hN
    rcases (hB_ev.and hAtail_ev).exists with ⟨N, hBN, hAN⟩
    have hFN_lit :
        (fun s ↦ nonautOrbit G s N - (s + (∑ k ∈ Finset.range N, β k) * s ^ 3)) =o[nhds 0]
          (fun s ↦ s ^ 3) :=
      (finite_composition_cubic_expansion hG_exp N).trans_isLittleO
        (isLittleO_pow_lt_of_lt (m := 3) (n := 4) (by norm_num))
    have hFN_ev := Asymptotics.isLittleO_iff.mp hFN_lit (show (0 : ℝ) < c / 3 by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < (2 / 3) * ρ by positivity), hFN_ev]
      with s hs hFN_s
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hFN_s ⊢
    have htail_s := tail_limitingDisplacement_bound hr hdefect hsum hρ_pos h2ρ hAρ (le_of_lt hs) N
    have hsN_bound : |nonautOrbit G s N| ≤ (3 / 2) * |s| :=
      abs_nonautOrbit_le_three_halves hr hdefect hsum hρ_pos h2ρ hAρ (by linarith) N
    have hcube : |nonautOrbit G s N| ^ 3 ≤ (27 / 8) * |s| ^ 3 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hsN_bound 3
      linarith [show ((3 / 2) * |s|) ^ 3 = (27 / 8) * |s| ^ 3 by ring]
    have hAtail_nonneg : 0 ≤ ∑' j, a (N + j) := tsum_nonneg fun j ↦ ha (N + j)
    have htail_bound : |limitingDisplacement G s - nonautOrbit G s N| ≤ (c / 3) * |s| ^ 3 := by
      calc
        |limitingDisplacement G s - nonautOrbit G s N|
            ≤ 8 * (∑' j, a (N + j)) * |nonautOrbit G s N| ^ 3 := htail_s
        _ ≤ 8 * (∑' j, a (N + j)) * ((27 / 8) * |s| ^ 3) :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
        _ = 27 * (∑' j, a (N + j)) * |s| ^ 3 := by ring
        _ ≤ (c / 3) * |s| ^ 3 := mul_le_mul_of_nonneg_right
          (by linarith) (pow_nonneg (abs_nonneg s) 3)
    have hB_bound :
        |(s + (∑ k ∈ Finset.range N, β k) * s ^ 3) - (s + B * s ^ 3)| ≤ (c / 3) * |s| ^ 3 := by
      have heq :
          (s + (∑ k ∈ Finset.range N, β k) * s ^ 3) - (s + B * s ^ 3) =
            (∑ k ∈ Finset.range N, β k - B) * s ^ 3 := by ring
      rw [heq, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (le_of_lt hBN) (pow_nonneg (abs_nonneg s) 3)
    have h1 := abs_sub_le (limitingDisplacement G s) (nonautOrbit G s N) (s + B * s ^ 3)
    have h2 := abs_sub_le (nonautOrbit G s N) (s + (∑ k ∈ Finset.range N, β k) * s ^ 3)
      (s + B * s ^ 3)
    linarith
  exact ⟨hL0, hL_deriv, hL_cubic⟩

end Papers.arxiv_2604_09872

end
