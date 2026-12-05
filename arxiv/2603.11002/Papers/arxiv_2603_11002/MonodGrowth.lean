module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tahani Mtar, Radhouane Fekih-Salem, "Global
   dynamics and bifurcation analysis of a chemostat model with obligate mutualism and
   mortality", arXiv:2603.11002, https://arxiv.org/abs/2603.11002. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import Papers.arxiv_2603_11002.Isoclines

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Monod-Mutualism Growth Functions: Boundary Roots and Isocline Extrema

Verification of `\label{SpeciFunc}` and Appendix A (`\label{AppendixA}`) for
`monodMutualismGrowth m k l`: partial derivatives, `IsObligateMutualismGrowth`, boundary-profile
derivative and unconditional at-most-two boundary roots (Proposition 1), and explicit Monod
isoclines with unique interior maximizer on `[x₁, x₂]` (Proposition 2). Proved under standard
Lean axioms.

## Main declarations

- **Growth & partials** (`\label{SpeciFunc}`): `growthPartialS_monodMutualismGrowth`,
  `growthPartialPartner_monodMutualismGrowth`, `isObligateMutualismGrowth_monodMutualismGrowth`,
  `isObligateMutualismGrowth_paperGrowthOne`, `isObligateMutualismGrowth_paperGrowthTwo`.
- **Boundary profiles & roots** (Prop. 1): `boundaryGrowthProfile_monodMutualismGrowth_lt_max`,
  `hasDerivAt_boundaryGrowthProfile_monodMutualismGrowth`,
  `hasAtMostTwoBoundaryRoots_monodMutualismGrowth`,
  `hasStrictBoundaryGrowthThreshold_of_two_boundaryRoots_monodMutualismGrowth`,
  `exact_two_boundaryRoots_monodMutualismGrowth`,
  `hasAtMostTwoBoundaryRoots_paperGrowthOne`, `hasAtMostTwoBoundaryRoots_paperGrowthTwo`.
- **Isoclines & extrema** (Prop. 2, species 1 & 2):
  `remSelf_lt_monodMax_of_boundaryGrowthProfile_le`,
  `remSelf_lt_monodMax_of_hasStrictBoundaryGrowthThreshold`,
  `monodIsoclineDenom_neg_of_le_boundaryGrowthProfile`, `isoclineFnOne_monodMutualismGrowth_eq`,
  `hasDerivAt_isoclineFnOne_monodMutualismGrowth`, `deriv_isoclineFnOne_monodMutualismGrowth_eq`,
  `hasDerivWithinAt_isoclineFnOne_monodMutualismGrowth`,
  `existsUnique_max_isoclineFnOne_monodMutualismGrowth`, `isoclineFnTwo_monodMutualismGrowth_eq`,
  `hasDerivAt_isoclineFnTwo_monodMutualismGrowth`, `deriv_isoclineFnTwo_monodMutualismGrowth_eq`,
  `existsUnique_max_isoclineFnTwo_monodMutualismGrowth`.

## Source correspondence & errata

- Preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 553–557, 1732–1796).
- **Source discrepancies**: (1) Line 1739 states non-strict `\eqref{CondExis_xji}` (`max φᵢ ≥
  Dᵢ`) while
  concluding *two* distinct roots in `(0, D * S_in / D_j)`; at equality, roots coalesce, so
  `exact_two_boundaryRoots_monodMutualismGrowth` assumes `HasStrictBoundaryGrowthThreshold`
  while `hasAtMostTwoBoundaryRoots_monodMutualismGrowth` is unconditional. (2) Line 1787 writes
  `D_i ((D_i - m_i) x_j + D_i L_i)^2` in the denominator of `F_i'(x_j)` instead of
  `θ_i ((D_i - m_i) x_j + D_i L_i)^2` (`θ_i = D_i / D`), off by `D` when `D ≠ 1`.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Real Set Topology

/-! ### 1. Monod-Mutualism Partial Derivatives and Growth Hypotheses -/

/-- Explicit substrate partial derivative of `monodMutualismGrowth m k l` on `0 ≤ s, 0 ≤ x`. -/
theorem growthPartialS_monodMutualismGrowth {m k l s x : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hs : 0 ≤ s) (hx : 0 ≤ x) :
    growthPartialS (monodMutualismGrowth m k l) s x = m * k * x / ((k + s) ^ 2 * (l + x)) := by
  have hks : k + s ≠ 0 := by linarith
  have hlx : l + x ≠ 0 := by linarith
  have hd := (((hasDerivAt_id' s).const_mul m).fun_div ((hasDerivAt_id' s).const_add k)
    hks).mul_const (x / (l + x))
  have hfn : (fun r ↦ (m * r / (k + r)) * (x / (l + x))) =
      fun r ↦ monodMutualismGrowth m k l (r, x) := by ext r; simp [monodMutualismGrowth_apply]
  rw [growthPartialS_def, ← hfn]; exact (hd.congr_deriv (by field_simp; ring)).deriv

/-- Explicit partner partial derivative of `monodMutualismGrowth m k l` on `0 ≤ s, 0 ≤ x`. -/
theorem growthPartialPartner_monodMutualismGrowth {m k l s x : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hs : 0 ≤ s) (hx : 0 ≤ x) :
    growthPartialPartner (monodMutualismGrowth m k l) s x =
      m * s * l / ((k + s) * (l + x) ^ 2) := by
  have hks : k + s ≠ 0 := by linarith
  have hlx : l + x ≠ 0 := by linarith
  have hd := ((hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add l) hlx).const_mul
    (m * s / (k + s))
  have hfn : (fun r ↦ (m * s / (k + s)) * (r / (l + r))) =
      fun r ↦ monodMutualismGrowth m k l (s, r) := by ext r; simp [monodMutualismGrowth_apply]
  rw [growthPartialPartner_def, ← hfn]; exact (hd.congr_deriv (by field_simp; ring)).deriv

/-- `monodMutualismGrowth m k l` satisfies `IsObligateMutualismGrowth` whenever `0 < m, k, l`. -/
theorem isObligateMutualismGrowth_monodMutualismGrowth {m k l : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hl : 0 < l) : IsObligateMutualismGrowth (monodMutualismGrowth m k l) := by
  rw [isObligateMutualismGrowth_iff]
  refine ⟨fun s hs x hx ↦ ?_, fun x _ ↦ ?_, fun s hs x hx ↦ ?_, fun s hs x hx ↦ ?_,
    fun s _ ↦ ?_⟩
  · rw [show monodMutualismGrowth m k l =
        fun p : ℝ × ℝ ↦ (m * p.1 / (k + p.1)) * (p.2 / (l + p.2))
      from funext (monodMutualismGrowth_def m k l)]
    fun_prop (disch := dsimp; linarith)
  · simp [monodMutualismGrowth_apply]
  · rw [growthPartialS_monodMutualismGrowth hk hl hs hx.le]; positivity
  · rw [growthPartialPartner_monodMutualismGrowth hk hl hs.le hx]; positivity
  · simp [monodMutualismGrowth_apply]

/-- Benchmark Monod-mutualism function `paperGrowthOne` satisfies `IsObligateMutualismGrowth`. -/
theorem isObligateMutualismGrowth_paperGrowthOne : IsObligateMutualismGrowth paperGrowthOne :=
  paperGrowthOne_def ▸
    isObligateMutualismGrowth_monodMutualismGrowth (by norm_num) (by norm_num) (by norm_num)

/-- Benchmark Monod-mutualism function `paperGrowthTwo` satisfies `IsObligateMutualismGrowth`. -/
theorem isObligateMutualismGrowth_paperGrowthTwo : IsObligateMutualismGrowth paperGrowthTwo :=
  paperGrowthTwo_def ▸
    isObligateMutualismGrowth_monodMutualismGrowth (by norm_num) (by norm_num) (by norm_num)

/-! ### 2. Appendix A Proposition 1: Boundary Profile Derivative and Root Count -/

/-- On `[0, D * S_in / D_partner]`, `boundaryGrowthProfile` for `monodMutualismGrowth` is
strictly below `m`. -/
theorem boundaryGrowthProfile_monodMutualismGrowth_lt_max {s d r₂ m k l x : ℝ}
    (hd : 0 < d) (hr₂ : 0 < r₂) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx : x ∈ Icc 0 (d * s / r₂)) :
    boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x < m := by
  rw [boundaryGrowthProfile_apply, monodMutualismGrowth_apply]
  have hmul : x * r₂ ≤ d * s := (le_div_iff₀ hr₂).mp hx.2
  have hu : 0 ≤ s - (r₂ / d) * x := by
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hd]; linarith
  have h1 : m * (s - (r₂ / d) * x) / (k + (s - (r₂ / d) * x)) < m := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h2 : 0 ≤ x / (l + x) := div_nonneg hx.1 (by linarith [hx.1])
  have h3 : x / (l + x) < 1 := (div_lt_one (by linarith [hx.1])).mpr (by linarith)
  have h4 : 0 ≤ m * (s - (r₂ / d) * x) / (k + (s - (r₂ / d) * x)) :=
    div_nonneg (mul_nonneg hm.le hu) (by linarith)
  nlinarith

/-- Explicit derivative formula for `boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l)`
on `[0, d * s / r₂]`. -/
theorem hasDerivAt_boundaryGrowthProfile_monodMutualismGrowth {s d r₂ m k l x : ℝ}
    (hd : 0 < d) (hr₂ : 0 < r₂) (hk : 0 < k) (hl : 0 < l) (hx : x ∈ Icc 0 (d * s / r₂)) :
    let θ := r₂ / d
    HasDerivAt (boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l))
      (m * ((θ ^ 2 * l - θ * k) * x ^ 2 - 2 * θ * l * (k + s) * x + s * l * (k + s)) /
        ((k + s - θ * x) ^ 2 * (l + x) ^ 2)) x := by
  intro θ
  have hsub : 0 ≤ s - θ * x := by
    have hmul : x * r₂ ≤ d * s := (le_div_iff₀ hr₂).mp hx.2
    dsimp [θ]; rw [sub_nonneg, div_mul_eq_mul_div, div_le_iff₀ hd]; linarith
  have hksx : k + (s - θ * x) ≠ 0 := by linarith
  have hlx : l + x ≠ 0 := by linarith [hx.1]
  have hksx' : k + s - θ * x ≠ 0 := by linarith
  have hlin : HasDerivAt (fun y ↦ s - θ * y) (-θ) x := by
    simpa using (hasDerivAt_const x s).fun_sub ((hasDerivAt_id' x).const_mul θ)
  have h1 := (hlin.const_mul m).fun_div (hlin.const_add k) hksx
  have h2 := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add l) hlx
  have hfun : (fun y ↦ (m * (s - θ * y) / (k + (s - θ * y))) * (y / (l + y))) =
      boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) := by
    ext y; simp [boundaryGrowthProfile_apply, monodMutualismGrowth_apply, θ]
  rw [← hfun]; refine (h1.fun_mul h2).congr_deriv ?_; field_simp; ring

private theorem boundaryNum_no_two_roots {s d r₂ m k l u₁ u₂ : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hr₂ : 0 < r₂) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hu₁ : u₁ ∈ Ioo 0 (d * s / r₂)) (hu : u₁ < u₂) (hu₂ : u₂ ∈ Ioo 0 (d * s / r₂))
    (hd₁ : HasDerivAt (boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l)) 0 u₁)
    (hd₂ : HasDerivAt (boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l)) 0 u₂) :
    False := by
  set A := (r₂ / d) ^ 2 * l - (r₂ / d) * k
  set B := -2 * (r₂ / d) * l * (k + s); set C := s * l * (k + s)
  have hzero (u : ℝ) (hu_m : u ∈ Ioo 0 (d * s / r₂))
      (hdz : HasDerivAt (boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l)) 0 u) :
      A * u ^ 2 + B * u + C = 0 := by
    have hd_val := (hasDerivAt_boundaryGrowthProfile_monodMutualismGrowth
      (m := m) hd hr₂ hk hl (Ioo_subset_Icc_self hu_m)).unique hdz
    have hmul : u * r₂ < d * s := (lt_div_iff₀ hr₂).mp hu_m.2
    have hsub : 0 < s - (r₂ / d) * u := by
      rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hd]; linarith
    have hden : 0 < (k + s - (r₂ / d) * u) ^ 2 * (l + u) ^ 2 := by
      have : 0 < k + s - (r₂ / d) * u := by linarith
      have : 0 < l + u := by linarith [hu_m.1]
      positivity
    have hN : m * (A * u ^ 2 + B * u + C) / ((k + s - (r₂ / d) * u) ^ 2 * (l + u) ^ 2) = 0 := by
      dsimp [A, B, C]; convert hd_val using 4; ring
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hN).resolve_right hden.ne')).resolve_left hm.ne'
  have hx₁ := hzero u₁ hu₁ hd₁; have hx₂ := hzero u₂ hu₂ hd₂
  have hB : B = -A * (u₁ + u₂) := by
    have hdiff : (u₁ - u₂) * (A * (u₁ + u₂) + B) = 0 := by linear_combination hx₁ - hx₂
    linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hu.ne)]
  have hC : C = A * u₁ * u₂ := by rw [hB] at hx₁; linear_combination hx₁
  have hA_pos : 0 < A := by
    have : 0 < A * u₁ * u₂ := by rw [← hC]; dsimp [C]; positivity
    nlinarith [mul_pos hu₁.1 (hu₁.1.trans hu)]
  have hb_eq : A * (d * s / r₂) ^ 2 + B * (d * s / r₂) + C = -k * s * (d * s / r₂ + l) := by
    dsimp [A, B, C]; have hd0 := hd.ne'; have hr0 := hr₂.ne'; field_simp; ring
  have hb_pos : 0 < A * (d * s / r₂) ^ 2 + B * (d * s / r₂) + C := by
    have hfac : A * ((d * s / r₂ - u₁) * (d * s / r₂ - u₂)) =
        A * (d * s / r₂) ^ 2 + B * (d * s / r₂) + C := by rw [hB, hC]; ring
    nlinarith [mul_pos (sub_pos.mpr (hu.trans hu₂.2)) (sub_pos.mpr hu₂.2)]
  have : 0 < k * s * (d * s / r₂ + l) := by positivity
  linarith

private theorem exists_three_ordered_of_two_lt_encard {S : Set ℝ} (h : (2 : ℕ∞) < S.encard) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, x₁ < x₂ ∧ x₂ < x₃ := by
  have hstep (T : Set ℝ) {n : ℕ∞} (hn : n + 1 < T.encard) {x : ℝ} (hx : x ∈ T) :
      n < (T \ {x}).encard := by
    by_contra! hle
    have heq := Set.encard_insert_of_notMem (a := x) (s := T \ {x}) (·.2 rfl)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at heq
    exact hn.not_ge (heq ▸ add_le_add hle le_rfl)
  obtain ⟨a, ha⟩ := Set.encard_pos.mp (lt_of_le_of_lt bot_le h)
  have h1 : (1 : ℕ∞) < (S \ {a}).encard := hstep S h ha
  obtain ⟨b, hbS, hba⟩ := Set.encard_pos.mp (lt_of_le_of_lt (by simp) h1)
  obtain ⟨c, ⟨hcS, hca⟩, hcb⟩ := Set.encard_pos.mp (hstep (S \ {a}) h1 ⟨hbS, hba⟩)
  rcases lt_or_gt_of_ne (Ne.symm hba) with hab | hba' <;>
    rcases lt_or_gt_of_ne (Ne.symm hca) with hac | hca' <;>
    rcases lt_or_gt_of_ne (Ne.symm hcb) with hbc | hcb'
  exacts [⟨a, ha, b, hbS, c, hcS, hab, hbc⟩, ⟨a, ha, c, hcS, b, hbS, hac, hcb'⟩,
    (hab.trans (hbc.trans hca')).false.elim, ⟨c, hcS, a, ha, b, hbS, hca', hab⟩,
    ⟨b, hbS, a, ha, c, hcS, hba', hac⟩, (hba'.trans (hac.trans hcb')).false.elim,
    ⟨b, hbS, c, hcS, a, ha, hbc, hca'⟩, ⟨c, hcS, b, hbS, a, ha, hcb', hba'⟩]

/-- Unconditionally, `boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x = r₁` has
at most two solutions in `(0, d * s / r₂)`. -/
theorem hasAtMostTwoBoundaryRoots_monodMutualismGrowth {s d r₂ m k l : ℝ} (r₁ : ℝ)
    (hs : 0 < s) (hd : 0 < d) (hr₂ : 0 < r₂) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l) :
    HasAtMostTwoBoundaryRoots s d r₁ r₂ (monodMutualismGrowth m k l) := by
  rw [hasAtMostTwoBoundaryRoots_iff]; by_contra! hgt
  let B := d * s / r₂; let φ := boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l)
  obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h23⟩ := exists_three_ordered_of_two_lt_encard hgt
  have hcont : ContinuousOn φ (Icc 0 B) := continuousOn_boundaryGrowthProfile s
    (isObligateMutualismGrowth_monodMutualismGrowth hm hk hl) hd hr₂
  have hdiff : ∀ x ∈ Ioo 0 B, DifferentiableAt ℝ φ x := fun x hx ↦
    (hasDerivAt_boundaryGrowthProfile_monodMutualismGrowth
      (m := m) hd hr₂ hk hl (Ioo_subset_Icc_self hx)).differentiableAt
  have hrolle {a b : ℝ} (hab : a < b) (ha : a ∈ Ioo 0 B) (hb : b ∈ Ioo 0 B)
      (heq : φ a = φ b) : ∃ u ∈ Ioo a b, HasDerivAt φ 0 u := by
    obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_zero hab
      (hcont.mono (Icc_subset_Icc ha.1.le hb.2.le)) heq
      fun x hx ↦ (hdiff x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).hasDerivAt
    exact ⟨u, hu, (hdiff u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩).hasDerivAt.congr_deriv hdu⟩
  obtain ⟨u₁, hu₁, hdu₁⟩ := hrolle h12 hz₁.1 hz₂.1 (hz₁.2.trans hz₂.2.symm)
  obtain ⟨u₂, hu₂, hdu₂⟩ := hrolle h23 hz₂.1 hz₃.1 (hz₂.2.trans hz₃.2.symm)
  exact boundaryNum_no_two_roots hs hd hr₂ hm hk hl
    ⟨hz₁.1.1.trans hu₁.1, hu₁.2.trans hz₂.1.2⟩ (hu₁.2.trans hu₂.1)
    ⟨hz₂.1.1.trans hu₂.1, hu₂.2.trans hz₃.1.2⟩ hdu₁ hdu₂

/-- Two distinct boundary roots in `[0, d * s / r₂]` force `HasStrictBoundaryGrowthThreshold`. -/
theorem hasStrictBoundaryGrowthThreshold_of_two_boundaryRoots_monodMutualismGrowth
    {s d r₁ r₂ m k l x₁ x₂ : ℝ} (hs : 0 < s) (hd : 0 < d) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hm : 0 < m) (hk : 0 < k) (hl : 0 < l) (hlt : x₁ < x₂) (hx₁ : x₁ ∈ Icc 0 (d * s / r₂))
    (heq₁ : boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x₁ = r₁)
    (hx₂ : x₂ ∈ Icc 0 (d * s / r₂))
    (heq₂ : boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x₂ = r₁) :
    HasStrictBoundaryGrowthThreshold s d r₁ r₂ (monodMutualismGrowth m k l) := by
  let φ := boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l)
  have hf := isObligateMutualismGrowth_monodMutualismGrowth hm hk hl
  have hx₁_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hs hd hr₁ hr₂ hf hx₁ heq₁
  have hx₂_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hs hd hr₁ hr₂ hf hx₂ heq₂
  obtain ⟨xm, _, hgreat, hsup, _⟩ := exists_isGreatest_boundaryGrowthProfile hs hd hr₂ hf
  have hle : r₁ ≤ φ xm := heq₁ ▸ hgreat.2 (mem_image_of_mem φ hx₁)
  have hmax (x : ℝ) (hx : x ∈ Icc 0 (d * s / r₂)) (hxIoo : x ∈ Ioo 0 (d * s / r₂))
      (heq : φ x = r₁) (h_eq : φ xm = r₁) : HasDerivAt φ 0 x := by
    have hmx : IsMaxOn φ (Icc 0 (d * s / r₂)) x := fun y hy ↦
      (hgreat.2 (mem_image_of_mem φ hy)).trans (h_eq.trans heq.symm).le
    exact (hmx.isLocalMax (Icc_mem_nhds hxIoo.1 hxIoo.2)).deriv_eq_zero ▸
      (hasDerivAt_boundaryGrowthProfile_monodMutualismGrowth
        (m := m) hd hr₂ hk hl hx).differentiableAt.hasDerivAt
  rw [hasStrictBoundaryGrowthThreshold_iff, hsup]
  exact hle.lt_of_ne' fun h_eq ↦ boundaryNum_no_two_roots hs hd hr₂ hm hk hl hx₁_Ioo hlt hx₂_Ioo
    (hmax x₁ hx₁ hx₁_Ioo heq₁ h_eq) (hmax x₂ hx₂ hx₂_Ioo heq₂ h_eq)

/-- Under `HasStrictBoundaryGrowthThreshold`, `φ(x) = r₁` has a unique ordered root pair
`x₁ < x₂` in `(0, d * s / r₂)`. -/
theorem exact_two_boundaryRoots_monodMutualismGrowth {s d r₁ r₂ m k l : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hm : 0 < m) (hk : 0 < k)
    (hl : 0 < l)
    (hstrict : HasStrictBoundaryGrowthThreshold s d r₁ r₂ (monodMutualismGrowth m k l)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < d * s / r₂ ∧
      {x ∈ Ioo 0 (d * s / r₂) |
          boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x = r₁} = {p.1, p.2} ∧
      (∀ x ∈ Ioo p.1 p.2, r₁ < boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x) ∧
      (∀ x ∈ Icc 0 (d * s / r₂), x ∉ Icc p.1 p.2 →
        boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x < r₁) :=
  existsUnique_ordered_boundaryRoots hs hd hr₁ hr₂
    (isObligateMutualismGrowth_monodMutualismGrowth hm hk hl) hstrict
    (hasAtMostTwoBoundaryRoots_monodMutualismGrowth r₁ hs hd hr₂ hm hk hl)

/-- Benchmark Monod-mutualism growth `paperGrowthOne` satisfies `HasAtMostTwoBoundaryRoots`. -/
theorem hasAtMostTwoBoundaryRoots_paperGrowthOne {s d r₂ : ℝ} (r₁ : ℝ)
    (hs : 0 < s) (hd : 0 < d) (hr₂ : 0 < r₂) :
    HasAtMostTwoBoundaryRoots s d r₁ r₂ paperGrowthOne :=
  paperGrowthOne_def ▸ hasAtMostTwoBoundaryRoots_monodMutualismGrowth
    r₁ hs hd hr₂ (by norm_num) (by norm_num) (by norm_num)

/-- Benchmark Monod-mutualism growth `paperGrowthTwo` satisfies `HasAtMostTwoBoundaryRoots`. -/
theorem hasAtMostTwoBoundaryRoots_paperGrowthTwo {s d r₁ : ℝ} (r₂ : ℝ)
    (hs : 0 < s) (hd : 0 < d) (hr₁ : 0 < r₁) :
    HasAtMostTwoBoundaryRoots s d r₂ r₁ paperGrowthTwo :=
  paperGrowthTwo_def ▸ hasAtMostTwoBoundaryRoots_monodMutualismGrowth
    r₂ hs hd hr₁ (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Appendix A Proposition 2: Explicit Isoclines and Unique Extrema -/

/-- If `r₁ ≤ φ(x)` for some `x ∈ [0, d * s / r₂]`, then `r₁ < m`. -/
theorem remSelf_lt_monodMax_of_boundaryGrowthProfile_le {s d r₁ r₂ m k l x : ℝ}
    (hd : 0 < d) (hr₂ : 0 < r₂) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx : x ∈ Icc 0 (d * s / r₂))
    (hle : r₁ ≤ boundaryGrowthProfile s d r₂ (monodMutualismGrowth m k l) x) : r₁ < m :=
  hle.trans_lt (boundaryGrowthProfile_monodMutualismGrowth_lt_max hd hr₂ hm hk hl hx)

/-- Strict boundary growth threshold for `monodMutualismGrowth m k l` forces `r₁ < m`. -/
theorem remSelf_lt_monodMax_of_hasStrictBoundaryGrowthThreshold {s d r₁ r₂ m k l : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hr₂ : 0 < r₂) (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hstrict : HasStrictBoundaryGrowthThreshold s d r₁ r₂ (monodMutualismGrowth m k l)) :
    r₁ < m := by
  obtain ⟨xm, hxm, _, hsup, _⟩ := exists_isGreatest_boundaryGrowthProfile hs hd hr₂
    (isObligateMutualismGrowth_monodMutualismGrowth hm hk hl)
  rw [hasStrictBoundaryGrowthThreshold_iff, hsup] at hstrict
  exact hstrict.trans (boundaryGrowthProfile_monodMutualismGrowth_lt_max
    hd hr₂ hm hk hl (Ioo_subset_Icc_self hxm))

private theorem isocline_monod_denom_and_val {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne ≤ boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    ((P.removalRateOne - m) * x₂ + P.removalRateOne * l < 0) ∧
    isoclineFnOne P (monodMutualismGrowth m k l) x₂ =
      (P.removalRateOne * (k + P.feedConc - θ₂ * x₂) * (l + x₂) -
          m * x₂ * (P.feedConc - θ₂ * x₂)) /
        (θ₁ * ((P.removalRateOne - m) * x₂ + P.removalRateOne * l)) := by
  obtain ⟨⟨hx₁_mem, hx₁_eq⟩, _⟩ :=
    isoclineFnOne_spec hP (isObligateMutualismGrowth_monodMutualismGrowth hm hk hl) hx₂ hbound
  let x₁ := isoclineFnOne P (monodMutualismGrowth m k l) x₂
  let sStar := equilibriumSubstrate P x₁ x₂
  have hs_pos : 0 < sStar := by
    have hmul := (lt_div_iff₀ hP.removalRateOne_pos).mp hx₁_mem.2
    have hlt_mul : (P.removalRateOne / P.dilutionRate) * x₁ +
        (P.removalRateTwo / P.dilutionRate) * x₂ < P.feedConc := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hP.dilutionRate_pos]
      linarith
    dsimp [sStar]; rw [equilibriumSubstrate_def]; linarith
  have hks_pos : 0 < k + sStar := by linarith
  have hlx_pos : 0 < l + x₂ := by linarith [hx₂.1]
  have hcross : m * sStar * x₂ = P.removalRateOne * (k + sStar) * (l + x₂) := by
    rw [monodMutualismGrowth_apply] at hx₁_eq
    have heq : (m * sStar / (k + sStar)) * (x₂ / (l + x₂)) = P.removalRateOne := hx₁_eq
    field_simp [hks_pos.ne', hlx_pos.ne'] at heq; linarith
  have hden_neg : (P.removalRateOne - m) * x₂ + P.removalRateOne * l < 0 := by
    by_contra! hge
    have : 0 < P.removalRateOne * k * (l + x₂) :=
      mul_pos (mul_pos hP.removalRateOne_pos hk) hlx_pos
    nlinarith [mul_nonneg hs_pos.le hge]
  refine ⟨hden_neg, ?_⟩
  let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
  have hlin : θ₁ * ((P.removalRateOne - m) * x₂ + P.removalRateOne * l) * x₁ =
      P.removalRateOne * (k + P.feedConc - θ₂ * x₂) * (l + x₂) -
        m * x₂ * (P.feedConc - θ₂ * x₂) := by
    have hs_def : sStar = P.feedConc - θ₁ * x₁ - θ₂ * x₂ := by
      dsimp [sStar, θ₁, θ₂]; rw [equilibriumSubstrate_def]
    rw [hs_def] at hcross; linear_combination hcross
  exact eq_div_of_mul_eq
    (mul_ne_zero (div_pos hP.removalRateOne_pos hP.dilutionRate_pos).ne' hden_neg.ne)
    (by linarith)

/-- Strict negativity of `(D₁ - m) * x₂ + D₁ * l` wherever `D₁ ≤ φ₁(x₂)`. -/
theorem monodIsoclineDenom_neg_of_le_boundaryGrowthProfile {P : ChemostatParams}
    (hP : P.HasPosRates) {m k l x₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne ≤ boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂) :
    (P.removalRateOne - m) * x₂ + P.removalRateOne * l < 0 :=
  (isocline_monod_denom_and_val hP hm hk hl hx₂ hbound).1

/-- Explicit rational formula for `isoclineFnOne` wherever `D₁ ≤ φ₁(x₂)`. -/
theorem isoclineFnOne_monodMutualismGrowth_eq {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne ≤ boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    isoclineFnOne P (monodMutualismGrowth m k l) x₂ =
      (P.removalRateOne * (k + P.feedConc - θ₂ * x₂) * (l + x₂) -
          m * x₂ * (P.feedConc - θ₂ * x₂)) /
        (θ₁ * ((P.removalRateOne - m) * x₂ + P.removalRateOne * l)) :=
  (isocline_monod_denom_and_val hP hm hk hl hx₂ hbound).2

private noncomputable def isoclineRatOne (s d r₁ r₂ m k l x : ℝ) : ℝ :=
  (r₁ * (k + s - (r₂ / d) * x) * (l + x) - m * x * (s - (r₂ / d) * x)) /
    ((r₁ / d) * ((r₁ - m) * x + r₁ * l))

private theorem hasDerivAt_isoclineRatOne {s d r₁ r₂ m k l x : ℝ} (hd : 0 < d) (hr₁ : 0 < r₁)
    (hden : (r₁ - m) * x + r₁ * l ≠ 0) :
    let θ₁ := r₁ / d; let θ₂ := r₂ / d
    HasDerivAt (isoclineRatOne s d r₁ r₂ m k l)
      ((-θ₂ * (r₁ - m) ^ 2 * x ^ 2 - 2 * θ₂ * r₁ * l * (r₁ - m) * x +
          r₁ * l * (m * k - r₁ * θ₂ * l)) / (θ₁ * ((r₁ - m) * x + r₁ * l) ^ 2)) x := by
  intro θ₁ θ₂
  have h1 : HasDerivAt (fun y ↦ r₁ * (k + s - θ₂ * y)) (r₁ * (-θ₂)) x := by
    simpa using ((hasDerivAt_const x (k + s)).fun_sub
      ((hasDerivAt_id' x).const_mul θ₂)).const_mul r₁
  have h4 : HasDerivAt (fun y ↦ s - θ₂ * y) (-θ₂) x := by
    simpa using (hasDerivAt_const x s).fun_sub ((hasDerivAt_id' x).const_mul θ₂)
  have hden_d : HasDerivAt (fun y ↦ θ₁ * ((r₁ - m) * y + r₁ * l)) (θ₁ * (r₁ - m)) x := by
    simpa using (((hasDerivAt_id' x).const_mul (r₁ - m)).add_const (r₁ * l)).const_mul θ₁
  have hfun : (fun y ↦ (r₁ * (k + s - θ₂ * y) * (l + y) - m * y * (s - θ₂ * y)) /
      (θ₁ * ((r₁ - m) * y + r₁ * l))) = isoclineRatOne s d r₁ r₂ m k l := by
    ext y; simp [isoclineRatOne, θ₁, θ₂]
  rw [← hfun]
  refine (((h1.fun_mul ((hasDerivAt_id' x).const_add l)).fun_sub
    (((hasDerivAt_id' x).const_mul m).fun_mul h4)).fun_div hden_d
    (mul_ne_zero (div_pos hr₁ hd).ne' hden)).congr_deriv ?_
  have hd0 := hd.ne'; have hr0 := hr₁.ne'; dsimp [θ₁, θ₂]; field_simp; ring

/-- Explicit `HasDerivAt` formula for `isoclineFnOne` whenever `D₁ < φ₁(x₂)` (with corrected
denominator `θ₁ = D₁ / D`). -/
theorem hasDerivAt_isoclineFnOne_monodMutualismGrowth {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne < boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    HasDerivAt (isoclineFnOne P (monodMutualismGrowth m k l))
      ((-θ₂ * (P.removalRateOne - m) ^ 2 * x₂ ^ 2 -
          2 * θ₂ * P.removalRateOne * l * (P.removalRateOne - m) * x₂ +
          P.removalRateOne * l * (m * k - P.removalRateOne * θ₂ * l)) /
        (θ₁ * ((P.removalRateOne - m) * x₂ + P.removalRateOne * l) ^ 2)) x₂ := by
  have hcont_φ := (continuousOn_boundaryGrowthProfile P.feedConc
    (isObligateMutualismGrowth_monodMutualismGrowth hm hk hl) hP.dilutionRate_pos
    hP.removalRateTwo_pos).continuousAt (Icc_mem_nhds hx₂.1 hx₂.2)
  have hev : isoclineFnOne P (monodMutualismGrowth m k l) =ᶠ[𝓝 x₂]
      isoclineRatOne P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo m k l := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₂, hcont_φ.eventually (Ioi_mem_nhds hbound)]
      with y hy_Ioo hy_gt
    exact isoclineFnOne_monodMutualismGrowth_eq hP hm hk hl hy_Ioo hy_gt.le
  exact (hasDerivAt_isoclineRatOne hP.dilutionRate_pos hP.removalRateOne_pos
    (monodIsoclineDenom_neg_of_le_boundaryGrowthProfile hP hm hk hl hx₂ hbound.le).ne
    ).congr_of_eventuallyEq hev

/-- Explicit `deriv` formula for `isoclineFnOne` whenever `D₁ < φ₁(x₂)` (with corrected
denominator `θ₁ = D₁ / D`). -/
theorem deriv_isoclineFnOne_monodMutualismGrowth_eq {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₂ : x₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (hbound : P.removalRateOne < boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    deriv (isoclineFnOne P (monodMutualismGrowth m k l)) x₂ =
      (-θ₂ * (P.removalRateOne - m) ^ 2 * x₂ ^ 2 -
          2 * θ₂ * P.removalRateOne * l * (P.removalRateOne - m) * x₂ +
          P.removalRateOne * l * (m * k - P.removalRateOne * θ₂ * l)) /
        (θ₁ * ((P.removalRateOne - m) * x₂ + P.removalRateOne * l) ^ 2) :=
  (hasDerivAt_isoclineFnOne_monodMutualismGrowth hP hm hk hl hx₂ hbound).deriv

private theorem two_roots_boundary_props {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₂₁ x₂₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l) (hlt : x₂₁ < x₂₂)
    (hx₂₁ : x₂₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂₁ = P.removalRateOne)
    (hx₂₂ : x₂₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂₂ = P.removalRateOne) :
    HasStrictBoundaryGrowthThreshold P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo
      (monodMutualismGrowth m k l) ∧
    HasAtMostTwoBoundaryRoots P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo
      (monodMutualismGrowth m k l) ∧
    (∀ y ∈ Icc x₂₁ x₂₂, y ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) ∧
      P.removalRateOne ≤ boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
        (monodMutualismGrowth m k l) y) ∧
    (∀ y ∈ Ioo x₂₁ x₂₂, P.removalRateOne < boundaryGrowthProfile P.feedConc P.dilutionRate
      P.removalRateTwo (monodMutualismGrowth m k l) y) := by
  have hf := isObligateMutualismGrowth_monodMutualismGrowth hm hk hl
  have hstrict := hasStrictBoundaryGrowthThreshold_of_two_boundaryRoots_monodMutualismGrowth
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateOne_pos hP.removalRateTwo_pos
    hm hk hl hlt hx₂₁ heq₁ hx₂₂ heq₂
  have hroots := hasAtMostTwoBoundaryRoots_monodMutualismGrowth P.removalRateOne
    hP.feedConc_pos hP.dilutionRate_pos hP.removalRateTwo_pos hm hk hl
  obtain ⟨⟨q₁, q₂⟩, ⟨_, hq_lt, _, hS_eq, hmid, _⟩, _⟩ :=
    existsUnique_ordered_boundaryRoots hP.feedConc_pos hP.dilutionRate_pos
      hP.removalRateOne_pos hP.removalRateTwo_pos hf hstrict hroots
  have h₁_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hP.feedConc_pos hP.dilutionRate_pos
    hP.removalRateOne_pos hP.removalRateTwo_pos hf hx₂₁ heq₁
  have h₂_Ioo := mem_Ioo_of_mem_Icc_boundaryGrowthProfile_eq hP.feedConc_pos hP.dilutionRate_pos
    hP.removalRateOne_pos hP.removalRateTwo_pos hf hx₂₂ heq₂
  have hpair : x₂₁ = q₁ ∧ x₂₂ = q₂ := by
    have hm1 : x₂₁ ∈ ({q₁, q₂} : Set ℝ) := hS_eq ▸ ⟨h₁_Ioo, heq₁⟩
    have hm2 : x₂₂ ∈ ({q₁, q₂} : Set ℝ) := hS_eq ▸ ⟨h₂_Ioo, heq₂⟩
    rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
    exacts [(lt_irrefl _ hlt).elim, ⟨rfl, rfl⟩,
      (hlt.trans hq_lt).false.elim, (lt_irrefl _ hlt).elim]
  refine ⟨hstrict, hroots, fun y hy ↦ ⟨⟨h₁_Ioo.1.trans_le hy.1, hy.2.trans_lt h₂_Ioo.2⟩, ?_⟩,
    fun y hy ↦ hmid y ⟨hpair.1 ▸ hy.1, hpair.2 ▸ hy.2⟩⟩
  rcases hy.1.eq_or_lt with rfl | h1; · exact heq₁.symm.le
  rcases hy.2.eq_or_lt with rfl | h2; · exact heq₂.symm.le
  exact (hmid y ⟨hpair.1 ▸ h1, hpair.2 ▸ h2⟩).le

/-- Closed-interval `HasDerivWithinAt` formula for `isoclineFnOne` on `[x₂₁, x₂₂]` (including
endpoints). -/
theorem hasDerivWithinAt_isoclineFnOne_monodMutualismGrowth {P : ChemostatParams}
    (hP : P.HasPosRates) {m k l x₂₁ x₂₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hlt : x₂₁ < x₂₂) (hx₂₁ : x₂₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂₁ = P.removalRateOne)
    (hx₂₂ : x₂₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂₂ = P.removalRateOne)
    {x₂ : ℝ} (hx₂ : x₂ ∈ Icc x₂₁ x₂₂) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    HasDerivWithinAt (isoclineFnOne P (monodMutualismGrowth m k l))
      ((-θ₂ * (P.removalRateOne - m) ^ 2 * x₂ ^ 2 -
          2 * θ₂ * P.removalRateOne * l * (P.removalRateOne - m) * x₂ +
          P.removalRateOne * l * (m * k - P.removalRateOne * θ₂ * l)) /
        (θ₁ * ((P.removalRateOne - m) * x₂ + P.removalRateOne * l) ^ 2)) (Icc x₂₁ x₂₂) x₂ := by
  obtain ⟨_, _, hIoo_on, _⟩ := two_roots_boundary_props hP hm hk hl hlt hx₂₁ heq₁ hx₂₂ heq₂
  have heqOn : EqOn (isoclineFnOne P (monodMutualismGrowth m k l))
      (isoclineRatOne P.feedConc P.dilutionRate P.removalRateOne P.removalRateTwo m k l)
      (Icc x₂₁ x₂₂) := fun y hy ↦
    isoclineFnOne_monodMutualismGrowth_eq hP hm hk hl (hIoo_on y hy).1 (hIoo_on y hy).2
  have hden := monodIsoclineDenom_neg_of_le_boundaryGrowthProfile hP hm hk hl
    (hIoo_on x₂ hx₂).1 (hIoo_on x₂ hx₂).2
  exact ((hasDerivAt_isoclineRatOne hP.dilutionRate_pos hP.removalRateOne_pos
    hden.ne).hasDerivWithinAt).congr heqOn (heqOn hx₂)

private theorem quadratic_pos_neg_of_concave {a b c x₁ xStar : ℝ} (ha : a < 0)
    (hx₁ : x₁ < xStar) (hq₁ : 0 ≤ a * x₁ ^ 2 + b * x₁ + c)
    (hqStar : a * xStar ^ 2 + b * xStar + c = 0) :
    (∀ x ∈ Ioo x₁ xStar, 0 < a * x ^ 2 + b * x + c) ∧
      (∀ x ∈ Ioi xStar, a * x ^ 2 + b * x + c < 0) := by
  have hfac (x : ℝ) : a * x ^ 2 + b * x + c = (x - xStar) * (a * x + a * xStar + b) := by
    linear_combination hqStar
  have hL : a * x₁ + a * xStar + b ≤ 0 := by rw [hfac] at hq₁; nlinarith [sub_neg.mpr hx₁]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hlin : a * x + a * xStar + b < 0 := by nlinarith [hx.1]
    rw [hfac]; exact mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) hlin
  · have hlin : a * x + a * xStar + b < 0 := by nlinarith [hx₁.trans hx]
    rw [hfac]; exact mul_neg_of_pos_of_neg (sub_pos.mpr hx) hlin

/-- Existence and uniqueness of a strict global maximizer and interior critical point
`x* ∈ (x₂₁, x₂₂)` for `isoclineFnOne` under Monod mutualism growth. -/
theorem existsUnique_max_isoclineFnOne_monodMutualismGrowth {P : ChemostatParams}
    (hP : P.HasPosRates) {m k l x₂₁ x₂₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hlt : x₂₁ < x₂₂) (hx₂₁ : x₂₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂₁ = P.removalRateOne)
    (hx₂₂ : x₂₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateTwo))
    (heq₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateTwo
      (monodMutualismGrowth m k l) x₂₂ = P.removalRateOne) :
    ∃! xStar, xStar ∈ Ioo x₂₁ x₂₂ ∧
      deriv (isoclineFnOne P (monodMutualismGrowth m k l)) xStar = 0 ∧
      IsMaxOn (isoclineFnOne P (monodMutualismGrowth m k l)) (Icc x₂₁ x₂₂) xStar ∧
      StrictMonoOn (isoclineFnOne P (monodMutualismGrowth m k l)) (Icc x₂₁ xStar) ∧
      StrictAntiOn (isoclineFnOne P (monodMutualismGrowth m k l)) (Icc xStar x₂₂) ∧
      (∀ x ∈ Ioo x₂₁ xStar, 0 < deriv (isoclineFnOne P (monodMutualismGrowth m k l)) x) ∧
      (∀ x ∈ Ioo xStar x₂₂, deriv (isoclineFnOne P (monodMutualismGrowth m k l)) x < 0) ∧
      (∀ x ∈ Icc x₂₁ x₂₂, x ≠ xStar →
        isoclineFnOne P (monodMutualismGrowth m k l) x <
          isoclineFnOne P (monodMutualismGrowth m k l) xStar) := by
  let F := isoclineFnOne P (monodMutualismGrowth m k l)
  obtain ⟨hstrict, hroots, hIoo_on, hmid_gt⟩ :=
    two_roots_boundary_props hP hm hk hl hlt hx₂₁ heq₁ hx₂₂ heq₂
  obtain ⟨hcd, ⟨hzero1, hzero2⟩, _, hint, _, _, _⟩ := isoclineFnOne_properties_on_Icc hP
    (isObligateMutualismGrowth_monodMutualismGrowth hm hk hl) hstrict hroots
    hlt hx₂₁ heq₁ hx₂₂ heq₂
  have hcont : ContinuousOn F (Icc x₂₁ x₂₂) := hcd.continuousOn
  have hpos_int : ∀ x ∈ Ioo x₂₁ x₂₂, 0 < F x := fun x hx ↦
    (interior_chemostatSimplexM hP ▸ hint x hx).1
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le) hcont
  have hxStar_pos : 0 < F xStar :=
    (hpos_int ((x₂₁ + x₂₂) / 2) ⟨by linarith, by linarith⟩).trans_le
      (hxStar_max ⟨by linarith, by linarith⟩)
  have hxStar_Ioo : xStar ∈ Ioo x₂₁ x₂₂ :=
    ⟨hxStar_mem.1.lt_of_ne' fun h ↦ hxStar_pos.ne' (h ▸ hzero1),
      hxStar_mem.2.lt_of_ne fun h ↦ hxStar_pos.ne' (h ▸ hzero2)⟩
  have hderiv_star : deriv F xStar = 0 :=
    (hxStar_max.isLocalMax (Icc_mem_nhds hxStar_Ioo.1 hxStar_Ioo.2)).deriv_eq_zero
  let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
  let a := -θ₂ * (P.removalRateOne - m) ^ 2
  let b := -2 * θ₂ * P.removalRateOne * l * (P.removalRateOne - m)
  let c := P.removalRateOne * l * (m * k - P.removalRateOne * θ₂ * l)
  let N : ℝ → ℝ := fun x ↦ a * x ^ 2 + b * x + c
  have hden_pos : ∀ y ∈ Icc x₂₁ x₂₂,
      0 < θ₁ * ((P.removalRateOne - m) * y + P.removalRateOne * l) ^ 2 := fun y hy ↦
    mul_pos (div_pos hP.removalRateOne_pos hP.dilutionRate_pos)
      (sq_pos_of_neg (monodIsoclineDenom_neg_of_le_boundaryGrowthProfile hP hm hk hl
        (hIoo_on y hy).1 (hIoo_on y hy).2))
  have hN_eq (y : ℝ) : N y = -θ₂ * (P.removalRateOne - m) ^ 2 * y ^ 2 -
      2 * θ₂ * P.removalRateOne * l * (P.removalRateOne - m) * y +
      P.removalRateOne * l * (m * k - P.removalRateOne * θ₂ * l) := by dsimp [N, a, b, c]; ring
  have hderiv_Ioo (x : ℝ) (hx : x ∈ Ioo x₂₁ x₂₂) :
      deriv F x = N x / (θ₁ * ((P.removalRateOne - m) * x + P.removalRateOne * l) ^ 2) := by
    have hd := deriv_isoclineFnOne_monodMutualismGrowth_eq hP hm hk hl
      (hIoo_on x (Ioo_subset_Icc_self hx)).1 (hmid_gt x hx)
    dsimp only at hd; rw [hd, hN_eq]
  have hN_left : 0 ≤ N x₂₁ := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_isoclineFnOne_monodMutualismGrowth hP hm hk hl hlt hx₂₁ heq₁ hx₂₂ heq₂
        ⟨le_rfl, hlt.le⟩)
    have _ : (𝓝[Ioo x₂₁ x₂₂] x₂₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩)
    have hslope_nn : ∀ᶠ y in 𝓝[Ioo x₂₁ x₂₂] x₂₁, 0 ≤ slope F x₂₁ y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      dsimp [F]; rw [slope_def_field, hzero1, sub_zero]
      exact div_nonneg (hpos_int y hy).le (sub_pos.mpr hy.1).le
    have hval_nn := ge_of_tendsto (htend.mono_left (nhdsWithin_mono x₂₁
      fun y hy ↦ ⟨Ioo_subset_Icc_self hy, hy.1.ne'⟩)) hslope_nn
    rw [← hN_eq x₂₁] at hval_nn
    exact (div_nonneg_iff.mp hval_nn).elim (·.1)
      fun h ↦ ((hden_pos x₂₁ ⟨le_rfl, hlt.le⟩).not_ge h.2).elim
  have hN_star : N xStar = 0 := by
    have hd := hderiv_Ioo xStar hxStar_Ioo; rw [hderiv_star] at hd
    exact (div_eq_zero_iff.mp hd.symm).resolve_right (hden_pos xStar hxStar_mem).ne'
  have ha_neg : a < 0 := by
    have hr₁_lt_m := remSelf_lt_monodMax_of_boundaryGrowthProfile_le
      hP.dilutionRate_pos hP.removalRateTwo_pos hm hk hl hx₂₁ heq₁.symm.le
    have hθ₂_pos : 0 < θ₂ := div_pos hP.removalRateTwo_pos hP.dilutionRate_pos
    have hsq : 0 < (P.removalRateOne - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr₁_lt_m.ne)
    dsimp [a]; nlinarith
  have hN_signs := quadratic_pos_neg_of_concave ha_neg hxStar_Ioo.1 hN_left hN_star
  have hderiv_pos : ∀ x ∈ Ioo x₂₁ xStar, 0 < deriv F x := fun x hx ↦
    (hderiv_Ioo x ⟨hx.1, hx.2.trans hxStar_Ioo.2⟩).symm ▸
      div_pos (hN_signs.1 x hx) (hden_pos x (Ioo_subset_Icc_self ⟨hx.1, hx.2.trans hxStar_Ioo.2⟩))
  have hderiv_neg : ∀ x ∈ Ioo xStar x₂₂, deriv F x < 0 := fun x hx ↦
    (hderiv_Ioo x ⟨hxStar_Ioo.1.trans hx.1, hx.2⟩).symm ▸
      div_neg_of_neg_of_pos (hN_signs.2 x hx.1)
        (hden_pos x (Ioo_subset_Icc_self ⟨hxStar_Ioo.1.trans hx.1, hx.2⟩))
  have hmono : StrictMonoOn F (Icc x₂₁ xStar) := strictMonoOn_of_deriv_pos (convex_Icc x₂₁ xStar)
    (hcont.mono (Icc_subset_Icc_right hxStar_Ioo.2.le))
    (fun x hx ↦ by rw [interior_Icc] at hx; exact hderiv_pos x hx)
  have hanti : StrictAntiOn F (Icc xStar x₂₂) := strictAntiOn_of_deriv_neg (convex_Icc xStar x₂₂)
    (hcont.mono (Icc_subset_Icc_left hxStar_Ioo.1.le))
    (fun x hx ↦ by rw [interior_Icc] at hx; exact hderiv_neg x hx)
  have hstrict_max : ∀ x ∈ Icc x₂₁ x₂₂, x ≠ xStar → F x < F xStar := fun x hx hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt_s | hgt_s
    · exact hmono ⟨hx.1, hlt_s.le⟩ ⟨hxStar_Ioo.1.le, le_rfl⟩ hlt_s
    · exact hanti ⟨le_rfl, hxStar_Ioo.2.le⟩ ⟨hgt_s.le, hx.2⟩ hgt_s
  refine ⟨xStar, ⟨hxStar_Ioo, hderiv_star, hxStar_max, hmono, hanti, hderiv_pos, hderiv_neg,
    hstrict_max⟩, fun y hy ↦ ?_⟩
  by_contra hne; exact (hstrict_max y (Ioo_subset_Icc_self hy.1) hne).not_ge (hy.2.2.1 hxStar_mem)

/-! ### 4. Symmetric Species-2 Formulas and Unique Extremum -/

private def swapChemostatParams (P : ChemostatParams) : ChemostatParams :=
  ⟨P.feedConc, P.dilutionRate, P.removalRateTwo, P.removalRateOne⟩

private theorem swapChemostatParams_hasPosRates {P : ChemostatParams} (hP : P.HasPosRates) :
    (swapChemostatParams P).HasPosRates :=
  ⟨hP.feedConc_pos, hP.dilutionRate_pos, hP.removalRateTwo_pos, hP.removalRateOne_pos⟩

private theorem isoclineFnTwo_eq_isoclineFnOne_swap (P : ChemostatParams) (f₂ : ℝ × ℝ → ℝ) :
    isoclineFnTwo P f₂ = isoclineFnOne (swapChemostatParams P) f₂ := by
  ext x₁; rw [isoclineFnTwo_def, isoclineFnOne_def]; congr 1; ext x₂
  have hsub : equilibriumSubstrate (swapChemostatParams P) x₂ x₁ =
      equilibriumSubstrate P x₁ x₂ := by
    simp only [equilibriumSubstrate_def, swapChemostatParams]; ring
  simp only [mem_ofPred_eq, hsub]
  simp only [ChemostatParams.hasPosRates_iff, swapChemostatParams]; tauto

/-- Explicit rational formula for `isoclineFnTwo` wherever `D₂ ≤ φ₂(x₁)`. -/
theorem isoclineFnTwo_monodMutualismGrowth_eq {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₁ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₁ : x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (hbound : P.removalRateTwo ≤ boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne
      (monodMutualismGrowth m k l) x₁) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    isoclineFnTwo P (monodMutualismGrowth m k l) x₁ =
      (P.removalRateTwo * (k + P.feedConc - θ₁ * x₁) * (l + x₁) -
          m * x₁ * (P.feedConc - θ₁ * x₁)) /
        (θ₂ * ((P.removalRateTwo - m) * x₁ + P.removalRateTwo * l)) :=
  isoclineFnTwo_eq_isoclineFnOne_swap P _ ▸
    isoclineFnOne_monodMutualismGrowth_eq (swapChemostatParams_hasPosRates hP) hm hk hl hx₁ hbound

/-- Explicit `HasDerivAt` formula for `isoclineFnTwo` whenever `D₂ < φ₂(x₁)` (with corrected
denominator `θ₂ = D₂ / D`). -/
theorem hasDerivAt_isoclineFnTwo_monodMutualismGrowth {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₁ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₁ : x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (hbound : P.removalRateTwo < boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne
      (monodMutualismGrowth m k l) x₁) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    HasDerivAt (isoclineFnTwo P (monodMutualismGrowth m k l))
      ((-θ₁ * (P.removalRateTwo - m) ^ 2 * x₁ ^ 2 -
          2 * θ₁ * P.removalRateTwo * l * (P.removalRateTwo - m) * x₁ +
          P.removalRateTwo * l * (m * k - P.removalRateTwo * θ₁ * l)) /
        (θ₂ * ((P.removalRateTwo - m) * x₁ + P.removalRateTwo * l) ^ 2)) x₁ :=
  isoclineFnTwo_eq_isoclineFnOne_swap P _ ▸
    hasDerivAt_isoclineFnOne_monodMutualismGrowth (swapChemostatParams_hasPosRates hP)
      hm hk hl hx₁ hbound

/-- Explicit `deriv` formula for `isoclineFnTwo` whenever `D₂ < φ₂(x₁)` (with corrected
denominator `θ₂ = D₂ / D`). -/
theorem deriv_isoclineFnTwo_monodMutualismGrowth_eq {P : ChemostatParams} (hP : P.HasPosRates)
    {m k l x₁ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hx₁ : x₁ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (hbound : P.removalRateTwo < boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne
      (monodMutualismGrowth m k l) x₁) :
    let θ₁ := P.removalRateOne / P.dilutionRate; let θ₂ := P.removalRateTwo / P.dilutionRate
    deriv (isoclineFnTwo P (monodMutualismGrowth m k l)) x₁ =
      (-θ₁ * (P.removalRateTwo - m) ^ 2 * x₁ ^ 2 -
          2 * θ₁ * P.removalRateTwo * l * (P.removalRateTwo - m) * x₁ +
          P.removalRateTwo * l * (m * k - P.removalRateTwo * θ₁ * l)) /
        (θ₂ * ((P.removalRateTwo - m) * x₁ + P.removalRateTwo * l) ^ 2) :=
  (hasDerivAt_isoclineFnTwo_monodMutualismGrowth hP hm hk hl hx₁ hbound).deriv

/-- Existence and uniqueness of a strict global maximizer and interior critical point
`x* ∈ (x₁₁, x₁₂)` for `isoclineFnTwo` under Monod mutualism growth. -/
theorem existsUnique_max_isoclineFnTwo_monodMutualismGrowth {P : ChemostatParams}
    (hP : P.HasPosRates) {m k l x₁₁ x₁₂ : ℝ} (hm : 0 < m) (hk : 0 < k) (hl : 0 < l)
    (hlt : x₁₁ < x₁₂) (hx₁₁ : x₁₁ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (heq₁ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne
      (monodMutualismGrowth m k l) x₁₁ = P.removalRateTwo)
    (hx₁₂ : x₁₂ ∈ Icc 0 (P.dilutionRate * P.feedConc / P.removalRateOne))
    (heq₂ : boundaryGrowthProfile P.feedConc P.dilutionRate P.removalRateOne
      (monodMutualismGrowth m k l) x₁₂ = P.removalRateTwo) :
    ∃! xStar, xStar ∈ Ioo x₁₁ x₁₂ ∧
      deriv (isoclineFnTwo P (monodMutualismGrowth m k l)) xStar = 0 ∧
      IsMaxOn (isoclineFnTwo P (monodMutualismGrowth m k l)) (Icc x₁₁ x₁₂) xStar ∧
      StrictMonoOn (isoclineFnTwo P (monodMutualismGrowth m k l)) (Icc x₁₁ xStar) ∧
      StrictAntiOn (isoclineFnTwo P (monodMutualismGrowth m k l)) (Icc xStar x₁₂) ∧
      (∀ x ∈ Ioo x₁₁ xStar, 0 < deriv (isoclineFnTwo P (monodMutualismGrowth m k l)) x) ∧
      (∀ x ∈ Ioo xStar x₁₂, deriv (isoclineFnTwo P (monodMutualismGrowth m k l)) x < 0) ∧
      (∀ x ∈ Icc x₁₁ x₁₂, x ≠ xStar →
        isoclineFnTwo P (monodMutualismGrowth m k l) x <
          isoclineFnTwo P (monodMutualismGrowth m k l) xStar) :=
  isoclineFnTwo_eq_isoclineFnOne_swap P _ ▸
    existsUnique_max_isoclineFnOne_monodMutualismGrowth (swapChemostatParams_hasPosRates hP)
      hm hk hl hlt hx₁₁ heq₁ hx₁₂ heq₂

end Papers.arxiv_2603_11002
