module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel,
"Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion",
arXiv:2601.10736 (v1), https://arxiv.org/abs/2601.10736.
Original paper copyright (c) 2026 Johannes Hagel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Data.Rat.Interval
public import Papers.arxiv_2601_10736.BenchmarkInterval
public import Papers.arxiv_2601_10736.BenchmarkQuarterBounds

/-!
# Shifted Quarter-`π` Trigonometric and Discriminant Interval Enclosures

Certified `ScaledInterval` evaluators for shifted quarter-`π` phases `t ∈ (m + 1/4 + [alo, ahi])π`
along the benchmark parameter set `y₀ = 1`, `ε = 8 / 100`, `z₀ = 1 / 4` (Section 3, "Results",
`paper4.tex`, lines 532--595; Figures 5--6) of Johannes Hagel,
*Algebraic Detection of Tube Rupture via a Cubic Discriminant Criterion* (`arXiv:2601.10736v1`).
All theorems are proved under standard Lean axioms.

## Main declarations

- **Shifted quarter-`π` trigonometric and perturbation-jet evaluators**:
  `Papers.arxiv_2601_10736.Dynamics.TrigIv`,
  `Papers.arxiv_2601_10736.Dynamics.evalTrigShiftedIv`,
  `Papers.arxiv_2601_10736.Dynamics.evalPertJetIv`,
  `Papers.arxiv_2601_10736.Dynamics.evalBenchmarkDiscIv`.
- **Certified sign-decision theorems for `benchmarkDisc`**:
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_pos_of_shift_iv`,
  `Papers.arxiv_2601_10736.Dynamics.benchmarkDisc_neg_of_shift_iv`.

## Source correspondence

From `paper4.tex` (`arXiv:2601.10736v1`, Section 3):
- Shifted quarter-`π` trigonometric reduction and perturbative jet enclosure supporting the
  onset bracket and progressive window-widening bounds (`Section 3`, lines 534--595):
  `evalTrigShiftedIv`, `evalPertJetIv`, `evalBenchmarkDiscIv`,
  `benchmarkDisc_pos_of_shift_iv`, `benchmarkDisc_neg_of_shift_iv`.
-/

public section

namespace Papers.arxiv_2601_10736.Dynamics

/-! ### 1. Shifted Quarter-`π` Trigonometric Identities and Interval Evaluators -/

private lemma trig_quarter_pi (m : ℕ) :
    let t : ℝ := ((m : ℝ) + 1 / 4) * Real.pi
    let s₀ : ℝ := if Even m then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)
    Real.sin t = s₀ ∧ Real.cos t = s₀ ∧ Real.sin (2 * t) = 1 ∧ Real.cos (2 * t) = 0 ∧
      Real.sin (3 * t) = s₀ ∧ Real.cos (3 * t) = -s₀ ∧
      Real.sin (4 * t) = 0 ∧ Real.cos (4 * t) = -1 := by
  intro t s₀
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := by rw [← two_mul]; exact even_two_mul k
    dsimp only [s₀]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hev hn]
    have h1 : t = Real.pi / 4 + k * (2 * Real.pi) := by dsimp only [t]; push_cast; ring
    have h2 : 2 * t = Real.pi / 2 + (2 * k : ℕ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    have h3 : 3 * t = (Real.pi - Real.pi / 4) + (3 * k : ℕ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    have h4 : 4 * t = Real.pi + (4 * k : ℕ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    exact ⟨by rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_four],
      by rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_four],
      by rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two],
      by rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two],
      by rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, Real.sin_pi_div_four],
      by rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_four],
      by rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi],
      by rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_pi]⟩
  · have hodd : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
    dsimp only [s₀]; rw [ite_eq_right_iff.mpr fun he ↦ absurd he hodd, neg_neg]
    have h1 : t = (Real.pi / 4 + Real.pi) + k * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    have h2 : 2 * t = Real.pi / 2 + (2 * k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    have h3 : 3 * t = (Real.pi - Real.pi / 4 + Real.pi) + (3 * k + 1 : ℕ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    have h4 : 4 * t = Real.pi + (4 * k + 2 : ℕ) * (2 * Real.pi) := by
      dsimp only [t]; push_cast; ring
    exact ⟨by rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_four],
      by rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_four],
      by rw [h2, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two],
      by rw [h2, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two],
      by rw [h3, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_sub,
        Real.sin_pi_div_four],
      by rw [h3, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_sub,
        Real.cos_pi_div_four, neg_neg],
      by rw [h4, Real.sin_add_nat_mul_two_pi, Real.sin_pi],
      by rw [h4, Real.cos_add_nat_mul_two_pi, Real.cos_pi]⟩

private lemma trig_shifted_quarter_pi (m : ℕ) (δ : ℝ) :
    let t : ℝ := ((m : ℝ) + 1 / 4) * Real.pi + δ
    let s₀ : ℝ := if Even m then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)
    Real.sin t = s₀ * (Real.cos δ + Real.sin δ) ∧
      Real.cos t = s₀ * (Real.cos δ - Real.sin δ) ∧
      Real.sin (2 * t) = Real.cos (2 * δ) ∧ Real.cos (2 * t) = -Real.sin (2 * δ) ∧
      Real.sin (3 * t) = s₀ * (Real.cos (3 * δ) - Real.sin (3 * δ)) ∧
      Real.cos (3 * t) = -s₀ * (Real.cos (3 * δ) + Real.sin (3 * δ)) ∧
      Real.sin (4 * t) = -Real.sin (4 * δ) ∧ Real.cos (4 * t) = -Real.cos (4 * δ) := by
  intro t s₀
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := trig_quarter_pi m
  have h2 : 2 * t = 2 * (((m : ℝ) + 1 / 4) * Real.pi) + 2 * δ := by dsimp only [t]; ring
  have h3 : 3 * t = 3 * (((m : ℝ) + 1 / 4) * Real.pi) + 3 * δ := by dsimp only [t]; ring
  have h4 : 4 * t = 4 * (((m : ℝ) + 1 / 4) * Real.pi) + 4 * δ := by dsimp only [t]; ring
  exact ⟨by dsimp only [t]; rw [Real.sin_add, hs1, hc1]; ring,
    by dsimp only [t]; rw [Real.cos_add, hs1, hc1]; ring,
    by rw [h2, Real.sin_add, hs2, hc2]; ring, by rw [h2, Real.cos_add, hs2, hc2]; ring,
    by rw [h3, Real.sin_add, hs3, hc3]; ring, by rw [h3, Real.cos_add, hs3, hc3]; ring,
    by rw [h4, Real.sin_add, hs4, hc4]; ring, by rw [h4, Real.cos_add, hs4, hc4]; ring⟩

/-- Scaled-interval enclosure of `(sin(kt), cos(kt))` for `k = 1, 2, 3, 4`. -/
structure TrigIv where
  /-- Enclosure of `sin t`. -/
  s1 : ScaledInterval
  /-- Enclosure of `cos t`. -/
  c1 : ScaledInterval
  /-- Enclosure of `sin (2 * t)`. -/
  s2 : ScaledInterval
  /-- Enclosure of `cos (2 * t)`. -/
  c2 : ScaledInterval
  /-- Enclosure of `sin (3 * t)`. -/
  s3 : ScaledInterval
  /-- Enclosure of `cos (3 * t)`. -/
  c3 : ScaledInterval
  /-- Enclosure of `sin (4 * t)`. -/
  s4 : ScaledInterval
  /-- Enclosure of `cos (4 * t)`. -/
  c4 : ScaledInterval
  deriving DecidableEq, Repr

/-- Scaled-interval evaluator for `sin(kt)` and `cos(kt)` (`k = 1..4`) at a shifted quarter-`π`
phase `((m : ℝ) + 1 / 4) * π + δ` with `δ` enclosed by `D`. -/
@[expose]
def evalTrigShiftedIv (m : ℕ) (D : ScaledInterval) : TrigIv :=
  let s0 : ScaledInterval :=
    if m % 2 = 0 then
      ⟨ScaledInterval.floorDiv (1414213 * ivScale) 2000000,
       ScaledInterval.ceilDiv (1414214 * ivScale) 2000000⟩
    else
      ⟨ScaledInterval.floorDiv (-1414214 * ivScale) 2000000,
       ScaledInterval.ceilDiv (-1414213 * ivScale) 2000000⟩
  let sd1 := sivSinSmall D; let cd1 := sivCosSmall D
  let D2 := sivScale 2 1 D; let sd2 := sivSinSmall D2; let cd2 := sivCosSmall D2
  let D3 := sivScale 3 1 D; let sd3 := sivSinSmall D3; let cd3 := sivCosSmall D3
  let D4 := sivScale 4 1 D; let sd4 := sivSinSmall D4; let cd4 := sivCosSmall D4
  { s1 := s0.mul ivScale (cd1.add sd1), c1 := s0.mul ivScale (cd1.sub sd1),
    s2 := cd2, c2 := sd2.neg,
    s3 := s0.mul ivScale (cd3.sub sd3), c3 := s0.neg.mul ivScale (cd3.add sd3),
    s4 := sd4.neg, c4 := cd4.neg }

private lemma mem_trig_shifted (m : ℕ) {δ : ℝ} {D : ScaledInterval}
    (hD : D.mem ivScale δ) (hD4 : 4 * max |D.lo| |D.hi| ≤ (ivScale : ℤ)) :
    let t : ℝ := ((m : ℝ) + 1 / 4) * Real.pi + δ
    let tr := evalTrigShiftedIv m D
    tr.s1.mem ivScale (Real.sin t) ∧ tr.c1.mem ivScale (Real.cos t) ∧
      tr.s2.mem ivScale (Real.sin (2 * t)) ∧ tr.c2.mem ivScale (Real.cos (2 * t)) ∧
      tr.s3.mem ivScale (Real.sin (3 * t)) ∧ tr.c3.mem ivScale (Real.cos (3 * t)) ∧
      tr.s4.mem ivScale (Real.sin (4 * t)) ∧ tr.c4.mem ivScale (Real.cos (4 * t)) := by
  intro t tr
  have hM0 : 0 ≤ max |D.lo| |D.hi| := le_trans (abs_nonneg D.lo) (le_max_left _ _)
  have hM1 : max |D.lo| |D.hi| ≤ (ivScale : ℤ) := by linarith
  have hscale_bound : ∀ k : ℤ, 0 ≤ k → k ≤ 4 →
      max |(sivScale k 1 D).lo| |(sivScale k 1 D).hi| ≤ (ivScale : ℤ) := by
    intro k hk0 hk4
    have hk_eq : sivScale k 1 D =
        ⟨ScaledInterval.floorDiv (k * D.lo) 1, ScaledInterval.ceilDiv (k * D.hi) 1⟩ := by
      change (if 0 ≤ k then
        (⟨ScaledInterval.floorDiv (k * D.lo) 1,
          ScaledInterval.ceilDiv (k * D.hi) 1⟩ : ScaledInterval)
      else
        ⟨ScaledInterval.floorDiv (k * D.hi) 1, ScaledInterval.ceilDiv (k * D.lo) 1⟩) = _
      exact ite_eq_left_iff.mpr fun h ↦ absurd hk0 h
    have hf1 : ScaledInterval.floorDiv (k * D.lo) 1 = k * D.lo := Int.ediv_one (k * D.lo)
    have hc1 : ScaledInterval.ceilDiv (k * D.hi) 1 = k * D.hi := by
      change -(-(k * D.hi) / (1 : ℤ)) = k * D.hi
      rw [Int.ediv_one, neg_neg]
    rw [hk_eq, hf1, hc1, abs_mul, abs_mul, abs_of_nonneg hk0, ← mul_max_of_nonneg _ _ hk0]
    nlinarith
  obtain ⟨hr2_1, hr2_2⟩ := sqrt_two_bounds_d6
  have hs0 : (if m % 2 = 0 then
        ⟨ScaledInterval.floorDiv (1414213 * ivScale) 2000000,
         ScaledInterval.ceilDiv (1414214 * ivScale) 2000000⟩
      else
        ⟨ScaledInterval.floorDiv (-1414214 * ivScale) 2000000,
         ScaledInterval.ceilDiv (-1414213 * ivScale) 2000000⟩ : ScaledInterval).mem ivScale
      (if Even m then Real.sqrt 2 / 2 else -(Real.sqrt 2 / 2)) := by
    have h2m_pos : 0 < 2000000 := by decide
    have hS' : (ivScale : ℝ) = 1000000 := by norm_num [ivScale]
    have hSpos : (0 : ℝ) < (ivScale : ℝ) := by norm_num [ivScale]
    have hlo1 : (ScaledInterval.floorDiv (1414213 * ivScale) 2000000 : ℝ) / (ivScale : ℝ) ≤
        Real.sqrt 2 / 2 := by
      have h := ScaledInterval.floorDiv_le_div (a := (1414213 : ℤ) * ivScale) h2m_pos
      push_cast at h; rw [div_le_iff₀ hSpos, hS']; linarith
    have hhi1 : Real.sqrt 2 / 2 ≤
        (ScaledInterval.ceilDiv (1414214 * ivScale) 2000000 : ℝ) / (ivScale : ℝ) := by
      have h := ScaledInterval.div_le_ceilDiv (a := (1414214 : ℤ) * ivScale) h2m_pos
      push_cast at h; rw [le_div_iff₀ hSpos, hS']; linarith
    have hlo2 : (ScaledInterval.floorDiv (-1414214 * ivScale) 2000000 : ℝ) / (ivScale : ℝ) ≤
        -(Real.sqrt 2 / 2) := by
      have h := ScaledInterval.floorDiv_le_div (a := (-1414214 : ℤ) * ivScale) h2m_pos
      push_cast at h; rw [div_le_iff₀ hSpos, hS']; linarith
    have hhi2 : -(Real.sqrt 2 / 2) ≤
        (ScaledInterval.ceilDiv (-1414213 * ivScale) 2000000 : ℝ) / (ivScale : ℝ) := by
      have h := ScaledInterval.div_le_ceilDiv (a := (-1414213 : ℤ) * ivScale) h2m_pos
      push_cast at h; rw [le_div_iff₀ hSpos, hS']; linarith
    simp only [Nat.even_iff.symm]; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have hsd1 := mem_sivSinSmall hD hM1; have hcd1 := mem_sivCosSmall hD hM1
  have hD2 : (sivScale 2 1 D).mem ivScale (2 * δ) := by
    simpa using mem_sivScale 2 (q := 1) (by decide) hD
  have hD3 : (sivScale 3 1 D).mem ivScale (3 * δ) := by
    simpa using mem_sivScale 3 (q := 1) (by decide) hD
  have hD4' : (sivScale 4 1 D).mem ivScale (4 * δ) := by
    simpa using mem_sivScale 4 (q := 1) (by decide) hD
  have hsd2 := mem_sivSinSmall hD2 (hscale_bound 2 (by decide) (by decide))
  have hcd2 := mem_sivCosSmall hD2 (hscale_bound 2 (by decide) (by decide))
  have hsd3 := mem_sivSinSmall hD3 (hscale_bound 3 (by decide) (by decide))
  have hcd3 := mem_sivCosSmall hD3 (hscale_bound 3 (by decide) (by decide))
  have hsd4 := mem_sivSinSmall hD4' (hscale_bound 4 (by decide) (by decide))
  have hcd4 := mem_sivCosSmall hD4' (hscale_bound 4 (by decide) (by decide))
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := trig_shifted_quarter_pi m δ
  dsimp only [tr, evalTrigShiftedIv]
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact ⟨ScaledInterval.mem_mul ivScale_pos hs0 (ScaledInterval.mem_add hcd1 hsd1),
    ScaledInterval.mem_mul ivScale_pos hs0 (ScaledInterval.mem_sub hcd1 hsd1),
    hcd2, ScaledInterval.mem_neg hsd2,
    ScaledInterval.mem_mul ivScale_pos hs0 (ScaledInterval.mem_sub hcd3 hsd3),
    ScaledInterval.mem_mul ivScale_pos (ScaledInterval.mem_neg hs0)
      (ScaledInterval.mem_add hcd3 hsd3),
    ScaledInterval.mem_neg hsd4, ScaledInterval.mem_neg hcd4⟩

/-! ### 2. Perturbative Jet and Benchmark Discriminant Interval Evaluators -/

/-- Scaled-interval evaluator for the second-order perturbative jet `(u, u', u'')` of
`pertExponent 1 (8 / 100)` given enclosures `T` of `t` and `tr` of `sin(kt), cos(kt)`. -/
@[expose]
def evalPertJetIv (T : ScaledInterval) (tr : TrigIv) :
    ScaledInterval × ScaledInterval × ScaledInterval :=
  let c0 : ScaledInterval :=
    ⟨ScaledInterval.floorDiv (-5 * ivScale) 288, ScaledInterval.ceilDiv (-5 * ivScale) 288⟩
  let r1 := (sivScale 1 3 tr.s1).sub (sivScale 1 6 tr.s2)
  let r2 := ((((c0.add (sivScale (-1) 24 tr.c1)).add (sivScale 19 288 tr.c2)).sub
    (sivScale 1 72 tr.c3)).add (sivScale 1 144 tr.c4)).add
    (sivScale 5 96 (T.mul ivScale tr.s2))
  let dr1 := (sivScale 1 3 tr.c1).sub (sivScale 1 3 tr.c2)
  let dr2 := ((((sivScale 1 24 tr.s1).sub (sivScale 23 288 tr.s2)).add
    (sivScale 1 24 tr.s3)).sub (sivScale 1 36 tr.s4)).add (sivScale 5 48 (T.mul ivScale tr.c2))
  let d2r1 := (sivScale (-1) 3 tr.s1).add (sivScale 2 3 tr.s2)
  let d2r2 := ((((sivScale 1 24 tr.c1).sub (sivScale 1 18 tr.c2)).add
    (sivScale 1 8 tr.c3)).sub (sivScale 1 9 tr.c4)).sub (sivScale 5 24 (T.mul ivScale tr.s2))
  ((sivScale 8 100 r1).add (sivScale 64 10000 r2),
   (sivScale 8 100 dr1).add (sivScale 64 10000 dr2),
   (sivScale 8 100 d2r1).add (sivScale 64 10000 d2r2))

private lemma mem_pert_jet {t : ℝ} {T : ScaledInterval} (hT : T.mem ivScale t) {tr : TrigIv}
    (hs1 : tr.s1.mem ivScale (Real.sin t)) (hc1 : tr.c1.mem ivScale (Real.cos t))
    (hs2 : tr.s2.mem ivScale (Real.sin (2 * t))) (hc2 : tr.c2.mem ivScale (Real.cos (2 * t)))
    (hs3 : tr.s3.mem ivScale (Real.sin (3 * t))) (hc3 : tr.c3.mem ivScale (Real.cos (3 * t)))
    (hs4 : tr.s4.mem ivScale (Real.sin (4 * t))) (hc4 : tr.c4.mem ivScale (Real.cos (4 * t))) :
    let jet := evalPertJetIv T tr
    jet.1.mem ivScale (pertExponent 1 (8 / 100) t) ∧
      jet.2.1.mem ivScale (deriv (pertExponent 1 (8 / 100)) t) ∧
      jet.2.2.mem ivScale (deriv^[2] (pertExponent 1 (8 / 100)) t) := by
  have hu_eq : pertExponent 1 (8 / 100) t =
      ((8 : ℝ) / 100) * (((1 : ℝ) / 3) * Real.sin t - ((1 : ℝ) / 6) * Real.sin (2 * t)) +
        ((64 : ℝ) / 10000) * (((((((-5 : ℝ) / 288 +
          ((-1 : ℤ) : ℝ) / (24 : ℕ) * Real.cos t) +
          ((19 : ℤ) : ℝ) / (288 : ℕ) * Real.cos (2 * t)) -
          ((1 : ℤ) : ℝ) / (72 : ℕ) * Real.cos (3 * t)) +
          ((1 : ℤ) : ℝ) / (144 : ℕ) * Real.cos (4 * t)) +
          ((5 : ℤ) : ℝ) / (96 : ℕ) * (t * Real.sin (2 * t)))) := by
    rw [pertExponent_def, rho1_one, rho2_one, rho1Core_def, rho2Core_def]; norm_num; ring
  have hdu_eq : deriv (pertExponent 1 (8 / 100)) t =
      ((8 : ℝ) / 100) * (((1 : ℝ) / 3) * Real.cos t - ((1 : ℝ) / 3) * Real.cos (2 * t)) +
        ((64 : ℝ) / 10000) * (((((1 : ℝ) / 24) * Real.sin t -
          ((23 : ℝ) / 288) * Real.sin (2 * t) + ((1 : ℝ) / 24) * Real.sin (3 * t) -
          ((1 : ℝ) / 36) * Real.sin (4 * t))) + ((5 : ℝ) / 48) * (t * Real.cos (2 * t))) := by
    rw [deriv_pertExponent, deriv_rho1, deriv_rho2]; simp only [Real.one_rpow, one_mul]
    rw [deriv_rho1Core, deriv_rho2Core]; ring
  have hd2u_eq : deriv^[2] (pertExponent 1 (8 / 100)) t =
      ((8 : ℝ) / 100) * ((((-1 : ℤ) : ℝ) / (3 : ℕ)) * Real.sin t +
          ((2 : ℝ) / 3) * Real.sin (2 * t)) +
        ((64 : ℝ) / 10000) * ((((((1 : ℝ) / 24) * Real.cos t -
          ((1 : ℝ) / 18) * Real.cos (2 * t) + ((1 : ℝ) / 8) * Real.cos (3 * t)) -
          ((1 : ℝ) / 9) * Real.cos (4 * t))) - ((5 : ℝ) / 24) * (t * Real.sin (2 * t))) := by
    rw [deriv2_pertExponent, deriv2_rho1, deriv2_rho2]; simp only [Real.one_rpow, one_mul]
    rw [deriv2_rho1Core, deriv2_rho2Core]; norm_num; ring
  refine ⟨?_, ?_, ?_⟩
  · have hc0 : (⟨ScaledInterval.floorDiv (-5 * ivScale) 288,
        ScaledInterval.ceilDiv (-5 * ivScale) 288⟩ :
        ScaledInterval).mem ivScale (-5 / 288 : ℝ) := by
      have hSpos : (0 : ℝ) < (ivScale : ℝ) := Nat.cast_pos.mpr ivScale_pos
      have hlo := ScaledInterval.floorDiv_le_div (a := (-5 : ℤ) * ivScale) (by decide : 0 < 288)
      have hhi := ScaledInterval.div_le_ceilDiv (a := (-5 : ℤ) * ivScale) (by decide : 0 < 288)
      push_cast at hlo hhi; rw [ScaledInterval.mem_def, div_le_iff₀ hSpos, le_div_iff₀ hSpos]
      exact ⟨by linarith, by linarith⟩
    have hr1 := ScaledInterval.mem_sub (mem_sivScale 1 (q := 3) (by decide) hs1)
      (mem_sivScale 1 (q := 6) (by decide) hs2)
    have hr2a := ScaledInterval.mem_add hc0 (mem_sivScale (-1) (q := 24) (by decide) hc1)
    have hr2 := ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_sub
      (ScaledInterval.mem_add hr2a (mem_sivScale 19 (q := 288) (by decide) hc2))
      (mem_sivScale 1 (q := 72) (by decide) hc3)) (mem_sivScale 1 (q := 144) (by decide) hc4))
      (mem_sivScale 5 (q := 96) (by decide) (ScaledInterval.mem_mul ivScale_pos hT hs2))
    rw [hu_eq]; dsimp only [evalPertJetIv]
    simpa using ScaledInterval.mem_add
      (mem_sivScale 8 (q := 100) (by decide) hr1) (mem_sivScale 64 (q := 10000) (by decide) hr2)
  · have hdr1 := ScaledInterval.mem_sub (mem_sivScale 1 (q := 3) (by decide) hc1)
      (mem_sivScale 1 (q := 3) (by decide) hc2)
    have hdr2 := ScaledInterval.mem_add (ScaledInterval.mem_sub (ScaledInterval.mem_add
      (ScaledInterval.mem_sub (mem_sivScale 1 (q := 24) (by decide) hs1)
        (mem_sivScale 23 (q := 288) (by decide) hs2))
      (mem_sivScale 1 (q := 24) (by decide) hs3)) (mem_sivScale 1 (q := 36) (by decide) hs4))
      (mem_sivScale 5 (q := 48) (by decide) (ScaledInterval.mem_mul ivScale_pos hT hc2))
    rw [hdu_eq]; dsimp only [evalPertJetIv]
    simpa using ScaledInterval.mem_add
      (mem_sivScale 8 (q := 100) (by decide) hdr1) (mem_sivScale 64 (q := 10000) (by decide) hdr2)
  · have hd2r1 := ScaledInterval.mem_add (mem_sivScale (-1) (q := 3) (by decide) hs1)
      (mem_sivScale 2 (q := 3) (by decide) hs2)
    have hd2r2 := ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_add
      (ScaledInterval.mem_sub (mem_sivScale 1 (q := 24) (by decide) hc1)
        (mem_sivScale 1 (q := 18) (by decide) hc2))
      (mem_sivScale 1 (q := 8) (by decide) hc3)) (mem_sivScale 1 (q := 9) (by decide) hc4))
      (mem_sivScale 5 (q := 24) (by decide) (ScaledInterval.mem_mul ivScale_pos hT hs2))
    rw [hd2u_eq]; dsimp only [evalPertJetIv]
    simpa using ScaledInterval.mem_add
      (mem_sivScale 8 (q := 100) (by decide) hd2r1) (mem_sivScale 64 (q := 10000) (by decide) hd2r2)

/-- Scaled interval enclosing `t` over
`[(m + 1/4 + alo_num/alo_den)π, (m + 1/4 + ahi_num/ahi_den)π]`. -/
@[expose]
def shiftPhaseT (m : ℕ) (alo_num alo_den ahi_num ahi_den : ℤ) : ScaledInterval :=
  (⟨ScaledInterval.floorDiv (((4 * (m : ℤ) + 1) * alo_den + 4 * alo_num) * ivScale)
      (4 * alo_den.toNat),
    ScaledInterval.ceilDiv (((4 * (m : ℤ) + 1) * ahi_den + 4 * ahi_num) * ivScale)
      (4 * ahi_den.toNat)⟩ : ScaledInterval).mul ivScale ⟨3141592, 3141593⟩

/-- Scaled interval enclosing `δ = t - (m + 1/4)π` over `[alo_num/alo_den, ahi_num/ahi_den]π`. -/
@[expose]
def shiftPhaseD (alo_num alo_den ahi_num ahi_den : ℤ) : ScaledInterval :=
  (⟨ScaledInterval.floorDiv (alo_num * ivScale) alo_den.toNat,
    ScaledInterval.ceilDiv (ahi_num * ivScale) ahi_den.toNat⟩ : ScaledInterval).mul
    ivScale ⟨3141592, 3141593⟩

/-- Scaled-interval evaluator for `benchmarkDisc t` over `t ∈ [m + 1/4 + alo, m + 1/4 + ahi] * π`
where `alo = alo_num / alo_den` and `ahi = ahi_num / ahi_den`. -/
@[expose]
def evalBenchmarkDiscIv (m : ℕ) (alo_num alo_den ahi_num ahi_den : ℤ) : ScaledInterval :=
  let tr := evalTrigShiftedIv m (shiftPhaseD alo_num alo_den ahi_num ahi_den)
  let jet := evalPertJetIv (shiftPhaseT m alo_num alo_den ahi_num ahi_den) tr
  let U := jet.1; let DU := jet.2.1; let D2U := jet.2.2
  let E := sivExp (sivScale (-1) 2 U)
  let Y := (sivExp (sivScale 1 2 U)).sq ivScale
  let B := ((DU.sq ivScale).add (sivScale 2 1 D2U)).add (ScaledInterval.ofInt ivScale 4)
  let C := sivScale (-8) 100 ((DU.mul ivScale tr.c1).add (sivScale 2 1 tr.s1))
  let A := sivScale (-8) 3 E
  let B' := ((Y.sq ivScale).mul ivScale B).neg
  let C' := Y.mul ivScale C
  let D' := (sivScale 1 625 (tr.c1.sq ivScale)).add (sivScale 7 24 Y)
  let B3 := (B'.mul ivScale B').mul ivScale B'
  let C3 := (C'.mul ivScale C').mul ivScale C'
  let t1 := sivScale 18 1 (((A.mul ivScale B').mul ivScale C').mul ivScale D')
  let t2 := sivScale 4 1 (B3.mul ivScale D')
  let t3 := (B'.sq ivScale).mul ivScale (C'.sq ivScale)
  let t4 := sivScale 4 1 (A.mul ivScale C3)
  let t5 := sivScale 27 1 ((A.sq ivScale).mul ivScale (D'.sq ivScale))
  (((t1.sub t2).add t3).sub t4).sub t5

/-- Boolean kernel-reducible domain admissibility check ensuring that `evalTrigShiftedIv` and
`sivExp` operate inside their certified Taylor-approximation domains. -/
@[expose]
def shiftDomainOk (m : ℕ) (alo_num alo_den ahi_num ahi_den : ℤ) : Bool :=
  let D := shiftPhaseD alo_num alo_den ahi_num ahi_den
  let U := (evalPertJetIv (shiftPhaseT m alo_num alo_den ahi_num ahi_den)
    (evalTrigShiftedIv m D)).1
  let Uneg := sivScale (-1) 2 U
  let Upos := sivScale 1 2 U
  let dmax := if |D.lo| ≤ |D.hi| then |D.hi| else |D.lo|
  decide (4 * dmax ≤ (ivScale : ℤ)) &&
    decide (-((ivScale : ℤ) / 4) ≤ Uneg.lo) &&
    decide (Uneg.hi ≤ (ivScale : ℤ) / 4) &&
    decide (-((ivScale : ℤ) / 4) ≤ Upos.lo) &&
    decide (Upos.hi ≤ (ivScale : ℤ) / 4)

private lemma mem_pi_iv : (⟨3141592, 3141593⟩ : ScaledInterval).mem ivScale Real.pi := by
  obtain ⟨hpi1, hpi2⟩ := pi_bounds_d6
  have hS : (ivScale : ℝ) = 1000000 := by
    change ((1000000 : ℕ) : ℝ) = 1000000
    norm_num
  rw [ScaledInterval.mem_def, hS]
  exact ⟨by linarith, by linarith⟩

private lemma mem_shiftPhase_aux {p_num : ℤ} {p_den : ℕ} (hp : 0 < p_den) {q_num : ℤ}
    {q_den : ℕ} (hq : 0 < q_den) {r : ℝ}
    (hr1 : (p_num : ℝ) / (p_den : ℝ) ≤ r / Real.pi)
    (hr2 : r / Real.pi ≤ (q_num : ℝ) / (q_den : ℝ)) :
    ((⟨ScaledInterval.floorDiv (p_num * ivScale) p_den,
        ScaledInterval.ceilDiv (q_num * ivScale) q_den⟩ : ScaledInterval).mul
      ivScale ⟨3141592, 3141593⟩).mem ivScale r := by
  have hSpos : (0 : ℝ) < (ivScale : ℝ) := Nat.cast_pos.mpr ivScale_pos
  have hp' : (0 : ℝ) < (p_den : ℝ) := Nat.cast_pos.mpr hp
  have hq' : (0 : ℝ) < (q_den : ℝ) := Nat.cast_pos.mpr hq
  have hcoeff : (⟨ScaledInterval.floorDiv (p_num * ivScale) p_den,
      ScaledInterval.ceilDiv (q_num * ivScale) q_den⟩ : ScaledInterval).mem
      ivScale (r / Real.pi) := by
    have hlo := ScaledInterval.floorDiv_le_div (a := p_num * ivScale) hp
    have hhi := ScaledInterval.div_le_ceilDiv (a := q_num * ivScale) hq
    push_cast at hlo hhi; rw [ScaledInterval.mem_def]
    refine ⟨le_trans ?_ hr1, le_trans hr2 ?_⟩
    · rw [div_le_iff₀ hSpos]; linarith [show (p_num : ℝ) * (ivScale : ℝ) / (p_den : ℝ) =
        (p_num : ℝ) / (p_den : ℝ) * (ivScale : ℝ) by ring]
    · rw [le_div_iff₀ hSpos]; linarith [show (q_num : ℝ) * (ivScale : ℝ) / (q_den : ℝ) =
        (q_num : ℝ) / (q_den : ℝ) * (ivScale : ℝ) by ring]
  simpa [div_mul_cancel₀ r Real.pi_pos.ne'] using
    ScaledInterval.mem_mul ivScale_pos hcoeff mem_pi_iv

private lemma benchmarkDisc_mem_evalBenchmarkDiscIv (m : ℕ)
    (alo_num alo_den ahi_num ahi_den : ℤ)
    (halo_den : 0 < alo_den) (hahi_den : 0 < ahi_den) {t : ℝ}
    (ht1 : ((m : ℝ) + 1 / 4 + (alo_num : ℝ) / (alo_den : ℝ)) * Real.pi ≤ t)
    (ht2 : t ≤ ((m : ℝ) + 1 / 4 + (ahi_num : ℝ) / (ahi_den : ℝ)) * Real.pi)
    (hdom : shiftDomainOk m alo_num alo_den ahi_num ahi_den = true) :
    (evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den).mem ivScale (benchmarkDisc t) := by
  dsimp only [shiftDomainOk] at hdom
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  rcases hdom with ⟨⟨⟨⟨hD_max, hU1⟩, hU2⟩, hV1⟩, hV2⟩
  set D := shiftPhaseD alo_num alo_den ahi_num ahi_den
  set T := shiftPhaseT m alo_num alo_den ahi_num ahi_den
  have hD_ok : 4 * max |D.lo| |D.hi| ≤ (ivScale : ℤ) := by
    rw [max_def]; split_ifs with hle <;> simpa [D, hle] using hD_max
  have halo' : (0 : ℝ) < (alo_den : ℝ) := by exact_mod_cast halo_den
  have hahi' : (0 : ℝ) < (ahi_den : ℝ) := by exact_mod_cast hahi_den
  have halo_nat : (alo_den.toNat : ℝ) = (alo_den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg halo_den.le
  have hahi_nat : (ahi_den.toNat : ℝ) = (ahi_den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hahi_den.le
  have hT_fac : T.mem ivScale t := by
    have h1 := (le_div_iff₀ Real.pi_pos).mpr ht1
    have h2 := (div_le_iff₀ Real.pi_pos).mpr ht2
    have hm := mem_shiftPhase_aux (by omega : 0 < 4 * alo_den.toNat)
      (by omega : 0 < 4 * ahi_den.toNat) (r := t)
      (p_num := (4 * (m : ℤ) + 1) * alo_den + 4 * alo_num)
      (q_num := (4 * (m : ℤ) + 1) * ahi_den + 4 * ahi_num)
      (by push_cast; rw [halo_nat]; linarith [show (((4 * (m : ℝ) + 1) * (alo_den : ℝ) +
          4 * (alo_num : ℝ)) / (4 * (alo_den : ℝ))) =
          (m : ℝ) + 1 / 4 + (alo_num : ℝ) / (alo_den : ℝ) by field_simp [halo'.ne']])
      (by push_cast; rw [hahi_nat]; linarith [show (((4 * (m : ℝ) + 1) * (ahi_den : ℝ) +
          4 * (ahi_num : ℝ)) / (4 * (ahi_den : ℝ))) =
          (m : ℝ) + 1 / 4 + (ahi_num : ℝ) / (ahi_den : ℝ) by field_simp [hahi'.ne']])
    simpa [T, shiftPhaseT] using hm
  set δ : ℝ := t - ((m : ℝ) + 1 / 4) * Real.pi
  have ht_eq : t = ((m : ℝ) + 1 / 4) * Real.pi + δ := by dsimp only [δ]; ring
  have hδ_iv : D.mem ivScale δ := by
    have hm := mem_shiftPhase_aux (by omega : 0 < alo_den.toNat)
      (by omega : 0 < ahi_den.toNat) (r := δ) (p_num := alo_num) (q_num := ahi_num)
      (by rw [halo_nat, le_div_iff₀ Real.pi_pos]; dsimp only [δ]; linarith)
      (by rw [hahi_nat, div_le_iff₀ Real.pi_pos]; dsimp only [δ]; linarith)
    simpa [D, shiftPhaseD] using hm
  let tr := evalTrigShiftedIv m D; let jet := evalPertJetIv T tr
  let U := jet.1; let DU := jet.2.1; let D2U := jet.2.2
  let E := sivExp (sivScale (-1) 2 U); let Y := (sivExp (sivScale 1 2 U)).sq ivScale
  let B := ((DU.sq ivScale).add (sivScale 2 1 D2U)).add (ScaledInterval.ofInt ivScale 4)
  let C := sivScale (-8) 100 ((DU.mul ivScale tr.c1).add (sivScale 2 1 tr.s1))
  let A := sivScale (-8) 3 E; let B' := ((Y.sq ivScale).mul ivScale B).neg
  let C' := Y.mul ivScale C; let D' := (sivScale 1 625 (tr.c1.sq ivScale)).add (sivScale 7 24 Y)
  obtain ⟨hs1, hc1, hs2, hc2, hs3, hc3, hs4, hc4⟩ := mem_trig_shifted m hδ_iv hD_ok
  rw [← ht_eq] at hs1 hc1 hs2 hc2 hs3 hc3 hs4 hc4
  obtain ⟨hU, hDU, hD2U⟩ := mem_pert_jet hT_fac hs1 hc1 hs2 hc2 hs3 hc3 hs4 hc4
  have hE : E.mem ivScale (Real.exp (-pertExponent 1 (8 / 100) t / 2)) := by
    have harg := mem_sivScale (-1) (q := 2) (by decide) hU
    rw [show (((-1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * pertExponent 1 (8 / 100) t =
      -pertExponent 1 (8 / 100) t / 2 by norm_num; ring] at harg
    exact mem_sivExp harg hU1 hU2
  have hYH : (sivExp (sivScale 1 2 U)).mem ivScale (Real.exp (pertExponent 1 (8 / 100) t / 2)) := by
    have harg := mem_sivScale 1 (q := 2) (by decide) hU
    rw [show (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)) * pertExponent 1 (8 / 100) t =
      pertExponent 1 (8 / 100) t / 2 by norm_num; ring] at harg
    exact mem_sivExp harg hV1 hV2
  have hY : Y.mem ivScale (Real.exp (pertExponent 1 (8 / 100) t)) := by
    rw [show Real.exp (pertExponent 1 (8 / 100) t) =
      (Real.exp (pertExponent 1 (8 / 100) t / 2)) ^ 2 by rw [sq, ← Real.exp_add, add_halves]]
    exact ScaledInterval.mem_sq ivScale_pos hYH
  have hY2 : (Y.sq ivScale).mem ivScale (Real.exp (2 * pertExponent 1 (8 / 100) t)) := by
    rw [show Real.exp (2 * pertExponent 1 (8 / 100) t) =
      (Real.exp (pertExponent 1 (8 / 100) t)) ^ 2 by rw [sq, ← Real.exp_add, two_mul]]
    exact ScaledInterval.mem_sq ivScale_pos hY
  have hB : B.mem ivScale ((deriv (pertExponent 1 (8 / 100)) t) ^ 2 +
      2 * deriv^[2] (pertExponent 1 (8 / 100)) t + 4) :=
    ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_sq ivScale_pos hDU)
      (by simpa using mem_sivScale 2 (q := 1) (by decide) hD2U))
      (by simpa using ScaledInterval.mem_ofInt ivScale_pos 4)
  have hC : C.mem ivScale (-(8 / 100 : ℝ) * (deriv (pertExponent 1 (8 / 100)) t * Real.cos t +
      2 * Real.sin t)) := by
    have hC' := mem_sivScale (-8) (q := 100) (by decide) (ScaledInterval.mem_add
      (ScaledInterval.mem_mul ivScale_pos hDU hc1)
      (by simpa using mem_sivScale 2 (q := 1) (by decide) hs1))
    rwa [show (((-8 : ℤ) : ℝ) / ((100 : ℕ) : ℝ)) = -(8 / 100 : ℝ) by norm_num] at hC'
  have hA : A.mem ivScale (-(8 / 3 : ℝ) * Real.exp (-pertExponent 1 (8 / 100) t / 2)) := by
    have hA' := mem_sivScale (-8) (q := 3) (by decide) hE
    rwa [show (((-8 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = -(8 / 3 : ℝ) by norm_num] at hA'
  have hB' : B'.mem ivScale (-Real.exp (2 * pertExponent 1 (8 / 100) t) *
      ((deriv (pertExponent 1 (8 / 100)) t) ^ 2 +
        2 * deriv^[2] (pertExponent 1 (8 / 100)) t + 4)) := by
    simpa only [neg_mul] using ScaledInterval.mem_neg (ScaledInterval.mem_mul ivScale_pos hY2 hB)
  have hC' := ScaledInterval.mem_mul ivScale_pos hY hC
  have hD' : D'.mem ivScale ((1 / 625 : ℝ) * (Real.cos t) ^ 2 +
      (7 / 24 : ℝ) * Real.exp (pertExponent 1 (8 / 100) t)) :=
    ScaledInterval.mem_add
      (by simpa using mem_sivScale 1 (q := 625) (by decide) (ScaledInterval.mem_sq ivScale_pos hc1))
      (by simpa using mem_sivScale 7 (q := 24) (by decide) hY)
  have hform := benchmarkDisc_formula t; dsimp only at hform; rw [hform]
  have hB3 : ((B'.mul ivScale B').mul ivScale B').mem ivScale
      ((-Real.exp (2 * pertExponent 1 (8 / 100) t) *
        ((deriv (pertExponent 1 (8 / 100)) t) ^ 2 +
          2 * deriv^[2] (pertExponent 1 (8 / 100)) t + 4)) ^ 3) := by
    rw [show ∀ x : ℝ, x ^ 3 = (x * x) * x from fun x ↦ by ring]
    exact ScaledInterval.mem_mul ivScale_pos (ScaledInterval.mem_mul ivScale_pos hB' hB') hB'
  have hC3 : ((C'.mul ivScale C').mul ivScale C').mem ivScale
      ((Real.exp (pertExponent 1 (8 / 100) t) *
        (-(8 / 100 : ℝ) * (deriv (pertExponent 1 (8 / 100)) t * Real.cos t +
          2 * Real.sin t))) ^ 3) := by
    rw [show ∀ x : ℝ, x ^ 3 = (x * x) * x from fun x ↦ by ring]
    exact ScaledInterval.mem_mul ivScale_pos (ScaledInterval.mem_mul ivScale_pos hC' hC') hC'
  have h1 := mem_sivScale 18 (q := 1) (by decide) (ScaledInterval.mem_mul ivScale_pos
    (ScaledInterval.mem_mul ivScale_pos (ScaledInterval.mem_mul ivScale_pos hA hB') hC') hD')
  have h2 := mem_sivScale 4 (q := 1) (by decide) (ScaledInterval.mem_mul ivScale_pos hB3 hD')
  have h3 := ScaledInterval.mem_mul ivScale_pos
    (ScaledInterval.mem_sq ivScale_pos hB') (ScaledInterval.mem_sq ivScale_pos hC')
  have h4 := mem_sivScale 4 (q := 1) (by decide) (ScaledInterval.mem_mul ivScale_pos hA hC3)
  have h5 := mem_sivScale 27 (q := 1) (by decide) (ScaledInterval.mem_mul ivScale_pos
    (ScaledInterval.mem_sq ivScale_pos hA) (ScaledInterval.mem_sq ivScale_pos hD'))
  simp only [Int.cast_ofNat, Nat.cast_one, div_one] at h1 h2 h4 h5
  rw [← mul_assoc (18 : ℝ), ← mul_assoc (18 : ℝ), ← mul_assoc (18 : ℝ)] at h1
  rw [← mul_assoc (4 : ℝ)] at h2 h4; rw [← mul_assoc (27 : ℝ)] at h5
  dsimp only [evalBenchmarkDiscIv]
  exact ScaledInterval.mem_sub
    (ScaledInterval.mem_sub (ScaledInterval.mem_add (ScaledInterval.mem_sub h1 h2) h3) h4) h5

/-- Positivity of `benchmarkDisc t` on `[(m + 1/4 + alo)π, (m + 1/4 + ahi)π]` from a
kernel-decidable `ScaledInterval` enclosure check. -/
theorem benchmarkDisc_pos_of_shift_iv (m : ℕ)
    (alo_num alo_den ahi_num ahi_den : ℤ)
    (halo_den : 0 < alo_den) (hahi_den : 0 < ahi_den) {t : ℝ}
    (ht1 : ((m : ℝ) + 1 / 4 + (alo_num : ℝ) / (alo_den : ℝ)) * Real.pi ≤ t)
    (ht2 : t ≤ ((m : ℝ) + 1 / 4 + (ahi_num : ℝ) / (ahi_den : ℝ)) * Real.pi)
    (hcheck : (shiftDomainOk m alo_num alo_den ahi_num ahi_den &&
      decide (0 < (evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den).lo)) = true) :
    0 < benchmarkDisc t := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hm := (benchmarkDisc_mem_evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den
    halo_den hahi_den ht1 ht2 hcheck.1).1
  have hpos' : (0 : ℝ) < ((evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den).lo : ℝ) := by
    exact_mod_cast hcheck.2
  have hS' : (0 : ℝ) < (ivScale : ℝ) := Nat.cast_pos.mpr ivScale_pos
  exact lt_of_lt_of_le (div_pos hpos' hS') hm

/-- Negativity of `benchmarkDisc t` on `[(m + 1/4 + alo)π, (m + 1/4 + ahi)π]` from a
kernel-decidable `ScaledInterval` enclosure check. -/
theorem benchmarkDisc_neg_of_shift_iv (m : ℕ)
    (alo_num alo_den ahi_num ahi_den : ℤ)
    (halo_den : 0 < alo_den) (hahi_den : 0 < ahi_den) {t : ℝ}
    (ht1 : ((m : ℝ) + 1 / 4 + (alo_num : ℝ) / (alo_den : ℝ)) * Real.pi ≤ t)
    (ht2 : t ≤ ((m : ℝ) + 1 / 4 + (ahi_num : ℝ) / (ahi_den : ℝ)) * Real.pi)
    (hcheck : (shiftDomainOk m alo_num alo_den ahi_num ahi_den &&
      decide ((evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den).hi < 0)) = true) :
    benchmarkDisc t < 0 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hm := (benchmarkDisc_mem_evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den
    halo_den hahi_den ht1 ht2 hcheck.1).2
  have hneg' : ((evalBenchmarkDiscIv m alo_num alo_den ahi_num ahi_den).hi : ℝ) < 0 := by
    exact_mod_cast hcheck.2
  have hS' : (0 : ℝ) < (ivScale : ℝ) := Nat.cast_pos.mpr ivScale_pos
  exact lt_of_le_of_lt hm (div_neg_of_neg_of_pos hneg' hS')

end Papers.arxiv_2601_10736.Dynamics

end
