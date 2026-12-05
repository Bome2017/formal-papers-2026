module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco Nyandwi, Christian Hägg, Celestin
   Kurujyibwami, Leon Fidele Ruganzu Uwimbabazi, "Voronoi limit measures for iterates of
   constant-coefficient differential operators on rational functions with simple poles",
   arXiv:2604.05189v1, https://arxiv.org/abs/2604.05189. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05189.BogvadHaggPotential

import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Canonical Voronoi Limit Measures, Limit Potentials, and Mass Escape

For a finite pole set $S \subset \mathbb{C}$ and a constant-coefficient differential operator
symbol $q \in \mathbb{C}[X]$ of degree $m = \deg q$ and vanishing order $r = \mathrm{ord}_0(q)$,
this module defines and analyzes the canonical Voronoi limit measure
$\mu_{c,r} = \frac{m(|S| - 1)}{|S|m - r}\,\mu_S$, the limiting logarithmic potential
$\Theta_{m,r}(z) = \frac{m(|S| - 1)}{|S|m - r}\,\Xi_S(z) - \frac{1}{|S|m - r}\log|c_r|$, and the
factorial-renormalized logarithmic potentials $\widehat{\mathcal{L}}_{\mu_n}$ of the iterate
numerators $\widetilde{A}_n$ under standard Lean axioms:

- **Canonical limit measure (`canonicalLimitMeasure`)**: Borel regularity and finiteness,
  specializations to $r = 0$, $r = m$, and $|S| = 1$, exact total mass formulas, subprobability
  bound $\mu_{c,r}(\mathbb{C}) \le 1$, characterization of probability measures ($r = m$,
  equivalently $q(X) = X^{\deg q}$ for monic $q$), escaped-mass identity
  $1 - \mu_{c,r}(\mathbb{C}) = \frac{m - r}{|S|m - r}$, and support containment in $V_S$.
- **Limiting and shifted logarithmic potentials (`limitPotential`, `shiftedLogPotential`,
  `shiftedERealLogPotential`)**: specializations to $c_0 \ne 0$ and $r = m$, continuity,
  plurisubharmonicity on $\mathbb{C}$, and the distributional Riesz identity
  $(2\pi)^{-1} \Delta \Theta_{m,r} = \mu_{c,r}$ (and $(2\pi)^{-1} \Delta \Theta_{m,r} = 0$ for
  $|S| = 1$).

## Main declarations

- `Papers.arxiv_2604_05189.canonicalLimitMeasure`, `Papers.arxiv_2604_05189.limitPotential`,
  `Papers.arxiv_2604_05189.shiftedLogPotential`,
  `Papers.arxiv_2604_05189.shiftedERealLogPotential`.
- `Papers.arxiv_2604_05189.canonicalLimitMeasure_zero_right`,
  `Papers.arxiv_2604_05189.canonicalLimitMeasure_self`,
  `Papers.arxiv_2604_05189.canonicalLimitMeasure_one_card`,
  `Papers.arxiv_2604_05189.canonicalLimitMeasure_univ`,
  `Papers.arxiv_2604_05189.canonicalLimitMeasure_real_univ`,
  `Papers.arxiv_2604_05189.canonicalLimitMeasure_univ_le_one`,
  `Papers.arxiv_2604_05189.isProbabilityMeasure_canonicalLimitMeasure_iff`,
  `Papers.arxiv_2604_05189.escaped_mass_canonicalLimitMeasure`,
  `Papers.arxiv_2604_05189.monic_natTrailingDegree_eq_natDegree_iff`,
  `Papers.arxiv_2604_05189.support_canonicalLimitMeasure_subset_voronoiDiagram`.
- `Papers.arxiv_2604_05189.limitPotential_of_coeff_zero_ne_zero`,
  `Papers.arxiv_2604_05189.limitPotential_X_pow`,
  `Papers.arxiv_2604_05189.shiftedLogPotential_of_coeff_zero_ne_zero`,
  `Papers.arxiv_2604_05189.shiftedLogPotential_of_natTrailingDegree_eq`,
  `Papers.arxiv_2604_05189.continuous_limitPotential`,
  `Papers.arxiv_2604_05189.isPlurisubharmonicOn_limitPotential`,
  `Papers.arxiv_2604_05189.isDistributionalRieszMeasure_limitPotential`,
  `Papers.arxiv_2604_05189.isDistributionalRieszMeasure_limitPotential_of_card_eq_one`.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

- Equation `\eqref{eq:main_limit_measure}` and Remark 20 (`\label{rem:c0}`):
  `canonicalLimitMeasure`, `limitPotential`, `shiftedLogPotential`, `shiftedERealLogPotential`,
  `canonicalLimitMeasure_zero_right`, `canonicalLimitMeasure_self`,
  `canonicalLimitMeasure_one_card`, `canonicalLimitMeasure_univ`,
  `canonicalLimitMeasure_real_univ`, `canonicalLimitMeasure_univ_le_one`,
  `isProbabilityMeasure_canonicalLimitMeasure_iff`, `escaped_mass_canonicalLimitMeasure`,
  `monic_natTrailingDegree_eq_natDegree_iff`,
  `support_canonicalLimitMeasure_subset_voronoiDiagram`, `limitPotential_of_coeff_zero_ne_zero`,
  `limitPotential_X_pow`, `shiftedLogPotential_of_coeff_zero_ne_zero`,
  `shiftedLogPotential_of_natTrailingDegree_eq`, `continuous_limitPotential`,
  `isPlurisubharmonicOn_limitPotential`, `isDistributionalRieszMeasure_limitPotential`,
  `isDistributionalRieszMeasure_limitPotential_of_card_eq_one`.

-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2604_05189

/-! ### Canonical Limit Measure, Limit Potential, Shifted Potentials, and Mass Escape -/

/-- The canonical Voronoi limit measure
$\mu_{c,r} = \frac{m(|S| - 1)}{|S|m - r}\,\mu_S$ on $\mathbb{C}$ associated with a finite pole set
$S \subset \mathbb{C}$, operator order $m \in \mathbb{N}$, and vanishing order $r \in \mathbb{N}$
at the origin. -/
noncomputable def canonicalLimitMeasure (S : Finset ℂ) (m r : ℕ) : MeasureTheory.Measure ℂ :=
  ENNReal.ofReal (((m : ℝ) * ((S.card : ℝ) - 1)) / ((S.card : ℝ) * (m : ℝ) - (r : ℝ))) •
    bogvadHaggMeasure S

/-- Definitional equality for `canonicalLimitMeasure`. -/
theorem canonicalLimitMeasure_def (S : Finset ℂ) (m r : ℕ) :
    canonicalLimitMeasure S m r =
      ENNReal.ofReal (((m : ℝ) * ((S.card : ℝ) - 1)) / ((S.card : ℝ) * (m : ℝ) - (r : ℝ))) •
        bogvadHaggMeasure S := by
  rfl

/-- Every `canonicalLimitMeasure S m r` is a regular Borel measure on $\mathbb{C}$. -/
instance regular_canonicalLimitMeasure (S : Finset ℂ) (m r : ℕ) :
    (canonicalLimitMeasure S m r).Regular := by
  rw [canonicalLimitMeasure_def]
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

/-- Every `canonicalLimitMeasure S m r` is a finite Borel measure on $\mathbb{C}$. -/
instance isFiniteMeasure_canonicalLimitMeasure (S : Finset ℂ) (m r : ℕ) :
    IsFiniteMeasure (canonicalLimitMeasure S m r) := by
  rw [canonicalLimitMeasure_def]
  exact ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- Every `canonicalLimitMeasure S m r` is a locally finite Borel measure on $\mathbb{C}$. -/
instance isLocallyFiniteMeasure_canonicalLimitMeasure (S : Finset ℂ) (m r : ℕ) :
    IsLocallyFiniteMeasure (canonicalLimitMeasure S m r) :=
  inferInstance

/-- The limiting logarithmic potential
$\Theta_{m,r}(z) = \frac{m(|S| - 1)}{|S|m - r}\,\Xi_S(z) - \frac{1}{|S|m - r}\log|c_r|$
associated with a finite pole set $S \subset \mathbb{C}$ and symbol polynomial
$q \in \mathbb{C}[X]$ with $m = \deg q$, $r = \mathrm{ord}_0(q)$, and trailing coefficient $c_r$.
-/
noncomputable def limitPotential (S : Finset ℂ) (q : Polynomial ℂ) (z : ℂ) : ℝ :=
  (((q.natDegree : ℝ) * ((S.card : ℝ) - 1)) /
      ((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))) *
    bogvadHaggPotential S z -
  (((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
    Real.log ‖q.trailingCoeff‖

/-- Definitional equality for `limitPotential`. -/
theorem limitPotential_def (S : Finset ℂ) (q : Polynomial ℂ) (z : ℂ) :
    limitPotential S q z =
      (((q.natDegree : ℝ) * ((S.card : ℝ) - 1)) /
          ((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))) *
        bogvadHaggPotential S z -
      (((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
        Real.log ‖q.trailingCoeff‖ := by
  rfl

/-- Real-valued factorial-renormalized logarithmic potential
$\widehat{\mathcal{L}}_{\mu_n}(z) = \mathcal{L}_{\mu_n}(z) - \frac{\log((mn)!) - \log((rn)!)}{d_n}$
of the $n$-th iterate numerator $\widetilde{A}_n = \mathrm{iterNum}(q, A, B, n)$. -/
noncomputable def shiftedLogPotential (q A B : Polynomial ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  logPotential (iterNum q A B n).zeroCountingMeasure z -
    (Real.log (((q.natDegree * n).factorial : ℝ)) -
      Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
      ((iterNum q A B n).natDegree : ℝ)

/-- Definitional equality for `shiftedLogPotential`. -/
theorem shiftedLogPotential_def (q A B : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    shiftedLogPotential q A B n z =
      logPotential (iterNum q A B n).zeroCountingMeasure z -
        (Real.log (((q.natDegree * n).factorial : ℝ)) -
          Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
          ((iterNum q A B n).natDegree : ℝ) := by
  rfl

/-- Extended-real factorial-renormalized logarithmic potential taking values in $[-\infty, \infty)$
at every point $z \in \mathbb{C}$, including zeros of $\widetilde{A}_n$. -/
noncomputable def shiftedERealLogPotential (q A B : Polynomial ℂ) (n : ℕ) (z : ℂ) : EReal :=
  erealLogPotential (iterNum q A B n).zeroCountingMeasure z -
    (((Real.log (((q.natDegree * n).factorial : ℝ)) -
        Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
        ((iterNum q A B n).natDegree : ℝ) : ℝ) : EReal)

/-- Definitional equality for `shiftedERealLogPotential`. -/
theorem shiftedERealLogPotential_def (q A B : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    shiftedERealLogPotential q A B n z =
      erealLogPotential (iterNum q A B n).zeroCountingMeasure z -
        (((Real.log (((q.natDegree * n).factorial : ℝ)) -
            Real.log (((q.natTrailingDegree * n).factorial : ℝ))) /
            ((iterNum q A B n).natDegree : ℝ) : ℝ) : EReal) := by
  rfl

private lemma bmr_pos {b m r : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (hr : r ≤ m) :
    0 < (b : ℝ) * (m : ℝ) - (r : ℝ) := by
  have hb' : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.2 hb
  have hm' : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hr' : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hr
  nlinarith

private lemma canonicalWeight_nonneg {S : Finset ℂ} (hS : 2 ≤ S.card) {m r : ℕ} (hr : r ≤ m) :
    0 ≤ ((m : ℝ) * ((S.card : ℝ) - 1)) / ((S.card : ℝ) * (m : ℝ) - (r : ℝ)) := by
  have hb' : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
  have hm' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr' : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hr
  exact div_nonneg (by nlinarith) (by nlinarith)

/-- For $m \ge 1$ and $r = 0$, the canonical limit measure reduces to
$\mu_{c,0} = \frac{|S| - 1}{|S|}\,\mu_S$. -/
theorem canonicalLimitMeasure_zero_right (S : Finset ℂ) {m : ℕ} (hm : 1 ≤ m) :
    canonicalLimitMeasure S m 0 =
      ENNReal.ofReal (((S.card : ℝ) - 1) / (S.card : ℝ)) • bogvadHaggMeasure S := by
  rw [canonicalLimitMeasure_def, Nat.cast_zero, sub_zero, mul_comm (S.card : ℝ) (m : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- For $|S| \ge 2$ and $m \ge 1$, the pure-derivative specialization $r = m$ recovers the
Bøgvad–Hägg probability measure $\mu_{c,m} = \mu_S$. -/
theorem canonicalLimitMeasure_self {S : Finset ℂ} (hS : 2 ≤ S.card) {m : ℕ} (hm : 1 ≤ m) :
    canonicalLimitMeasure S m m = bogvadHaggMeasure S := by
  have hden : (S.card : ℝ) * (m : ℝ) - (m : ℝ) = (m : ℝ) * ((S.card : ℝ) - 1) := by ring
  have hpos : 0 < (m : ℝ) * ((S.card : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    nlinarith
  rw [canonicalLimitMeasure_def, hden, div_self hpos.ne', ENNReal.ofReal_one, one_smul]

/-- For a single-pole set ($|S| = 1$), `canonicalLimitMeasure S m r` is the zero measure. -/
theorem canonicalLimitMeasure_one_card {S : Finset ℂ} (hS : S.card = 1) (m r : ℕ) :
    canonicalLimitMeasure S m r = 0 := by
  rw [canonicalLimitMeasure_def, hS, Nat.cast_one, sub_self, mul_zero, zero_div,
    ENNReal.ofReal_zero, zero_smul]

/-- Total `ℝ≥0∞`-valued mass of `canonicalLimitMeasure S m r` on $\mathbb{C}$ when $|S| \ge 2$. -/
theorem canonicalLimitMeasure_univ {S : Finset ℂ} (hS : 2 ≤ S.card) (m r : ℕ) :
    canonicalLimitMeasure S m r Set.univ =
      ENNReal.ofReal (((m : ℝ) * ((S.card : ℝ) - 1)) / ((S.card : ℝ) * (m : ℝ) - (r : ℝ))) := by
  rw [canonicalLimitMeasure_def, smul_apply, bogvadHaggMeasure_univ hS, smul_eq_mul, mul_one]

/-- Real-valued total mass `(canonicalLimitMeasure S m r).real Set.univ` when $|S| \ge 2$,
$m \ge 1$, and $r \le m$. -/
theorem canonicalLimitMeasure_real_univ {S : Finset ℂ} (hS : 2 ≤ S.card) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) :
    (canonicalLimitMeasure S m r).real Set.univ =
      ((m : ℝ) * ((S.card : ℝ) - 1)) / ((S.card : ℝ) * (m : ℝ) - (r : ℝ)) := by
  have hden : 0 < (S.card : ℝ) * (m : ℝ) - (r : ℝ) := bmr_pos hS hm hr
  have hb' : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
  rw [Measure.real, canonicalLimitMeasure_univ hS m r,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg m) (by linarith)) hden.le)]

/-- Subprobability bound: for $|S| \ge 2$, $m \ge 1$, and $r \le m$,
`canonicalLimitMeasure S m r Set.univ ≤ 1`. -/
theorem canonicalLimitMeasure_univ_le_one {S : Finset ℂ} (hS : 2 ≤ S.card) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) :
    canonicalLimitMeasure S m r Set.univ ≤ 1 := by
  have hden : 0 < (S.card : ℝ) * (m : ℝ) - (r : ℝ) := bmr_pos hS hm hr
  have hr' : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hr
  rw [canonicalLimitMeasure_univ hS m r, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((div_le_one hden).2 (by linarith))

/-- For $|S| \ge 2$, $m \ge 1$, and $r \le m$, `canonicalLimitMeasure S m r` is a probability
measure on $\mathbb{C}$ if and only if $r = m$. -/
theorem isProbabilityMeasure_canonicalLimitMeasure_iff {S : Finset ℂ} (hS : 2 ≤ S.card) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) :
    IsProbabilityMeasure (canonicalLimitMeasure S m r) ↔ r = m := by
  refine ⟨fun hprob ↦ ?_, fun hrm ↦ ?_⟩
  · have hden : 0 < (S.card : ℝ) * (m : ℝ) - (r : ℝ) := bmr_pos hS hm hr
    have htr := congrArg ENNReal.toReal (canonicalLimitMeasure_univ hS m r ▸ hprob.measure_univ)
    rw [ENNReal.toReal_ofReal (canonicalWeight_nonneg hS hr), ENNReal.toReal_one,
      div_eq_one_iff_eq hden.ne'] at htr
    exact Nat.cast_injective (by linarith : (r : ℝ) = (m : ℝ))
  · rw [hrm, canonicalLimitMeasure_self hS hm]
    exact isProbabilityMeasure_bogvadHaggMeasure hS

/-- Escaped-mass identity: for $|S| \ge 2$, $m \ge 1$, and $r \le m$, the mass escaping to infinity
equals $1 - \mu_{c,r}(\mathbb{C}) = \frac{m - r}{|S|m - r}$. -/
theorem escaped_mass_canonicalLimitMeasure {S : Finset ℂ} (hS : 2 ≤ S.card) {m r : ℕ}
    (hm : 1 ≤ m) (hr : r ≤ m) :
    1 - (canonicalLimitMeasure S m r).real Set.univ =
      ((m : ℝ) - (r : ℝ)) / ((S.card : ℝ) * (m : ℝ) - (r : ℝ)) := by
  rw [canonicalLimitMeasure_real_univ hS hm hr, one_sub_div (bmr_pos hS hm hr).ne']
  congr 1
  ring

/-- A monic polynomial $q \in \mathbb{C}[X]$ satisfies $\mathrm{ord}_0(q) = \deg q$ if and only if
$q(X) = X^{\deg q}$ (corresponding to the pure derivative operator $P(D) = D^m$). -/
theorem monic_natTrailingDegree_eq_natDegree_iff {q : Polynomial ℂ} (hq : q.Monic) :
    q.natTrailingDegree = q.natDegree ↔ q = Polynomial.X ^ q.natDegree := by
  refine ⟨fun htr ↦ ?_, fun hq_eq ↦ by conv_lhs => rw [hq_eq]; exact natTrailingDegree_X_pow _⟩
  ext k
  rcases lt_trichotomy k q.natDegree with hlt | rfl | hgt
  · rw [coeff_eq_zero_of_lt_natTrailingDegree (htr.symm ▸ hlt), coeff_X_pow,
      ite_eq_right_iff.2 fun h ↦ absurd h hlt.ne]
  · rw [← leadingCoeff, hq.leadingCoeff, coeff_X_pow_self]
  · rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_X_pow,
      ite_eq_right_iff.2 fun h ↦ absurd h hgt.ne']

/-- For $|S| \ge 2$, the topological support of `canonicalLimitMeasure S m r` is contained in the
Voronoi diagram $V_S$. -/
theorem support_canonicalLimitMeasure_subset_voronoiDiagram {S : Finset ℂ} (hS : 2 ≤ S.card)
    (m r : ℕ) :
    (canonicalLimitMeasure S m r).support ⊆ voronoiDiagram S := by
  refine Measure.support_subset_of_isClosed (isClosed_voronoiDiagram S) ?_
  rw [mem_ae_iff, canonicalLimitMeasure_def, smul_apply,
    bogvadHaggMeasure_compl_voronoiDiagram_eq_zero hS, smul_zero]

/-- When $m = \deg q \ge 1$ and $c_0 = q(0) \ne 0$, the limit potential specializes to
$\Theta_{m,0}(z) = \frac{|S| - 1}{|S|}\,\Xi_S(z) - \frac{1}{m|S|}\log|c_0|$. -/
theorem limitPotential_of_coeff_zero_ne_zero (S : Finset ℂ) {q : Polynomial ℂ}
    (hm : 1 ≤ q.natDegree) (hc₀ : q.coeff 0 ≠ 0) (z : ℂ) :
    limitPotential S q z =
      (((S.card : ℝ) - 1) / (S.card : ℝ)) * bogvadHaggPotential S z -
        ((q.natDegree : ℝ) * (S.card : ℝ))⁻¹ * Real.log ‖q.coeff 0‖ := by
  rw [limitPotential_def, Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hc₀),
    trailingCoeff_eq_coeff_zero hc₀, Nat.cast_zero, sub_zero,
    mul_comm (S.card : ℝ) (q.natDegree : ℝ),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- For $|S| \ge 2$ and $m \ge 1$, the pure-derivative symbol $q(X) = X^m$ satisfies
`limitPotential S (X ^ m) z = bogvadHaggPotential S z`. -/
theorem limitPotential_X_pow {S : Finset ℂ} (hS : 2 ≤ S.card) {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    limitPotential S (Polynomial.X ^ m) z = bogvadHaggPotential S z := by
  have htc : (X ^ m : ℂ[X]).trailingCoeff = 1 := by
    rw [trailingCoeff, natTrailingDegree_X_pow, coeff_X_pow_self]
  have hden : (S.card : ℝ) * (m : ℝ) - (m : ℝ) = (m : ℝ) * ((S.card : ℝ) - 1) := by ring
  have hpos : 0 < (m : ℝ) * ((S.card : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    nlinarith
  rw [limitPotential_def, natDegree_X_pow, natTrailingDegree_X_pow, htc, norm_one, Real.log_one,
    mul_zero, sub_zero, hden, div_self hpos.ne', one_mul]

/-- When $q(0) \ne 0$, the factorial shift in `shiftedLogPotential q A B n z` simplifies to
$\log((mn)!) / d_n$. -/
theorem shiftedLogPotential_of_coeff_zero_ne_zero {q : Polynomial ℂ} (hc₀ : q.coeff 0 ≠ 0)
    (A B : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    shiftedLogPotential q A B n z =
      logPotential (iterNum q A B n).zeroCountingMeasure z -
        Real.log (((q.natDegree * n).factorial : ℝ)) / ((iterNum q A B n).natDegree : ℝ) := by
  rw [shiftedLogPotential_def, Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hc₀),
    zero_mul, Nat.factorial_zero, Nat.cast_one, Real.log_one, sub_zero]

/-- When $\mathrm{ord}_0(q) = \deg q$, the factorial shift in `shiftedLogPotential` vanishes
identically. -/
theorem shiftedLogPotential_of_natTrailingDegree_eq {q : Polynomial ℂ}
    (hr : q.natTrailingDegree = q.natDegree) (A B : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    shiftedLogPotential q A B n z = logPotential (iterNum q A B n).zeroCountingMeasure z := by
  rw [shiftedLogPotential_def, hr, sub_self, zero_div, sub_zero]

/-- The limiting potential `limitPotential S q` is continuous on all of $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_limitPotential (S : Finset ℂ) (q : Polynomial ℂ) :
    Continuous (limitPotential S q) := by
  rw [funext (limitPotential_def S q)]
  exact (continuous_const.mul (continuous_bogvadHaggPotential S)).sub continuous_const

/-- Whenever $|S| \ge 2$, the limiting potential `limitPotential S q` is plurisubharmonic
(subharmonic) on $\mathbb{C}$. -/
theorem isPlurisubharmonicOn_limitPotential {S : Finset ℂ} (hS : 2 ≤ S.card) (q : Polynomial ℂ) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (limitPotential S q z : EReal)) Set.univ := by
  have hc₁_nn := canonicalWeight_nonneg hS (natTrailingDegree_le_natDegree q)
  let c₂ : ℝ := (((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
    Real.log ‖q.trailingCoeff‖
  refine (((isPlurisubharmonicOn_bogvadHaggPotential hS).const_mul hc₁_nn).add
    (Complex.isPlurisubharmonicOn_coe_const (-c₂) Set.univ)).congr fun z _ ↦ ?_
  dsimp only [Pi.add_apply]
  rw [← EReal.coe_mul, ← EReal.coe_add, limitPotential_def]
  exact congrArg Real.toEReal (by ring)

/-- Distributional Riesz measure identity $(2\pi)^{-1} \Delta \Theta_{m,r} = \mu_{c,r}$ whenever
$|S| \ge 2$. -/
theorem isDistributionalRieszMeasure_limitPotential {S : Finset ℂ} (hS : 2 ≤ S.card)
    (q : Polynomial ℂ) :
    IsDistributionalRieszMeasure (limitPotential S q)
      (canonicalLimitMeasure S q.natDegree q.natTrailingDegree) := by
  rw [isDistributionalRieszMeasure_iff]
  refine ⟨(continuous_limitPotential S q).locallyIntegrable, inferInstance, fun φ ↦ ?_⟩
  set c₁ : ℝ := (((q.natDegree : ℝ) * ((S.card : ℝ) - 1)) /
    ((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ)))
  set c₂ : ℝ := (((S.card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
    Real.log ‖q.trailingCoeff‖
  have hc₁_nn : 0 ≤ c₁ := canonicalWeight_nonneg hS (Polynomial.natTrailingDegree_le_natDegree q)
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hΔc : HasCompactSupport (Δ (φ : ℂ → ℝ)) := φ.hasCompactSupport.laplacian
  have hΔ_cont : Continuous (Δ (φ : ℂ → ℝ)) := hφ2.continuous_laplacian
  have hint_BH : Integrable (fun z ↦ (c₁ * bogvadHaggPotential S z) * Δ (φ : ℂ → ℝ) z) volume := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      ((locallyIntegrable_bogvadHaggPotential S).smul c₁).integrable_smul_right_of_hasCompactSupport
        hΔ_cont hΔc
  have hint_c₂ : Integrable (fun z ↦ c₂ * Δ (φ : ℂ → ℝ) z) volume :=
    (hΔ_cont.integrable_of_hasCompactSupport hΔc).const_mul c₂
  have hc₂_zero : ∫ z, c₂ * Δ (φ : ℂ → ℝ) z = 0 := by
    rw [integral_const_mul,
      TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hφ2 φ.hasCompactSupport, mul_zero]
  have heq : (fun z ↦ limitPotential S q z * Δ (φ : ℂ → ℝ) z) =
      fun z ↦ (c₁ * bogvadHaggPotential S z) * Δ (φ : ℂ → ℝ) z - c₂ * Δ (φ : ℂ → ℝ) z := by
    ext z; rw [limitPotential_def, sub_mul]
  have hmul_assoc : (fun z ↦ (c₁ * bogvadHaggPotential S z) * Δ (φ : ℂ → ℝ) z) =
      fun z ↦ c₁ * (bogvadHaggPotential S z * Δ (φ : ℂ → ℝ) z) :=
    funext fun _ ↦ mul_assoc _ _ _
  rw [heq, integral_sub hint_BH hint_c₂, hc₂_zero, sub_zero, hmul_assoc, integral_const_mul,
    ← mul_left_comm, integral_bogvadHaggPotential_mul_laplacian hS φ, canonicalLimitMeasure_def,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hc₁_nn]

/-- For a single-pole set ($|S| = 1$), `limitPotential S q` is constant and its distributional
Riesz measure is `0`. -/
theorem isDistributionalRieszMeasure_limitPotential_of_card_eq_one {S : Finset ℂ}
    (hS : S.card = 1) (q : Polynomial ℂ) :
    IsDistributionalRieszMeasure (limitPotential S q) 0 := by
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hS
  rw [isDistributionalRieszMeasure_iff]
  refine ⟨(continuous_limitPotential {w} q).locallyIntegrable, inferInstance, fun φ ↦ ?_⟩
  set c₂ : ℝ :=
    ((((({w} : Finset ℂ).card : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))⁻¹) *
      Real.log ‖q.trailingCoeff‖)
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have heq : (fun z ↦ limitPotential {w} q z * Δ (φ : ℂ → ℝ) z) =
      fun z ↦ (-c₂) * Δ (φ : ℂ → ℝ) z := by
    ext z; rw [limitPotential_def, bogvadHaggPotential_singleton, mul_zero, zero_sub]
  rw [heq, integral_const_mul,
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hφ2 φ.hasCompactSupport, mul_zero,
    mul_zero, integral_zero_measure]

end Papers.arxiv_2604_05189

end
