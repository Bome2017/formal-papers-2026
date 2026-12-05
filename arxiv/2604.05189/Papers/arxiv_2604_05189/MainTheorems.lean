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

public import Papers.arxiv_2604_05189.AsymptoticEngine

/-!
# Main Limit Theorems for Differential Operator Iterates on Simple-Pole Rational Functions

For a reduced rational function $h(z) = A(z)/B(z)$ with monic separable denominator $B$ of degree
$b \ge 2$ and a monic constant-coefficient differential operator $P(D) = q(D)$ of order
$m = \deg q \ge 1$ and vanishing order $r = \mathrm{ord}_0(q) \in \{0, \dots, m\}$, this module
formalizes the main Voronoi limit theorems and zero-free compact-set corollaries of
`arXiv:2604.05189v1` under standard Lean axioms:

- **The case $r = 0$ ($c_0 = q(0) \ne 0$)**: local $L^1(\mathbb{C})$ convergence of the shifted
  logarithmic potentials to $\Theta_{m,0}(z) = \frac{b-1}{b}\Xi_S(z) - \frac{1}{mb}\log|c_0|$,
  divergence of the unshifted potentials off $V_S \cup S$, vague convergence of $\mu_n$ to
  $\mu_{c,0} = \frac{b-1}{b}\mu_S$ supported on $V_S$ (`theorem_r_eq_zero`), and the vanishing
  zero-proportion corollary away from $V_S$ (`corollary_away_from_voronoi_r_eq_zero`).
- **The case $r \ge 1$ ($c_0 = 0$)**: local $L^1(\mathbb{C})$ convergence of the shifted
  logarithmic potentials to $\Theta_{m,r}$, divergence of unshifted potentials when $r < m$, vague
  convergence of $\mu_n$ to $\mu_{c,r} = \frac{m(b-1)}{bm - r}\mu_S$ supported on $V_S$ in both the
  proper case (`theorem_r_pos`) and without properness (`theorem_r_pos_general`), the pure
  derivative specialization $P(D) = D^m$ (`iterNum_X_pow`, `theorem_pure_deriv_iterate`), and the
  zero-free compact-set corollaries (`corollary_away_from_voronoi_r_pos`,
  `corollary_away_from_voronoi_r_pos_general`).

## Main declarations

- `Papers.arxiv_2604_05189.tendstoL1Loc_r_eq_zero`,
  `Papers.arxiv_2604_05189.tendsto_logPotential_atTop_r_eq_zero`,
  `Papers.arxiv_2604_05189.tendstoVaguely_r_eq_zero`,
  `Papers.arxiv_2604_05189.theorem_r_eq_zero`,
  `Papers.arxiv_2604_05189.corollary_away_from_voronoi_r_eq_zero`.
- `Papers.arxiv_2604_05189.tendstoL1Loc_r_pos`,
  `Papers.arxiv_2604_05189.tendsto_logPotential_atTop_r_pos`,
  `Papers.arxiv_2604_05189.tendstoVaguely_r_pos`,
  `Papers.arxiv_2604_05189.theorem_r_pos_general`,
  `Papers.arxiv_2604_05189.theorem_r_pos`,
  `Papers.arxiv_2604_05189.iterNum_X_pow`,
  `Papers.arxiv_2604_05189.theorem_pure_deriv_iterate`,
  `Papers.arxiv_2604_05189.corollary_away_from_voronoi_r_pos`,
  `Papers.arxiv_2604_05189.corollary_away_from_voronoi_r_pos_general`.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`).

- Section 4.4, Theorem 13 (`\label{thr5:mainm}`): `tendstoL1Loc_r_eq_zero`,
  `tendsto_logPotential_atTop_r_eq_zero`, `tendstoVaguely_r_eq_zero`, `theorem_r_eq_zero`.
- Section 4.4, Corollary 15 (`\label{cor:away_from_V}`):
  `corollary_away_from_voronoi_r_eq_zero`.
- Section 5.3, Theorem 18 (`\label{thr:r_positive}`): `tendstoL1Loc_r_pos`,
  `tendsto_logPotential_atTop_r_pos`, `tendstoVaguely_r_pos`, `theorem_r_pos_general`,
  `theorem_r_pos`, `iterNum_X_pow`, `theorem_pure_deriv_iterate`.
- Section 5.3, Corollary 19 (`\label{cor:away_from_V_r}`):
  `corollary_away_from_voronoi_r_pos`, `corollary_away_from_voronoi_r_pos_general`.

-/

public section

open Filter MeasureTheory Metric Polynomial Set
open scoped Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2604_05189

private lemma bmr_nat_pos {b m r : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (hr : r ≤ m) :
    0 < b * m - r :=
  Nat.sub_pos_of_lt (by nlinarith)

/-! ### 1. Main Theorem and Corollary for $c_0 \ne 0$ ($r = 0$) -/

/-- Local $L^1(\mathbb{C})$ convergence of the factorial-renormalized logarithmic potentials in
the nonvanishing constant-term case $c_0 = q(0) \ne 0$. -/
theorem tendstoL1Loc_r_eq_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B) (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hc₀ : q.coeff 0 ≠ 0) :
    TendstoL1Loc
      (fun n z ↦ logPotential (iterNum q A B n).zeroCountingMeasure z -
        Real.log (((q.natDegree * n).factorial : ℝ)) / ((iterNum q A B n).natDegree : ℝ))
      (fun z ↦ (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) *
        bogvadHaggPotential (poleSet B) z -
        ((q.natDegree : ℝ) * (B.natDegree : ℝ))⁻¹ * Real.log ‖q.coeff 0‖) := by
  have hr0 : q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hc₀)
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    bmr_nat_pos hB_deg hm (hr0 ▸ Nat.zero_le _)
  have hl1 := (tendstoL1Loc_shiftedLogPotential hcop hB_monic hB_sep (by omega) hq hm
    (Or.inl hr0) hbmr).1
  have hseq_eq : (fun n z ↦ logPotential (iterNum q A B n).zeroCountingMeasure z -
        Real.log (((q.natDegree * n).factorial : ℝ)) / ((iterNum q A B n).natDegree : ℝ)) =
      shiftedLogPotential q A B :=
    funext fun n ↦ funext fun z ↦ (shiftedLogPotential_of_coeff_zero_ne_zero hc₀ A B n z).symm
  have hlim_eq : (fun z ↦ (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) *
        bogvadHaggPotential (poleSet B) z -
        ((q.natDegree : ℝ) * (B.natDegree : ℝ))⁻¹ * Real.log ‖q.coeff 0‖) =
      limitPotential (poleSet B) q := by
    ext z
    rw [limitPotential_of_coeff_zero_ne_zero (poleSet B) hm hc₀ z,
      card_poleSet_eq_natDegree hB_monic hB_sep]
  rwa [hseq_eq, hlim_eq]

/-- Pointwise divergence of the unshifted logarithmic potentials off $V_S \cup S$ when
$c_0 = q(0) \ne 0$. -/
theorem tendsto_logPotential_atTop_r_eq_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hc₀ : q.coeff 0 ≠ 0) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z) atTop atTop ∧
      Tendsto (fun n ↦ erealLogPotential (iterNum q A B n).zeroCountingMeasure z) atTop
        (nhds ⊤) := by
  have hr0 : q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hc₀)
  exact tendsto_logPotential_iterNum_atTop hcop hB_monic hB_sep (by omega) hq hm (Or.inl hr0)
    (by omega) hz

/-- Vague convergence of the zero-counting measures to
$\frac{b - 1}{b}\,\mu_S$ when $c_0 = q(0) \ne 0$. -/
theorem tendstoVaguely_r_eq_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hc₀ : q.coeff 0 ≠ 0) :
    MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
      (ENNReal.ofReal (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) •
        bogvadHaggMeasure (poleSet B)) := by
  have hr0 : q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hc₀)
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    bmr_nat_pos hB_deg hm (hr0 ▸ Nat.zero_le _)
  have hv := tendstoVaguely_zeroCountingMeasure_iterNum hcop hB_monic hB_sep (by omega) hq hm
    (Or.inl hr0) hbmr
  rwa [hr0, canonicalLimitMeasure_zero_right (poleSet B) hm,
    card_poleSet_eq_natDegree hB_monic hB_sep] at hv

/-- Main asymptotic theorem in the nonvanishing constant-term case ($c_0 = q(0) \ne 0$): for a
reduced rational function $h = A/B$ with monic separable denominator $B$ of degree $b \ge 2$ and a
monic constant-coefficient differential operator $P(D) = q(D)$ of order $m \ge 1$ with
$c_0 = q(0) \ne 0$, the iterate numerators $\widetilde{A}_n$ have degree $d_n = a + n b m$,
their factorial-shifted logarithmic potentials converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to
$\Theta_{m,0}(z) = \frac{b - 1}{b}\,\Xi_S(z) - \frac{1}{mb}\log|c_0|$, the unshifted potentials
diverge to $+\infty$ off $V_S \cup S$, and the zero-counting measures converge vaguely on
$\mathbb{C}$ to the canonical subprobability measure $\mu_{c,0} = \frac{b - 1}{b}\,\mu_S$
supported on $V_S$ of total mass $(b - 1)/b$. -/
theorem theorem_r_eq_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B) (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hc₀ : q.coeff 0 ≠ 0) :
    (∀ n, (iterNum q A B n).natDegree = A.natDegree + n * (B.natDegree * q.natDegree)) ∧
      TendstoL1Loc
        (fun n z ↦ logPotential (iterNum q A B n).zeroCountingMeasure z -
          Real.log (((q.natDegree * n).factorial : ℝ)) / ((iterNum q A B n).natDegree : ℝ))
        (fun z ↦ (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) *
          bogvadHaggPotential (poleSet B) z -
          ((q.natDegree : ℝ) * (B.natDegree : ℝ))⁻¹ * Real.log ‖q.coeff 0‖) ∧
      TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) ∧
      TendstoL1LocEReal (shiftedERealLogPotential q A B) (limitPotential (poleSet B) q) ∧
      (∀ z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ),
        Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z) atTop atTop ∧
          Tendsto (fun n ↦ erealLogPotential (iterNum q A B n).zeroCountingMeasure z) atTop
            (nhds ⊤)) ∧
      MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
        (ENNReal.ofReal (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) •
          bogvadHaggMeasure (poleSet B)) ∧
      (ENNReal.ofReal (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) •
        bogvadHaggMeasure (poleSet B)).support ⊆ voronoiDiagram (poleSet B) ∧
      (ENNReal.ofReal (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) •
        bogvadHaggMeasure (poleSet B)) Set.univ =
        ENNReal.ofReal (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) := by
  have hr0 : q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hc₀)
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    bmr_nat_pos hB_deg hm (hr0 ▸ Nat.zero_le _)
  have hcard : (poleSet B).card = B.natDegree := card_poleSet_eq_natDegree hB_monic hB_sep
  have hS2 : 2 ≤ (poleSet B).card := hcard.symm ▸ hB_deg
  have hl1_pair := tendstoL1Loc_shiftedLogPotential hcop hB_monic hB_sep (by omega) hq hm
    (Or.inl hr0) hbmr
  have hmeas_eq : canonicalLimitMeasure (poleSet B) q.natDegree 0 =
      ENNReal.ofReal (((B.natDegree : ℝ) - 1) / (B.natDegree : ℝ)) •
        bogvadHaggMeasure (poleSet B) := by
    rw [canonicalLimitMeasure_zero_right (poleSet B) hm, hcard]
  refine ⟨fun n ↦ ?_, tendstoL1Loc_r_eq_zero hcop hB_monic hB_sep hB_deg hq hm hc₀,
    hl1_pair.1, hl1_pair.2,
    fun z hz ↦ tendsto_logPotential_atTop_r_eq_zero hcop hB_monic hB_sep hB_deg hq hm hc₀ hz,
    tendstoVaguely_r_eq_zero hcop hB_monic hB_sep hB_deg hq hm hc₀, ?_, ?_⟩
  · simpa only [hr0, Nat.sub_zero] using
      natDegree_iterNum hq.ne_zero hcop hB_monic (by omega) (Or.inl hr0) n
  · rw [← hmeas_eq]
    exact support_canonicalLimitMeasure_subset_voronoiDiagram hS2 q.natDegree 0
  · rw [smul_apply, bogvadHaggMeasure_univ hS2, smul_eq_mul, mul_one]

/-- Zero-free compact sets away from the Voronoi diagram ($c_0 \ne 0$): for any compact subset
$K \subset \mathbb{C}$ disjoint from $V_S$, the zero-counting measure $\mu_n(K)$ tends to $0$ and
the number of zeros of $\widetilde{A}_n$ in $K$ is $o(d_n)$ as $n \to \infty$. -/
theorem corollary_away_from_voronoi_r_eq_zero {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hc₀ : q.coeff 0 ≠ 0) {K : Set ℂ} (hK : IsCompact K)
    (hKV : Disjoint K (voronoiDiagram (poleSet B))) :
    Tendsto (fun n ↦ (iterNum q A B n).zeroCountingMeasure K) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (iterNum q A B n).zeroCountingMeasure.real K) atTop (nhds 0) ∧
      ∀ [DecidablePred (· ∈ K)],
        Tendsto
          (fun n ↦
            (Multiset.countP (· ∈ K) (iterNum q A B n).roots : ℝ) /
              ((iterNum q A B n).natDegree : ℝ))
          atTop (nhds 0) := by
  have hr0 : q.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hc₀)
  have hbmr : 0 < B.natDegree * q.natDegree - q.natTrailingDegree :=
    bmr_nat_pos hB_deg hm (hr0 ▸ Nat.zero_le _)
  have hS2 : 2 ≤ (poleSet B).card :=
    (card_poleSet_eq_natDegree hB_monic hB_sep).symm ▸ hB_deg
  exact away_from_voronoi_of_tendstoVaguely
    (support_canonicalLimitMeasure_subset_voronoiDiagram hS2 q.natDegree q.natTrailingDegree)
    (tendstoVaguely_zeroCountingMeasure_iterNum hcop hB_monic hB_sep (by omega) hq hm
      (Or.inl hr0) hbmr) hK hKV

/-! ### 2. Main Theorem and Corollary for $r = \mathrm{ord}_0(q) \ge 1$ -/

/-- Local $L^1(\mathbb{C})$ convergence of the factorial-shifted logarithmic potentials for a
proper reduced rational function. -/
theorem tendstoL1Loc_r_pos {A B q : Polynomial ℂ} (hcop : IsCoprime A B) (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hab : A.natDegree < B.natDegree)
    (hq : q.Monic) (hm : 1 ≤ q.natDegree) :
    TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) ∧
      TendstoL1LocEReal (shiftedERealLogPotential q A B) (limitPotential (poleSet B) q) :=
  tendstoL1Loc_shiftedLogPotential hcop hB_monic hB_sep (by omega) hq hm (Or.inr hab)
    (bmr_nat_pos hB_deg hm (Polynomial.natTrailingDegree_le_natDegree q))

/-- Pointwise divergence of the unshifted logarithmic potentials off $V_S \cup S$ in the proper
case when $r < m$. -/
theorem tendsto_logPotential_atTop_r_pos {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree)
    (hab : A.natDegree < B.natDegree) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hr_lt : q.natTrailingDegree < q.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z) atTop atTop ∧
      Tendsto (fun n ↦ erealLogPotential (iterNum q A B n).zeroCountingMeasure z) atTop
        (nhds ⊤) :=
  tendsto_logPotential_iterNum_atTop hcop hB_monic hB_sep (by omega) hq hm (Or.inr hab) hr_lt hz

/-- Vague convergence of the zero-counting measures to
$\mu_{c,r} = \frac{m(b - 1)}{bm - r}\,\mu_S$ in the proper case. -/
theorem tendstoVaguely_r_pos {A B q : Polynomial ℂ} (hcop : IsCoprime A B) (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hab : A.natDegree < B.natDegree)
    (hq : q.Monic) (hm : 1 ≤ q.natDegree) :
    MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
      (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree) :=
  tendstoVaguely_zeroCountingMeasure_iterNum hcop hB_monic hB_sep (by omega) hq hm (Or.inr hab)
    (bmr_nat_pos hB_deg hm (Polynomial.natTrailingDegree_le_natDegree q))

/-- General asymptotic theorem for $r = \mathrm{ord}_0(q) \ge 1$ without assuming properness of
$h = A/B$: by Euclidean reduction $A = Q B + (A \%_m B)$, the polynomial part $Q$ is annihilated
for all $n$ with $\deg Q < r n$, so local $L^1(\mathbb{C})$ convergence of
`shiftedLogPotential q A B`, divergence of unshifted potentials when $r < m$, and vague
convergence of `(iterNum q A B n).zeroCountingMeasure` to $\mu_{c,r}$ hold for arbitrary reduced
$h = A/B$. -/
theorem theorem_r_pos_general {A B q : Polynomial ℂ} (hcop : IsCoprime A B) (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hr : 1 ≤ q.natTrailingDegree) :
    (∀ᶠ n in atTop, (iterNum q A B n).natDegree =
        (A %ₘ B).natDegree + n * (B.natDegree * q.natDegree - q.natTrailingDegree)) ∧
      TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) ∧
      TendstoL1LocEReal (shiftedERealLogPotential q A B) (limitPotential (poleSet B) q) ∧
      (q.natTrailingDegree < q.natDegree →
        ∀ z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ),
          Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z) atTop atTop ∧
            Tendsto (fun n ↦ erealLogPotential (iterNum q A B n).zeroCountingMeasure z) atTop
              (nhds ⊤)) ∧
      MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
        (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree) ∧
      (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree).support ⊆
        voronoiDiagram (poleSet B) ∧
      canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree Set.univ =
        ENNReal.ofReal
          (((q.natDegree : ℝ) * ((B.natDegree : ℝ) - 1)) /
            ((B.natDegree : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))) := by
  let R : Polynomial ℂ := A %ₘ B
  have hcopR : IsCoprime R B := isCoprime_modByMonic hcop
  have habR : R.natDegree < B.natDegree := natDegree_modByMonic_lt A hB_monic (by omega)
  have hev_iter : ∀ᶠ n : ℕ in atTop, iterNum q A B n = iterNum q R B n := by
    filter_upwards [eventually_ge_atTop ((A /ₘ B).natDegree + 1)] with n hn
    exact iterNum_eq_modByMonic hB_monic hq.ne_zero (by nlinarith)
  have htr := transfer_asymptotics_of_eventually_iterNum_eq hev_iter
    (tendstoL1Loc_r_pos hcopR hB_monic hB_sep hB_deg habR hq hm).1
    (tendstoVaguely_r_pos hcopR hB_monic hB_sep hB_deg habR hq hm)
  have hcard : (poleSet B).card = B.natDegree := card_poleSet_eq_natDegree hB_monic hB_sep
  have hS2 : 2 ≤ (poleSet B).card := hcard.symm ▸ hB_deg
  refine ⟨?_, htr.1, htr.2.1, fun hr_lt z hz ↦ ?_, htr.2.2,
    support_canonicalLimitMeasure_subset_voronoiDiagram hS2 q.natDegree q.natTrailingDegree, ?_⟩
  · filter_upwards [hev_iter] with n hn
    rw [hn, natDegree_iterNum hq.ne_zero hcopR hB_monic (by omega) (Or.inr habR) n]
  · obtain ⟨hd1, hd2⟩ :=
      tendsto_logPotential_atTop_r_pos hcopR hB_monic hB_sep hB_deg habR hq hm hr_lt hz
    exact ⟨hd1.congr' (by filter_upwards [hev_iter] with n hn; rw [hn]),
      hd2.congr' (by filter_upwards [hev_iter] with n hn; rw [hn])⟩
  · rw [canonicalLimitMeasure_univ hS2 q.natDegree q.natTrailingDegree, hcard]

/-- Main asymptotic theorem in the proper vanishing-constant-term case
($r = \mathrm{ord}_0(q) \ge 1$ and $\deg A < \deg B$): the iterate numerators $\widetilde{A}_n$
have degree $d_n = a + n(bm - r)$, their factorial-shifted logarithmic potentials converge in
$L^1_{\mathrm{loc}}(\mathbb{C})$ to $\Theta_{m,r}$, the unshifted potentials diverge to $+\infty$
off $V_S \cup S$ whenever $r < m$, and the zero-counting measures converge vaguely on
$\mathbb{C}$ to $\mu_{c,r} = \frac{m(b - 1)}{bm - r}\,\mu_S$ supported on $V_S$ with total mass
$\frac{m(b - 1)}{bm - r}$. -/
theorem theorem_r_pos {A B q : Polynomial ℂ} (hcop : IsCoprime A B) (hB_monic : B.Monic)
    (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hab : A.natDegree < B.natDegree)
    (hq : q.Monic) (hm : 1 ≤ q.natDegree) (hr : 1 ≤ q.natTrailingDegree) :
    (∀ n, (iterNum q A B n).natDegree =
        A.natDegree + n * (B.natDegree * q.natDegree - q.natTrailingDegree)) ∧
      TendstoL1Loc (shiftedLogPotential q A B) (limitPotential (poleSet B) q) ∧
      TendstoL1LocEReal (shiftedERealLogPotential q A B) (limitPotential (poleSet B) q) ∧
      (q.natTrailingDegree < q.natDegree →
        ∀ z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ),
          Tendsto (fun n ↦ logPotential (iterNum q A B n).zeroCountingMeasure z) atTop atTop ∧
            Tendsto (fun n ↦ erealLogPotential (iterNum q A B n).zeroCountingMeasure z) atTop
              (nhds ⊤)) ∧
      MeasureTheory.TendstoVaguely (fun n ↦ (iterNum q A B n).zeroCountingMeasure) Filter.atTop
        (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree) ∧
      (canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree).support ⊆
        voronoiDiagram (poleSet B) ∧
      canonicalLimitMeasure (poleSet B) q.natDegree q.natTrailingDegree Set.univ =
        ENNReal.ofReal
          (((q.natDegree : ℝ) * ((B.natDegree : ℝ) - 1)) /
            ((B.natDegree : ℝ) * (q.natDegree : ℝ) - (q.natTrailingDegree : ℝ))) :=
  ⟨fun n ↦ natDegree_iterNum hq.ne_zero hcop hB_monic (by omega) (Or.inr hab) n,
    (theorem_r_pos_general hcop hB_monic hB_sep hB_deg hq hm hr).2⟩

/-- For the pure-derivative symbol $q(X) = X^m$, the iterate numerator `iterNum (X ^ m) A B n`
coincides with the $(mn)$-th derivative numerator `derivNum A B (m * n)`. -/
theorem iterNum_X_pow (A B : Polynomial ℂ) (m n : ℕ) :
    iterNum (Polynomial.X ^ m) A B n = derivNum A B (m * n) := by
  rw [iterNum_def, Polynomial.natDegree_X_pow, ← pow_mul, Finset.sum_eq_single (m * n)]
  · rw [Polynomial.coeff_X_pow_self, map_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  · intro k _ hne
    rw [Polynomial.coeff_X_pow, ite_eq_right hne, map_zero, zero_mul, zero_mul]
  · exact fun hmem ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_self (m * n))) hmem

/-- Pure-derivative iterate specialization ($P(D) = D^m$, $r = m \ge 1$) for arbitrary reduced
$h = A/B$ with $\deg B \ge 2$: the unshifted logarithmic potentials of `iterNum (X ^ m) A B n`
(equivalently `derivNum A B (m * n)`) converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to
`bogvadHaggPotential (poleSet B)`, and the zero-counting measures converge vaguely on
$\mathbb{C}$ to the probability measure `bogvadHaggMeasure (poleSet B)`. -/
theorem theorem_pure_deriv_iterate {A B : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) {m : ℕ}
    (hm : 1 ≤ m) :
    TendstoL1Loc
        (fun n ↦ logPotential (iterNum (Polynomial.X ^ m) A B n).zeroCountingMeasure)
        (bogvadHaggPotential (poleSet B)) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ (iterNum (Polynomial.X ^ m) A B n).zeroCountingMeasure) Filter.atTop
        (bogvadHaggMeasure (poleSet B)) ∧
      TendstoL1Loc
        (fun n ↦ logPotential (derivNum A B (m * n)).zeroCountingMeasure)
        (bogvadHaggPotential (poleSet B)) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ (derivNum A B (m * n)).zeroCountingMeasure) Filter.atTop
        (bogvadHaggMeasure (poleSet B)) := by
  have hq : (Polynomial.X ^ m : Polynomial ℂ).Monic := Polynomial.monic_X_pow m
  have hm_deg : 1 ≤ (Polynomial.X ^ m : Polynomial ℂ).natDegree := by
    rw [Polynomial.natDegree_X_pow]; exact hm
  have hr_deg : 1 ≤ (Polynomial.X ^ m : Polynomial ℂ).natTrailingDegree := by
    rw [Polynomial.natTrailingDegree_X_pow]; exact hm
  have hS2 : 2 ≤ (poleSet B).card := (card_poleSet_eq_natDegree hB_monic hB_sep).symm ▸ hB_deg
  have hgen := theorem_r_pos_general hcop hB_monic hB_sep hB_deg hq hm_deg hr_deg
  have hsh_eq : shiftedLogPotential (Polynomial.X ^ m) A B =
      fun n ↦ logPotential (iterNum (Polynomial.X ^ m) A B n).zeroCountingMeasure :=
    funext fun n ↦ funext (shiftedLogPotential_of_natTrailingDegree_eq
      (by rw [Polynomial.natTrailingDegree_X_pow, Polynomial.natDegree_X_pow]) A B n)
  have hlim_eq : limitPotential (poleSet B) (Polynomial.X ^ m) = bogvadHaggPotential (poleSet B) :=
    funext (limitPotential_X_pow hS2 hm)
  have hmeas_eq : canonicalLimitMeasure (poleSet B)
      (Polynomial.X ^ m : Polynomial ℂ).natDegree
      (Polynomial.X ^ m : Polynomial ℂ).natTrailingDegree =
      bogvadHaggMeasure (poleSet B) := by
    rw [Polynomial.natDegree_X_pow, Polynomial.natTrailingDegree_X_pow]
    exact canonicalLimitMeasure_self hS2 hm
  have hl1 : TendstoL1Loc
      (fun n ↦ logPotential (iterNum (Polynomial.X ^ m) A B n).zeroCountingMeasure)
      (bogvadHaggPotential (poleSet B)) := by simpa only [hsh_eq, hlim_eq] using hgen.2.1
  have hv : MeasureTheory.TendstoVaguely
      (fun n ↦ (iterNum (Polynomial.X ^ m) A B n).zeroCountingMeasure) Filter.atTop
      (bogvadHaggMeasure (poleSet B)) := by simpa only [hmeas_eq] using hgen.2.2.2.2.1
  have hiter_eq : (fun n ↦ iterNum (Polynomial.X ^ m) A B n) = fun n ↦ derivNum A B (m * n) :=
    funext (iterNum_X_pow A B m)
  exact ⟨hl1, hv, by simpa only [hiter_eq] using hl1, by simpa only [hiter_eq] using hv⟩

/-- Zero-free compact sets away from the Voronoi diagram ($r \ge 1$, proper case): for any compact
subset $K \subset \mathbb{C}$ disjoint from $V_S$, $\mu_n(K) \to 0$ and the number of zeros of
$\widetilde{A}_n$ in $K$ is $o(d_n)$ with $d_n = a + n(bm - r)$. -/
theorem corollary_away_from_voronoi_r_pos {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree)
    (hab : A.natDegree < B.natDegree) (hq : q.Monic) (hm : 1 ≤ q.natDegree)
    (hr : 1 ≤ q.natTrailingDegree) {K : Set ℂ} (hK : IsCompact K)
    (hKV : Disjoint K (voronoiDiagram (poleSet B))) :
    Tendsto (fun n ↦ (iterNum q A B n).zeroCountingMeasure K) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (iterNum q A B n).zeroCountingMeasure.real K) atTop (nhds 0) ∧
      ∀ [DecidablePred (· ∈ K)],
        Tendsto
          (fun n ↦
            (Multiset.countP (· ∈ K) (iterNum q A B n).roots : ℝ) /
              ((iterNum q A B n).natDegree : ℝ))
          atTop (nhds 0) := by
  have hthm := theorem_r_pos hcop hB_monic hB_sep hB_deg hab hq hm hr
  exact away_from_voronoi_of_tendstoVaguely hthm.2.2.2.2.2.1 hthm.2.2.2.2.1 hK hKV

/-- Zero-free compact sets away from the Voronoi diagram ($r \ge 1$, general reduced $h = A/B$
without properness). -/
theorem corollary_away_from_voronoi_r_pos_general {A B q : Polynomial ℂ} (hcop : IsCoprime A B)
    (hB_monic : B.Monic) (hB_sep : B.Separable) (hB_deg : 2 ≤ B.natDegree) (hq : q.Monic)
    (hm : 1 ≤ q.natDegree) (hr : 1 ≤ q.natTrailingDegree) {K : Set ℂ} (hK : IsCompact K)
    (hKV : Disjoint K (voronoiDiagram (poleSet B))) :
    Tendsto (fun n ↦ (iterNum q A B n).zeroCountingMeasure K) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (iterNum q A B n).zeroCountingMeasure.real K) atTop (nhds 0) ∧
      ∀ [DecidablePred (· ∈ K)],
        Tendsto
          (fun n ↦
            (Multiset.countP (· ∈ K) (iterNum q A B n).roots : ℝ) /
              ((iterNum q A B n).natDegree : ℝ))
          atTop (nhds 0) := by
  have hgen := theorem_r_pos_general hcop hB_monic hB_sep hB_deg hq hm hr
  exact away_from_voronoi_of_tendstoVaguely hgen.2.2.2.2.2.1 hgen.2.2.2.2.1 hK hKV

end Papers.arxiv_2604_05189

end
