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

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Asymptotic Zero Distributions for Rational and Exponential-Rational Derivatives

For a reduced rational function $f(z) = A(z) / B(z)$ whose denominator $B$ is monic of degree
$b \ge 2$ with distinct zeros $S = \{z_1, \dots, z_b\} \subset \mathbb{C}$, this module formalizes
under standard Lean axioms the two foundational asymptotic zero-distribution theorems recalled in
Section 3, together with the first-order exponential conjugation bridge for numerator polynomials:

- **Pure-derivative numerator bridge and polynomial-part reduction**: identification of the iterate
  numerator `iterNum Polynomial.X A B n` with `derivNum A B n`, Euclidean reduction
  `derivNum A B n = derivNum (A %ₘ B) B n` once $n > \deg(A /_m B)$, and the exact polynomial
  identity `iterNum (X + C c₀) A B n = expDerivNum A B (C c₀ * X) n` linking first-order shifted
  differential iterates $(D + c_0)^n(A/B)$ to exponential-rational derivatives of
  $(A/B) e^{c_0 z}$.
- **Bøgvad–Hägg theorem**: vague convergence of the normalized zero-counting measures of the
  numerator polynomials of $(A/B)^{(n)}$ (without any properness restriction on $\deg A$) to the
  Bøgvad–Hägg probability measure $\mu_S$ supported on the Voronoi diagram $V_S$, together with
  pointwise convergence off $V_S \cup S$ and $L^1_{\mathrm{loc}}(\mathbb{C})$ convergence of the
  logarithmic potentials to $\Xi_S$.
- **Hägg's theorem for $(A/B) e^T$ ($\deg T = t \ge 1$)**: definition of the canonical
  subprobability measure $\mu_{\mathrm{can}} = \frac{b - 1}{b + t - 1} \mu_S$ and limit potential
  $\widehat{\Xi}$, vague convergence of the zero-counting measures to $\mu_{\mathrm{can}}$,
  pointwise divergence to $+\infty$ off $V_S$ (including at every pole in $S$) and
  $L^1_{\mathrm{loc}}(\mathbb{C})$ non-convergence of the unshifted logarithmic potentials, and
  $L^1_{\mathrm{loc}}(\mathbb{C})$ convergence of the factorially shifted logarithmic potentials to
  $\widehat{\Xi}$ with distributional Riesz measure $\mu_{\mathrm{can}} = (2\pi)^{-1} \Delta
  \widehat{\Xi}$.

## Main declarations

- `Papers.arxiv_2604_05189.iterNum_X`, `Papers.arxiv_2604_05189.derivNum_eq_modByMonic`,
  `Papers.arxiv_2604_05189.iterNum_X_add_C_eq_expDerivNum`: pure-derivative specialization,
  Euclidean reduction to the proper part, and first-order exponential conjugation of numerators.
- `Papers.arxiv_2604_05189.tendsto_logPotential_derivNum`,
  `Papers.arxiv_2604_05189.tendstoL1Loc_logPotential_derivNum`,
  `Papers.arxiv_2604_05189.tendstoL1LocEReal_erealLogPotential_derivNum`,
  `Papers.arxiv_2604_05189.tendstoVaguely_zeroCountingMeasure_derivNum`,
  `Papers.arxiv_2604_05189.theorem_bogvad_hagg`: Bøgvad–Hägg convergence of zero-counting
  measures and logarithmic potentials for iterated derivatives of $A/B$.
- `Papers.arxiv_2604_05189.haggCanonicalMeasure`,
  `Papers.arxiv_2604_05189.haggLimitPotential`,
  `Papers.arxiv_2604_05189.haggShiftedLogPotential`,
  `Papers.arxiv_2604_05189.haggLimitPotential_poleSet_eq_sup'_inv_of_eval_ne_zero`,
  `Papers.arxiv_2604_05189.isDistributionalRieszMeasure_haggLimitPotential`: canonical limit
  subprobability measure, limit potential, and shifted logarithmic potential for $(A/B) e^T$.
- `Papers.arxiv_2604_05189.tendsto_haggShiftedLogPotential`,
  `Papers.arxiv_2604_05189.tendstoL1Loc_haggShiftedLogPotential`,
  `Papers.arxiv_2604_05189.tendstoVaguely_zeroCountingMeasure_expDerivNum`,
  `Papers.arxiv_2604_05189.tendsto_log_factorial_div_linear_atTop`,
  `Papers.arxiv_2604_05189.tendsto_logPotential_expDerivNum_atTop`,
  `Papers.arxiv_2604_05189.not_exists_tendstoL1Loc_logPotential_expDerivNum`,
  `Papers.arxiv_2604_05189.theorem_hagg`: Hägg's vague convergence, unshifted potential
  divergence, and shifted $L^1_{\mathrm{loc}}(\mathbb{C})$ convergence for $(A/B) e^T$.

## Source correspondence

Reference: `Paper3BoscoArxiv.tex` (`arXiv:2604.05189v1`), Section 3
(`\label{sec3}`, Subsection 3.1 `\label{subsec31}`) and Remark 16 (`\label{rem:specialcases}`).

- Pure-derivative specialization and `\label{lem:kill_poly_part}` for $P(D) = D$: `iterNum_X`,
  `derivNum_eq_modByMonic`, `eventually_derivNum_eq_modByMonic`.
- Remark 16 (`\label{rem:specialcases}`, $(D + c_0)^n(h) = e^{-c_0 z} D^n(e^{c_0 z} h)$):
  `iterNum_X_add_C_eq_expDerivNum`.
- Theorem 6 (`\label{thr1}`, Bøgvad–Hägg): `isProbabilityMeasure_zeroCountingMeasure_derivNum`,
  `tendsto_logPotential_derivNum`, `tendstoL1Loc_logPotential_derivNum`,
  `tendstoL1LocEReal_erealLogPotential_derivNum`, `tendstoVaguely_zeroCountingMeasure_derivNum`,
  `theorem_bogvad_hagg`.
- Theorem 7 (`\label{thr2}`, Hägg): `haggCanonicalMeasure`, `haggLimitPotential`,
  `haggShiftedLogPotential`, `haggLimitPotential_poleSet_eq_sup'_inv_of_eval_ne_zero`,
  `continuous_haggLimitPotential`, `isPlurisubharmonicOn_haggLimitPotential`,
  `isDistributionalRieszMeasure_haggLimitPotential`,
  `support_haggCanonicalMeasure_subset_voronoiDiagram`, `haggCanonicalMeasure_univ`,
  `tendsto_haggShiftedLogPotential`, `tendstoL1Loc_haggShiftedLogPotential`,
  `tendstoL1LocEReal_haggShiftedLogPotential`, `tendstoVaguely_zeroCountingMeasure_expDerivNum`,
  `tendsto_log_factorial_div_linear_atTop`, `tendsto_logPotential_expDerivNum_atTop`,
  `tendsto_erealLogPotential_expDerivNum_top`,
  `not_exists_tendstoL1Loc_logPotential_expDerivNum`, `theorem_hagg`.

-/

@[expose] public section

open Filter MeasureTheory Metric Polynomial Set
open scoped CompactlySupported Distributions ENNReal Laplacian Topology

namespace Papers.arxiv_2604_05189

/-! ### 1. Numerator Bridges, Polynomial-Part Reduction, and Exponential Conjugation -/

/-- For the pure derivative symbol $q(X) = X$, the iterate numerator `iterNum X A B n` coincides
with the $n$-th derivative numerator `derivNum A B n`. -/
@[simp, grind =]
theorem iterNum_X (A B : Polynomial ℂ) (n : ℕ) :
    iterNum Polynomial.X A B n = derivNum A B n := by
  rw [iterNum_def, Polynomial.natDegree_X, one_mul, Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    rw [Polynomial.coeff_X_pow, ite_eq_right hkn, map_zero, zero_mul, zero_mul]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Euclidean reduction to the proper part for pure derivatives: when $B$ is monic and
$\deg(A /_m B) < n$, the $n$-th derivative numerators of $A/B$ and $(A \%_m B)/B$ coincide. -/
theorem derivNum_eq_modByMonic {A B : Polynomial ℂ} (hmonic : B.Monic) {n : ℕ}
    (hdeg : (A /ₘ B).natDegree < n) :
    derivNum A B n = derivNum (A %ₘ B) B n := by
  rw [← iterNum_X A B n, ← iterNum_X (A %ₘ B) B n]
  refine iterNum_eq_modByMonic hmonic Polynomial.X_ne_zero ?_
  simpa only [Polynomial.natTrailingDegree_X, one_mul] using hdeg

/-- Eventual equality of `derivNum A B n` and `derivNum (A %ₘ B) B n` as $n \to \infty$ for any
numerator $A$ and monic denominator $B$. -/
theorem eventually_derivNum_eq_modByMonic (A : Polynomial ℂ) {B : Polynomial ℂ}
    (hmonic : B.Monic) :
    ∀ᶠ n : ℕ in Filter.atTop, derivNum A B n = derivNum (A %ₘ B) B n := by
  filter_upwards [Filter.eventually_gt_atTop (A /ₘ B).natDegree] with n hn
  exact derivNum_eq_modByMonic hmonic hn

/-- Exact numerator polynomial identity from first-order exponential conjugation
$(D + c_0)^n(A/B) = e^{-c_0 z} D^n(e^{c_0 z} A/B)$: for any $c_0 \in \mathbb{C}$,
$A \in \mathbb{C}[X]$, nonzero $B \in \mathbb{C}[X]$, and $n \in \mathbb{N}$, the iterate numerator
of $X + c_0$ on $A/B$ equals the exponential-rational derivative numerator of $(A/B) e^{c_0 X}$. -/
theorem iterNum_X_add_C_eq_expDerivNum (c₀ : ℂ) (A : Polynomial ℂ) {B : Polynomial ℂ}
    (hB : B ≠ 0) (n : ℕ) :
    iterNum (Polynomial.X + Polynomial.C c₀) A B n =
      expDerivNum A B (Polynomial.C c₀ * Polynomial.X) n := by
  set q : Polynomial ℂ := Polynomial.X + Polynomial.C c₀
  set T : Polynomial ℂ := Polynomial.C c₀ * Polynomial.X
  by_cases hsub : iterNum q A B n - expDerivNum A B T n = 0
  · exact sub_eq_zero.mp hsub
  · exfalso
    set D : Polynomial ℂ := iterNum q A B n - expDerivNum A B T n
    have hq_deg : q.natDegree = 1 := Polynomial.natDegree_X_add_C c₀
    have hU : IsOpen {w : ℂ | B.eval w ≠ 0} := isOpen_compl_singleton.preimage B.continuous
    have hvanish : ∀ z : ℂ, B.eval z ≠ 0 → D.eval z = 0 := by
      intro z hz
      have h1 := diffOp_iterate_ratEval q A B n hz
      rw [hq_deg, one_mul] at h1
      have h2 := diffOp_X_add_C_iterate c₀ hU (differentiableOn_ratEval A B) n hz
      have hfun :
          (fun w : ℂ ↦ Complex.exp (c₀ * w) * ratEval A B w) =
            fun w : ℂ ↦ ratEval A B w * Complex.exp (T.eval w) := by
        ext w
        rw [mul_comm]
        simp [T]
      rw [hfun, iteratedDeriv_ratEval_mul_exp A B T n hz] at h2
      have hexp_cancel : Complex.exp (-c₀ * z) * Complex.exp (T.eval z) = 1 := by
        simp only [T, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          ← Complex.exp_add]
        ring_nf
        exact Complex.exp_zero
      have h2' :
          ((diffOp q)^[n] (ratEval A B)) z =
            (expDerivNum A B T n).eval z / (B.eval z) ^ (n + 1) := by
        calc
          ((diffOp q)^[n] (ratEval A B)) z
            = Complex.exp (-c₀ * z) *
                ((expDerivNum A B T n).eval z / (B.eval z) ^ (n + 1) *
                  Complex.exp (T.eval z)) := h2
          _ = (Complex.exp (-c₀ * z) * Complex.exp (T.eval z)) *
                ((expDerivNum A B T n).eval z / (B.eval z) ^ (n + 1)) := by ring
          _ = (expDerivNum A B T n).eval z / (B.eval z) ^ (n + 1) := by rw [hexp_cancel, one_mul]
      have heq_div :
          (iterNum q A B n).eval z / (B.eval z) ^ (n + 1) =
            (expDerivNum A B T n).eval z / (B.eval z) ^ (n + 1) :=
        h1.symm.trans h2'
      have hpow_ne : (B.eval z) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hz
      rw [div_eq_div_iff hpow_ne hpow_ne] at heq_div
      simp [D, Polynomial.eval_sub, mul_right_cancel₀ hpow_ne heq_div]
    have hprod_zero : D * B = 0 := Polynomial.funext fun z ↦ by
      by_cases hz : B.eval z = 0 <;> simp [hz, hvanish z]
    exact mul_ne_zero hsub hB hprod_zero

/-! ### Private Sequence-Shift and Asymptotic Ratio Helpers -/

private lemma exists_supp_zeroCountingMeasure (P : Polynomial ℂ) :
    ∃ r, zeroCountingMeasure P (Metric.closedBall 0 r)ᶜ = 0 := by
  obtain ⟨r, -, hr⟩ := exists_closedBall_compl_zeroCountingMeasure_eq_zero P
  exact ⟨r, hr⟩

private lemma tendstoL1Loc_of_shift_one {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (h0 : LocallyIntegrable (u 0) volume)
    (hshift : TendstoL1Loc (fun k ↦ u (k + 1)) v) :
    TendstoL1Loc u v := by
  rw [tendstoL1Loc_iff] at hshift ⊢
  refine ⟨fun n ↦ ?_, hshift.2.1, fun K hK ↦ ?_⟩
  · cases n with
    | zero => exact h0
    | succ k => exact hshift.1 k
  · exact (Filter.tendsto_add_atTop_iff_nat 1).mp (hshift.2.2 K hK)

private lemma tendstoL1Loc_of_eventuallyEq {u₁ u₂ : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hu₂ : ∀ n, LocallyIntegrable (u₂ n) volume)
    (hev : ∀ᶠ n : ℕ in Filter.atTop, u₂ n = u₁ n)
    (h₁ : TendstoL1Loc u₁ v) :
    TendstoL1Loc u₂ v := by
  rw [tendstoL1Loc_iff] at h₁ ⊢
  refine ⟨hu₂, h₁.2.1, fun K hK ↦ (h₁.2.2 K hK).congr' ?_⟩
  filter_upwards [hev] with n hn
  rw [hn]

private lemma tendstoVaguely_of_shift_one {ν : ℕ → Measure ℂ} {μ : Measure ℂ}
    (hshift : MeasureTheory.TendstoVaguely (fun k ↦ ν (k + 1)) Filter.atTop μ) :
    MeasureTheory.TendstoVaguely ν Filter.atTop μ := by
  obtain ⟨hμ, hfin, hint⟩ := MeasureTheory.tendstoVaguely_iff.mp hshift
  refine MeasureTheory.tendstoVaguely_iff.mpr ⟨hμ, ?_, fun φ ↦
    (Filter.tendsto_add_atTop_iff_nat 1).mp (hint φ)⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfin
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hN (n - 1) (by omega)

private lemma tendsto_const_div_linear_atTop {a d : ℕ} (hd : 0 < d) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((a + n * d : ℕ) : ℝ)) atTop (nhds 0) := by
  refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Nat.cast_pos.mpr hd)))
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) a]

private lemma tendsto_nat_div_linear_atTop {a d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((a + n * d : ℕ) : ℝ)) atTop (nhds ((d : ℝ)⁻¹)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hinv_n : Tendsto (fun n : ℕ ↦ (a : ℝ) / (n : ℝ) + (d : ℝ)) atTop (nhds (0 + (d : ℝ))) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at hinv_n
  have hinv : Tendsto (fun n : ℕ ↦ ((a : ℝ) / (n : ℝ) + (d : ℝ))⁻¹) atTop (nhds ((d : ℝ)⁻¹)) :=
    hinv_n.inv₀ hd_ne
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn_ne]

private lemma tendsto_succ_div_linear_atTop {a d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((a + n * d : ℕ) : ℝ)) atTop (nhds ((d : ℝ)⁻¹)) := by
  have hsum := (tendsto_nat_div_linear_atTop (a := a) hd).add
    (tendsto_const_div_linear_atTop (a := a) hd 1)
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ (add_div (n : ℝ) 1 _).symm

/-! ### 2. The Bøgvad–Hägg Theorem on Iterated Rational Derivatives -/

/-- For any reduced rational function $A/B$ with monic separable denominator $B$ of degree at least
$2$ and every $n \ge 1$, the zero-counting measure of `derivNum A B n` is a Borel probability
measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_zeroCountingMeasure_derivNum {A B : Polynomial ℂ}
    (hcop : IsCoprime A B) (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (zeroCountingMeasure (derivNum A B n)) :=
  isProbabilityMeasure_zeroCountingMeasure (one_le_natDegree_derivNum hcop hmonic hsep hB hn)

private lemma tendsto_logPotential_derivNum_of_lt {R B : Polynomial ℂ}
    (hcop : IsCoprime R B) (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree)
    (hlt : R.natDegree < B.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ logPotential (zeroCountingMeasure (derivNum R B n)) z) atTop
      (nhds (bogvadHaggPotential (poleSet B) z)) := by
  have hB1 : 1 ≤ B.natDegree := by omega
  have hR_ne : R ≠ 0 := ne_zero_of_isCoprime_of_pos_natDegree hcop hB1
  have hzB : B.eval z ≠ 0 := by
    rw [ne_eq, ← mem_poleSet_iff hmonic.ne_zero]
    intro hmem
    exact hz (Set.mem_union_right _ (Finset.mem_coe.2 hmem))
  have hB_pos : 0 < ‖B.eval z‖ := norm_pos_iff.mpr hzB
  have hRlc_pos : 0 < ‖R.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR_ne)
  set a : ℕ := R.natDegree
  set b : ℕ := B.natDegree
  have hb_sub : 0 < b - 1 := by omega
  have hev_eval : ∀ᶠ n : ℕ in atTop, (derivNum R B n).eval z ≠ 0 := by
    simpa only [iterNum_X] using
      eventually_iterNum_eval_ne_zero hcop hmonic hsep hB1 Polynomial.monic_X
        (by simp : 1 ≤ (Polynomial.X : Polynomial ℂ).natDegree) hz
  have hlog_growth :=
    tendsto_log_norm_diffOp_iterate_ratEval_div_nat hcop hmonic hsep hB1 Polynomial.monic_X
      (by simp : 1 ≤ (Polynomial.X : Polynomial ℂ).natDegree) hz
  simp only [Polynomial.natDegree_X, Nat.cast_one, neg_mul, one_mul] at hlog_growth
  have hterm1 :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) / ((a + n * (b - 1) : ℕ) : ℝ)) *
            (Real.log ‖((diffOp Polynomial.X)^[n] (ratEval R B)) z / (n.factorial : ℂ)‖ /
              (n : ℝ)))
        atTop (nhds (((b - 1 : ℕ) : ℝ)⁻¹ * (-Real.log (poleDist (poleSet B) z)))) :=
    (tendsto_nat_div_linear_atTop (a := a) hb_sub).mul hlog_growth
  have hterm2 :
      Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1) / ((a + n * (b - 1) : ℕ) : ℝ) * Real.log ‖B.eval z‖)
        atTop (nhds (((b - 1 : ℕ) : ℝ)⁻¹ * Real.log ‖B.eval z‖)) :=
    (tendsto_succ_div_linear_atTop (a := a) hb_sub).mul tendsto_const_nhds
  have hterm3 :
      Tendsto
        (fun n : ℕ ↦
          (Real.log ‖(descPochhammer ℂ n).eval ((a : ℂ) - (b : ℂ))‖ -
            Real.log (n.factorial : ℝ)) / ((a + n * (b - 1) : ℕ) : ℝ))
        atTop (nhds 0) := by
    simpa only [mul_one, one_mul] using
      tendsto_inv_mul_log_descPochhammer_sub_log_factorial (m := 1) (r := 1) hlt
        (by simpa only [mul_one] using hb_sub)
  have hterm4 :
      Tendsto (fun n : ℕ ↦ Real.log ‖R.leadingCoeff‖ / ((a + n * (b - 1) : ℕ) : ℝ))
        atTop (nhds 0) :=
    tendsto_const_div_linear_atTop hb_sub (Real.log ‖R.leadingCoeff‖)
  have hcomb := ((hterm1.add hterm2).sub hterm3).sub hterm4
  have hlim_eq :
      (((b - 1 : ℕ) : ℝ)⁻¹ * (-Real.log (poleDist (poleSet B) z)) +
          ((b - 1 : ℕ) : ℝ)⁻¹ * Real.log ‖B.eval z‖ - 0 - 0) =
        bogvadHaggPotential (poleSet B) z := by
    rw [sub_zero, sub_zero, ← mul_add, bogvadHaggPotential_poleSet_of_eval_ne_zero hmonic hsep hzB,
      Nat.cast_sub hB1, Nat.cast_one]
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_eval] with n hn hne_z
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg_n : (derivNum R B n).natDegree = a + n * (b - 1) :=
    natDegree_derivNum_of_lt hR_ne hmonic hlt n
  have hdeg_pos : 1 ≤ (derivNum R B n).natDegree := by rw [hdeg_n]; nlinarith
  have hdn_ne : ((a + n * (b - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hrat := diffOp_iterate_ratEval Polynomial.X R B n hzB
  rw [iterNum_X, Polynomial.natDegree_X, one_mul] at hrat
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : 0 < ‖(B.eval z) ^ (n + 1)‖ := by
    rw [norm_pow]
    exact pow_pos hB_pos (n + 1)
  have heval_pos : 0 < ‖(derivNum R B n).eval z‖ := norm_pos_iff.mpr hne_z
  have hlog_iter :
      Real.log ‖((diffOp Polynomial.X)^[n] (ratEval R B)) z / (n.factorial : ℂ)‖ =
        Real.log ‖(derivNum R B n).eval z‖ -
          (((n : ℝ) + 1) * Real.log ‖B.eval z‖ + Real.log (n.factorial : ℝ)) := by
    rw [hrat, div_div, norm_div, norm_mul, Complex.norm_natCast,
      Real.log_div heval_pos.ne' (mul_pos hpow_pos hfac_pos).ne',
      Real.log_mul hpow_pos.ne' hfac_pos.ne', norm_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
  have hff_ne : (descPochhammer ℂ n).eval ((a : ℂ) - (b : ℂ)) ≠ 0 := by
    rw [show (a : ℂ) - (b : ℂ) = -((b - a : ℕ) : ℂ) by
      rw [show (b : ℂ) = (a : ℂ) + ((b - a : ℕ) : ℂ) from
        mod_cast (Nat.add_sub_of_le hlt.le).symm]
      ring]
    exact descPochhammer_eval_neg_nat_ne_zero (Nat.sub_pos_of_lt hlt) n
  have hff_pos : 0 < ‖(descPochhammer ℂ n).eval ((a : ℂ) - (b : ℂ))‖ := norm_pos_iff.mpr hff_ne
  have hlog_lc :
      Real.log ‖(derivNum R B n).leadingCoeff‖ =
        Real.log ‖R.leadingCoeff‖ + Real.log ‖(descPochhammer ℂ n).eval ((a : ℂ) - (b : ℂ))‖ := by
    rw [leadingCoeff_derivNum_of_lt hR_ne hmonic hlt n, norm_mul,
      Real.log_mul hRlc_pos.ne' hff_pos.ne']
  rw [logPotential_zeroCountingMeasure_of_eval_ne_zero hdeg_pos hne_z, hdeg_n, hlog_lc, hlog_iter]
  field_simp [hn_ne, hdn_ne]
  ring

/-- Pointwise convergence of the logarithmic potentials of the derivative numerators of any reduced
rational function $A/B$ (with monic separable $B$ of degree $\ge 2$) off $V_S \cup S$ to the
Bøgvad–Hägg potential $\Xi_S$. -/
theorem tendsto_logPotential_derivNum {A B : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) {z : ℂ}
    (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ logPotential (zeroCountingMeasure (derivNum A B n)) z) atTop
      (nhds (bogvadHaggPotential (poleSet B) z)) := by
  have hproper := tendsto_logPotential_derivNum_of_lt (isCoprime_modByMonic hcop) hmonic hsep hB
    (natDegree_modByMonic_lt A hmonic (by omega)) hz
  refine hproper.congr' ?_
  filter_upwards [eventually_derivNum_eq_modByMonic A hmonic] with n hn
  rw [hn]

/-- Local $L^1(\mathbb{C})$ convergence of the logarithmic potentials of the derivative numerators
of any reduced rational function $A/B$ (with monic separable $B$ of degree $\ge 2$) to the
Bøgvad–Hägg potential $\Xi_S$. -/
theorem tendstoL1Loc_logPotential_derivNum {A B : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) :
    TendstoL1Loc (fun n ↦ logPotential (zeroCountingMeasure (derivNum A B n)))
      (bogvadHaggPotential (poleSet B)) := by
  set R : Polynomial ℂ := A %ₘ B
  have hcop_R : IsCoprime R B := isCoprime_modByMonic hcop
  have hlt_R : R.natDegree < B.natDegree := natDegree_modByMonic_lt A hmonic (by omega)
  have hprob_shift : ∀ k : ℕ, IsProbabilityMeasure (zeroCountingMeasure (derivNum R B (k + 1))) :=
    fun k ↦ isProbabilityMeasure_zeroCountingMeasure_derivNum hcop_R hmonic hsep hB
      (Nat.succ_pos k)
  have hsupp_shift : ∀ k : ℕ, ∃ r,
      zeroCountingMeasure (derivNum R B (k + 1)) (Metric.closedBall 0 r)ᶜ = 0 :=
    fun k ↦ exists_supp_zeroCountingMeasure (derivNum R B (k + 1))
  have hae : ∀ᵐ z ∂volume,
      Tendsto (fun k ↦ logPotential (zeroCountingMeasure (derivNum R B (k + 1))) z - 0)
        atTop (nhds (bogvadHaggPotential (poleSet B) z)) := by
    have hnull : ∀ᵐ z ∂volume, z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ) := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using
        volume_voronoiDiagram_union_poles_eq_zero (poleSet B)
    filter_upwards [hnull] with z hz
    simpa only [sub_zero] using
      (Filter.tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_logPotential_derivNum_of_lt hcop_R hmonic hsep hB hlt_R hz)
  have hl1_shift :
      TendstoL1Loc (fun k ↦ logPotential (zeroCountingMeasure (derivNum R B (k + 1))))
        (bogvadHaggPotential (poleSet B)) := by
    simpa only [sub_zero] using tendstoL1Loc_shifted_logPotential hprob_shift hsupp_shift
      (locallyIntegrable_bogvadHaggPotential (poleSet B)) hae
  have hloc_all : ∀ P : Polynomial ℂ, LocallyIntegrable (logPotential (zeroCountingMeasure P))
      volume := fun P ↦ by
    have := isFiniteMeasure_zeroCountingMeasure P
    exact locallyIntegrable_logPotential (exists_supp_zeroCountingMeasure P)
  have hl1_R :
      TendstoL1Loc (fun n ↦ logPotential (zeroCountingMeasure (derivNum R B n)))
        (bogvadHaggPotential (poleSet B)) :=
    tendstoL1Loc_of_shift_one (hloc_all (derivNum R B 0)) hl1_shift
  refine tendstoL1Loc_of_eventuallyEq (fun n ↦ hloc_all (derivNum A B n)) ?_ hl1_R
  filter_upwards [eventually_derivNum_eq_modByMonic A hmonic] with n hn
  rw [hn]

/-- Extended-real `TendstoL1LocEReal` companion to `tendstoL1Loc_logPotential_derivNum` for the
$[-\infty, \infty)$-valued logarithmic potentials `erealLogPotential` of the derivative numerators
of $A/B$. -/
theorem tendstoL1LocEReal_erealLogPotential_derivNum {A B : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) :
    TendstoL1LocEReal (fun n ↦ erealLogPotential (zeroCountingMeasure (derivNum A B n)))
      (bogvadHaggPotential (poleSet B)) := by
  refine tendstoL1LocEReal_of_tendstoL1Loc (fun n ↦ ?_)
    (tendstoL1Loc_logPotential_derivNum hcop hmonic hsep hB)
  have := isFiniteMeasure_zeroCountingMeasure (derivNum A B n)
  exact erealLogPotential_ae_eq_coe_logPotential (exists_supp_zeroCountingMeasure (derivNum A B n))

/-- Vague convergence on $\mathbb{C}$ of the normalized zero-counting measures of `derivNum A B n`
to the Bøgvad–Hägg probability measure `bogvadHaggMeasure (poleSet B)` for any reduced rational
function $A/B$ with monic separable denominator $B$ of degree $\ge 2$. -/
theorem tendstoVaguely_zeroCountingMeasure_derivNum {A B : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) :
    MeasureTheory.TendstoVaguely (fun n ↦ zeroCountingMeasure (derivNum A B n)) Filter.atTop
      (bogvadHaggMeasure (poleSet B)) := by
  have hS_card : 2 ≤ (poleSet B).card := by
    rw [card_poleSet_eq_natDegree hmonic hsep]
    exact hB
  have hprob_shift : ∀ k : ℕ, IsProbabilityMeasure (zeroCountingMeasure (derivNum A B (k + 1))) :=
    fun k ↦ isProbabilityMeasure_zeroCountingMeasure_derivNum hcop hmonic hsep hB (Nat.succ_pos k)
  have hsupp_shift : ∀ k : ℕ, ∃ r,
      zeroCountingMeasure (derivNum A B (k + 1)) (Metric.closedBall 0 r)ᶜ = 0 :=
    fun k ↦ exists_supp_zeroCountingMeasure (derivNum A B (k + 1))
  have hl1_full := tendstoL1Loc_logPotential_derivNum hcop hmonic hsep hB
  rw [tendstoL1Loc_iff] at hl1_full
  have hl1_shift :
      TendstoL1Loc
        (fun k z ↦ logPotential (zeroCountingMeasure (derivNum A B (k + 1))) z - 0)
        (bogvadHaggPotential (poleSet B)) := by
    rw [tendstoL1Loc_iff]
    refine ⟨fun k ↦ by simpa only [sub_zero] using hl1_full.1 (k + 1), hl1_full.2.1, fun K hK ↦ ?_⟩
    simpa only [sub_zero] using (Filter.tendsto_add_atTop_iff_nat 1).mpr (hl1_full.2.2 K hK)
  have hvague_shift :=
    (tendstoVaguely_of_tendstoL1Loc_shifted_logPotential hprob_shift hsupp_shift hl1_shift
      (integral_bogvadHaggPotential_mul_laplacian hS_card)).1
  exact tendstoVaguely_of_shift_one hvague_shift

/-- **Bøgvad–Hägg Theorem**: for any reduced rational function $f = A/B$ whose denominator $B$ is
monic of degree $b \ge 2$ with distinct zeros $S = \mathrm{poleSet}(B)$, the normalized
zero-counting measures of the derivative numerators `derivNum A B n` converge vaguely on
$\mathbb{C}$ to the Bøgvad–Hägg probability measure $\mu_S$ supported on the Voronoi diagram $V_S$,
and their logarithmic potentials converge in $L^1_{\mathrm{loc}}(\mathbb{C})$ to the Bøgvad–Hägg
potential $\Xi_S$ satisfying $(2\pi)^{-1} \Delta \Xi_S = \mu_S$. -/
theorem theorem_bogvad_hagg {A B : Polynomial ℂ} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hsep : B.Separable) (hB : 2 ≤ B.natDegree) :
    MeasureTheory.TendstoVaguely (fun n ↦ zeroCountingMeasure (derivNum A B n)) Filter.atTop
        (bogvadHaggMeasure (poleSet B)) ∧
      IsProbabilityMeasure (bogvadHaggMeasure (poleSet B)) ∧
      (bogvadHaggMeasure (poleSet B)).support ⊆ voronoiDiagram (poleSet B) ∧
      TendstoL1Loc (fun n ↦ logPotential (zeroCountingMeasure (derivNum A B n)))
        (bogvadHaggPotential (poleSet B)) ∧
      IsDistributionalRieszMeasure (bogvadHaggPotential (poleSet B))
        (bogvadHaggMeasure (poleSet B)) := by
  have hS_card : 2 ≤ (poleSet B).card := by
    rw [card_poleSet_eq_natDegree hmonic hsep]
    exact hB
  exact ⟨tendstoVaguely_zeroCountingMeasure_derivNum hcop hmonic hsep hB,
    isProbabilityMeasure_bogvadHaggMeasure hS_card,
    support_bogvadHaggMeasure_subset_voronoiDiagram hS_card,
    tendstoL1Loc_logPotential_derivNum hcop hmonic hsep hB,
    isDistributionalRieszMeasure_bogvadHaggMeasure hS_card⟩

/-! ### 3. Hägg's Canonical Measure, Limit Potential, and Theorem on $(A/B) e^T$ -/

/-- Hägg's canonical limit measure
$\mu_{\mathrm{can}} = \frac{|S| - 1}{|S| + t - 1} \mu_S$ associated with a finite pole set
$S \subset \mathbb{C}$ and an exponential polynomial degree $t \in \mathbb{N}$. -/
noncomputable def haggCanonicalMeasure (S : Finset ℂ) (t : ℕ) : MeasureTheory.Measure ℂ :=
  ENNReal.ofReal (((S.card : ℝ) - 1) / ((S.card : ℝ) + (t : ℝ) - 1)) • bogvadHaggMeasure S

/-- Definitional equality for `haggCanonicalMeasure`. -/
theorem haggCanonicalMeasure_def (S : Finset ℂ) (t : ℕ) :
    haggCanonicalMeasure S t =
      ENNReal.ofReal (((S.card : ℝ) - 1) / ((S.card : ℝ) + (t : ℝ) - 1)) • bogvadHaggMeasure S :=
  rfl

/-- Hägg's limit logarithmic potential
$\widehat{\Xi}(z) = \frac{|S| - 1}{|S| + \deg T - 1} \Xi_S(z) -
(|S| + \deg T - 1)^{-1} \log(|\mathrm{LC}(T)| \deg T)$ on $\mathbb{C}$. -/
noncomputable def haggLimitPotential (S : Finset ℂ) (T : Polynomial ℂ) (z : ℂ) : ℝ :=
  (((S.card : ℝ) - 1) / ((S.card : ℝ) + (T.natDegree : ℝ) - 1)) * bogvadHaggPotential S z -
    (((S.card : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) *
      Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))

/-- Definitional equality for `haggLimitPotential`. -/
theorem haggLimitPotential_def (S : Finset ℂ) (T : Polynomial ℂ) (z : ℂ) :
    haggLimitPotential S T z =
      (((S.card : ℝ) - 1) / ((S.card : ℝ) + (T.natDegree : ℝ) - 1)) * bogvadHaggPotential S z -
        (((S.card : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) *
          Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)) :=
  rfl

/-- Factorially shifted logarithmic potential
$\widetilde{\mathcal{L}}_{\mu_n}(z) = \mathcal{L}_{\mu_{E_n}}(z) -
\frac{\log(n!)}{n(\deg B + \deg T - 1) + \deg A}$ for the $n$-th derivative numerator $E_n$ of
$(A/B) e^T$. -/
noncomputable def haggShiftedLogPotential (A B T : Polynomial ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  logPotential (zeroCountingMeasure (expDerivNum A B T n)) z -
    Real.log (n.factorial : ℝ) / ((n * (B.natDegree + T.natDegree - 1) + A.natDegree : ℕ) : ℝ)

/-- Definitional equality for `haggShiftedLogPotential`. -/
theorem haggShiftedLogPotential_def (A B T : Polynomial ℂ) (n : ℕ) (z : ℂ) :
    haggShiftedLogPotential A B T n z =
      logPotential (zeroCountingMeasure (expDerivNum A B T n)) z -
        Real.log (n.factorial : ℝ) /
          ((n * (B.natDegree + T.natDegree - 1) + A.natDegree : ℕ) : ℝ) :=
  rfl

/-- Every `haggCanonicalMeasure S t` is a regular Borel measure on $\mathbb{C}$. -/
instance regular_haggCanonicalMeasure (S : Finset ℂ) (t : ℕ) :
    (haggCanonicalMeasure S t).Regular := by
  rw [haggCanonicalMeasure_def]
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

/-- Every `haggCanonicalMeasure S t` is a finite Borel measure on $\mathbb{C}$. -/
instance isFiniteMeasure_haggCanonicalMeasure (S : Finset ℂ) (t : ℕ) :
    IsFiniteMeasure (haggCanonicalMeasure S t) := by
  rw [haggCanonicalMeasure_def]
  exact ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (bogvadHaggMeasure S) univ)⟩

/-- Every `haggCanonicalMeasure S t` is a locally finite Borel measure on $\mathbb{C}$. -/
instance isLocallyFiniteMeasure_haggCanonicalMeasure (S : Finset ℂ) (t : ℕ) :
    IsLocallyFiniteMeasure (haggCanonicalMeasure S t) :=
  inferInstance

/-- For $2 \le |S|$, the total mass of `haggCanonicalMeasure S t` on $\mathbb{C}$ equals
`ENNReal.ofReal (((S.card : ℝ) - 1) / ((S.card : ℝ) + (t : ℝ) - 1))`. -/
theorem haggCanonicalMeasure_univ {S : Finset ℂ} (hS : 2 ≤ S.card) (t : ℕ) :
    haggCanonicalMeasure S t Set.univ =
      ENNReal.ofReal (((S.card : ℝ) - 1) / ((S.card : ℝ) + (t : ℝ) - 1)) := by
  rw [haggCanonicalMeasure_def, smul_apply, smul_eq_mul, bogvadHaggMeasure_univ hS, mul_one]

/-- For $2 \le |S|$ and $1 \le t$, `haggCanonicalMeasure S t` is a strict subprobability measure
($0 < \mu_{\mathrm{can}}(\mathbb{C}) < 1$). -/
theorem haggCanonicalMeasure_univ_lt_one {S : Finset ℂ} (hS : 2 ≤ S.card) {t : ℕ} (ht : 1 ≤ t) :
    0 < haggCanonicalMeasure S t Set.univ ∧ haggCanonicalMeasure S t Set.univ < 1 := by
  rw [haggCanonicalMeasure_univ hS]
  have hcard : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
  have ht_cast : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
  have hnum_pos : 0 < (S.card : ℝ) - 1 := by linarith
  have hden_pos : 0 < (S.card : ℝ) + (t : ℝ) - 1 := by linarith
  refine ⟨ENNReal.ofReal_pos.2 (div_pos hnum_pos hden_pos), ?_⟩
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ((div_lt_one hden_pos).2 (by linarith))

/-- For $2 \le |S|$, the topological support of `haggCanonicalMeasure S t` is contained in the
Voronoi diagram $V_S$. -/
theorem support_haggCanonicalMeasure_subset_voronoiDiagram {S : Finset ℂ} (hS : 2 ≤ S.card)
    (t : ℕ) :
    (haggCanonicalMeasure S t).support ⊆ voronoiDiagram S := by
  have hcompl_zero : haggCanonicalMeasure S t (voronoiDiagram S)ᶜ = 0 := by
    rw [haggCanonicalMeasure_def, smul_apply, smul_eq_mul,
      bogvadHaggMeasure_compl_voronoiDiagram_eq_zero hS, mul_zero]
  simpa only [compl_compl] using Set.compl_subset_compl.mpr
    (Measure.subset_compl_support_of_isOpen (isClosed_voronoiDiagram S).isOpen_compl hcompl_zero)

/-- Polynomial specialization of `haggLimitPotential` away from the zeros of a monic separable
denominator $B$ of degree $\ge 2$:
$\widehat{\Xi}(z) = (\deg B + \deg T - 1)^{-1}
(-\log \psi_S(z) + \log |B(z)| - \log(|\mathrm{LC}(T)| \deg T))$. -/
theorem haggLimitPotential_poleSet_of_eval_ne_zero {B : Polynomial ℂ} (T : Polynomial ℂ)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) {z : ℂ} (hz : B.eval z ≠ 0) :
    haggLimitPotential (poleSet B) T z =
      (((B.natDegree : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) *
        (-Real.log (poleDist (poleSet B) z) + Real.log ‖B.eval z‖ -
          Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))) := by
  have hb_ge : (2 : ℝ) ≤ (B.natDegree : ℝ) := Nat.ofNat_le_cast.2 hB
  have hb1_ne : (B.natDegree : ℝ) - 1 ≠ 0 := by linarith
  have hden_ne : (B.natDegree : ℝ) + (T.natDegree : ℝ) - 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) T.natDegree]
  rw [haggLimitPotential_def, card_poleSet_eq_natDegree hmonic hsep,
    bogvadHaggPotential_poleSet_of_eval_ne_zero hmonic hsep hz]
  field_simp [hb1_ne, hden_ne]

/-- Reciprocal-distance maximum formula for `haggLimitPotential` away from the zeros of a monic
separable denominator $B$ of degree $\ge 2$:
$\widehat{\Xi}(z) = (\deg B + \deg T - 1)^{-1}
(\max_{w \in S} \log(|z - w|^{-1}) + \log |B(z)| - \log(|\mathrm{LC}(T)| \deg T))$. -/
theorem haggLimitPotential_poleSet_eq_sup'_inv_of_eval_ne_zero {B : Polynomial ℂ}
    (T : Polynomial ℂ) (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree)
    (hS : (poleSet B).Nonempty) {z : ℂ} (hz : B.eval z ≠ 0) :
    haggLimitPotential (poleSet B) T z =
      (((B.natDegree : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) *
        (((poleSet B).sup' hS fun w ↦ Real.log (‖z - w‖⁻¹)) + Real.log ‖B.eval z‖ -
          Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))) := by
  have hb_ge : (2 : ℝ) ≤ (B.natDegree : ℝ) := Nat.ofNat_le_cast.2 hB
  have hb1_ne : (B.natDegree : ℝ) - 1 ≠ 0 := by linarith
  have hden_ne : (B.natDegree : ℝ) + (T.natDegree : ℝ) - 1 ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) T.natDegree]
  rw [haggLimitPotential_def, card_poleSet_eq_natDegree hmonic hsep,
    bogvadHaggPotential_poleSet_eq_sup'_inv_of_eval_ne_zero hmonic hsep hS hz]
  field_simp [hb1_ne, hden_ne]

/-- Hägg's limit potential `haggLimitPotential S T` is continuous on all of $\mathbb{C}$. -/
@[fun_prop]
theorem continuous_haggLimitPotential (S : Finset ℂ) (T : Polynomial ℂ) :
    Continuous (haggLimitPotential S T) := by
  have heq : haggLimitPotential S T = fun z ↦
      (((S.card : ℝ) - 1) / ((S.card : ℝ) + (T.natDegree : ℝ) - 1)) * bogvadHaggPotential S z -
        (((S.card : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) *
          Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)) :=
    funext (haggLimitPotential_def S T)
  rw [heq]
  exact (continuous_const.mul (continuous_bogvadHaggPotential S)).sub continuous_const

/-- Hägg's limit potential `haggLimitPotential S T` is locally integrable on $\mathbb{C}$ with
respect to planar Lebesgue measure. -/
theorem locallyIntegrable_haggLimitPotential (S : Finset ℂ) (T : Polynomial ℂ) :
    LocallyIntegrable (haggLimitPotential S T) volume :=
  (continuous_haggLimitPotential S T).locallyIntegrable

/-- For $2 \le |S|$, Hägg's limit potential `haggLimitPotential S T` is plurisubharmonic
(subharmonic) on all of $\mathbb{C}$. -/
theorem isPlurisubharmonicOn_haggLimitPotential {S : Finset ℂ} (hS : 2 ≤ S.card)
    (T : Polynomial ℂ) :
    Complex.IsPlurisubharmonicOn (fun z ↦ (haggLimitPotential S T z : EReal)) Set.univ := by
  have hcard : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
  have hα_nn : 0 ≤ ((S.card : ℝ) - 1) / ((S.card : ℝ) + (T.natDegree : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) T.natDegree])
  set c : ℝ :=
    (((S.card : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))
  have hscaled := (isPlurisubharmonicOn_bogvadHaggPotential hS).const_mul hα_nn
  have hshifted := hscaled.add (Complex.isPlurisubharmonicOn_coe_const (-c) Set.univ)
  refine hshifted.congr fun z _ ↦ ?_
  rw [Pi.add_apply, haggLimitPotential_def, ← EReal.coe_mul, ← EReal.coe_add]
  congr 1

/-- For $2 \le |S|$, `haggCanonicalMeasure S T.natDegree` is the distributional Riesz measure
$(2\pi)^{-1} \Delta \widehat{\Xi}$ of `haggLimitPotential S T`. -/
theorem isDistributionalRieszMeasure_haggLimitPotential {S : Finset ℂ} (hS : 2 ≤ S.card)
    (T : Polynomial ℂ) :
    IsDistributionalRieszMeasure (haggLimitPotential S T)
      (haggCanonicalMeasure S T.natDegree) := by
  rw [isDistributionalRieszMeasure_iff]
  refine ⟨locallyIntegrable_haggLimitPotential S T, inferInstance, fun φ ↦ ?_⟩
  set α : ℝ := ((S.card : ℝ) - 1) / ((S.card : ℝ) + (T.natDegree : ℝ) - 1)
  set c : ℝ :=
    (((S.card : ℝ) + (T.natDegree : ℝ) - 1)⁻¹) * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))
  have hcard : (2 : ℝ) ≤ (S.card : ℝ) := Nat.ofNat_le_cast.2 hS
  have hα_nn : 0 ≤ α :=
    div_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) T.natDegree])
  have hφ2 : ContDiff ℝ 2 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
  have hφc : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hΔc : HasCompactSupport (Δ (φ : ℂ → ℝ)) := hφc.laplacian
  have hΔ_cont : Continuous (Δ (φ : ℂ → ℝ)) := hφ2.continuous_laplacian
  have hint_bh : Integrable (fun z ↦ bogvadHaggPotential S z * Δ (φ : ℂ → ℝ) z) volume :=
    (locallyIntegrable_bogvadHaggPotential S).integrable_smul_right_of_hasCompactSupport hΔ_cont hΔc
  have hint_scaled : Integrable (fun z ↦ (α * bogvadHaggPotential S z) * Δ (φ : ℂ → ℝ) z) volume :=
    (hint_bh.const_mul α).congr (ae_of_all _ fun z ↦ (mul_assoc _ _ _).symm)
  have hint_c : Integrable (fun z ↦ c * Δ (φ : ℂ → ℝ) z) volume :=
    (hΔ_cont.integrable_of_hasCompactSupport hΔc).const_mul c
  have hc_zero : ∫ z, c * Δ (φ : ℂ → ℝ) z = 0 := by
    rw [integral_const_mul, TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport hφ2 hφc,
      mul_zero]
  have hfn : (fun z ↦ haggLimitPotential S T z * Δ (φ : ℂ → ℝ) z) =
      fun z ↦ (α * bogvadHaggPotential S z) * Δ (φ : ℂ → ℝ) z - c * Δ (φ : ℂ → ℝ) z := by
    ext z
    rw [haggLimitPotential_def, sub_mul]
  have hmul_assoc : (fun z ↦ (α * bogvadHaggPotential S z) * Δ (φ : ℂ → ℝ) z) =
      fun z ↦ α * (bogvadHaggPotential S z * Δ (φ : ℂ → ℝ) z) :=
    funext fun _ ↦ mul_assoc _ _ _
  rw [hfn, integral_sub hint_scaled hint_c, hc_zero, sub_zero, hmul_assoc, integral_const_mul,
    mul_left_comm, integral_bogvadHaggPotential_mul_laplacian hS φ, haggCanonicalMeasure_def,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hα_nn]

/-! ### 4. Proof of Hägg's Theorem: Shifted Potentials, Vague Limit, and Unshifted Divergence -/

/-- For any reduced rational function $A/B$ with monic $B$ of degree $\ge 2$, polynomial $T$ of
degree $\ge 1$, and $n \ge 1$, the zero-counting measure of `expDerivNum A B T n` is a Borel
probability measure on $\mathbb{C}$. -/
theorem isProbabilityMeasure_zeroCountingMeasure_expDerivNum {A B T : Polynomial ℂ}
    (hcop : IsCoprime A B) (hmonic : B.Monic) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (zeroCountingMeasure (expDerivNum A B T n)) := by
  refine isProbabilityMeasure_zeroCountingMeasure ?_
  rw [natDegree_expDerivNum hcop hmonic (by omega) hT n]
  have hd : 1 ≤ B.natDegree + T.natDegree - 1 := by omega
  have hmul : 1 ≤ n * (B.natDegree + T.natDegree - 1) := Nat.mul_le_mul hn hd
  omega

/-- Pointwise convergence off $V_S \cup S$ of the factorially shifted logarithmic potentials
`haggShiftedLogPotential A B T n z` to `haggLimitPotential (poleSet B) T z`. -/
theorem tendsto_haggShiftedLogPotential {A B T : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree)
    {z : ℂ} (hz : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ)) :
    Tendsto (fun n ↦ haggShiftedLogPotential A B T n z) atTop
      (nhds (haggLimitPotential (poleSet B) T z)) := by
  have hB1 : 1 ≤ B.natDegree := by omega
  have hA_ne : A ≠ 0 := ne_zero_of_isCoprime_of_pos_natDegree hcop hB1
  have hT_ne : T ≠ 0 := by rintro rfl; simp at hT
  have hzB : B.eval z ≠ 0 := by
    rw [ne_eq, ← mem_poleSet_iff hmonic.ne_zero]
    intro hmem
    exact hz (Set.mem_union_right _ (Finset.mem_coe.2 hmem))
  have hB_pos : 0 < ‖B.eval z‖ := norm_pos_iff.mpr hzB
  have hAlc_pos : 0 < ‖A.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
  have hTlc_pos : 0 < ‖T.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hT_ne)
  have ht_pos : (0 : ℝ) < (T.natDegree : ℝ) := Nat.cast_pos.mpr hT
  have hTprod_pos : 0 < ‖T.leadingCoeff‖ * (T.natDegree : ℝ) := mul_pos hTlc_pos ht_pos
  set a : ℕ := A.natDegree
  set d : ℕ := B.natDegree + T.natDegree - 1
  have hd_pos : 0 < d := by omega
  have hev_eval : ∀ᶠ n : ℕ in atTop, (expDerivNum A B T n).eval z ≠ 0 :=
    eventually_expDerivNum_eval_ne_zero T hcop hmonic hsep hB1 hz
  have hlog_growth :=
    tendsto_log_norm_iteratedDeriv_ratEval_mul_exp_div_nat T hcop hmonic hsep hB1 hz
  have hterm1 :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) / ((a + n * d : ℕ) : ℝ)) *
            (Real.log
                ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
                  (n.factorial : ℂ)‖ /
              (n : ℝ)))
        atTop (nhds ((d : ℝ)⁻¹ * (-Real.log (poleDist (poleSet B) z)))) :=
    (tendsto_nat_div_linear_atTop (a := a) hd_pos).mul hlog_growth
  have hterm2 :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((a + n * d : ℕ) : ℝ) * Real.log ‖B.eval z‖)
        atTop (nhds ((d : ℝ)⁻¹ * Real.log ‖B.eval z‖)) :=
    (tendsto_succ_div_linear_atTop (a := a) hd_pos).mul tendsto_const_nhds
  have hterm3 :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) / ((a + n * d : ℕ) : ℝ)) * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)))
        atTop (nhds ((d : ℝ)⁻¹ * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)))) :=
    (tendsto_nat_div_linear_atTop (a := a) hd_pos).mul tendsto_const_nhds
  have hterm4 :
      Tendsto (fun n : ℕ ↦ ((T.eval z).re + Real.log ‖A.leadingCoeff‖) / ((a + n * d : ℕ) : ℝ))
        atTop (nhds 0) :=
    tendsto_const_div_linear_atTop hd_pos ((T.eval z).re + Real.log ‖A.leadingCoeff‖)
  have hcomb := ((hterm1.add hterm2).sub hterm3).sub hterm4
  have hd_cast : (d : ℝ) = (B.natDegree : ℝ) + (T.natDegree : ℝ) - 1 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ B.natDegree + T.natDegree), Nat.cast_add, Nat.cast_one]
  have hlim_eq :
      ((d : ℝ)⁻¹ * (-Real.log (poleDist (poleSet B) z)) + (d : ℝ)⁻¹ * Real.log ‖B.eval z‖ -
          (d : ℝ)⁻¹ * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)) - 0) =
        haggLimitPotential (poleSet B) T z := by
    rw [sub_zero, haggLimitPotential_poleSet_of_eval_ne_zero T hmonic hsep hB hzB, ← hd_cast]
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_eval] with n hn hne_z
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg_n : (expDerivNum A B T n).natDegree = a + n * d :=
    natDegree_expDerivNum hcop hmonic hB1 hT n
  have hdeg_pos : 1 ≤ (expDerivNum A B T n).natDegree := by rw [hdeg_n]; nlinarith
  have hdn_ne : ((a + n * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdn_comm : n * (B.natDegree + T.natDegree - 1) + A.natDegree = a + n * d :=
    Nat.add_comm _ _
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : 0 < ‖(B.eval z) ^ (n + 1)‖ := by
    rw [norm_pow]
    exact pow_pos hB_pos (n + 1)
  have heval_pos : 0 < ‖(expDerivNum A B T n).eval z‖ := norm_pos_iff.mpr hne_z
  have hexp_pos : 0 < ‖Complex.exp (T.eval z)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
  have hiter_eq := iteratedDeriv_ratEval_mul_exp A B T n hzB
  have hlog_iter :
      Real.log
          ‖iteratedDeriv n (fun w ↦ ratEval A B w * Complex.exp (T.eval w)) z /
            (n.factorial : ℂ)‖ =
        Real.log ‖(expDerivNum A B T n).eval z‖ + (T.eval z).re -
          (((n : ℝ) + 1) * Real.log ‖B.eval z‖ + Real.log (n.factorial : ℝ)) := by
    rw [hiter_eq, mul_div_right_comm, div_div, norm_mul, norm_div, norm_mul,
      Complex.norm_natCast,
      Real.log_mul (div_pos heval_pos (mul_pos hpow_pos hfac_pos)).ne' hexp_pos.ne',
      Real.log_div heval_pos.ne' (mul_pos hpow_pos hfac_pos).ne',
      Real.log_mul hpow_pos.ne' hfac_pos.ne', norm_pow, Real.log_pow, Nat.cast_add, Nat.cast_one,
      Complex.norm_exp, Real.log_exp]
    ring
  have hlog_lc :
      Real.log ‖(expDerivNum A B T n).leadingCoeff‖ =
        Real.log ‖A.leadingCoeff‖ +
          (n : ℝ) * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)) := by
    have hpow_t_pos : 0 < ‖((T.natDegree : ℂ) * T.leadingCoeff) ^ n‖ := by
      rw [norm_pow, norm_mul, Complex.norm_natCast, mul_comm]
      exact pow_pos hTprod_pos n
    rw [leadingCoeff_expDerivNum hcop hmonic hB1 hT n, norm_mul,
      Real.log_mul hAlc_pos.ne' hpow_t_pos.ne', norm_pow, norm_mul, Complex.norm_natCast,
      mul_comm (T.natDegree : ℝ), Real.log_pow]
  rw [haggShiftedLogPotential_def, hdn_comm,
    logPotential_zeroCountingMeasure_of_eval_ne_zero hdeg_pos hne_z, hdeg_n, hlog_lc, hlog_iter]
  field_simp [hn_ne, hdn_ne]
  ring

/-- Local $L^1(\mathbb{C})$ convergence of the factorially shifted logarithmic potentials
`haggShiftedLogPotential A B T` to `haggLimitPotential (poleSet B) T`. -/
theorem tendstoL1Loc_haggShiftedLogPotential {A B T : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) :
    TendstoL1Loc (haggShiftedLogPotential A B T) (haggLimitPotential (poleSet B) T) := by
  set c : ℕ → ℝ := fun n ↦
    Real.log (n.factorial : ℝ) /
      ((n * (B.natDegree + T.natDegree - 1) + A.natDegree : ℕ) : ℝ)
  have hprob_shift :
      ∀ k : ℕ, IsProbabilityMeasure (zeroCountingMeasure (expDerivNum A B T (k + 1))) :=
    fun k ↦ isProbabilityMeasure_zeroCountingMeasure_expDerivNum hcop hmonic hB hT (Nat.succ_pos k)
  have hsupp_shift : ∀ k : ℕ, ∃ r,
      zeroCountingMeasure (expDerivNum A B T (k + 1)) (Metric.closedBall 0 r)ᶜ = 0 :=
    fun k ↦ exists_supp_zeroCountingMeasure (expDerivNum A B T (k + 1))
  have hae : ∀ᵐ z ∂volume,
      Tendsto
        (fun k ↦ logPotential (zeroCountingMeasure (expDerivNum A B T (k + 1))) z - c (k + 1))
        atTop (nhds (haggLimitPotential (poleSet B) T z)) := by
    have hnull : ∀ᵐ z ∂volume, z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ) := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using
        volume_voronoiDiagram_union_poles_eq_zero (poleSet B)
    filter_upwards [hnull] with z hz
    have hpt := (Filter.tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_haggShiftedLogPotential hcop hmonic hsep hB hT hz)
    exact hpt.congr fun k ↦ haggShiftedLogPotential_def A B T (k + 1) z
  have hl1_shift :
      TendstoL1Loc (fun k ↦ haggShiftedLogPotential A B T (k + 1))
        (haggLimitPotential (poleSet B) T) := by
    have hraw := tendstoL1Loc_shifted_logPotential hprob_shift hsupp_shift
      (locallyIntegrable_haggLimitPotential (poleSet B) T) hae
    refine tendstoL1Loc_of_eventuallyEq (fun k ↦ ?_)
      (Eventually.of_forall fun k ↦ (funext (haggShiftedLogPotential_def A B T (k + 1))).symm) hraw
    exact (locallyIntegrable_logPotential
      (exists_supp_zeroCountingMeasure (expDerivNum A B T (k + 1)))).sub
      (locallyIntegrable_const (c (k + 1)))
  have hloc0 : LocallyIntegrable (haggShiftedLogPotential A B T 0) volume := by
    have heq0 : haggShiftedLogPotential A B T 0 =
        fun z ↦ logPotential (zeroCountingMeasure (expDerivNum A B T 0)) z - c 0 :=
      funext (haggShiftedLogPotential_def A B T 0)
    rw [heq0]
    have := isFiniteMeasure_zeroCountingMeasure (expDerivNum A B T 0)
    exact (locallyIntegrable_logPotential
      (exists_supp_zeroCountingMeasure (expDerivNum A B T 0))).sub
      (locallyIntegrable_const (c 0))
  exact tendstoL1Loc_of_shift_one hloc0 hl1_shift

/-- Extended-real `TendstoL1LocEReal` companion to `tendstoL1Loc_haggShiftedLogPotential` for the
shifted $[-\infty, \infty)$-valued logarithmic potentials of `expDerivNum A B T n`. -/
theorem tendstoL1LocEReal_haggShiftedLogPotential {A B T : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) :
    TendstoL1LocEReal
      (fun n z ↦
        erealLogPotential (zeroCountingMeasure (expDerivNum A B T n)) z -
          ((Real.log (n.factorial : ℝ) /
            ((n * (B.natDegree + T.natDegree - 1) + A.natDegree : ℕ) : ℝ) : ℝ) : EReal))
      (haggLimitPotential (poleSet B) T) := by
  refine tendstoL1LocEReal_of_tendstoL1Loc (fun n ↦ ?_)
    (tendstoL1Loc_haggShiftedLogPotential hcop hmonic hsep hB hT)
  have := isFiniteMeasure_zeroCountingMeasure (expDerivNum A B T n)
  filter_upwards [erealLogPotential_ae_eq_coe_logPotential
    (exists_supp_zeroCountingMeasure (expDerivNum A B T n))] with z hz
  rw [hz, ← EReal.coe_sub, ← haggShiftedLogPotential_def]

/-- Vague convergence on $\mathbb{C}$ of the normalized zero-counting measures of
`expDerivNum A B T n` to Hägg's canonical subprobability measure
`haggCanonicalMeasure (poleSet B) T.natDegree`. -/
theorem tendstoVaguely_zeroCountingMeasure_expDerivNum {A B T : Polynomial ℂ}
    (hcop : IsCoprime A B) (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree)
    (hT : 1 ≤ T.natDegree) :
    MeasureTheory.TendstoVaguely (fun n ↦ zeroCountingMeasure (expDerivNum A B T n)) Filter.atTop
      (haggCanonicalMeasure (poleSet B) T.natDegree) := by
  have hS_card : 2 ≤ (poleSet B).card := by
    rw [card_poleSet_eq_natDegree hmonic hsep]
    exact hB
  set c : ℕ → ℝ := fun n ↦
    Real.log (n.factorial : ℝ) /
      ((n * (B.natDegree + T.natDegree - 1) + A.natDegree : ℕ) : ℝ)
  have hprob_shift :
      ∀ k : ℕ, IsProbabilityMeasure (zeroCountingMeasure (expDerivNum A B T (k + 1))) :=
    fun k ↦ isProbabilityMeasure_zeroCountingMeasure_expDerivNum hcop hmonic hB hT (Nat.succ_pos k)
  have hsupp_shift : ∀ k : ℕ, ∃ r,
      zeroCountingMeasure (expDerivNum A B T (k + 1)) (Metric.closedBall 0 r)ᶜ = 0 :=
    fun k ↦ exists_supp_zeroCountingMeasure (expDerivNum A B T (k + 1))
  have hl1_full := tendstoL1Loc_haggShiftedLogPotential hcop hmonic hsep hB hT
  rw [tendstoL1Loc_iff] at hl1_full
  have hl1_shift :
      TendstoL1Loc
        (fun k z ↦ logPotential (zeroCountingMeasure (expDerivNum A B T (k + 1))) z - c (k + 1))
        (haggLimitPotential (poleSet B) T) := by
    rw [tendstoL1Loc_iff]
    refine ⟨fun k ↦ ?_, hl1_full.2.1, fun K hK ↦ ?_⟩
    · have hk := hl1_full.1 (k + 1)
      rwa [funext (haggShiftedLogPotential_def A B T (k + 1))] at hk
    · have hk := (Filter.tendsto_add_atTop_iff_nat 1).mpr (hl1_full.2.2 K hK)
      exact hk.congr fun k ↦ by simp_rw [haggShiftedLogPotential_def]; rfl
  have hriesz :=
    (isDistributionalRieszMeasure_iff.1
      (isDistributionalRieszMeasure_haggLimitPotential hS_card T)).2.2
  have hvague_shift :=
    (tendstoVaguely_of_tendstoL1Loc_shifted_logPotential hprob_shift hsupp_shift hl1_shift
      hriesz).1
  exact tendstoVaguely_of_shift_one hvague_shift

/-! ### 5. Divergence of the Unshifted Logarithmic Potentials for $(A/B) e^T$ -/

private lemma pow_le_factorial_add (M k : ℕ) : M ^ k ≤ (M + k).factorial := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.add_zero]
    exact Nat.factorial_pos M
  | succ k ih =>
    rw [pow_succ', ← Nat.add_assoc, Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Superlinear growth of $\log(n!)$: for any $a \in \mathbb{N}$ and $0 < d$, the ratio
$\frac{\log(n!)}{n d + a}$ diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_log_factorial_div_linear_atTop {a d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ) / ((n * d + a : ℕ) : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  set R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (Real.exp (2 * ((d : ℝ) + 1) * R₀))
  have hexp_gt_one : 1 < Real.exp (2 * ((d : ℝ) + 1) * R₀) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hM_real_gt_one : (1 : ℝ) < (M : ℝ) := hexp_gt_one.trans hM_gt
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans hM_real_gt_one
  have hlogM_gt : 2 * ((d : ℝ) + 1) * R₀ < Real.log (M : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hM_gt
    rwa [Real.log_exp] at h
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_real_gt_one
  refine Filter.eventually_atTop.mpr ⟨max (2 * M) (max a 1), fun n hn ↦ ?_⟩
  have hn_2M : 2 * M ≤ n := (le_max_left _ _).trans hn
  have hn_a : a ≤ n := (le_max_left a 1).trans ((le_max_right _ _).trans hn)
  have hn_1 : 1 ≤ n := (le_max_right a 1).trans ((le_max_right _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_1
  have hden_pos : (0 : ℝ) < ((n * d + a : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
  have hfac_ge : (M : ℝ) ^ (n - M) ≤ (n.factorial : ℝ) := by
    have hnat : M ^ (n - M) ≤ n.factorial := by
      simpa only [Nat.add_sub_of_le (by omega : M ≤ n)] using pow_le_factorial_add M (n - M)
    exact_mod_cast hnat
  have hlog_ge : ((n - M : ℕ) : ℝ) * Real.log (M : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.log_le_log (pow_pos hM_pos _) hfac_ge
    rwa [Real.log_pow] at h
  have hhalf : (n : ℝ) / 2 ≤ ((n - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : M ≤ n)]
    have h2M : 2 * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2M
    linarith
  have hden_le : ((n * d + a : ℕ) : ℝ) ≤ (n : ℝ) * ((d : ℝ) + 1) := by
    have hnat : n * d + a ≤ n * (d + 1) := by nlinarith
    exact_mod_cast hnat
  calc
    R ≤ R₀ := le_max_left R 1
    _ ≤ Real.log (M : ℝ) / (2 * ((d : ℝ) + 1)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
    _ = ((n : ℝ) / 2) * Real.log (M : ℝ) / ((n : ℝ) * ((d : ℝ) + 1)) := by
        field_simp [hn_pos.ne', hd1_pos.ne']
    _ ≤ ((n - M : ℕ) : ℝ) * Real.log (M : ℝ) / ((n : ℝ) * ((d : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf hlogM_pos.le)
          (mul_pos hn_pos hd1_pos).le
    _ ≤ ((n - M : ℕ) : ℝ) * Real.log (M : ℝ) / ((n * d + a : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogM_pos.le) hden_pos hden_le
    _ ≤ Real.log (n.factorial : ℝ) / ((n * d + a : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlog_ge hden_pos.le

private lemma expDerivNum_eval_of_root (A B T : Polynomial ℂ) (n : ℕ) {z₀ : ℂ}
    (hz₀ : B.eval z₀ = 0) :
    (expDerivNum A B T n).eval z₀ =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * A.eval z₀ * (B.derivative.eval z₀) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [expDerivNum_succ, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_natCast, hz₀, mul_zero, zero_sub, ih, Nat.factorial_succ, Nat.cast_mul,
      pow_succ]
    ring

private lemma tendsto_logPotential_expDerivNum_atTop_of_root {A B T : Polynomial ℂ}
    (hcop : IsCoprime A B) (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree)
    (hT : 1 ≤ T.natDegree) {z₀ : ℂ} (hz₀ : B.eval z₀ = 0) :
    Tendsto (fun n ↦ logPotential (zeroCountingMeasure (expDerivNum A B T n)) z₀) atTop atTop := by
  have hB1 : 1 ≤ B.natDegree := by omega
  have hA_ne : A ≠ 0 := ne_zero_of_isCoprime_of_pos_natDegree hcop hB1
  have hT_ne : T ≠ 0 := by rintro rfl; simp at hT
  have hAz₀_ne : A.eval z₀ ≠ 0 := by
    intro h0
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congr_arg (Polynomial.eval z₀) huv
    simp [h0, hz₀] at h1
  have hB'z₀_ne : B.derivative.eval z₀ ≠ 0 :=
    hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hz₀)
  have hAz₀_pos : 0 < ‖A.eval z₀‖ := norm_pos_iff.mpr hAz₀_ne
  have hB'z₀_pos : 0 < ‖B.derivative.eval z₀‖ := norm_pos_iff.mpr hB'z₀_ne
  have hAlc_pos : 0 < ‖A.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hA_ne)
  have hTlc_pos : 0 < ‖T.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hT_ne)
  have ht_pos : (0 : ℝ) < (T.natDegree : ℝ) := Nat.cast_pos.mpr hT
  have hTprod_pos : 0 < ‖T.leadingCoeff‖ * (T.natDegree : ℝ) := mul_pos hTlc_pos ht_pos
  set a : ℕ := A.natDegree
  set d : ℕ := B.natDegree + T.natDegree - 1
  have hd_pos : 0 < d := by omega
  have hrem_lim :
      Tendsto
        (fun n : ℕ ↦
          ((n : ℝ) / ((a + n * d : ℕ) : ℝ)) *
              (Real.log ‖B.derivative.eval z₀‖ -
                Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))) +
            (Real.log ‖A.eval z₀‖ - Real.log ‖A.leadingCoeff‖) / ((a + n * d : ℕ) : ℝ))
        atTop
        (nhds
          ((d : ℝ)⁻¹ *
              (Real.log ‖B.derivative.eval z₀‖ -
                Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ))) +
            0)) :=
    ((tendsto_nat_div_linear_atTop (a := a) hd_pos).mul tendsto_const_nhds).add
      (tendsto_const_div_linear_atTop hd_pos (Real.log ‖A.eval z₀‖ - Real.log ‖A.leadingCoeff‖))
  have hfac_top :
      Tendsto (fun n : ℕ ↦ Real.log (n.factorial : ℝ) / ((a + n * d : ℕ) : ℝ)) atTop atTop :=
    (tendsto_log_factorial_div_linear_atTop (a := a) hd_pos).congr fun n ↦ by rw [Nat.add_comm]
  have hsum_top := hfac_top.atTop_add hrem_lim
  refine hsum_top.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hdeg_n : (expDerivNum A B T n).natDegree = a + n * d :=
    natDegree_expDerivNum hcop hmonic hB1 hT n
  have hdeg_pos : 1 ≤ (expDerivNum A B T n).natDegree := by rw [hdeg_n]; nlinarith
  have hdn_ne : ((a + n * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heval_eq := expDerivNum_eval_of_root A B T n hz₀
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hB'pow_pos : 0 < ‖(B.derivative.eval z₀) ^ n‖ := by
    rw [norm_pow]
    exact pow_pos hB'z₀_pos n
  have heval_ne : (expDerivNum A B T n).eval z₀ ≠ 0 := by
    rw [heval_eq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hAz₀_ne) (pow_ne_zero n hB'z₀_ne)
  have hlog_eval :
      Real.log ‖(expDerivNum A B T n).eval z₀‖ =
        Real.log (n.factorial : ℝ) + Real.log ‖A.eval z₀‖ +
          (n : ℝ) * Real.log ‖B.derivative.eval z₀‖ := by
    rw [heval_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast,
      Real.log_mul (mul_pos hfac_pos hAz₀_pos).ne' hB'pow_pos.ne',
      Real.log_mul hfac_pos.ne' hAz₀_pos.ne', norm_pow, Real.log_pow]
  have hlog_lc :
      Real.log ‖(expDerivNum A B T n).leadingCoeff‖ =
        Real.log ‖A.leadingCoeff‖ +
          (n : ℝ) * Real.log (‖T.leadingCoeff‖ * (T.natDegree : ℝ)) := by
    have hpow_t_pos : 0 < ‖((T.natDegree : ℂ) * T.leadingCoeff) ^ n‖ := by
      rw [norm_pow, norm_mul, Complex.norm_natCast, mul_comm]
      exact pow_pos hTprod_pos n
    rw [leadingCoeff_expDerivNum hcop hmonic hB1 hT n, norm_mul,
      Real.log_mul hAlc_pos.ne' hpow_t_pos.ne', norm_pow, norm_mul, Complex.norm_natCast,
      mul_comm (T.natDegree : ℝ), Real.log_pow]
  rw [logPotential_zeroCountingMeasure_of_eval_ne_zero hdeg_pos heval_ne, hdeg_n, hlog_eval,
    hlog_lc]
  field_simp [hdn_ne]
  ring

/-- Pointwise divergence to $+\infty$ of the unshifted logarithmic potentials
`logPotential (zeroCountingMeasure (expDerivNum A B T n)) z` at **every** point
$z \notin \mathrm{voronoiDiagram}(\mathrm{poleSet}(B))$ (including at the poles of $A/B$). -/
theorem tendsto_logPotential_expDerivNum_atTop {A B T : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree)
    {z : ℂ} (hz : z ∉ voronoiDiagram (poleSet B)) :
    Tendsto (fun n ↦ logPotential (zeroCountingMeasure (expDerivNum A B T n)) z) atTop atTop := by
  by_cases hzB : B.eval z = 0
  · exact tendsto_logPotential_expDerivNum_atTop_of_root hcop hmonic hsep hB hT hzB
  · have hz_union : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ) := by
      rw [Set.mem_union, not_or]
      refine ⟨hz, ?_⟩
      rw [Finset.mem_coe, mem_poleSet_iff hmonic.ne_zero]
      exact hzB
    have hshift := tendsto_haggShiftedLogPotential hcop hmonic hsep hB hT hz_union
    have hd_pos : 0 < B.natDegree + T.natDegree - 1 := by omega
    have hfac := tendsto_log_factorial_div_linear_atTop (a := A.natDegree) hd_pos
    have hsum := hfac.atTop_add hshift
    refine hsum.congr fun n ↦ ?_
    rw [haggShiftedLogPotential_def]
    ring

/-- Extended-real pointwise divergence to $+\infty$ (`⊤ : EReal`) of
`erealLogPotential (zeroCountingMeasure (expDerivNum A B T n)) z` at every point
$z \notin \mathrm{voronoiDiagram}(\mathrm{poleSet}(B))$. -/
theorem tendsto_erealLogPotential_expDerivNum_top {A B T : Polynomial ℂ} (hcop : IsCoprime A B)
    (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree)
    {z : ℂ} (hz : z ∉ voronoiDiagram (poleSet B)) :
    Tendsto (fun n ↦ erealLogPotential (zeroCountingMeasure (expDerivNum A B T n)) z)
      atTop (nhds (⊤ : EReal)) := by
  have hreal := tendsto_logPotential_expDerivNum_atTop hcop hmonic hsep hB hT hz
  have hcoe :
      Tendsto (fun n ↦ (logPotential (zeroCountingMeasure (expDerivNum A B T n)) z : EReal))
        atTop (nhds (⊤ : EReal)) :=
    EReal.tendsto_coe_atTop.comp hreal
  have hev_eval : ∀ᶠ n : ℕ in atTop, (expDerivNum A B T n).eval z ≠ 0 := by
    by_cases hzB : B.eval z = 0
    · refine Eventually.of_forall fun n ↦ ?_
      have hAz_ne : A.eval z ≠ 0 := by
        intro h0
        rcases hcop with ⟨u, v, huv⟩
        have h1 := congr_arg (Polynomial.eval z) huv
        simp [h0, hzB] at h1
      have hB'z_ne : B.derivative.eval z ≠ 0 :=
        hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hzB)
      rw [expDerivNum_eval_of_root A B T n hzB]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hAz_ne) (pow_ne_zero n hB'z_ne)
    · have hz_union : z ∉ voronoiDiagram (poleSet B) ∪ (poleSet B : Set ℂ) := by
        rw [Set.mem_union, not_or]
        exact ⟨hz, fun hmem ↦ hzB ((mem_poleSet_iff hmonic.ne_zero).1 (Finset.mem_coe.1 hmem))⟩
      exact eventually_expDerivNum_eval_ne_zero T hcop hmonic hsep (by omega) hz_union
  refine hcoe.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hev_eval] with n hn hne
  have hdeg_pos : 1 ≤ (expDerivNum A B T n).natDegree := by
    rw [natDegree_expDerivNum hcop hmonic (by omega) hT n]
    have hd : 1 ≤ B.natDegree + T.natDegree - 1 := by omega
    have hmul : 1 ≤ n * (B.natDegree + T.natDegree - 1) := Nat.mul_le_mul hn hd
    omega
  rw [erealLogPotential_zeroCountingMeasure hdeg_pos z,
    logPotential_zeroCountingMeasure_of_eval_ne_zero hdeg_pos hne,
    ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr hne), ← EReal.coe_mul, ← EReal.coe_sub]

/-- Local $L^1(\mathbb{C})$ divergence of the unshifted logarithmic potentials of
`expDerivNum A B T n`: there exists no locally integrable real limit
$v : \mathbb{C} \to \mathbb{R}$ to which
`logPotential (zeroCountingMeasure (expDerivNum A B T n))` converges in
$L^1_{\mathrm{loc}}(\mathbb{C})$. -/
theorem not_exists_tendstoL1Loc_logPotential_expDerivNum {A B T : Polynomial ℂ}
    (hcop : IsCoprime A B) (hmonic : B.Monic) (hsep : B.Separable) (hB : 2 ≤ B.natDegree)
    (hT : 1 ≤ T.natDegree) :
    ¬ ∃ v : ℂ → ℝ,
      TendstoL1Loc (fun n ↦ logPotential (zeroCountingMeasure (expDerivNum A B T n))) v := by
  rintro ⟨v, hv⟩
  have hshift := tendstoL1Loc_haggShiftedLogPotential hcop hmonic hsep hB hT
  rw [tendstoL1Loc_iff] at hv hshift
  set K : Set ℂ := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall 0 1
  have hvol_pos : 0 < volume.real K := by
    have hball_pos : 0 < volume (Metric.ball (0 : ℂ) 1) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩
    have hK_pos : 0 < volume K := hball_pos.trans_le (measure_mono ball_subset_closedBall)
    exact ENNReal.toReal_pos hK_pos.ne' hK.measure_lt_top.ne
  set s : ℕ → ℝ := fun n ↦
    Real.log (n.factorial : ℝ) /
      ((n * (B.natDegree + T.natDegree - 1) + A.natDegree : ℕ) : ℝ)
  set u : ℕ → ℂ → ℝ := fun n ↦ logPotential (zeroCountingMeasure (expDerivNum A B T n))
  set w : ℂ → ℝ := haggLimitPotential (poleSet B) T
  have hint_vw : IntegrableOn (fun z ↦ |v z - w z|) K volume :=
    ((hv.2.1.integrableOn_isCompact hK).sub (hshift.2.1.integrableOn_isCompact hK)).abs
  set C : ℝ := ∫ z in K, |v z - w z|
  have hlim_rhs :
      Tendsto
        (fun n ↦
          (∫ z in K, |u n z - v z|) + (∫ z in K, |haggShiftedLogPotential A B T n z - w z|) + C)
        atTop (nhds (0 + 0 + C)) :=
    ((hv.2.2 K hK).add (hshift.2.2 K hK)).add tendsto_const_nhds
  rw [zero_add, zero_add] at hlim_rhs
  have hd_pos : 0 < B.natDegree + T.natDegree - 1 := by omega
  have hs_top : Tendsto s atTop atTop :=
    tendsto_log_factorial_div_linear_atTop (a := A.natDegree) hd_pos
  have hmul_top : Tendsto (fun n ↦ volume.real K * s n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hvol_pos hs_top
  have hle : ∀ᶠ n : ℕ in atTop,
      volume.real K * s n ≤
        (∫ z in K, |u n z - v z|) +
          (∫ z in K, |haggShiftedLogPotential A B T n z - w z|) + C := by
    filter_upwards [hs_top.eventually_ge_atTop 0] with n _
    have hint1 : IntegrableOn (fun z ↦ |u n z - v z|) K volume :=
      (((hv.1 n).integrableOn_isCompact hK).sub (hv.2.1.integrableOn_isCompact hK)).abs
    have hint2 : IntegrableOn (fun z ↦ |haggShiftedLogPotential A B T n z - w z|) K volume :=
      (((hshift.1 n).integrableOn_isCompact hK).sub (hshift.2.1.integrableOn_isCompact hK)).abs
    calc
      volume.real K * s n
        = ∫ _z in K, s n := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in K,
            (|u n z - v z| + |haggShiftedLogPotential A B T n z - w z| + |v z - w z|) := by
          refine setIntegral_mono_on (integrableOn_const hK.measure_lt_top.ne)
            ((hint1.add hint2).add hint_vw) hK.measurableSet fun z _ ↦ ?_
          have hid :
              s n = (u n z - v z) - (haggShiftedLogPotential A B T n z - w z) + (v z - w z) := by
            rw [haggShiftedLogPotential_def]
            ring
          have h1 := le_abs_self (s n)
          rw [hid] at h1
          have h2 := abs_add_le ((u n z - v z) - (haggShiftedLogPotential A B T n z - w z))
            (v z - w z)
          have h3 := abs_sub (u n z - v z) (haggShiftedLogPotential A B T n z - w z)
          linarith
      _ = (∫ z in K, |u n z - v z|) +
            (∫ z in K, |haggShiftedLogPotential A B T n z - w z|) + C := by
          rw [integral_add
              (f := fun z ↦ |u n z - v z| + |haggShiftedLogPotential A B T n z - w z|)
              (g := fun z ↦ |v z - w z|) (hint1.add hint2) hint_vw,
            integral_add (f := fun z ↦ |u n z - v z|)
              (g := fun z ↦ |haggShiftedLogPotential A B T n z - w z|) hint1 hint2]
  have hev_lt :
      ∀ᶠ n : ℕ in atTop,
        (∫ z in K, |u n z - v z|) + (∫ z in K, |haggShiftedLogPotential A B T n z - w z|) + C <
          C + 1 :=
    hlim_rhs.eventually (gt_mem_nhds (lt_add_one C))
  obtain ⟨n, hn_ge, hn_le, hn_lt⟩ :=
    ((hmul_top.eventually_ge_atTop (C + 1)).and (hle.and hev_lt)).exists
  linarith

/-- **Hägg's Theorem**: for $f(z) = (A(z)/B(z)) e^{T(z)}$ with $\gcd(A, B) = 1$, $B$ monic of
degree $b \ge 2$ with distinct zeros $S = \mathrm{poleSet}(B)$, and $\deg T = t \ge 1$:
1. the normalized zero-counting measures of the derivative numerators `expDerivNum A B T n`
   converge vaguely on $\mathbb{C}$ to $\mu_{\mathrm{can}} = \frac{b - 1}{b + t - 1} \mu_S$, which
   is supported on the Voronoi diagram $V_S$ and has total mass $\frac{b - 1}{b + t - 1}$;
2. the unshifted logarithmic potentials diverge pointwise to $+\infty$ at every point outside $V_S$
   and fail to converge in $L^1_{\mathrm{loc}}(\mathbb{C})$;
3. the factorially shifted logarithmic potentials `haggShiftedLogPotential A B T n` converge in
   $L^1_{\mathrm{loc}}(\mathbb{C})$ to `haggLimitPotential (poleSet B) T`, whose distributional
   Riesz measure is $\mu_{\mathrm{can}}$. -/
theorem theorem_hagg {A B T : Polynomial ℂ} (hcop : IsCoprime A B) (hmonic : B.Monic)
    (hsep : B.Separable) (hB : 2 ≤ B.natDegree) (hT : 1 ≤ T.natDegree) :
    (MeasureTheory.TendstoVaguely (fun n ↦ zeroCountingMeasure (expDerivNum A B T n)) Filter.atTop
        (haggCanonicalMeasure (poleSet B) T.natDegree) ∧
      (haggCanonicalMeasure (poleSet B) T.natDegree).support ⊆ voronoiDiagram (poleSet B) ∧
      haggCanonicalMeasure (poleSet B) T.natDegree Set.univ =
        ENNReal.ofReal
          (((B.natDegree : ℝ) - 1) / ((B.natDegree : ℝ) + (T.natDegree : ℝ) - 1))) ∧
    ((∀ z ∉ voronoiDiagram (poleSet B),
        Tendsto (fun n ↦ logPotential (zeroCountingMeasure (expDerivNum A B T n)) z) atTop atTop) ∧
      ¬ ∃ v : ℂ → ℝ,
        TendstoL1Loc (fun n ↦ logPotential (zeroCountingMeasure (expDerivNum A B T n))) v) ∧
    TendstoL1Loc (haggShiftedLogPotential A B T) (haggLimitPotential (poleSet B) T) ∧
    IsDistributionalRieszMeasure (haggLimitPotential (poleSet B) T)
      (haggCanonicalMeasure (poleSet B) T.natDegree) := by
  have hcard_eq : (poleSet B).card = B.natDegree := card_poleSet_eq_natDegree hmonic hsep
  have hS_card : 2 ≤ (poleSet B).card := hcard_eq ▸ hB
  refine ⟨⟨tendstoVaguely_zeroCountingMeasure_expDerivNum hcop hmonic hsep hB hT,
      support_haggCanonicalMeasure_subset_voronoiDiagram hS_card T.natDegree, ?_⟩,
    ⟨fun _ hz ↦ tendsto_logPotential_expDerivNum_atTop hcop hmonic hsep hB hT hz,
      not_exists_tendstoL1Loc_logPotential_expDerivNum hcop hmonic hsep hB hT⟩,
    tendstoL1Loc_haggShiftedLogPotential hcop hmonic hsep hB hT,
    isDistributionalRieszMeasure_haggLimitPotential hS_card T⟩
  rw [haggCanonicalMeasure_univ hS_card T.natDegree, hcard_eq]

/-! ### 6. Concrete Two-Pole Benchmark ($A = 1$, $B = X^2 - 1$, $T = X$) -/

private lemma monic_separable_X_sq_sub_one :
    ((Polynomial.X : Polynomial ℂ) ^ 2 - 1).Monic ∧
      ((Polynomial.X : Polynomial ℂ) ^ 2 - 1).Separable ∧
      ((Polynomial.X : Polynomial ℂ) ^ 2 - 1).natDegree = 2 ∧
      poleSet ((Polynomial.X : Polynomial ℂ) ^ 2 - 1) = ({-1, 1} : Finset ℂ) := by
  set B : Polynomial ℂ := Polynomial.X ^ 2 - 1
  have hfact : B = (Polynomial.X - Polynomial.C (-1 : ℂ)) * (Polynomial.X - Polynomial.C 1) := by
    simp only [B, map_neg, map_one, sub_neg_eq_add]
    ring
  have hmonic : B.Monic := by
    rw [hfact]
    exact (Polynomial.monic_X_sub_C (-1)).mul (Polynomial.monic_X_sub_C 1)
  have hdeg : B.natDegree = 2 := by
    rw [hfact, (Polynomial.monic_X_sub_C (-1)).natDegree_mul (Polynomial.monic_X_sub_C 1),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hsep : B.Separable := by
    rw [hfact]
    exact Polynomial.Separable.mul Polynomial.separable_X_sub_C Polynomial.separable_X_sub_C
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by norm_num)))
  have hpole : poleSet B = ({-1, 1} : Finset ℂ) := by
    ext w
    rw [mem_poleSet_iff hmonic.ne_zero, hfact]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg, Or.comm]
  exact ⟨hmonic, hsep, hdeg, hpole⟩

/-- Concrete two-pole specialization of `theorem_bogvad_hagg` and `theorem_hagg` on
$f_0(z) = (z^2 - 1)^{-1}$ and $f_1(z) = (z^2 - 1)^{-1} e^z$, verifying joint satisfiability of all
hypotheses on genuine non-degenerate polynomials: the zero-counting measures of
`derivNum 1 (X^2 - 1) n` converge vaguely to the Bøgvad–Hägg probability measure on the imaginary
axis, while those of `expDerivNum 1 (X^2 - 1) X n` converge vaguely to the half-mass
subprobability measure $\frac{1}{2} \mu_{\{-1, 1\}}$. -/
theorem tendstoVaguely_two_pole_benchmarks :
    MeasureTheory.TendstoVaguely
        (fun n ↦ zeroCountingMeasure (derivNum 1 (Polynomial.X ^ 2 - 1) n)) Filter.atTop
        (bogvadHaggMeasure ({-1, 1} : Finset ℂ)) ∧
      MeasureTheory.TendstoVaguely
        (fun n ↦ zeroCountingMeasure (expDerivNum 1 (Polynomial.X ^ 2 - 1) Polynomial.X n))
        Filter.atTop
        (haggCanonicalMeasure ({-1, 1} : Finset ℂ) 1) ∧
      haggCanonicalMeasure ({-1, 1} : Finset ℂ) 1 Set.univ = ENNReal.ofReal (1 / 2 : ℝ) := by
  obtain ⟨hmonic, hsep, hdeg, hpole⟩ := monic_separable_X_sq_sub_one
  have hcop : IsCoprime (1 : Polynomial ℂ) (Polynomial.X ^ 2 - 1) := isCoprime_one_left
  have hB : 2 ≤ (Polynomial.X ^ 2 - 1 : Polynomial ℂ).natDegree := hdeg.ge
  have hT : 1 ≤ (Polynomial.X : Polynomial ℂ).natDegree := by simp
  have hv1 := (theorem_bogvad_hagg hcop hmonic hsep hB).1
  have hv2 := (theorem_hagg hcop hmonic hsep hB hT).1.1
  have hmass := (theorem_hagg hcop hmonic hsep hB hT).1.2.2
  rw [hpole] at hv1 hv2 hmass
  rw [Polynomial.natDegree_X] at hv2 hmass
  rw [hdeg] at hmass
  refine ⟨hv1, hv2, ?_⟩
  convert hmass using 2
  norm_num

end Papers.arxiv_2604_05189

end
