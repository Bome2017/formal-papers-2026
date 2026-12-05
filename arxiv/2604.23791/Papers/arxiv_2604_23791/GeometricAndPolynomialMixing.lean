module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "Finite-sample
   Borel--Cantelli inequalities under mixing conditions", arXiv:2604.23791,
   https://arxiv.org/abs/2604.23791, DOI: https://doi.org/10.1016/j.spl.2026.110902. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23791.FirstOrderMixingBounds
public import Papers.arxiv_2604_23791.TwoStateMarkovChain
public import PaperLib.Probability.BorelCantelli.KochenStone
public import PaperLib.Probability.ContactProcessPhaseTransition.TreeMacroSurvival

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Geometric $\varphi$-Mixing, Polynomial $\alpha$-Mixing, and Classical Comparison Bounds

This module formalizes Section 4 (`sec:ex`, "An example and comparisons") of Chatchawan Panraksa,
*Finite-sample Borel--Cantelli inequalities under mixing conditions* (`arXiv:2604.23791v3`,
`manuscript.tex`), together with supplemental polynomial $\alpha$-mixing and numerical table
extensions:

- **Geometrically $\varphi$-mixing sequences** (Proposition 4.1, `prop:geom`): fixed-spacing finite
  union lower bounds under geometric $\varphi$-mixing decay $\varphi(n) \le C \rho^n$ and uniform
  positive lower mass $p > 0$.
- **Stationary two-state Markov chain instantiation and supplemental numerical checks** (Section 4,
  `sec:ex`): event-sequence geometric $\varphi$-mixing bound $\varphi_A(n) \le |1-a-b|^n$,
  fixed-spacing union lower bound, plus supplemental optimized two-state bound $B_{\mathrm{opt}}$
  and numerical table checks.
- **Supplemental polynomially $\alpha$-mixing sequences**: finite-sample
  union lower bounds under polynomial strong-mixing decay $\alpha(n) \le C n^{-\gamma}$ for
  general exponent parameter $\theta \in (0, 1]$ and the balanced specialization
  $\theta = 2 / (\gamma + 2)$.
- **Comparison with classical second-moment Borel--Cantelli bounds** (Section 4, `sec:ex`):
  the finite-sample Chung--Erdős / Paley--Zygmund union lower bound via the pairwise overlap matrix
  sum and the asymptotic Kochen--Stone limsup inequality bridged to
  `PaperLib.Probability.BorelCantelli.KochenStone`.

## Main declarations

- `Papers.«arxiv-2604.23791».finPhiMixing_geom_union_ge`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_geom_union_ge`.
- `Papers.«arxiv-2604.23791».seqPhiMixing_twoStateEvent_le`,
  `Papers.«arxiv-2604.23791».twoStateLaw_geom_union_ge`,
  `Papers.«arxiv-2604.23791».twoStateOptBound`,
  `Papers.«arxiv-2604.23791».twoStateOptBound_le_union`,
  `Papers.«arxiv-2604.23791».twoState_table_row1`,
  `Papers.«arxiv-2604.23791».twoState_table_row2`.
- `Papers.«arxiv-2604.23791».finAlphaMixing_poly_union_ge_param`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_poly_union_ge_param`,
  `Papers.«arxiv-2604.23791».finAlphaMixing_poly_union_ge`,
  `Papers.«arxiv-2604.23791».seqAlphaMixing_poly_union_ge`.
- `Papers.«arxiv-2604.23791».pairwiseOverlapMatrixSum`,
  `Papers.«arxiv-2604.23791».chungErdos_union_ge`,
  `Papers.«arxiv-2604.23791».prefixEventCount_shift_eq`,
  `Papers.«arxiv-2604.23791».prefixCorrelationRatio_shift_eq`,
  `Papers.«arxiv-2604.23791».kochenStone_limsup_ge`,
  `Papers.«arxiv-2604.23791».kochenStone_limsup_ge_of_isPairwiseQuasiIndepSet`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`, Section 4, `sec:ex`):

- Proposition 4.1 (`prop:geom`):
  `finPhiMixing_geom_union_ge`, `seqPhiMixing_geom_union_ge`.
- Two-state Markov chain instantiation (Section 4, `sec:ex`):
  `seqPhiMixing_twoStateEvent_le`, `twoStateLaw_geom_union_ge` (plus supplemental
  `twoStateOptBound`, `twoStateOptBound_def`, `bddAbove_twoStateOptBound_range`,
  `twoStateOptBound_le_union`, `twoState_table_row1`, `twoState_table_row2`).
- Comparison with classical bounds (Section 4, `sec:ex`):
  - Chung--Erdős / Paley--Zygmund: `pairwiseOverlapMatrixSum`, `pairwiseOverlapMatrixSum_def`,
    `pairwiseOverlapMatrixSum_nonneg`, `chungErdos_union_ge`.
  - Kochen--Stone: `prefixEventCount_shift_eq`, `prefixCorrelationRatio_shift_eq`,
    `kochenStone_limsup_ge`, `kochenStone_limsup_ge_of_isPairwiseQuasiIndepSet`.
- Supplemental polynomial $\alpha$-mixing extensions:
  `finAlphaMixing_poly_union_ge_param`, `seqAlphaMixing_poly_union_ge_param`,
  `finAlphaMixing_poly_union_ge`, `seqAlphaMixing_poly_union_ge`.
-/

public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Geometrically $\varphi$-mixing sequences (Section 4, Proposition 4.1) -/

section GeometricPhiMixing

private lemma mul_natCast_le_eventMassSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (N : ℕ) {p : ℝ} (hp_le : ∀ k ∈ Finset.Icc 1 N, p ≤ P.real (A k)) :
    p * (N : ℝ) ≤ eventMassSum P A N := by
  calc
    p * (N : ℝ) = ∑ _k ∈ Finset.Icc 1 N, p := by simp [mul_comm]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, P.real (A k) := Finset.sum_le_sum hp_le
    _ = eventMassSum P A N := (eventMassSum_def P A N).symm

/-- Proposition 4.1 (`prop:geom`) for the finite restricted coefficient
$\varphi^{(N)}$: if $\varphi^{(N)}(L_0 + 1) \le C \rho^{L_0 + 1} \le p / 2$ and
$\mathbb{P}(A_k) \ge p > 0$ for all $1 \le k \le N$, then
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr) \ge 1 - \exp\Bigl(-\frac{S_N}{2(L_0+1)}\Bigr)
\ge 1 - \exp\Bigl(-\frac{pN}{2(L_0+1)}\Bigr).$$ -/
theorem finPhiMixing_geom_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L₀ : ℕ} {C ρ p : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (hp_le : ∀ k ∈ Finset.Icc 1 N, p ≤ P.real (A k))
    (hφ : finPhiMixing A P N (L₀ + 1) ≤ C * ρ ^ (L₀ + 1))
    (hdecay : C * ρ ^ (L₀ + 1) ≤ p / 2) :
    (1 - Real.exp (-(eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)))) ≤
        P.real (⋃ k ∈ Finset.Icc 1 N, A k)) ∧
      (1 - Real.exp (-(p * (N : ℝ) / (2 * ((L₀ : ℝ) + 1)))) ≤
        P.real (⋃ k ∈ Finset.Icc 1 N, A k)) := by
  have hdecay_nn : 0 ≤ C * ρ ^ (L₀ + 1) := mul_nonneg hC (pow_nonneg hρ (L₀ + 1))
  have hφ_half : finPhiMixing A P N (L₀ + 1) ≤ p / 2 := hφ.trans hdecay
  have hmin : ∀ k ∈ Finset.Icc 1 N, finPhiMixing A P N (L₀ + 1) ≤ P.real (A k) := fun k hk ↦ by
    linarith [hdecay_nn, hp, hφ_half, hp_le k hk]
  have hbase := finPhiMixing_union_ge_of_le_min hA hmin
  have hpN_le_SN : p * (N : ℝ) ≤ eventMassSum P A N := mul_natCast_le_eventMassSum P A N hp_le
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hL_pos : (0 : ℝ) < (L₀ : ℝ) + 1 := by positivity
  have h2L_pos : (0 : ℝ) < 2 * ((L₀ : ℝ) + 1) := by positivity
  have hsub_ge : eventMassSum P A N / 2 ≤
      eventMassSum P A N - (N : ℝ) * finPhiMixing A P N (L₀ + 1) := by
    have hmul : (N : ℝ) * finPhiMixing A P N (L₀ + 1) ≤ (N : ℝ) * (p / 2) :=
      mul_le_mul_of_nonneg_left hφ_half hN_nn
    linarith [show (N : ℝ) * (p / 2) = p * (N : ℝ) / 2 by ring]
  have hexp1 : eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)) ≤
      (eventMassSum P A N - (N : ℝ) * finPhiMixing A P N (L₀ + 1)) / ((L₀ : ℝ) + 1) := by
    rw [div_le_div_iff₀ h2L_pos hL_pos]
    nlinarith
  have h1 : 1 - Real.exp (-(eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
    have hexp_le : Real.exp (-((eventMassSum P A N -
        (N : ℝ) * finPhiMixing A P N (L₀ + 1)) / ((L₀ : ℝ) + 1))) ≤
        Real.exp (-(eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)))) :=
      Real.exp_le_exp.mpr (neg_le_neg hexp1)
    linarith
  have hexp2 : p * (N : ℝ) / (2 * ((L₀ : ℝ) + 1)) ≤
      eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)) :=
    div_le_div_of_nonneg_right hpN_le_SN h2L_pos.le
  have h2 : 1 - Real.exp (-(p * (N : ℝ) / (2 * ((L₀ : ℝ) + 1)))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
    have hexp_le : Real.exp (-(eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)))) ≤
        Real.exp (-(p * (N : ℝ) / (2 * ((L₀ : ℝ) + 1)))) :=
      Real.exp_le_exp.mpr (neg_le_neg hexp2)
    linarith
  exact ⟨h1, h2⟩

/-- Proposition 4.1 (`prop:geom`) for the ambient sequence coefficient
$\varphi$: if $\varphi(L_0 + 1) \le C \rho^{L_0 + 1} \le p / 2$ and $\mathbb{P}(A_k) \ge p > 0$
for all $1 \le k \le N$, then
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr) \ge 1 - \exp\Bigl(-\frac{S_N}{2(L_0+1)}\Bigr)
\ge 1 - \exp\Bigl(-\frac{pN}{2(L_0+1)}\Bigr).$$ -/
theorem seqPhiMixing_geom_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N L₀ : ℕ} {C ρ p : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (hp_le : ∀ k ∈ Finset.Icc 1 N, p ≤ P.real (A k))
    (hφ : seqPhiMixing A P (L₀ + 1) ≤ C * ρ ^ (L₀ + 1))
    (hdecay : C * ρ ^ (L₀ + 1) ≤ p / 2) :
    (1 - Real.exp (-(eventMassSum P A N / (2 * ((L₀ : ℝ) + 1)))) ≤
        P.real (⋃ k ∈ Finset.Icc 1 N, A k)) ∧
      (1 - Real.exp (-(p * (N : ℝ) / (2 * ((L₀ : ℝ) + 1)))) ≤
        P.real (⋃ k ∈ Finset.Icc 1 N, A k)) :=
  finPhiMixing_geom_union_ge hA hC hρ hp hp_le
    ((finPhiMixing_le_seqPhiMixing A P N (L₀ + 1)).trans hφ) hdecay

end GeometricPhiMixing

/-! ### 2. Two-state Markov chain instantiation & table verification (Example 4.3) -/

section TwoStateExample

private lemma exp_neg_le_of_inv_le_sum {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (n : ℕ)
    (hsum : r⁻¹ ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) :
    Real.exp (-x) ≤ r := by
  have hexp_ge : r⁻¹ ≤ Real.exp x := hsum.trans (Real.sum_le_exp_of_nonneg hx n)
  rw [Real.exp_neg]
  calc
    (Real.exp x)⁻¹ ≤ (r⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hr) hexp_ge
    _ = r := inv_inv r

/-- Section 4 (`sec:ex`): for the stationary two-state Markov chain with
parameters $a, b \in (0, 1)$ and coordinate events $A_k = \{X_k = 1\}$, the event-sequence
$\varphi$-mixing coefficient satisfies $\varphi_A(n) \le |1 - a - b|^n$. -/
theorem seqPhiMixing_twoStateEvent_le {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    seqPhiMixing twoStateEvent (twoStateLaw a b) n ≤ |1 - a - b| ^ n := by
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  have hAX : ∀ k : ℕ,
      MeasurableSet[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
        (twoStateEvent k) :=
    fun k ↦ ⟨{true}, .of_discrete, rfl⟩
  exact (seqPhiMixing_le_natProcessPhiMixing hAX n).trans
    (natProcessPhiMixing_twoStateLaw_le ha hb n)

/-- Section 4 (`sec:ex`): for $a, b \in (0, 1)$ and any spacing $L_0$
satisfying $|1 - a - b|^{L_0 + 1} \le \frac{a}{2(a+b)}$,
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N \{X_k = 1\}\Bigr) \ge
1 - \exp\Bigl(-\frac{aN}{2(a+b)(L_0+1)}\Bigr).$$ -/
theorem twoStateLaw_geom_union_ge {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (N L₀ : ℕ)
    (hL₀ : |1 - a - b| ^ (L₀ + 1) ≤ a / (2 * (a + b))) :
    1 - Real.exp (-(a * (N : ℝ) / (2 * (a + b) * ((L₀ : ℝ) + 1)))) ≤
      (twoStateLaw a b).real (⋃ k ∈ Finset.Icc 1 N, twoStateEvent k) := by
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  have hab : 0 < a + b := add_pos ha.1 hb.1
  have hL_pos : (0 : ℝ) < (L₀ : ℝ) + 1 := by positivity
  have hp_pos : 0 < a / (a + b) := div_pos ha.1 hab
  have hp_le : ∀ k ∈ Finset.Icc 1 N, a / (a + b) ≤ (twoStateLaw a b).real (twoStateEvent k) :=
    fun k _ ↦ (twoStateLaw_real_twoStateEvent ha hb k).ge
  have hdecay : 1 * |1 - a - b| ^ (L₀ + 1) ≤ (a / (a + b)) / 2 := by
    rw [one_mul, div_div, mul_comm (a + b) 2]
    exact hL₀
  have hφ : seqPhiMixing twoStateEvent (twoStateLaw a b) (L₀ + 1) ≤
      1 * |1 - a - b| ^ (L₀ + 1) := by
    rw [one_mul]
    exact seqPhiMixing_twoStateEvent_le ha hb (L₀ + 1)
  have h := (seqPhiMixing_geom_union_ge (fun k _ ↦ measurableSet_twoStateEvent k)
    zero_le_one (abs_nonneg _) hp_pos hp_le hφ hdecay).2
  have hexp_eq : (a / (a + b)) * (N : ℝ) / (2 * ((L₀ : ℝ) + 1)) =
      a * (N : ℝ) / (2 * (a + b) * ((L₀ : ℝ) + 1)) := by
    field_simp [hab.ne', hL_pos.ne']
  rwa [hexp_eq] at h

/-- Optimized two-state union bound $B_{\mathrm{opt}}$ from Example 4.3 (`\label{ex:two-state}`,
eq. (25)) obtained by applying Theorem 3.1 with $\varphi_A(n) \le |1 - a - b|^n$ and maximizing
over $L \ge 0$. -/
@[expose] noncomputable def twoStateOptBound (a b : ℝ) (N : ℕ) : ℝ :=
  sSup (Set.range fun L : ℕ ↦
    1 - Real.exp (-((N : ℝ) * max (a / (a + b) - |1 - a - b| ^ (L + 1)) 0 / ((L : ℝ) + 1))))

/-- Definitional expansion of `twoStateOptBound`. -/
theorem twoStateOptBound_def (a b : ℝ) (N : ℕ) :
    twoStateOptBound a b N =
      sSup (Set.range fun L : ℕ ↦
        1 - Real.exp (-((N : ℝ) * max (a / (a + b) - |1 - a - b| ^ (L + 1)) 0 / ((L : ℝ) + 1)))) :=
  rfl

/-- The objective family defining `twoStateOptBound` is bounded above by `1`. -/
theorem bddAbove_twoStateOptBound_range (a b : ℝ) (N : ℕ) :
    BddAbove (Set.range fun L : ℕ ↦
      1 - Real.exp (-((N : ℝ) * max (a / (a + b) - |1 - a - b| ^ (L + 1)) 0 / ((L : ℝ) + 1)))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨L, rfl⟩
  linarith [Real.exp_nonneg
    (-((N : ℝ) * max (a / (a + b) - |1 - a - b| ^ (L + 1)) 0 / ((L : ℝ) + 1)))]

/-- Example 4.3 (`\label{ex:two-state}`, eq. (25)): $B_{\mathrm{opt}}$ is a valid lower bound on
the stationary union probability $\mathbb{P}(\bigcup_{k=1}^N \{X_k = 1\})$ for every
$a, b \in (0, 1)$ and $N \in \mathbb{N}$. -/
theorem twoStateOptBound_le_union {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    twoStateOptBound a b N ≤ (twoStateLaw a b).real (⋃ k ∈ Finset.Icc 1 N, twoStateEvent k) := by
  have hP := isProbabilityMeasure_twoStateLaw ha hb
  rw [twoStateOptBound_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  have hφ : finPhiMixing twoStateEvent (twoStateLaw a b) N (L + 1) ≤ |1 - a - b| ^ (L + 1) :=
    (finPhiMixing_le_seqPhiMixing twoStateEvent (twoStateLaw a b) N (L + 1)).trans
      (seqPhiMixing_twoStateEvent_le ha hb (L + 1))
  have hbound := measureReal_biUnion_Icc_ge_of_phiMixing_le
    (fun k _ ↦ measurableSet_twoStateEvent k) hφ
  have hsum : ∑ k ∈ Finset.Icc 1 N,
      max ((twoStateLaw a b).real (twoStateEvent k) - |1 - a - b| ^ (L + 1)) 0 =
      (N : ℝ) * max (a / (a + b) - |1 - a - b| ^ (L + 1)) 0 := by
    simp [twoStateLaw_real_twoStateEvent ha hb]
  rwa [hsum] at hbound

/-- Numerical table verification for Row 1 of Example 4.3 (`BC-mixing-arxiv.tex`, line 1469):
at $(a, b, N) = (0.20, 0.30, 50)$ with $L_0 = 2$, the spacing condition holds, the
Proposition 4.2 lower bound exceeds $0.963$, $B_{\mathrm{opt}} \ge 0.989$, and the exact stationary
union probability exceeds $0.99998$. -/
theorem twoState_table_row1 :
    (|1 - (1 / 5 : ℝ) - (3 / 10 : ℝ)| ^ (2 + 1) ≤
        (1 / 5 : ℝ) / (2 * ((1 / 5 : ℝ) + (3 / 10 : ℝ)))) ∧
      ((0.963 : ℝ) ≤ 1 - Real.exp (-((1 / 5 : ℝ) * (50 : ℕ) /
        (2 * ((1 / 5 : ℝ) + (3 / 10 : ℝ)) * ((2 : ℕ) + 1))))) ∧
      ((0.989 : ℝ) ≤ twoStateOptBound (1 / 5) (3 / 10) 50) ∧
      ((0.99998 : ℝ) ≤ (twoStateLaw (1 / 5) (3 / 10)).real
        (⋃ k ∈ Finset.Icc 1 50, twoStateEvent k)) := by
  have ha : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hb : (3 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · have hexp : Real.exp (-(10 / 3 : ℝ)) ≤ (37 / 1000 : ℝ) := by
      refine exp_neg_le_of_inv_le_sum (by norm_num) (by norm_num) 8 ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have hrew : -((1 / 5 : ℝ) * (50 : ℕ) /
        (2 * ((1 / 5 : ℝ) + (3 / 10 : ℝ)) * ((2 : ℕ) + 1))) = -(10 / 3 : ℝ) := by norm_num
    rw [hrew]
    linarith
  · have hL2 : 1 - Real.exp (-(((50 : ℕ) : ℝ) *
        max ((1 / 5 : ℝ) / ((1 / 5 : ℝ) + (3 / 10 : ℝ)) -
          |1 - (1 / 5 : ℝ) - (3 / 10 : ℝ)| ^ (2 + 1)) 0 /
        ((2 : ℕ) + 1))) ≤ twoStateOptBound (1 / 5) (3 / 10) 50 :=
      le_csSup (bddAbove_twoStateOptBound_range (1 / 5) (3 / 10) 50) ⟨2, rfl⟩
    have hexp : Real.exp (-(55 / 12 : ℝ)) ≤ (11 / 1000 : ℝ) := by
      refine exp_neg_le_of_inv_le_sum (by norm_num) (by norm_num) 11 ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have hrew : -(((50 : ℕ) : ℝ) *
        max ((1 / 5 : ℝ) / ((1 / 5 : ℝ) + (3 / 10 : ℝ)) -
          |1 - (1 / 5 : ℝ) - (3 / 10 : ℝ)| ^ (2 + 1)) 0 /
        ((2 : ℕ) + 1)) = -(55 / 12 : ℝ) := by
      rw [max_eq_left (by norm_num)]
      norm_num
    rw [hrew] at hL2
    linarith
  · rw [twoStateLaw_real_biUnion_Icc ha hb (by omega : 1 ≤ 50)]
    norm_num

/-- Numerical table verification for Row 2 of Example 4.3 (`BC-mixing-arxiv.tex`, line 1470):
at $(a, b, N) = (0.05, 0.15, 100)$ with $L_0 = 9$, the spacing condition holds, the
Proposition 4.2 lower bound exceeds $0.712$, $B_{\mathrm{opt}} \ge 0.778$, and the exact stationary
union probability exceeds $0.994$. -/
theorem twoState_table_row2 :
    (|1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| ^ (9 + 1) ≤
        (1 / 20 : ℝ) / (2 * ((1 / 20 : ℝ) + (3 / 20 : ℝ)))) ∧
      ((0.712 : ℝ) ≤ 1 - Real.exp (-((1 / 20 : ℝ) * (100 : ℕ) /
        (2 * ((1 / 20 : ℝ) + (3 / 20 : ℝ)) * ((9 : ℕ) + 1))))) ∧
      ((0.778 : ℝ) ≤ twoStateOptBound (1 / 20) (3 / 20) 100) ∧
      ((0.994 : ℝ) ≤ (twoStateLaw (1 / 20) (3 / 20)).real
        (⋃ k ∈ Finset.Icc 1 100, twoStateEvent k)) := by
  have ha : (1 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hb : (3 / 20 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have habs : |1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| = (4 / 5 : ℝ) := by norm_num
    rw [habs]
    have hpow5 : (4 / 5 : ℝ) ^ 5 ≤ (1 / 3 : ℝ) := by norm_num
    have hpow10 : (4 / 5 : ℝ) ^ 10 ≤ (1 / 3 : ℝ) ^ 2 := by
      rw [show (4 / 5 : ℝ) ^ 10 = ((4 / 5 : ℝ) ^ 5) ^ 2 by ring]
      exact pow_le_pow_left₀ (by norm_num) hpow5 2
    linarith [show (1 / 3 : ℝ) ^ 2 ≤ (1 / 20 : ℝ) / (2 * ((1 / 20 : ℝ) + (3 / 20 : ℝ))) by norm_num]
  · have hexp : Real.exp (-(5 / 4 : ℝ)) ≤ (36 / 125 : ℝ) := by
      refine exp_neg_le_of_inv_le_sum (by norm_num) (by norm_num) 6 ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    have hrew : -((1 / 20 : ℝ) * (100 : ℕ) /
        (2 * ((1 / 20 : ℝ) + (3 / 20 : ℝ)) * ((9 : ℕ) + 1))) = -(5 / 4 : ℝ) := by norm_num
    rw [hrew]
    linarith [show (0.712 : ℝ) ≤ 1 - (36 / 125 : ℝ) by norm_num]
  · have hL11 : 1 - Real.exp (-(((100 : ℕ) : ℝ) *
        max ((1 / 20 : ℝ) / ((1 / 20 : ℝ) + (3 / 20 : ℝ)) -
          |1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| ^ (11 + 1)) 0 /
        ((11 : ℕ) + 1))) ≤ twoStateOptBound (1 / 20) (3 / 20) 100 :=
      le_csSup (bddAbove_twoStateOptBound_range (1 / 20) (3 / 20) 100) ⟨11, rfl⟩
    have hmax : max ((1 / 20 : ℝ) / ((1 / 20 : ℝ) + (3 / 20 : ℝ)) -
          |1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| ^ (11 + 1)) 0 =
        (1 / 20 : ℝ) / ((1 / 20 : ℝ) + (3 / 20 : ℝ)) -
          |1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| ^ (11 + 1) :=
      max_eq_left (by norm_num)
    rw [hmax] at hL11
    have hx_nonneg : (0 : ℝ) ≤
        ((100 : ℕ) : ℝ) * ((1 / 20 : ℝ) / ((1 / 20 : ℝ) + (3 / 20 : ℝ)) -
          |1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| ^ (11 + 1)) / ((11 : ℕ) + 1) := by
      norm_num
    have hexp : Real.exp (-(((100 : ℕ) : ℝ) *
        ((1 / 20 : ℝ) / ((1 / 20 : ℝ) + (3 / 20 : ℝ)) -
          |1 - (1 / 20 : ℝ) - (3 / 20 : ℝ)| ^ (11 + 1)) /
        ((11 : ℕ) + 1))) ≤ (111 / 500 : ℝ) := by
      refine exp_neg_le_of_inv_le_sum hx_nonneg (by norm_num) 6 ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    linarith [show (0.778 : ℝ) ≤ 1 - (111 / 500 : ℝ) by norm_num]
  · rw [twoStateLaw_real_biUnion_Icc ha hb (by omega : 1 ≤ 100)]
    have h11 : (1 - (1 / 20 : ℝ)) ^ 11 ≤ (57 / 100 : ℝ) := by
      have h5 : (1 - (1 / 20 : ℝ)) ^ 5 ≤ (774 / 1000 : ℝ) := by norm_num
      have h6 : (1 - (1 / 20 : ℝ)) ^ 6 ≤ (736 / 1000 : ℝ) := by norm_num
      calc
        (1 - (1 / 20 : ℝ)) ^ 11 = (1 - (1 / 20 : ℝ)) ^ 5 * (1 - (1 / 20 : ℝ)) ^ 6 := by ring
        _ ≤ (774 / 1000 : ℝ) * (736 / 1000 : ℝ) :=
            mul_le_mul h5 h6 (by norm_num) (by norm_num)
        _ ≤ (57 / 100 : ℝ) := by norm_num
    have h99 : (1 - (1 / 20 : ℝ)) ^ 99 ≤ (7 / 1000 : ℝ) := by
      have h3 : (57 / 100 : ℝ) ^ 3 ≤ (186 / 1000 : ℝ) := by norm_num
      calc
        (1 - (1 / 20 : ℝ)) ^ 99 = ((1 - (1 / 20 : ℝ)) ^ 11) ^ 9 := by ring
        _ ≤ (57 / 100 : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) h11 9
        _ = ((57 / 100 : ℝ) ^ 3) ^ 3 := by ring
        _ ≤ (186 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
        _ ≤ (7 / 1000 : ℝ) := by norm_num
    nlinarith [show (3 / 20 : ℝ) / ((1 / 20 : ℝ) + (3 / 20 : ℝ)) = 3 / 4 by norm_num]

end TwoStateExample

/-! ### 3. Polynomially $\alpha$-mixing sequences (Section 4.3, Proposition 4.5) -/

section PolynomialAlphaMixing

/-- Proposition 4.5 (`\label{prop:poly-alpha}`, eq. (26)) for the finite restricted coefficient
$\alpha^{(N)}$: for $C \ge 0$, $\gamma > 0$, $\theta \in (0, 1]$, and $N \ge 2$, if
$\alpha^{(N)}(\lceil N^\theta \rceil) \le C \lceil N^\theta \rceil^{-\gamma}$, then
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr) \ge
1 - \exp\bigl(-\tfrac{1}{2} S_N N^{-\theta}\bigr) - 2 C N^{1 - \theta(\gamma + 1)}.$$ -/
theorem finAlphaMixing_poly_union_ge_param
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N : ℕ} {C γ θ : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hC : 0 ≤ C) (hγ : 0 < γ) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hN : 2 ≤ N)
    (hα : finAlphaMixing A P N ⌈(N : ℝ) ^ θ⌉₊ ≤ C * (⌈(N : ℝ) ^ θ⌉₊ : ℝ) ^ (-γ)) :
    1 - Real.exp (-((1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-θ))) -
      2 * C * (N : ℝ) ^ (1 - θ * (γ + 1)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hN_ge_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt_one
  have hx_gt_one : (1 : ℝ) < (N : ℝ) ^ θ := Real.one_lt_rpow hN_gt_one hθ.1
  have hx_pos : (0 : ℝ) < (N : ℝ) ^ θ := zero_lt_one.trans hx_gt_one
  have hx_le_N : (N : ℝ) ^ θ ≤ (N : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN_gt_one.le hθ.2
  set m : ℕ := ⌈(N : ℝ) ^ θ⌉₊
  have hm_ge_two : 2 ≤ m := by
    rw [← Nat.lt_iff_add_one_le]
    exact Nat.lt_ceil.mpr (by simpa using hx_gt_one)
  set L : ℕ := m - 1
  have hL_succ : L + 1 = m := Nat.sub_add_cancel (by omega)
  have hL1_eq : (L : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hL_succ
  have hx_le_L1 : (N : ℝ) ^ θ ≤ (L : ℝ) + 1 := by
    rw [hL1_eq]
    exact Nat.le_ceil ((N : ℝ) ^ θ)
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := hx_pos.trans_le hx_le_L1
  have hL1_le_two_x : (L : ℝ) + 1 ≤ 2 * (N : ℝ) ^ θ := by
    have hceil_lt : (m : ℝ) < (N : ℝ) ^ θ + 1 := Nat.ceil_lt_add_one hx_pos.le
    linarith
  have hm_le_N : m ≤ N := Nat.ceil_le.mpr hx_le_N
  have hL1_le_N : (L : ℝ) + 1 ≤ (N : ℝ) := by
    rw [hL1_eq]
    exact_mod_cast hm_le_N
  have hceil_ratio_le : (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) ≤ 2 * (N : ℝ) / ((L : ℝ) + 1) := by
    have hratio_ge_one : (1 : ℝ) ≤ (N : ℝ) / ((L : ℝ) + 1) := (one_le_div hL1_pos).mpr hL1_le_N
    have hceil_lt : (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) < (N : ℝ) / ((L : ℝ) + 1) + 1 :=
      Int.ceil_lt_add_one ((N : ℝ) / ((L : ℝ) + 1))
    linarith [show 2 * ((N : ℝ) / ((L : ℝ) + 1)) = 2 * (N : ℝ) / ((L : ℝ) + 1) by ring]
  have hα_L : finAlphaMixing A P N (L + 1) ≤ C * ((L : ℝ) + 1) ^ (-γ) := by
    rw [hL_succ, hL1_eq]
    exact hα
  have hbase := measureReal_biUnion_Icc_ge_of_alphaMixing_le hA hα_L
  have hexp_arg : (1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-θ) ≤
      eventMassSum P A N / ((L : ℝ) + 1) := by
    have hrew : (1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-θ) =
        eventMassSum P A N / (2 * (N : ℝ) ^ θ) := by
      rw [Real.rpow_neg hN_pos.le]
      field_simp [hx_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (eventMassSum_nonneg P A N) hL1_pos hL1_le_two_x
  have hexp_le : Real.exp (-(eventMassSum P A N / ((L : ℝ) + 1))) ≤
      Real.exp (-((1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-θ))) :=
    Real.exp_le_exp.mpr (neg_le_neg hexp_arg)
  have hα_star_nn : 0 ≤ C * ((L : ℝ) + 1) ^ (-γ) :=
    mul_nonneg hC (Real.rpow_nonneg hL1_pos.le _)
  have herr_le : (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * (C * ((L : ℝ) + 1) ^ (-γ)) ≤
      2 * C * (N : ℝ) ^ (1 - θ * (γ + 1)) := by
    have h1 : (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * (C * ((L : ℝ) + 1) ^ (-γ)) ≤
        (2 * (N : ℝ) / ((L : ℝ) + 1)) * (C * ((L : ℝ) + 1) ^ (-γ)) :=
      mul_le_mul_of_nonneg_right hceil_ratio_le hα_star_nn
    have h2 : (2 * (N : ℝ) / ((L : ℝ) + 1)) * (C * ((L : ℝ) + 1) ^ (-γ)) =
        2 * C * (N : ℝ) * ((L : ℝ) + 1) ^ (-(γ + 1)) := by
      have hrpow_comb : ((L : ℝ) + 1)⁻¹ * ((L : ℝ) + 1) ^ (-γ) =
          ((L : ℝ) + 1) ^ (-(γ + 1)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hL1_pos]
        congr 1
        ring
      calc
        (2 * (N : ℝ) / ((L : ℝ) + 1)) * (C * ((L : ℝ) + 1) ^ (-γ))
            = 2 * C * (N : ℝ) * (((L : ℝ) + 1)⁻¹ * ((L : ℝ) + 1) ^ (-γ)) := by ring
        _ = 2 * C * (N : ℝ) * ((L : ℝ) + 1) ^ (-(γ + 1)) := by rw [hrpow_comb]
    have h3 : ((L : ℝ) + 1) ^ (-(γ + 1)) ≤ ((N : ℝ) ^ θ) ^ (-(γ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hx_pos hx_le_L1 (by linarith)
    have h4 : (N : ℝ) * ((N : ℝ) ^ θ) ^ (-(γ + 1)) = (N : ℝ) ^ (1 - θ * (γ + 1)) := by
      rw [← Real.rpow_mul hN_pos.le]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]
      congr 1
      ring
    calc
      (⌈(N : ℝ) / ((L : ℝ) + 1)⌉ : ℝ) * (C * ((L : ℝ) + 1) ^ (-γ))
          ≤ 2 * C * (N : ℝ) * ((L : ℝ) + 1) ^ (-(γ + 1)) := h1.trans_eq h2
      _ ≤ 2 * C * (N : ℝ) * ((N : ℝ) ^ θ) ^ (-(γ + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * C * (N : ℝ) ^ (1 - θ * (γ + 1)) := by
          rw [mul_assoc, h4]
  linarith

/-- Proposition 4.5 (`\label{prop:poly-alpha}`, eq. (26)) for the ambient sequence coefficient
$\alpha$: for $C \ge 0$, $\gamma > 0$, $\theta \in (0, 1]$, and $N \ge 2$, if
$\alpha(\lceil N^\theta \rceil) \le C \lceil N^\theta \rceil^{-\gamma}$, then
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr) \ge
1 - \exp\bigl(-\tfrac{1}{2} S_N N^{-\theta}\bigr) - 2 C N^{1 - \theta(\gamma + 1)}.$$ -/
theorem seqAlphaMixing_poly_union_ge_param
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N : ℕ} {C γ θ : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hC : 0 ≤ C) (hγ : 0 < γ) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hN : 2 ≤ N)
    (hα : seqAlphaMixing A P ⌈(N : ℝ) ^ θ⌉₊ ≤ C * (⌈(N : ℝ) ^ θ⌉₊ : ℝ) ^ (-γ)) :
    1 - Real.exp (-((1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-θ))) -
      2 * C * (N : ℝ) ^ (1 - θ * (γ + 1)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  finAlphaMixing_poly_union_ge_param hA hC hγ hθ hN
    ((finAlphaMixing_le_seqAlphaMixing A P N ⌈(N : ℝ) ^ θ⌉₊).trans hα)

/-- Proposition 4.5 (`\label{prop:poly-alpha}`, eq. (27)) for the finite restricted coefficient
$\alpha^{(N)}$ at the balanced exponent $\theta = 2 / (\gamma + 2)$:
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr) \ge
1 - \exp\bigl(-\tfrac{1}{2} S_N N^{-2/(\gamma + 2)}\bigr) - 2 C N^{-\gamma/(\gamma + 2)}.$$ -/
theorem finAlphaMixing_poly_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N : ℕ} {C γ : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hC : 0 ≤ C) (hγ : 0 < γ) (hN : 2 ≤ N)
    (hα : finAlphaMixing A P N ⌈(N : ℝ) ^ (2 / (γ + 2))⌉₊ ≤
      C * (⌈(N : ℝ) ^ (2 / (γ + 2))⌉₊ : ℝ) ^ (-γ)) :
    1 - Real.exp (-((1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-(2 / (γ + 2))))) -
      2 * C * (N : ℝ) ^ (-(γ / (γ + 2))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hθ : (2 / (γ + 2)) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have h := finAlphaMixing_poly_union_ge_param hA hC hγ hθ hN hα
  have hexp_eq : 1 - (2 / (γ + 2)) * (γ + 1) = -(γ / (γ + 2)) := by
    have hden : γ + 2 ≠ 0 := by linarith
    field_simp [hden]
    ring
  rwa [hexp_eq] at h

/-- Proposition 4.5 (`\label{prop:poly-alpha}`, eq. (27)) for the ambient sequence coefficient
$\alpha$ at the balanced exponent $\theta = 2 / (\gamma + 2)$:
$$\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr) \ge
1 - \exp\bigl(-\tfrac{1}{2} S_N N^{-2/(\gamma + 2)}\bigr) - 2 C N^{-\gamma/(\gamma + 2)}.$$ -/
theorem seqAlphaMixing_poly_union_ge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ℕ → Set Ω} {N : ℕ} {C γ : ℝ}
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hC : 0 ≤ C) (hγ : 0 < γ) (hN : 2 ≤ N)
    (hα : seqAlphaMixing A P ⌈(N : ℝ) ^ (2 / (γ + 2))⌉₊ ≤
      C * (⌈(N : ℝ) ^ (2 / (γ + 2))⌉₊ : ℝ) ^ (-γ)) :
    1 - Real.exp (-((1 / 2 : ℝ) * eventMassSum P A N * (N : ℝ) ^ (-(2 / (γ + 2))))) -
      2 * C * (N : ℝ) ^ (-(γ / (γ + 2))) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  finAlphaMixing_poly_union_ge hA hC hγ hN
    ((finAlphaMixing_le_seqAlphaMixing A P N ⌈(N : ℝ) ^ (2 / (γ + 2))⌉₊).trans hα)

end PolynomialAlphaMixing

/-! ### 4. Comparison with classical bounds (Section 4.5, eqs. (29)--(30)) -/

section ClassicalComparison

/-- Pairwise intersection matrix sum $\sum_{i=1}^N \sum_{j=1}^N \mathbb{P}(A_i \cap A_j)$ from
Section 4.5 (`\label{subsec:ex-classical}`, eq. (29)). -/
@[expose] noncomputable def pairwiseOverlapMatrixSum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, P.real (A i ∩ A j)

/-- Definitional expansion of `pairwiseOverlapMatrixSum`. -/
theorem pairwiseOverlapMatrixSum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (N : ℕ) :
    pairwiseOverlapMatrixSum P A N =
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, P.real (A i ∩ A j) := rfl

/-- Nonnegativity of `pairwiseOverlapMatrixSum`. -/
theorem pairwiseOverlapMatrixSum_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) (N : ℕ) :
    0 ≤ pairwiseOverlapMatrixSum P A N :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Section 4.5 (`\label{subsec:ex-classical}`, eq. (29), Chung--Erdős / Paley--Zygmund finite
union bound): for measurable events $A_1, \dots, A_N$ with
$\sum_{i,j=1}^N \mathbb{P}(A_i \cap A_j) > 0$,
$$\frac{S_N^2}{\sum_{i,j=1}^N \mathbb{P}(A_i \cap A_j)} \le
\mathbb{P}\Bigl(\bigcup_{k=1}^N A_k\Bigr).$$ -/
theorem chungErdos_union_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (N : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hpos : 0 < pairwiseOverlapMatrixSum P A N) :
    (eventMassSum P A N) ^ 2 / pairwiseOverlapMatrixSum P A N ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hpz := ProbabilityTheory.paleyZygmund_finset_indicator P
    (fun i : Finset.Icc 1 N ↦ A i.1) (fun i ↦ hA i.1 i.2)
  have hsum1 : ∑ i : Finset.Icc 1 N, P.real (A i.1) = eventMassSum P A N := by
    rw [eventMassSum_def, ← Finset.sum_coe_sort (Finset.Icc 1 N) (fun k ↦ P.real (A k))]
  have hsum2 : ∑ i : Finset.Icc 1 N, ∑ j : Finset.Icc 1 N, P.real (A i.1 ∩ A j.1) =
      pairwiseOverlapMatrixSum P A N := by
    rw [pairwiseOverlapMatrixSum_def,
      ← Finset.sum_coe_sort (Finset.Icc 1 N)
        (fun i ↦ ∑ j ∈ Finset.Icc 1 N, P.real (A i ∩ A j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort (Finset.Icc 1 N) (fun j ↦ P.real (A i.1 ∩ A j))]
  have hunion : (⋃ i : Finset.Icc 1 N, A i.1) = ⋃ k ∈ Finset.Icc 1 N, A k := by
    ext ω
    simp
  rw [hsum1, hsum2, hunion] at hpz
  exact (div_le_iff₀' hpos).mpr hpz

private lemma sum_range_shift_one_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (k + 1) = ∑ k ∈ Finset.Icc 1 N, f k := by
  have hmap : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hk1, hkN⟩
      exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [hmap, Finset.sum_map]
  rfl

private lemma limsup_shift_one_eq {Ω : Type*} (A : ℕ → Set Ω) :
    limsup (fun k ↦ A (k + 1)) atTop = limsup A atTop := by
  ext ω
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro h n
    obtain ⟨k, hk, hω⟩ := h n
    exact ⟨k + 1, by omega, hω⟩
  · intro h n
    obtain ⟨m, hm, hω⟩ := h (n + 1)
    exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩

/-- Bridge between the 1-indexed partial indicator sum $Z_N = \sum_{k=1}^N \mathbf{1}_{A_k}$ of
Section 4.5 and `ProbabilityTheory.prefixEventCount` for the shifted sequence $k \mapsto A_{k+1}$.
-/
theorem prefixEventCount_shift_eq {Ω : Type*} (A : ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    prefixEventCount (fun k ↦ A (k + 1)) N ω =
      ∑ k ∈ Finset.Icc 1 N, (A k).indicator (1 : Ω → ℝ) ω := by
  rw [prefixEventCount_apply, sum_range_shift_one_eq (fun k ↦ (A k).indicator (1 : Ω → ℝ) ω) N]

/-- Bridge between `ProbabilityTheory.prefixCorrelationRatio` on $k \mapsto A_{k+1}$ and the
1-indexed Chung--Erdős / Kochen--Stone ratio $S_N^2 / \sum_{i,j=1}^N \mathbb{P}(A_i \cap A_j)$. -/
theorem prefixCorrelationRatio_shift_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : ℕ → Set Ω) (N : ℕ) :
    prefixCorrelationRatio P (fun k ↦ A (k + 1)) N =
      (eventMassSum P A N) ^ 2 / pairwiseOverlapMatrixSum P A N := by
  rw [prefixCorrelationRatio_def, eventMassSum_def, pairwiseOverlapMatrixSum_def,
    sum_range_shift_one_eq (fun k ↦ P.real (A k)) N]
  refine congrArg ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) ^ 2 / ·) ?_
  rw [sum_range_shift_one_eq (fun i ↦ ∑ j ∈ Finset.range N, P.real (A i ∩ A (j + 1))) N]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_range_shift_one_eq (fun j ↦ P.real (A i ∩ A j)) N

/-- Section 4.5 (`\label{subsec:ex-classical}`, eq. (30)): the asymptotic Kochen--Stone inequality
$$\limsup_{N \to \infty} \frac{\bigl(\sum_{k=1}^N \mathbb{P}(A_k)\bigr)^2}
{\sum_{i,j=1}^N \mathbb{P}(A_i \cap A_j)} \le \mathbb{P}(A_k\ \mathrm{i.o.})$$
for a sequence of measurable events $(A_k)_{k \ge 1}$ with $\sum_{k=1}^\infty \mathbb{P}(A_k) =
\infty$, derived via `ProbabilityTheory.limsup_prefixCorrelationRatio_le_measureReal_limsup` from
`PaperLib.Probability.BorelCantelli.KochenStone`. -/
theorem kochenStone_limsup_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k))
    (hdiv : ¬ Summable (fun k : ℕ ↦ P.real (A k))) :
    limsup (fun N : ℕ ↦ (eventMassSum P A N) ^ 2 / pairwiseOverlapMatrixSum P A N) atTop ≤
      P.real (limsup A atTop) := by
  have hdiv_shift : ¬ Summable (fun k : ℕ ↦ P.real (A (k + 1))) :=
    (summable_nat_add_iff 1).not.mpr hdiv
  have hks := ProbabilityTheory.limsup_prefixCorrelationRatio_le_measureReal_limsup
    (μ := P) (E := fun k ↦ A (k + 1)) (fun k ↦ hA (k + 1)) hdiv_shift
  have hfun : prefixCorrelationRatio P (fun k ↦ A (k + 1)) =
      fun N : ℕ ↦ (eventMassSum P A N) ^ 2 / pairwiseOverlapMatrixSum P A N := by
    ext N
    exact prefixCorrelationRatio_shift_eq P A N
  rw [hfun, limsup_shift_one_eq A] at hks
  exact hks

/-- Section 4.5 (`\label{subsec:ex-classical}`, eq. (30), pairwise quasi-independent form): if
$(A_{k+1})_{k \ge 0}$ is $C$-pairwise quasi-independent ($C > 0$) with
$\sum_{k=1}^\infty \mathbb{P}(A_k) = \infty$, then
$(\mathrm{ofReal}\, C)^{-1} \le \mathbb{P}(A_k\ \mathrm{i.o.})$ via
`ProbabilityTheory.inv_ofReal_le_measure_limsup_of_isPairwiseQuasiIndepSet`. -/
theorem kochenStone_limsup_ge_of_isPairwiseQuasiIndepSet
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {C : ℝ} {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k))
    (hdiv : ¬ Summable (fun k : ℕ ↦ P.real (A k)))
    (hQI : IsPairwiseQuasiIndepSet P C (fun k ↦ A (k + 1))) (hC : 0 < C) :
    (ENNReal.ofReal C)⁻¹ ≤ P (limsup A atTop) := by
  have hdiv_shift : ¬ Summable (fun k : ℕ ↦ P.real (A (k + 1))) :=
    (summable_nat_add_iff 1).not.mpr hdiv
  have hks := ProbabilityTheory.inv_ofReal_le_measure_limsup_of_isPairwiseQuasiIndepSet
    (μ := P) (E := fun k ↦ A (k + 1)) (fun k ↦ hA (k + 1)) hdiv_shift hQI hC
  rwa [limsup_shift_one_eq A] at hks

end ClassicalComparison

end Papers.arxiv_2604_23791
