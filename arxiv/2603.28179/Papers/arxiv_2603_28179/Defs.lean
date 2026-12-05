module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. M. Emmerich, "Critical phase
   transitions in minimum-energy configurations for the exponential kernel family $e^{-|x-y|^q}$
   on the unit interval", arXiv:2603.28179, https://arxiv.org/abs/2603.28179. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Energy Carriers, Gap Simplex Bridge, and Full-Span Property

Foundational definitions and structural lemmas for the discrete pair-potential energy associated
with the bounded exponential kernel family $K_q(d) = e^{-d^q}$ ($q > 0$) on ordered $k$-point
configurations in $[0, 1]$, proved under standard Lean axioms:

- Exponential pair kernel `expKernel`, monotonicity in distance and exponent, continuity on
  $[0, \infty)$, and the short-distance asymptotic expansion $e^{-d^q} = 1 - d^q + O(d^{2q})$ as
  $d \downarrow 0$.
- Ordered configuration space `orderedUnitConfigs`, compactness, nonemptiness, convexity, discrete
  point energy `pointEnergy`, permutation invariance, continuity, global minimizer existence, and
  equivalence between ordered and unordered minimization on $[0, 1]^k$.
- Adjacent gap map `gapsOf`, partial-sum reconstruction `pointsOfGaps`, telescoping identities,
  gap-simplex correspondence with `Convexity.StdSimplex ℝ (Fin (k - 1))`, and gap-variable energy
  `gapEnergy`.
- Midpoint reflection `reversePointConfig` and gap-vector reversal `reverseGaps`, together with
  involutivity, domain invariance, and energy invariance.
- Full-span endpoint property ($x_1 = 0$ and $x_k = 1$, equivalently $\sum_{r=1}^{k-1} g_r = 1$)
  for all global minimizers when $k \ge 2$ and $q > 0$, equivalence between point-energy and
  gap-energy minimization, and uniqueness of the two-point minimizer $(0, 1)$.

## Main declarations

- `Papers.arxiv_2603_28179.expKernel`,
  `Papers.arxiv_2603_28179.strictAntiOn_expKernel`,
  `Papers.arxiv_2603_28179.strictMonoOn_expKernel_q`,
  `Papers.arxiv_2603_28179.isBigO_expKernel_sub_one_add_rpow`.
- `Papers.arxiv_2603_28179.orderedUnitConfigs`,
  `Papers.arxiv_2603_28179.pointEnergy`,
  `Papers.arxiv_2603_28179.pointEnergy_comp_perm`,
  `Papers.arxiv_2603_28179.exists_isMinOn_pointEnergy`,
  `Papers.arxiv_2603_28179.isMinOn_orderedUnitConfigs_iff_isMinOn_Icc`.
- `Papers.arxiv_2603_28179.gapsOf`,
  `Papers.arxiv_2603_28179.pointsOfGaps`,
  `Papers.arxiv_2603_28179.sub_eq_sum_gapsOf`,
  `Papers.arxiv_2603_28179.gapEnergy`,
  `Papers.arxiv_2603_28179.exists_isMinOn_gapEnergy`.
- `Papers.arxiv_2603_28179.reversePointConfig`,
  `Papers.arxiv_2603_28179.reverseGaps`,
  `Papers.arxiv_2603_28179.pointEnergy_reversePointConfig`,
  `Papers.arxiv_2603_28179.gapEnergy_reverseGaps`.
- `Papers.arxiv_2603_28179.full_span_of_isMinOn_pointEnergy`,
  `Papers.arxiv_2603_28179.sum_gapsOf_eq_one_of_isMinOn_pointEnergy`,
  `Papers.arxiv_2603_28179.gapsOf_mem_stdSimplex_of_isMinOn_pointEnergy`,
  `Papers.arxiv_2603_28179.isMinOn_pointEnergy_pointsOfGaps_iff_isMinOn_gapEnergy`,
  `Papers.arxiv_2603_28179.unique_minimizer_two`.

## Source correspondence

Read against `main_emmerich_critical_transitions_arxiv.tex`
(`arXiv:2603.28179v2`):
- Abstract and Section 1 (Eq. (1), lines 41–81): `expKernel`,
  `isBigO_expKernel_sub_one_add_rpow`, `orderedUnitConfigs`, `pointEnergy`,
  `exists_isMinOn_pointEnergy`, `isMinOn_orderedUnitConfigs_iff_isMinOn_Icc`.
- Section 2 (Eq. (2), lines 100–117): `gapsOf`, `pointsOfGaps`,
  `sub_eq_sum_gapsOf`, `gapEnergy`, `pointEnergy_eq_gapEnergy_gapsOf`,
  `pointEnergy_pointsOfGaps_eq_gapEnergy`, `exists_isMinOn_gapEnergy`.
- Section 2, Lemma 2.1 (Full-span property, lines 119–128): `full_span_of_isMinOn_pointEnergy`,
  `sum_gapsOf_eq_one_of_isMinOn_pointEnergy`, `gapsOf_mem_stdSimplex_of_isMinOn_pointEnergy`,
  `isMinOn_gapEnergy_gapsOf_of_isMinOn_pointEnergy`,
  `isMinOn_pointEnergy_pointsOfGaps_iff_isMinOn_gapEnergy`, `unique_minimizer_two`.
- Section 2, midpoint reflection and gap reversal (lines 145–153): `reversePointConfig`,
  `reverseGaps`, `gapsOf_reversePointConfig`, `pointsOfGaps_reverseGaps`,
  `pointEnergy_reversePointConfig`, `gapEnergy_reverseGaps`.
-/

public section

namespace Papers.arxiv_2603_28179

open Set Finset Filter Convexity

/-! ### 1. Exponential pair kernel -/

/-- The bounded exponential pair kernel $K_q(d) = \exp(-d^q)$. -/
noncomputable def expKernel (q d : ℝ) : ℝ :=
  Real.exp (-(d ^ q))

/-- Unapplied definitional equality for `expKernel`. -/
theorem expKernel_def : expKernel = fun q d ↦ Real.exp (-(d ^ q)) :=
  (rfl)

@[simp]
theorem expKernel_apply (q d : ℝ) : expKernel q d = Real.exp (-(d ^ q)) :=
  (rfl)

/-- At zero distance and for $q > 0$, the exponential kernel evaluates to $1$. -/
theorem expKernel_zero {q : ℝ} (hq : 0 < q) : expKernel q 0 = 1 := by
  simp [Real.zero_rpow hq.ne']

/-- At unit distance, the exponential kernel evaluates to $e^{-1}$ for every exponent $q$. -/
theorem expKernel_one (q : ℝ) : expKernel q 1 = Real.exp (-1) := by
  simp

/-- The exponential kernel is strictly positive everywhere. -/
theorem expKernel_pos (q d : ℝ) : 0 < expKernel q d := by
  rw [expKernel_apply]
  exact Real.exp_pos _

/-- On $[0, \infty)$, the exponential kernel is bounded above by $1$. -/
theorem expKernel_le_one {q d : ℝ} (hd : 0 ≤ d) : expKernel q d ≤ 1 := by
  rw [expKernel_apply, Real.exp_le_one_iff, neg_nonpos]
  exact Real.rpow_nonneg hd q

/-- On $(0, \infty)$, the exponential kernel is strictly less than $1$. -/
theorem expKernel_lt_one {q d : ℝ} (hd : 0 < d) : expKernel q d < 1 := by
  rw [expKernel_apply, Real.exp_lt_one_iff, neg_lt_zero]
  exact Real.rpow_pos_of_pos hd q

/-- For $q > 0$, the map $d \mapsto \exp(-d^q)$ is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_expKernel {q : ℝ} (hq : 0 < q) :
    StrictAntiOn (expKernel q) (Set.Ici 0) := by
  intro a ha b _ hab
  rw [expKernel_apply, expKernel_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact Real.rpow_lt_rpow ha hab hq

/-- For $q > 0$, the map $d \mapsto \exp(-d^q)$ is nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_expKernel {q : ℝ} (hq : 0 < q) :
    AntitoneOn (expKernel q) (Set.Ici 0) :=
  (strictAntiOn_expKernel hq).antitoneOn

/-- For fixed $d \in (0, 1)$, the map $q \mapsto \exp(-d^q)$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_expKernel_q {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    StrictMonoOn (fun q ↦ expKernel q d) (Set.Ioi 0) := by
  intro q₁ _ q₂ _ hq
  dsimp only
  rw [expKernel_apply, expKernel_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  exact Real.rpow_lt_rpow_of_exponent_gt hd0 hd1 hq

/-- For $q > 0$, the exponential kernel $d \mapsto \exp(-d^q)$ is continuous on $[0, \infty)$. -/
theorem continuousOn_expKernel {q : ℝ} (hq : 0 < q) :
    ContinuousOn (expKernel q) (Set.Ici 0) := by
  rw [expKernel_def]
  have hrpow : Continuous (fun d : ℝ ↦ d ^ q) := Real.continuous_rpow_const hq.le
  exact (Real.continuous_exp.comp hrpow.neg).continuousOn

/-- Explicit quadratic remainder bound $|\exp(-d^q) - (1 - d^q)| \le d^{2q}$ for $d \in [0, 1]$
and $q > 0$. -/
theorem abs_expKernel_sub_one_add_rpow_le {q d : ℝ} (hq : 0 < q) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    |expKernel q d - (1 - d ^ q)| ≤ d ^ (2 * q) := by
  have hdq0 : 0 ≤ d ^ q := Real.rpow_nonneg hd0 q
  have hdq1 : d ^ q ≤ 1 := Real.rpow_le_one hd0 hd1 hq.le
  have hbound : |Real.exp (-(d ^ q)) - 1 - -(d ^ q)| ≤ (-(d ^ q)) ^ 2 := by
    apply Real.abs_exp_sub_one_sub_id_le
    rw [abs_neg, abs_of_nonneg hdq0]
    exact hdq1
  have hsq : (-(d ^ q)) ^ 2 = d ^ (2 * q) := by
    rw [neg_sq, ← Real.rpow_natCast (d ^ q) 2, ← Real.rpow_mul hd0,
      show q * ((2 : ℕ) : ℝ) = 2 * q by ring]
  have heq : expKernel q d - (1 - d ^ q) = Real.exp (-(d ^ q)) - 1 - -(d ^ q) := by
    rw [expKernel_apply]
    ring
  rw [heq, ← hsq]
  exact hbound

/-- Short-distance asymptotic expansion $\exp(-d^q) - (1 - d^q) = O(d^{2q})$ as $d \downarrow 0$
for $q > 0$. -/
theorem isBigO_expKernel_sub_one_add_rpow {q : ℝ} (hq : 0 < q) :
    (fun d ↦ expKernel q d - (1 - d ^ q)) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun d ↦ d ^ (2 * q)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one,
      fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  filter_upwards [hmem] with d hd
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hd.1.le (2 * q))]
  exact abs_expKernel_sub_one_add_rpow_le hq hd.1.le hd.2.le

/-! ### 2. Ordered unit-interval configurations and discrete point energy -/

/-- The space of ordered $k$-point configurations $0 \le x_0 \le \cdots \le x_{k-1} \le 1$ in the
unit interval $[0, 1]$. -/
def orderedUnitConfigs (k : ℕ) : Set (Fin k → ℝ) :=
  {x | Monotone x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional characterization of `orderedUnitConfigs`. -/
theorem orderedUnitConfigs_def (k : ℕ) :
    orderedUnitConfigs k = {x | Monotone x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
  (rfl)

@[simp]
theorem mem_orderedUnitConfigs_iff {k : ℕ} {x : Fin k → ℝ} :
    x ∈ orderedUnitConfigs k ↔ Monotone x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

private lemma isClosed_orderedUnitConfigs (k : ℕ) : IsClosed (orderedUnitConfigs k) := by
  have hmono : {x : Fin k → ℝ | Monotone x} =
      ⋂ (i : Fin k) (j : Fin k) (_ : i ≤ j), {x | x i ≤ x j} := by
    ext x
    simp [Monotone]
  have hbox : {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
      ⋂ i : Fin k, {x | x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp
  have heq : orderedUnitConfigs k =
      {x : Fin k → ℝ | Monotone x} ∩ {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} :=
    rfl
  rw [heq, hmono, hbox]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  · exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)

/-- The ordered configuration space `orderedUnitConfigs k` is compact in `Fin k → ℝ`. -/
theorem isCompact_orderedUnitConfigs (k : ℕ) : IsCompact (orderedUnitConfigs k) := by
  have hcube : IsCompact (Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hcube (isClosed_orderedUnitConfigs k) ?_
  intro x hx i _
  exact hx.2 i

/-- The ordered configuration space `orderedUnitConfigs k` is nonempty (containing $0$). -/
theorem orderedUnitConfigs_nonempty (k : ℕ) : (orderedUnitConfigs k).Nonempty :=
  ⟨0, monotone_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- The ordered configuration space `orderedUnitConfigs k` is convex over `ℝ`. -/
theorem convex_orderedUnitConfigs (k : ℕ) : Convex ℝ (orderedUnitConfigs k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.1 hij) hb)
  · simp only [Pi.add_apply, Pi.smul_apply]
    exact convex_Icc (0 : ℝ) 1 (hx.2 i) (hy.2 i) ha hb hab

/-- Discrete pairwise exponential energy $E_{k,q}(x) = \sum_{i < j} \exp(-|x_j - x_i|^q)$ of a
$k$-point configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$. -/
noncomputable def pointEnergy (k : ℕ) (q : ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i|

/-- Unapplied definitional equality for `pointEnergy`. -/
theorem pointEnergy_def (k : ℕ) (q : ℝ) :
    pointEnergy k q = fun x ↦ ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i| :=
  (rfl)

@[simp]
theorem pointEnergy_apply (k : ℕ) (q : ℝ) (x : Fin k → ℝ) :
    pointEnergy k q x = ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i| :=
  (rfl)

/-- For a monotone configuration $x$, the absolute values in `pointEnergy` drop out:
$E_{k,q}(x) = \sum_{i < j} \exp(-(x_j - x_i)^q)$. -/
theorem pointEnergy_of_monotone {k : ℕ} {q : ℝ} {x : Fin k → ℝ} (hx : Monotone x) :
    pointEnergy k q x = ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q (x j - x i) := by
  rw [pointEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  rw [abs_of_nonneg (sub_nonneg.mpr (hx hj.le))]

private lemma double_sum_expKernel_eq_two_mul_pointEnergy {k : ℕ} (q : ℝ) (x : Fin k → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, expKernel q |x j - x i|) =
      2 * pointEnergy k q x + (k : ℝ) * expKernel q 0 := by
  have hsplit : ∀ i : Fin k,
      (∑ j : Fin k, expKernel q |x j - x i|) =
        (∑ j ∈ Finset.Iio i, expKernel q |x j - x i|) + expKernel q 0 +
          ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i| := by
    intro i
    have huniv : (Finset.univ : Finset (Fin k)) =
        insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hi_not_mem : i ∉ Finset.Iio i ∪ Finset.Ioi i := by
      simp
    have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (lt_trans (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)).false
    rw [huniv, Finset.sum_insert hi_not_mem, Finset.sum_union hdisj, sub_self, abs_zero]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin k, ∑ j ∈ Finset.Iio i, expKernel q |x j - x i|) =
        pointEnergy k q x := by
    rw [pointEnergy_apply]
    have h1 :
        (∑ i : Fin k, ∑ j ∈ Finset.Iio i, expKernel q |x j - x i|) =
          ∑ i : Fin k, ∑ j : Fin k, if j < i then expKernel q |x j - x i| else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp
    have h2 :
        (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i|) =
          ∑ j : Fin k, ∑ i : Fin k, if j < i then expKernel q |x i - x j| else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_sub_comm]
  have hdiag : (∑ _i : Fin k, expKernel q 0) = (k : ℝ) * expKernel q 0 := by
    simp
  rw [hswap, hdiag, ← pointEnergy_apply]
  ring

/-- The discrete energy `pointEnergy` is invariant under arbitrary coordinate permutations. -/
theorem pointEnergy_comp_perm {k : ℕ} (q : ℝ) (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    pointEnergy k q (x ∘ σ) = pointEnergy k q x := by
  have hdouble :
      (∑ i : Fin k, ∑ j : Fin k, expKernel q |(x ∘ σ) j - (x ∘ σ) i|) =
        ∑ i : Fin k, ∑ j : Fin k, expKernel q |x j - x i| := by
    simp only [Function.comp_apply]
    refine (Equiv.sum_comp σ
      (fun a ↦ ∑ j : Fin k, expKernel q |x (σ j) - x a|)).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦
      Equiv.sum_comp σ (fun b ↦ expKernel q |x b - x i|)
  have h1 := double_sum_expKernel_eq_two_mul_pointEnergy q (x ∘ σ)
  have h2 := double_sum_expKernel_eq_two_mul_pointEnergy q x
  linarith

/-- For $q > 0$, the discrete energy `pointEnergy k q` is continuous on `Fin k → ℝ`. -/
theorem continuous_pointEnergy {k : ℕ} {q : ℝ} (hq : 0 < q) :
    Continuous (pointEnergy k q) := by
  rw [pointEnergy_def]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact (continuousOn_expKernel hq).comp_continuous
    (continuous_abs.comp ((continuous_apply j).sub (continuous_apply i)))
    fun x ↦ abs_nonneg _

/-- For every $k$ and $q > 0$, the energy `pointEnergy k q` attains a global minimum on
`orderedUnitConfigs k`. -/
theorem exists_isMinOn_pointEnergy (k : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ x ∈ orderedUnitConfigs k, IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x :=
  (isCompact_orderedUnitConfigs k).exists_isMinOn (orderedUnitConfigs_nonempty k)
    (continuous_pointEnergy hq).continuousOn

/-- A configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$ minimizes `pointEnergy k q` over
`orderedUnitConfigs k` if and only if it minimizes `pointEnergy k q` over all unordered
configurations in $[0, 1]^k$. -/
theorem isMinOn_orderedUnitConfigs_iff_isMinOn_Icc {k : ℕ} {q : ℝ} {x : Fin k → ℝ} :
    IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x ↔
      IsMinOn (pointEnergy k q) {y : Fin k → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} x := by
  refine ⟨fun hmin y hy ↦ ?_, fun hmin z hz ↦ hmin hz.2⟩
  have hsort_mem : y ∘ Tuple.sort y ∈ orderedUnitConfigs k :=
    ⟨Tuple.monotone_sort y, fun i ↦ hy (Tuple.sort y i)⟩
  calc
    pointEnergy k q x ≤ pointEnergy k q (y ∘ Tuple.sort y) := hmin hsort_mem
    _ = pointEnergy k q y := pointEnergy_comp_perm q y (Tuple.sort y)

/-! ### 3. Gap variables, standard simplex correspondence, and gap energy -/

/-- Adjacent gap vector $g_r = x_{r+1} - x_r$ ($0 \le r < k - 1$) associated with a $k$-point
configuration $x$. -/
def gapsOf {k : ℕ} (x : Fin k → ℝ) : Fin (k - 1) → ℝ :=
  fun r ↦ x ⟨r.1 + 1, by omega⟩ - x ⟨r.1, by omega⟩

/-- Unapplied definitional equality for `gapsOf`. -/
theorem gapsOf_def {k : ℕ} (x : Fin k → ℝ) :
    gapsOf x = fun r ↦ x ⟨r.1 + 1, by omega⟩ - x ⟨r.1, by omega⟩ :=
  (rfl)

@[simp]
theorem gapsOf_apply {k : ℕ} (x : Fin k → ℝ) (r : Fin (k - 1)) :
    gapsOf x r = x ⟨r.1 + 1, by omega⟩ - x ⟨r.1, by omega⟩ :=
  (rfl)

/-- Monotone configurations have nonnegative adjacent gaps. -/
theorem gapsOf_nonneg {k : ℕ} {x : Fin k → ℝ} (hx : Monotone x) (r : Fin (k - 1)) :
    0 ≤ gapsOf x r := by
  rw [gapsOf_apply, sub_nonneg]
  exact hx (Fin.mk_le_mk.mpr (Nat.le_succ r.1))

/-- Point configuration reconstructed from a gap vector $g$ anchored at $x_0 = 0$:
$x_i = \sum_{r < i} g_r$. -/
def pointsOfGaps {k : ℕ} (g : Fin (k - 1) → ℝ) : Fin k → ℝ :=
  fun i ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < i.1), g r

/-- Unapplied definitional equality for `pointsOfGaps`. -/
theorem pointsOfGaps_def {k : ℕ} (g : Fin (k - 1) → ℝ) :
    pointsOfGaps g = fun i ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < i.1), g r :=
  (rfl)

@[simp]
theorem pointsOfGaps_apply {k : ℕ} (g : Fin (k - 1) → ℝ) (i : Fin k) :
    pointsOfGaps g i = ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < i.1), g r :=
  (rfl)

/-- The initial point of `pointsOfGaps g` is anchored at $0$. -/
theorem pointsOfGaps_zero {k : ℕ} (hk : 1 ≤ k) (g : Fin (k - 1) → ℝ) :
    pointsOfGaps g ⟨0, hk⟩ = 0 := by
  rw [pointsOfGaps_apply]
  convert Finset.sum_empty
  ext r
  simp

/-- For $k \ge 2$, the terminal point of `pointsOfGaps g` equals the total gap sum
$\sum_r g_r$. -/
theorem pointsOfGaps_last {k : ℕ} (hk : 2 ≤ k) (g : Fin (k - 1) → ℝ) :
    pointsOfGaps g ⟨k - 1, by omega⟩ = ∑ r, g r := by
  rw [pointsOfGaps_apply]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp

/-- Telescoping identity expressing $x_j - x_i$ for $i \le j$ as the sum of intermediate gaps
$\sum_{i \le r < j} g_r$. -/
theorem sub_eq_sum_gapsOf {k : ℕ} (x : Fin k → ℝ) {i j : Fin k} (hij : i ≤ j) :
    x j - x i =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), gapsOf x r := by
  have haux : ∀ d : ℕ, ∀ hd : i.1 + d < k,
      x ⟨i.1 + d, hd⟩ - x i =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < i.1 + d),
          gapsOf x r := by
    intro d
    induction d with
    | zero =>
        intro hd
        have heq : (⟨i.1 + 0, hd⟩ : Fin k) = i := Fin.ext (Nat.add_zero i.1)
        rw [heq, sub_self]
        symm
        convert Finset.sum_empty
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
    | succ d ih =>
        intro hd
        let r₀ : Fin (k - 1) := ⟨i.1 + d, by omega⟩
        have hfilt :
            Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < i.1 + (d + 1)) =
              insert r₀
                (Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < i.1 + d)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, r₀]
          omega
        have hnotmem :
            r₀ ∉ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < i.1 + d) := by
          simp [r₀]
        rw [hfilt, Finset.sum_insert hnotmem, ← ih (by omega), gapsOf_apply]
        have hf1 : (⟨r₀.1 + 1, by omega⟩ : Fin k) = ⟨i.1 + (d + 1), hd⟩ := by
          ext
          simp only [r₀]
          omega
        have hf0 : (⟨r₀.1, by omega⟩ : Fin k) = ⟨i.1 + d, by omega⟩ :=
          Fin.ext rfl
        rw [hf1, hf0]
        ring
  have hj : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := by
    ext
    have hij' : i.1 ≤ j.1 := hij
    simp only
    omega
  conv_lhs => rw [hj]
  rw [haux (j.1 - i.1) (by omega)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  have hij' : i.1 ≤ j.1 := hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Total sum of gaps $\sum_r (x_{r+1} - x_r) = x_{k-1} - x_0$ for $k \ge 1$. -/
theorem sum_gapsOf {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    ∑ r, gapsOf x r = x ⟨k - 1, by omega⟩ - x ⟨0, hk⟩ := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have h := sub_eq_sum_gapsOf x (i := ⟨0, hk⟩) (j := ⟨k - 1, by omega⟩)
      (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [h]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp

/-- Pairwise differences of `pointsOfGaps g` equal partial sums of `g`. -/
theorem pointsOfGaps_sub_pointsOfGaps {k : ℕ} (g : Fin (k - 1) → ℝ) {i j : Fin k} (hij : i ≤ j) :
    pointsOfGaps g j - pointsOfGaps g i =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g r := by
  rw [pointsOfGaps_apply, pointsOfGaps_apply]
  have hunion :
      Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < j.1) =
        Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < i.1) ∪
          Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1) := by
    ext r
    have hij' : i.1 ≤ j.1 := hij
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj :
      Disjoint (Finset.univ.filter (fun r : Fin (k - 1) ↦ r.1 < i.1))
        (Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1)) := by
    refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-- Nonnegative gap vectors generate monotone point configurations via `pointsOfGaps`. -/
theorem monotone_pointsOfGaps {k : ℕ} {g : Fin (k - 1) → ℝ} (hg : ∀ r, 0 ≤ g r) :
    Monotone (pointsOfGaps g) := by
  intro i j hij
  rw [← sub_nonneg, pointsOfGaps_sub_pointsOfGaps g hij]
  exact Finset.sum_nonneg fun r _ ↦ hg r

@[simp]
theorem gapsOf_pointsOfGaps {k : ℕ} (g : Fin (k - 1) → ℝ) :
    gapsOf (pointsOfGaps (k := k) g) = g := by
  ext r
  rw [gapsOf_apply, pointsOfGaps_sub_pointsOfGaps g (Fin.mk_le_mk.mpr (Nat.le_succ r.1))]
  have hsing :
      Finset.univ.filter (fun s : Fin (k - 1) ↦ r.1 ≤ s.1 ∧ s.1 < r.1 + 1) = {r} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsing, Finset.sum_singleton]

/-- A configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$ is monotone if and only if all of its
adjacent gaps are nonnegative. -/
theorem monotone_iff_forall_gapsOf_nonneg {k : ℕ} {x : Fin k → ℝ} :
    Monotone x ↔ ∀ r, 0 ≤ gapsOf x r := by
  refine ⟨gapsOf_nonneg, fun hg i j hij ↦ ?_⟩
  rw [← sub_nonneg, sub_eq_sum_gapsOf x hij]
  exact Finset.sum_nonneg fun r _ ↦ hg r

/-- A configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$ is strictly monotone if and only if all of
its adjacent gaps are strictly positive. -/
theorem strictMono_iff_forall_gapsOf_pos {k : ℕ} {x : Fin k → ℝ} :
    StrictMono x ↔ ∀ r, 0 < gapsOf x r := by
  refine ⟨fun hx r ↦ ?_, fun hg i j hij ↦ ?_⟩
  · rw [gapsOf_apply, sub_pos]
    exact hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
  · rw [← sub_pos, sub_eq_sum_gapsOf x hij.le]
    have hij_val : i.1 < j.1 := hij
    have hj_lt : j.1 < k := j.isLt
    let r₀ : Fin (k - 1) := ⟨i.1, by omega⟩
    have hr₀ : r₀ ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1) := by
      simp [r₀, hij_val]
    exact Finset.sum_pos (fun r _ ↦ hg r) ⟨r₀, hr₀⟩

/-- The reconstructed point configuration `pointsOfGaps g` is strictly monotone if and only if
every coordinate of $g$ is strictly positive. -/
theorem strictMono_pointsOfGaps_iff {k : ℕ} {g : Fin (k - 1) → ℝ} :
    StrictMono (pointsOfGaps g) ↔ ∀ r, 0 < g r := by
  rw [strictMono_iff_forall_gapsOf_pos, gapsOf_pointsOfGaps]

/-- Reconstructing points from `gapsOf x` recovers $x$ whenever $x_0 = 0$. -/
theorem pointsOfGaps_gapsOf {k : ℕ} {x : Fin k → ℝ} (hk : 1 ≤ k) (hx0 : x ⟨0, hk⟩ = 0) :
    pointsOfGaps (gapsOf x) = x := by
  ext i
  have h := sub_eq_sum_gapsOf x (i := ⟨0, hk⟩) (j := i) (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  rw [hx0, sub_zero] at h
  rw [pointsOfGaps_apply, h]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp

/-- Every weight vector $g$ in the standard gap simplex `Convexity.StdSimplex ℝ (Fin (k - 1))`
maps under `pointsOfGaps` into `orderedUnitConfigs k`. -/
theorem pointsOfGaps_mem_orderedUnitConfigs {k : ℕ} {g : Fin (k - 1) → ℝ}
    (hg : g ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) :
    pointsOfGaps (k := k) g ∈ orderedUnitConfigs k := by
  obtain ⟨hg0, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hg
  refine ⟨monotone_pointsOfGaps hg0, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [pointsOfGaps_apply]
    exact Finset.sum_nonneg fun r _ ↦ hg0 r
  · rw [pointsOfGaps_apply, ← hsum]
    exact Finset.sum_le_univ_sum_of_nonneg hg0

/-- For $k \ge 2$ and an ordered unit configuration $x$ with $x_0 = 0$, the gap vector `gapsOf x`
lies in the standard simplex if and only if $x_{k-1} = 1$. -/
theorem gapsOf_mem_stdSimplex_iff {k : ℕ} (hk : 2 ≤ k) {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k) (hx0 : x ⟨0, by omega⟩ = 0) :
    (gapsOf x ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) ↔
      x ⟨k - 1, by omega⟩ = 1 := by
  rw [StdSimplex.mem_range_toFun_comp_weights_iff, sum_gapsOf (by omega) x, hx0, sub_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨gapsOf_nonneg hx.1, h⟩⟩

/-- Pairwise exponential energy expressed in gap variables:
$\mathcal{E}_{k,q}(g) = \sum_{i < j} \exp(-(\sum_{i \le r < j} g_r)^q)$. -/
noncomputable def gapEnergy (k : ℕ) (q : ℝ) (g : Fin (k - 1) → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
    expKernel q (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g r)

/-- Unapplied definitional equality for `gapEnergy`. -/
theorem gapEnergy_def (k : ℕ) (q : ℝ) :
    gapEnergy k q = fun g ↦
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        expKernel q
          (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g r) :=
  (rfl)

@[simp]
theorem gapEnergy_apply (k : ℕ) (q : ℝ) (g : Fin (k - 1) → ℝ) :
    gapEnergy k q g =
      ∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
        expKernel q
          (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1), g r) :=
  (rfl)

/-- For any monotone point configuration $x$, the point energy coincides with the gap energy of
`gapsOf x`. -/
theorem pointEnergy_eq_gapEnergy_gapsOf {k : ℕ} {q : ℝ} {x : Fin k → ℝ} (hx : Monotone x) :
    pointEnergy k q x = gapEnergy k q (gapsOf x) := by
  rw [pointEnergy_of_monotone hx, gapEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  rw [sub_eq_sum_gapsOf x hj.le]

/-- For any nonnegative gap vector $g$, the point energy of `pointsOfGaps g` equals
`gapEnergy k q g`. -/
theorem pointEnergy_pointsOfGaps_eq_gapEnergy {k : ℕ} {q : ℝ} {g : Fin (k - 1) → ℝ}
    (hg : ∀ r, 0 ≤ g r) :
    pointEnergy k q (pointsOfGaps g) = gapEnergy k q g := by
  rw [pointEnergy_eq_gapEnergy_gapsOf (monotone_pointsOfGaps hg), gapsOf_pointsOfGaps]

/-- For $q > 0$, `gapEnergy k q` is continuous on the nonnegative orthant
$\{g : \mathrm{Fin}\,(k - 1) \to \mathbb{R} \mid \forall r,\, 0 \le g_r\}$. -/
theorem continuousOn_gapEnergy {k : ℕ} {q : ℝ} (hq : 0 < q) :
    ContinuousOn (gapEnergy k q) {g : Fin (k - 1) → ℝ | ∀ r, 0 ≤ g r} := by
  rw [gapEnergy_def]
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  refine (continuousOn_expKernel hq).comp
    (continuous_finsetSum _ fun r _ ↦ continuous_apply r).continuousOn ?_
  intro g hg
  exact Finset.sum_nonneg fun r _ ↦ hg r

/-- For $k \ge 2$ and $q > 0$, `gapEnergy k q` attains a global minimum on the standard gap
simplex. -/
theorem exists_isMinOn_gapEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q) :
    ∃ g ∈ Set.range (fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights),
      IsMinOn (gapEnergy k q) (Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) g := by
  have hcomp : IsCompact (Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k - 1))).continuous
  have hne : (Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights).Nonempty :=
    ⟨_, StdSimplex.single ⟨0, by omega⟩, rfl⟩
  have hcont :
      ContinuousOn (gapEnergy k q)
        (Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) :=
    (continuousOn_gapEnergy hq).mono fun g hg ↦
      (StdSimplex.mem_range_toFun_comp_weights_iff.mp hg).1
  exact hcomp.exists_isMinOn hne hcont

/-! ### 4. Midpoint reflection and gap reversal -/

/-- Midpoint reflection $(x_0, \dots, x_{k-1}) \mapsto (1 - x_{k-1}, \dots, 1 - x_0)$ on
$k$-point configurations. -/
def reversePointConfig {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ 1 - x (Fin.rev i)

/-- Unapplied definitional equality for `reversePointConfig`. -/
theorem reversePointConfig_def {k : ℕ} (x : Fin k → ℝ) :
    reversePointConfig x = fun i ↦ 1 - x (Fin.rev i) :=
  (rfl)

@[simp]
theorem reversePointConfig_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    reversePointConfig x i = 1 - x (Fin.rev i) :=
  (rfl)

@[simp]
theorem reversePointConfig_reversePointConfig {k : ℕ} (x : Fin k → ℝ) :
    reversePointConfig (reversePointConfig x) = x := by
  ext i
  simp

/-- Reversal $(g_0, \dots, g_{k-2}) \mapsto (g_{k-2}, \dots, g_0)$ of a gap vector. -/
def reverseGaps {k : ℕ} (g : Fin (k - 1) → ℝ) : Fin (k - 1) → ℝ :=
  fun r ↦ g (Fin.rev r)

/-- Unapplied definitional equality for `reverseGaps`. -/
theorem reverseGaps_def {k : ℕ} (g : Fin (k - 1) → ℝ) :
    reverseGaps g = fun r ↦ g (Fin.rev r) :=
  (rfl)

@[simp]
theorem reverseGaps_apply {k : ℕ} (g : Fin (k - 1) → ℝ) (r : Fin (k - 1)) :
    reverseGaps g r = g (Fin.rev r) :=
  (rfl)

@[simp]
theorem reverseGaps_reverseGaps {k : ℕ} (g : Fin (k - 1) → ℝ) :
    reverseGaps (reverseGaps g) = g := by
  ext r
  simp

/-- Midpoint reflection preserves `orderedUnitConfigs k`. -/
theorem reversePointConfig_mem_orderedUnitConfigs {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k) :
    reversePointConfig x ∈ orderedUnitConfigs k := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [reversePointConfig_apply, reversePointConfig_apply]
    exact sub_le_sub_left (hx.1 (Fin.rev_le_rev.mpr hij)) 1
  · rw [reversePointConfig_apply]
    have hi := hx.2 (Fin.rev i)
    exact ⟨sub_nonneg.mpr hi.2, sub_le_self 1 hi.1⟩

/-- Gap reversal preserves the standard gap simplex. -/
theorem reverseGaps_mem_stdSimplex {k : ℕ} {g : Fin (k - 1) → ℝ}
    (hg : g ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) :
    reverseGaps g ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights := by
  obtain ⟨hg0, hsum⟩ := StdSimplex.mem_range_toFun_comp_weights_iff.mp hg
  rw [StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun r ↦ hg0 (Fin.rev r), ?_⟩
  simpa only [reverseGaps_apply, Fin.revPerm_apply, ← hsum] using Equiv.sum_comp Fin.revPerm g

/-- Midpoint reflection on points corresponds to coordinate reversal on gaps. -/
theorem gapsOf_reversePointConfig {k : ℕ} (x : Fin k → ℝ) :
    gapsOf (reversePointConfig x) = reverseGaps (gapsOf x) := by
  ext r
  rw [gapsOf_apply, reversePointConfig_apply, reversePointConfig_apply, reverseGaps_apply,
    gapsOf_apply]
  have h1 : Fin.rev (⟨r.1 + 1, by omega⟩ : Fin k) = ⟨(Fin.rev r).1, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  have h2 : Fin.rev (⟨r.1, by omega⟩ : Fin k) = ⟨(Fin.rev r).1 + 1, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  rw [h1, h2]
  ring

/-- For any gap vector summing to $1$, reconstructing points from `reverseGaps g` yields the
midpoint reflection of `pointsOfGaps g`. -/
theorem pointsOfGaps_reverseGaps {k : ℕ} {g : Fin (k - 1) → ℝ} (hsum : ∑ r, g r = 1) :
    pointsOfGaps (k := k) (reverseGaps g) = reversePointConfig (pointsOfGaps g) := by
  rcases k with _ | _ | k'
  · ext i
    exact Fin.elim0 i
  · simp at hsum
  · have hx0 : reversePointConfig (pointsOfGaps (k := k' + 2) g) ⟨0, by omega⟩ = 0 := by
      rw [reversePointConfig_apply]
      have hrev : Fin.rev (⟨0, by omega⟩ : Fin (k' + 2)) = ⟨k' + 2 - 1, by omega⟩ := by
        ext
        simp
      rw [hrev, pointsOfGaps_last (by omega) g, hsum, sub_self]
    calc
      pointsOfGaps (k := k' + 2) (reverseGaps g) =
          pointsOfGaps (gapsOf (reversePointConfig (pointsOfGaps (k := k' + 2) g))) := by
        rw [gapsOf_reversePointConfig, gapsOf_pointsOfGaps]
      _ = reversePointConfig (pointsOfGaps (k := k' + 2) g) :=
        pointsOfGaps_gapsOf (by omega) hx0

/-- Midpoint reflection preserves `pointEnergy`. -/
theorem pointEnergy_reversePointConfig {k : ℕ} (q : ℝ) (x : Fin k → ℝ) :
    pointEnergy k q (reversePointConfig x) = pointEnergy k q x := by
  have hcomp : reversePointConfig x = (fun i ↦ 1 - x i) ∘ Fin.revPerm := by
    ext i
    simp [reversePointConfig_apply]
  rw [hcomp, pointEnergy_comp_perm, pointEnergy_apply, pointEnergy_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have habs : |(1 - x j) - (1 - x i)| = |x j - x i| := by
    rw [show (1 - x j) - (1 - x i) = -(x j - x i) by ring, abs_neg]
  rw [habs]

/-- Gap reversal preserves `gapEnergy`. -/
theorem gapEnergy_reverseGaps {k : ℕ} (q : ℝ) (g : Fin (k - 1) → ℝ) :
    gapEnergy k q (reverseGaps g) = gapEnergy k q g := by
  rw [gapEnergy_apply, gapEnergy_apply]
  have hinner : ∀ (i j : Fin k), i < j →
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
          reverseGaps g r) =
        ∑ s ∈ Finset.univ.filter
            (fun s : Fin (k - 1) ↦ (Fin.rev j).1 ≤ s.1 ∧ s.1 < (Fin.rev i).1), g s := by
    intro i j hij
    have hij_val : i.1 < j.1 := hij
    have hj_lt : j.1 < k := j.isLt
    refine Finset.sum_nbij Fin.rev ?_ ?_ ?_ (fun _ _ ↦ reverseGaps_apply g _)
    · intro r hr
      have hr_lt : r.1 < k - 1 := r.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hr ⊢
      omega
    · intro r₁ _ r₂ _ h
      exact Fin.rev_injective h
    · intro s hs
      have hs_lt : s.1 < k - 1 := s.isLt
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      refine ⟨Fin.rev s, ?_, Fin.rev_rev s⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Fin.val_rev] at hs ⊢
      omega
  have hrew :
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i,
          expKernel q
            (∑ r ∈ Finset.univ.filter (fun r : Fin (k - 1) ↦ i.1 ≤ r.1 ∧ r.1 < j.1),
              reverseGaps g r)) =
        ∑ i : Fin k, ∑ j : Fin k,
          if i < j then
            expKernel q
              (∑ s ∈ Finset.univ.filter
                  (fun s : Fin (k - 1) ↦ (Fin.rev j).1 ≤ s.1 ∧ s.1 < (Fin.rev i).1), g s)
          else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [hinner i j hj.2]
  rw [hrew]
  have hperm2 :
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then
            expKernel q
              (∑ s ∈ Finset.univ.filter
                  (fun s : Fin (k - 1) ↦ (Fin.rev j).1 ≤ s.1 ∧ s.1 < (Fin.rev i).1), g s)
          else 0) =
        ∑ a : Fin k, ∑ b : Fin k,
          if b < a then
            expKernel q
              (∑ s ∈ Finset.univ.filter (fun s : Fin (k - 1) ↦ b.1 ≤ s.1 ∧ s.1 < a.1), g s)
          else 0 := by
    refine (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦
      (Equiv.sum_comp Fin.revPerm _).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_rev]
  rw [hperm2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl

/-! ### 5. Full-span property and simplex minimization equivalence -/

private lemma first_eq_zero_of_isMinOn_pointEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    x ⟨0, by omega⟩ = 0 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨k - 1, by omega⟩
  by_contra hne
  have hx0_pos : 0 < x i₀ := lt_of_le_of_ne (hx.2 i₀).1 (Ne.symm hne)
  let x' : Fin k → ℝ := Function.update x i₀ 0
  have hx'_mem : x' ∈ orderedUnitConfigs k := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        simp only [x', Function.update_self]
        by_cases hj : j = i₀
        · subst hj
          simp
        · simp only [Function.update_of_ne hj]
          exact (hx.2 j).1
      · have hj : j ≠ i₀ := by
          intro hj
          apply hi
          ext
          have hij' : i.1 ≤ j.1 := hij
          have hj0 : j.1 = 0 := congrArg Fin.val hj
          omega
        simp only [x', Function.update_of_ne hi, Function.update_of_ne hj]
        exact hx.1 hij
    · by_cases hi : i = i₀
      · subst hi
        simp [x']
      · simp only [x', Function.update_of_ne hi]
        exact hx.2 i
  have hle_term : ∀ (i j : Fin k), i < j →
      expKernel q (x' j - x' i) ≤ expKernel q (x j - x i) := by
    intro i j hij
    have hj_ne : j ≠ i₀ := by
      intro hj
      have hij' : i.1 < j.1 := hij
      have hj0 : j.1 = 0 := congrArg Fin.val hj
      omega
    have hx'j : x' j = x j := Function.update_of_ne hj_ne 0 x
    have hx'i : x' i ≤ x i := by
      by_cases hi : i = i₀
      · subst hi
        simp only [x', Function.update_self]
        exact (hx.2 i₀).1
      · simp [x', Function.update_of_ne hi]
    apply antitoneOn_expKernel hq
    · exact sub_nonneg.mpr (hx.1 hij.le)
    · exact sub_nonneg.mpr (hx'_mem.1 hij.le)
    · linarith
  have hlt_term : expKernel q (x' j₁ - x' i₀) < expKernel q (x j₁ - x i₀) := by
    have hij₁ : i₀ < j₁ := Fin.mk_lt_mk.mpr (by omega)
    have hj₁_ne : j₁ ≠ i₀ := hij₁.ne'
    have hx'j₁ : x' j₁ = x j₁ := Function.update_of_ne hj₁_ne 0 x
    have hx'i₀ : x' i₀ = 0 := Function.update_self i₀ 0 x
    apply strictAntiOn_expKernel hq
    · exact sub_nonneg.mpr (hx.1 hij₁.le)
    · exact sub_nonneg.mpr (hx'_mem.1 hij₁.le)
    · linarith
  have hlt_energy : pointEnergy k q x' < pointEnergy k q x := by
    rw [pointEnergy_of_monotone hx'_mem.1, pointEnergy_of_monotone hx.1]
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro i _
      exact Finset.sum_le_sum fun j hj ↦ hle_term i j (Finset.mem_Ioi.mp hj)
    · refine Finset.sum_lt_sum (fun j hj ↦ hle_term i₀ j (Finset.mem_Ioi.mp hj))
        ⟨j₁, Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by omega)), hlt_term⟩
  exact (not_lt_of_ge (hmin hx'_mem)) hlt_energy

/-- Full-span property: for every $k \ge 2$ and $q > 0$, every global minimizer $x$ of
`pointEnergy k q` on `orderedUnitConfigs k` satisfies $x_0 = 0$ and $x_{k-1} = 1$. -/
theorem full_span_of_isMinOn_pointEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    x ⟨0, by omega⟩ = 0 ∧ x ⟨k - 1, by omega⟩ = 1 := by
  refine ⟨first_eq_zero_of_isMinOn_pointEnergy hk hq hx hmin, ?_⟩
  have hrev_mem : reversePointConfig x ∈ orderedUnitConfigs k :=
    reversePointConfig_mem_orderedUnitConfigs hx
  have hrev_min : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (reversePointConfig x) := by
    intro y hy
    calc
      pointEnergy k q (reversePointConfig x) = pointEnergy k q x :=
        pointEnergy_reversePointConfig q x
      _ ≤ pointEnergy k q (reversePointConfig y) :=
        hmin (reversePointConfig_mem_orderedUnitConfigs hy)
      _ = pointEnergy k q y := pointEnergy_reversePointConfig q y
  have h0 := first_eq_zero_of_isMinOn_pointEnergy hk hq hrev_mem hrev_min
  rw [reversePointConfig_apply] at h0
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by
    ext
    simp
  rw [hrev0] at h0
  linarith

/-- For $k \ge 2$ and $q > 0$, the gaps of every minimizer of `pointEnergy k q` on
`orderedUnitConfigs k` sum to $1$. -/
theorem sum_gapsOf_eq_one_of_isMinOn_pointEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    ∑ r, gapsOf x r = 1 := by
  obtain ⟨hx0, hxk⟩ := full_span_of_isMinOn_pointEnergy hk hq hx hmin
  rw [sum_gapsOf (by omega) x, hxk, hx0, sub_zero]

/-- For $k \ge 2$ and $q > 0$, the gap vector `gapsOf x` of every minimizer $x$ of
`pointEnergy k q` on `orderedUnitConfigs k` belongs to the standard simplex. -/
theorem gapsOf_mem_stdSimplex_of_isMinOn_pointEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    {x : Fin k → ℝ} (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    gapsOf x ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights := by
  obtain ⟨hx0, hxk⟩ := full_span_of_isMinOn_pointEnergy hk hq hx hmin
  exact (gapsOf_mem_stdSimplex_iff hk hx hx0).mpr hxk

/-- Every ordered-configuration minimizer $x$ of `pointEnergy k q` induces a simplex minimizer
`gapsOf x` of `gapEnergy k q`. -/
theorem isMinOn_gapEnergy_gapsOf_of_isMinOn_pointEnergy {k : ℕ} {q : ℝ} {x : Fin k → ℝ}
    (hx : x ∈ orderedUnitConfigs k)
    (hmin : IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x) :
    IsMinOn (gapEnergy k q) (Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights)
      (gapsOf x) := by
  intro g hg
  have hg0 : ∀ r, 0 ≤ g r := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hg).1
  calc
    gapEnergy k q (gapsOf x) = pointEnergy k q x :=
      (pointEnergy_eq_gapEnergy_gapsOf hx.1).symm
    _ ≤ pointEnergy k q (pointsOfGaps g) :=
      hmin (pointsOfGaps_mem_orderedUnitConfigs hg)
    _ = gapEnergy k q g :=
      pointEnergy_pointsOfGaps_eq_gapEnergy hg0

/-- For $k \ge 2$, $q > 0$, and $g$ in the standard simplex, `pointsOfGaps g` minimizes
`pointEnergy k q` on `orderedUnitConfigs k` if and only if $g$ minimizes `gapEnergy k q` on the
standard simplex. -/
theorem isMinOn_pointEnergy_pointsOfGaps_iff_isMinOn_gapEnergy {k : ℕ} (hk : 2 ≤ k) {q : ℝ}
    (hq : 0 < q) {g : Fin (k - 1) → ℝ}
    (hg : g ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) :
    IsMinOn (pointEnergy k q) (orderedUnitConfigs k) (pointsOfGaps g) ↔
      IsMinOn (gapEnergy k q) (Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights) g := by
  have hg0 : ∀ r, 0 ≤ g r := (StdSimplex.mem_range_toFun_comp_weights_iff.mp hg).1
  refine ⟨fun hmin ↦ ?_, fun hmin y hy ↦ ?_⟩
  · simpa only [gapsOf_pointsOfGaps] using
      isMinOn_gapEnergy_gapsOf_of_isMinOn_pointEnergy (pointsOfGaps_mem_orderedUnitConfigs hg) hmin
  · obtain ⟨x, hx, hxmin⟩ := exists_isMinOn_pointEnergy k hq
    have hx_simp : gapsOf x ∈ Set.range fun s : StdSimplex ℝ (Fin (k - 1)) ↦ ⇑s.weights :=
      gapsOf_mem_stdSimplex_of_isMinOn_pointEnergy hk hq hx hxmin
    calc
      pointEnergy k q (pointsOfGaps g) = gapEnergy k q g :=
        pointEnergy_pointsOfGaps_eq_gapEnergy hg0
      _ ≤ gapEnergy k q (gapsOf x) := hmin hx_simp
      _ = pointEnergy k q x := (pointEnergy_eq_gapEnergy_gapsOf hx.1).symm
      _ ≤ pointEnergy k q y := hxmin hy

/-- At $k = 2$, the two-endpoint configuration $(0, 1)$ has energy $e^{-1}$. -/
theorem pointEnergy_two_endpoints (q : ℝ) :
    pointEnergy 2 q ![(0 : ℝ), 1] = Real.exp (-1) := by
  rw [pointEnergy_apply, Fin.sum_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext j
    fin_cases j <;> simp
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext j
    fin_cases j <;> simp
  rw [h0, h1, Finset.sum_singleton, Finset.sum_empty]
  simp

/-- For $k = 2$ and any $q > 0$, the endpoint configuration $(0, 1)$ is the unique minimizer of
`pointEnergy 2 q` on `orderedUnitConfigs 2`. -/
theorem unique_minimizer_two {q : ℝ} (hq : 0 < q) :
    ![(0 : ℝ), 1] ∈ orderedUnitConfigs 2 ∧
      IsMinOn (pointEnergy 2 q) (orderedUnitConfigs 2) ![(0 : ℝ), 1] ∧
      ∀ x ∈ orderedUnitConfigs 2,
        IsMinOn (pointEnergy 2 q) (orderedUnitConfigs 2) x → x = ![(0 : ℝ), 1] := by
  have hmem : ![(0 : ℝ), 1] ∈ orderedUnitConfigs 2 := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · fin_cases i <;> simp
  have heq : ∀ x ∈ orderedUnitConfigs 2,
      IsMinOn (pointEnergy 2 q) (orderedUnitConfigs 2) x → x = ![(0 : ℝ), 1] := by
    intro x hx hmin
    obtain ⟨hx0, hx1⟩ := full_span_of_isMinOn_pointEnergy (by decide : 2 ≤ 2) hq hx hmin
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  obtain ⟨x, hx, hxmin⟩ := exists_isMinOn_pointEnergy 2 hq
  have hx_eq : x = ![(0 : ℝ), 1] := heq x hx hxmin
  exact ⟨hmem, hx_eq ▸ hxmin, heq⟩

end Papers.arxiv_2603_28179

end
