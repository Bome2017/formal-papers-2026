module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_05239.Defs
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import PaperLib.Algebra.ContinuedFractions.Cylinders
import PaperLib.Dynamics.Circle.ConvergentError
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import PaperLib.NumberTheory.DiophantineApproximation.Metric.Hausdorff
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.Topology.Instances.Irrational

/-!
# Arithmetic of the Frequency Class

Continued-fraction estimates, arithmetic frequency classes $\mathcal{BR}_\alpha$, $\mathcal{BR}_1$,
$\Delta_k^\alpha$, and $\Delta^\alpha$, Baire-category meagerness, full Lebesgue measure and
Hausdorff dimension, continuum-cardinality separation $\Delta^\alpha \setminus \mathcal{BR}_\alpha$,
and stretched-exponential small-divisor bounds for Qi Li, Yi Liu, and Lin Wang, *Persistence of
invariant graphs for twist maps under analytic perturbations* (`arXiv:2608.05239`), proved under
standard Lean axioms.

## Main declarations

- `convNum`, `convDen`, `convError`, `irrationalUnitOpen`, `brjunoRussmannClass`, `brjunoClass`,
  `deltaClassK`, `deltaClass`: continued-fraction convergents $p_n / q_n$, linear-form errors
  $\rho_n = q_n \omega - p_n$, Brjuno–Rüssmann classes $\mathcal{BR}_\alpha$, Brjuno class
  $\mathcal{BR}_1$, and tail frequency classes $\Delta_k^\alpha$ and $\Delta^\alpha$.
- `one_div_convDen_add_lt_abs_convError`, `abs_convError_lt_one_div_convDen`,
  `convError_mul_convError_succ_neg`, `abs_convError_le_of_lt_convDen_succ`,
  `abs_sub_convNum_div_convDen_lt`, `continued_fraction_estimates`: continued-fraction error,
  sign-alternation, and best-approximation bounds.
- `isNowhereDense_deltaClassK`, `isMeagre_deltaClass`: nowhere density of each $\Delta_k^\alpha$
  and Baire meagerness of $\Delta^\alpha$.
- `summable_convDen_rpow_neg`, `tsum_convDen_rpow_neg_le`: geometric tail bound for negative
  powers of convergent denominators.
- `mem_deltaClass_iff_exists_log_convDen_le`, `mem_deltaClass_iff_log_convDen_le`,
  `brjunoRussmannClass_subset_deltaClass`, `deltaClass_subset_brjunoClass`: pointwise growth
  characterization $\log q_{n+1} = O(q_n^{1/\alpha})$ of $\Delta^\alpha$ and class inclusions.
- `volume_Ioo_diff_brjunoRussmannClass`, `volume_brjunoRussmannClass`,
  `volume_Ioo_diff_deltaClass`, `volume_deltaClass`, `dimH_brjunoRussmannClass`,
  `dimH_deltaClass`: full Lebesgue measure in $(0, 1)$ and Hausdorff dimension one.
- `explicitDeltaMinusBRSeq`, `explicitDeltaMinusBR`, `explicitDeltaMinusBRSeq_add_two`,
  `tendsto_log_convDen_div_explicitDeltaMinusBR`, `explicitDeltaMinusBR_mem`,
  `injective_explicitDeltaMinusBR`, `cardinal_mk_deltaClass_diff_brjunoRussmannClass`,
  `volume_deltaClass_diff_brjunoRussmannClass`, `dimH_deltaClass_diff_brjunoRussmannClass`,
  `brjunoRussmannClass_ssubset_deltaClass`: explicit binary-sequence family in
  $\Delta^\alpha \setminus \mathcal{BR}_\alpha$ establishing cardinality $2^{\aleph_0}$, Lebesgue
  measure zero, Hausdorff dimension zero, and strict inclusion
  $\mathcal{BR}_\alpha \subsetneq \Delta^\alpha$.
- `distInt_mul_gt_of_log_convDen_le`, `stretchedDivisorBound_of_log_convDen_le`,
  `exists_stretchedDivisorBound_of_mem_deltaClass`: stretched-exponential small-divisor bounds
  $\|j \omega\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{1}{2} \exp(-H |j|^{1/\alpha})$ on $\Delta^\alpha$.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- Lines 199–232: `convNum`, `convDen`, `convDen_one`, `convDen_add_two`, `convError`,
  `irrationalUnitOpen`, `brjunoRussmannClass`, `brjunoClass`, `deltaClassK`, `deltaClass`,
  `two_mul_convDen_le_add_two`.
- `\label{prop:continued-fraction-estimates}` (lines 415–432):
  `one_div_convDen_add_lt_abs_convError`, `abs_convError_lt_one_div_convDen`,
  `convError_mul_convError_succ_neg`, `abs_convError_le_of_lt_convDen_succ`,
  `abs_sub_convNum_div_convDen_lt`, `continued_fraction_estimates`.
- Lines 434–458: `exists_irrationalCylinder_subset_of_isOpen`, `isNowhereDense_deltaClassK`,
  `isMeagre_deltaClass`.
- `\label{fs}` (lines 462–481): `summable_convDen_rpow_neg`, `tsum_convDen_rpow_neg_le`.
- `\label{bca}`, `\label{arithmetic-inclusions}` (lines 482–540):
  `mem_deltaClass_iff_exists_log_convDen_le`, `mem_deltaClass_iff_log_convDen_le`,
  `brjunoRussmannClass_subset_deltaClass`, `deltaClass_subset_brjunoClass`.
- `\label{arithmetic-full-measure}` (lines 541–606): `volume_Ioo_diff_brjunoRussmannClass`,
  `volume_brjunoRussmannClass`, `volume_Ioo_diff_deltaClass`, `volume_deltaClass`,
  `dimH_brjunoRussmannClass`, `dimH_deltaClass`.
- Lines 607–732: `explicitDeltaMinusBRSeq`, `explicitDeltaMinusBR`,
  `explicitDeltaMinusBRSeq_add_two`, `tendsto_log_convDen_div_explicitDeltaMinusBR`,
  `explicitDeltaMinusBR_mem`, `injective_explicitDeltaMinusBR`,
  `cardinal_mk_deltaClass_diff_brjunoRussmannClass`, `volume_deltaClass_diff_brjunoRussmannClass`,
  `dimH_deltaClass_diff_brjunoRussmannClass`, `brjunoRussmannClass_ssubset_deltaClass`,
  `deltaClass_diff_brjunoRussmannClass_properties`.
- `\label{sec:newton-arithmetic}`, `\label{eq:newton-small-divisor}` (lines 1221–1247):
  `distInt_mul_gt_of_log_convDen_le`, `stretchedDivisorBound_of_log_convDen_le`,
  `exists_stretchedDivisorBound_of_mem_deltaClass`, `cohomologicalExponent_eq_of_one_lt`,
  `exists_stretchedDivisorBound_explicitDeltaMinusBR`.

## Formalization Notes

None.
-/

public section
open Filter MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology
namespace Papers.arxiv_2608_05239

/-! ### 1. Convergents, linear-form errors, and arithmetic frequency classes -/

/-- Numerator $p_n(\omega) \in \mathbb{Z}$ of the $n$-th continued-fraction convergent of
$\omega \in \mathbb{R}$. -/
noncomputable def convNum (ω : ℝ) (n : ℕ) : ℤ := (ω.convergent n).num
/-- Definitional formula for `convNum`. -/
theorem convNum_def (ω : ℝ) (n : ℕ) : convNum ω n = (ω.convergent n).num := by rfl
/-- Pointwise evaluation of `convNum`. -/
@[simp, grind =] theorem convNum_zero_eq_floor (ω : ℝ) : convNum ω 0 = ⌊ω⌋ := by
  simp [convNum, Real.convergent_zero]
/-- For $\omega \in (0, 1)$, the zeroth convergent numerator is $p_0(\omega) = 0$. -/
theorem convNum_zero {ω : ℝ} (hω : ω ∈ Ioo 0 1) : convNum ω 0 = 0 := by
  rw [convNum_zero_eq_floor]; exact Int.floor_eq_zero_iff.mpr ⟨hω.1.le, hω.2⟩

/-- Denominator $q_n(\omega) \in \mathbb{N}$ of the $n$-th continued-fraction convergent of
$\omega \in \mathbb{R}$. -/
noncomputable def convDen (ω : ℝ) (n : ℕ) : ℕ := (ω.convergent n).den
/-- Definitional formula for `convDen`. -/
theorem convDen_def (ω : ℝ) (n : ℕ) : convDen ω n = (ω.convergent n).den := by rfl
/-- Initial value $q_0(\omega) = 1$ of the convergent denominator sequence. -/
@[simp, grind =] theorem convDen_zero (ω : ℝ) : convDen ω 0 = 1 := by
  simp [convDen, Real.convergent_zero]
/-- Strict positivity $0 < q_n(\omega)$ of every convergent denominator. -/
theorem convDen_pos (ω : ℝ) (n : ℕ) : 0 < convDen ω n := by exact (ω.convergent n).pos
/-- Unit lower bound $1 \le q_n(\omega)$ on every convergent denominator. -/
theorem one_le_convDen (ω : ℝ) (n : ℕ) : 1 ≤ convDen ω n := by exact (ω.convergent n).pos
/-- Monotonicity $q_m(\omega) \le q_n(\omega)$ for $m \le n$. -/
theorem monotone_convDen (ω : ℝ) : Monotone (convDen ω) := by exact Real.monotone_den_convergent ω
/-- For irrational $\omega$, the convergent denominators $q_n(\omega)$ tend to $+\infty$. -/
theorem tendsto_convDen {ω : ℝ} (hω : Irrational ω) : Tendsto (convDen ω) atTop atTop := by
  exact Real.tendsto_den_convergent hω

private theorem convDen_eq_dynamics {ω : ℝ} (hω : Irrational ω) (n : ℕ) :
    convDen ω n = Dynamics.convDen ω n :=
  Dynamics.den_convergent_eq_convDen hω n

private theorem convNum_eq_dynamics {ω : ℝ} (hω : Irrational ω) (n : ℕ) :
    convNum ω n = PaperLib.Dynamics.convNum ω n :=
  (PaperLib.Dynamics.convNum_eq_num_convergent hω n).symm

/-- Two-step denominator doubling $2 q_n(\omega) \le q_{n+2}(\omega)$ for irrational $\omega$. -/
theorem two_mul_convDen_le_add_two {ω : ℝ} (hω : Irrational ω) (n : ℕ) :
    2 * convDen ω n ≤ convDen ω (n + 2) := by
  rw [convDen_eq_dynamics hω n, convDen_eq_dynamics hω (n + 2)]
  exact PaperLib.Dynamics.two_mul_convDen_le_add_two hω n

/-- Exponential denominator growth $2^{\lfloor j/2 \rfloor} q_m(\omega) \le q_{m+j}(\omega)$ for
irrational $\omega$. -/
theorem two_pow_div_two_mul_convDen_le {ω : ℝ} (hω : Irrational ω) (m j : ℕ) :
    2 ^ (j / 2) * convDen ω m ≤ convDen ω (m + j) := by
  have h1 : 2 ^ (j / 2) * convDen ω m ≤ convDen ω (m + 2 * (j / 2)) := by
    rw [convDen_eq_dynamics hω m, convDen_eq_dynamics hω (m + 2 * (j / 2))]
    exact PaperLib.Dynamics.two_pow_mul_convDen_le hω m (j / 2)
  exact h1.trans (monotone_convDen ω (by omega))

/-- Signed continued-fraction linear-form error $\rho_n(\omega) = q_n(\omega) \omega - p_n(\omega)$.
-/
noncomputable def convError (ω : ℝ) (n : ℕ) : ℝ := (convDen ω n : ℝ) * ω - (convNum ω n : ℝ)
/-- Definitional formula for `convError`. -/
theorem convError_def (ω : ℝ) (n : ℕ) :
    convError ω n = (convDen ω n : ℝ) * ω - (convNum ω n : ℝ) := by rfl
/-- Pointwise evaluation of `convError`. -/
@[simp, grind =] theorem convError_apply (ω : ℝ) (n : ℕ) :
    convError ω n = (convDen ω n : ℝ) * ω - (convNum ω n : ℝ) := by rfl
/-- For $\omega \in (0, 1)$, $\rho_0(\omega) = \omega$. -/
theorem convError_zero {ω : ℝ} (hω : ω ∈ Ioo 0 1) : convError ω 0 = ω := by
  rw [convError_def, convDen_zero, convNum_zero hω]; simp

/-- Ambient set $(0, 1) \setminus \mathbb{Q}$ of irrational rotation numbers in $(0, 1)$. -/
def irrationalUnitOpen : Set ℝ := {ω : ℝ | ω ∈ Ioo 0 1 ∧ Irrational ω}
/-- Definitional formula for `irrationalUnitOpen`. -/
theorem irrationalUnitOpen_def :
    irrationalUnitOpen = {ω : ℝ | ω ∈ Ioo 0 1 ∧ Irrational ω} := by rfl
/-- Membership characterization for `irrationalUnitOpen`. -/
@[simp, grind =] theorem mem_irrationalUnitOpen_iff {ω : ℝ} :
    ω ∈ irrationalUnitOpen ↔ ω ∈ Ioo 0 1 ∧ Irrational ω := by rfl

/-- Brjuno–Rüssmann frequency class $\mathcal{BR}_\alpha$ consisting of $\omega \in (0, 1)
\setminus \mathbb{Q}$ such that $\sum_{n \ge 0} \frac{\log q_{n+1}(\omega)}{q_n(\omega)^{1/\alpha}}
< \infty$. -/
noncomputable def brjunoRussmannClass (α : ℝ) : Set ℝ :=
  {ω ∈ irrationalUnitOpen |
    Summable fun n : ℕ ↦ Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α)}
/-- Definitional formula for `brjunoRussmannClass`. -/
theorem brjunoRussmannClass_def (α : ℝ) : brjunoRussmannClass α =
    {ω ∈ irrationalUnitOpen |
      Summable fun n : ℕ ↦
        Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α)} := by rfl
/-- Membership characterization for `brjunoRussmannClass`. -/
@[simp, grind =] theorem mem_brjunoRussmannClass_iff {α ω : ℝ} :
    ω ∈ brjunoRussmannClass α ↔ ω ∈ irrationalUnitOpen ∧
      Summable fun n : ℕ ↦
        Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α) := by rfl
/-- Every element of $\mathcal{BR}_\alpha$ is an irrational number in $(0, 1)$. -/
theorem brjunoRussmannClass_subset_irrationalUnitOpen (α : ℝ) :
    brjunoRussmannClass α ⊆ irrationalUnitOpen := by exact fun _ h ↦ h.1

/-- Classical Brjuno frequency class $\mathcal{BR}_1 = \{\omega \in (0, 1) \setminus \mathbb{Q} :
\sum_{n \ge 0} \frac{\log q_{n+1}(\omega)}{q_n(\omega)} < \infty\}$. -/
noncomputable def brjunoClass : Set ℝ := brjunoRussmannClass 1
/-- Definitional formula for `brjunoClass`. -/
theorem brjunoClass_def : brjunoClass = brjunoRussmannClass 1 := by rfl
/-- Membership characterization for `brjunoClass`. -/
@[simp, grind =] theorem mem_brjunoClass_iff {ω : ℝ} :
    ω ∈ brjunoClass ↔ ω ∈ irrationalUnitOpen ∧
      Summable fun n : ℕ ↦ Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) := by
  simp [brjunoClass]

/-- Quantitative tail frequency class $\Delta_k^\alpha$ consisting of $\omega \in (0, 1) \setminus
\mathbb{Q}$ such that $\sum_{n \ge m} \frac{\log q_{n+1}(\omega)}{q_n(\omega)}$ converges and is at
most $k q_m(\omega)^{1/\alpha - 1}$ for every $m \ge 0$. -/
noncomputable def deltaClassK (α : ℝ) (k : ℕ) : Set ℝ :=
  {ω ∈ irrationalUnitOpen | ∀ m : ℕ,
    Summable (fun j : ℕ ↦ Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ∧
    (∑' j : ℕ, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ≤
      (k : ℝ) * (convDen ω m : ℝ) ^ (1 / α - 1)}
/-- Definitional formula for `deltaClassK`. -/
theorem deltaClassK_def (α : ℝ) (k : ℕ) : deltaClassK α k =
    {ω ∈ irrationalUnitOpen | ∀ m : ℕ,
      Summable (fun j : ℕ ↦ Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ∧
      (∑' j : ℕ, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ≤
        (k : ℝ) * (convDen ω m : ℝ) ^ (1 / α - 1)} := by rfl
/-- Membership characterization for `deltaClassK`. -/
@[simp, grind =] theorem mem_deltaClassK_iff {α : ℝ} {k : ℕ} {ω : ℝ} :
    ω ∈ deltaClassK α k ↔ ω ∈ irrationalUnitOpen ∧ ∀ m : ℕ,
      Summable (fun j : ℕ ↦ Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ∧
      (∑' j : ℕ, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ≤
        (k : ℝ) * (convDen ω m : ℝ) ^ (1 / α - 1) := by rfl

/-- Frequency class $\Delta^\alpha = \bigcup_{k \ge 1} \Delta_k^\alpha$. -/
noncomputable def deltaClass (α : ℝ) : Set ℝ := ⋃ (k : ℕ) (_ : 1 ≤ k), deltaClassK α k
/-- Definitional formula for `deltaClass`. -/
theorem deltaClass_def (α : ℝ) : deltaClass α = ⋃ (k : ℕ) (_ : 1 ≤ k), deltaClassK α k := by rfl
/-- Membership characterization for `deltaClass`. -/
@[simp, grind =] theorem mem_deltaClass_iff {α ω : ℝ} :
    ω ∈ deltaClass α ↔ ∃ k : ℕ, 1 ≤ k ∧ ω ∈ deltaClassK α k := by
  simp only [deltaClass, mem_iUnion, exists_prop]
/-- Every element of $\Delta^\alpha$ is an irrational number in $(0, 1)$. -/
theorem deltaClass_subset_irrationalUnitOpen (α : ℝ) :
    deltaClass α ⊆ irrationalUnitOpen := by
  rintro ω hω; rw [mem_deltaClass_iff] at hω; obtain ⟨k, -, hk⟩ := hω; exact hk.1

/-! ### 2. Continued-fraction error and best-approximation bounds -/

private theorem abs_convError_eq_cfApproxDist {ω : ℝ} (hω : Irrational ω) (n : ℕ) :
    |convError ω n| = PaperLib.Dynamics.cfApproxDist ω n :=
  (PaperLib.Dynamics.cfApproxDist_eq_abs_convergent hω n).symm

/-- Lower bound $\frac{1}{q_{n+1}(\omega) + q_n(\omega)} < |\rho_n(\omega)|$ for
$\omega \in (0, 1) \setminus \mathbb{Q}$. -/
theorem one_div_convDen_add_lt_abs_convError {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    1 / ((convDen ω (n + 1) : ℝ) + (convDen ω n : ℝ)) < |convError ω n| := by
  rw [abs_convError_eq_cfApproxDist hω.2, convDen_eq_dynamics hω.2 n,
    convDen_eq_dynamics hω.2 (n + 1)]
  exact PaperLib.Dynamics.one_div_convDen_add_lt_cfApproxDist hω.2 n

/-- Upper bound $|\rho_n(\omega)| < \frac{1}{q_{n+1}(\omega)}$ for
$\omega \in (0, 1) \setminus \mathbb{Q}$. -/
theorem abs_convError_lt_one_div_convDen {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    |convError ω n| < 1 / (convDen ω (n + 1) : ℝ) := by
  rw [abs_convError_eq_cfApproxDist hω.2, convDen_eq_dynamics hω.2 (n + 1)]
  exact PaperLib.Dynamics.cfApproxDist_lt_one_div_convDen hω.2 n

/-- Consecutive linear-form errors alternate strictly in sign:
$\rho_n(\omega) \rho_{n+1}(\omega) < 0$ for $\omega \in (0, 1) \setminus \mathbb{Q}$. -/
theorem convError_mul_convError_succ_neg {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    convError ω n * convError ω (n + 1) < 0 := by
  have hsign : ∀ k : ℕ, convError ω k = (-1 : ℝ) ^ k * PaperLib.Dynamics.cfApproxDist ω k :=
    fun k ↦ by
      have h := PaperLib.Dynamics.cfApproxDist_eq_neg_one_pow_mul hω.2 k
      rw [← convDen_eq_dynamics hω.2 k, ← convNum_eq_dynamics hω.2 k, ← convError_def] at h
      rw [h, ← mul_assoc, ← mul_pow]; norm_num
  have hpos :
      0 < PaperLib.Dynamics.cfApproxDist ω n * PaperLib.Dynamics.cfApproxDist ω (n + 1) :=
    mul_pos (PaperLib.Dynamics.cfApproxDist_pos hω.2 n)
      (PaperLib.Dynamics.cfApproxDist_pos hω.2 (n + 1))
  have hprod : convError ω n * convError ω (n + 1) =
      -(PaperLib.Dynamics.cfApproxDist ω n * PaperLib.Dynamics.cfApproxDist ω (n + 1)) := by
    rw [hsign n, hsign (n + 1), pow_succ]
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination
      -(PaperLib.Dynamics.cfApproxDist ω n * PaperLib.Dynamics.cfApproxDist ω (n + 1)) * hsq
  linarith

/-- Best-approximation lower bound: for $\omega \in (0, 1) \setminus \mathbb{Q}$, whenever
$q_n(\omega) \le k < q_{n+1}(\omega)$ and $1 \le k$, every $\ell \in \mathbb{Z}$ satisfies
$|\rho_n(\omega)| \le |k \omega - \ell|$. -/
theorem abs_convError_le_of_lt_convDen_succ {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) {n k : ℕ}
    (hkn : convDen ω n ≤ k) (hkn1 : k < convDen ω (n + 1)) (hk1 : 1 ≤ k) (ℓ : ℤ) :
    |convError ω n| ≤ |(k : ℝ) * ω - (ℓ : ℝ)| := by
  rcases eq_or_lt_of_le hkn with rfl | hgt
  · by_cases hℓ : ℓ = convNum ω n
    · subst hℓ; rw [convError_def]
    · exact Real.abs_den_convergent_mul_sub_num_le (hω.2.not_of_terminatedAt n) hk1 hkn1
        fun hpair ↦ hℓ (congrArg Prod.fst hpair)
  · exact Real.abs_den_convergent_mul_sub_num_le (hω.2.not_of_terminatedAt n) hk1 hkn1
      fun hpair ↦ hgt.ne (congrArg Prod.snd hpair).symm

/-- Convergent rational approximation bound $|\omega - p_n(\omega)/q_n(\omega)| <
\frac{1}{q_n(\omega) q_{n+1}(\omega)}$ for $\omega \in (0, 1) \setminus \mathbb{Q}$. -/
theorem abs_sub_convNum_div_convDen_lt {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    |ω - (convNum ω n : ℝ) / (convDen ω n : ℝ)| <
      1 / ((convDen ω n : ℝ) * (convDen ω (n + 1) : ℝ)) := by
  have hqn : (0 : ℝ) < convDen ω n := Nat.cast_pos.mpr (convDen_pos ω n)
  have hqn1 : (0 : ℝ) < convDen ω (n + 1) := Nat.cast_pos.mpr (convDen_pos ω (n + 1))
  have herr := abs_convError_lt_one_div_convDen hω n
  have hdiv : |ω - (convNum ω n : ℝ) / (convDen ω n : ℝ)| =
      |convError ω n| / (convDen ω n : ℝ) := by
    calc |ω - (convNum ω n : ℝ) / (convDen ω n : ℝ)|
        = |convError ω n / (convDen ω n : ℝ)| := by
          congr 1; rw [convError_def]; field_simp [hqn.ne']
      _ = |convError ω n| / (convDen ω n : ℝ) := by rw [abs_div, abs_of_pos hqn]
  rw [hdiv, div_lt_iff₀ hqn]
  calc |convError ω n| < 1 / (convDen ω (n + 1) : ℝ) := herr
    _ = 1 / ((convDen ω n : ℝ) * (convDen ω (n + 1) : ℝ)) * (convDen ω n : ℝ) := by
      field_simp [hqn.ne', hqn1.ne']

/-- Combined continued-fraction error, sign-alternation, and best-approximation bounds for
$\omega \in (0, 1) \setminus \mathbb{Q}$. -/
theorem continued_fraction_estimates {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    (1 / ((convDen ω (n + 1) : ℝ) + (convDen ω n : ℝ)) < |convError ω n| ∧
      |convError ω n| < 1 / (convDen ω (n + 1) : ℝ)) ∧
    convError ω n * convError ω (n + 1) < 0 ∧
    (∀ k : ℕ, convDen ω n ≤ k → k < convDen ω (n + 1) → 1 ≤ k → ∀ ℓ : ℤ,
      |convError ω n| ≤ |(k : ℝ) * ω - (ℓ : ℝ)|) ∧
    |ω - (convNum ω n : ℝ) / (convDen ω n : ℝ)| <
      1 / ((convDen ω n : ℝ) * (convDen ω (n + 1) : ℝ)) :=
  ⟨⟨one_div_convDen_add_lt_abs_convError hω n, abs_convError_lt_one_div_convDen hω n⟩,
    convError_mul_convError_succ_neg hω n,
    fun _ hkn hkn1 hk1 ℓ ↦ abs_convError_le_of_lt_convDen_succ hω hkn hkn1 hk1 ℓ,
    abs_sub_convNum_div_convDen_lt hω n⟩

/-! ### 3. Cylinder-set Baire category and meagerness of $\Delta^\alpha$ -/

private theorem convDen_eq_cfDenSeq_cfDigit {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    convDen ω n = GenContFract.cfDenSeq (GenContFract.cfDigit ω) n := by
  rw [convDen_eq_dynamics hω.2 n,
    GenContFract.cfDenSeq_cfDigit_eq_convDen ⟨hω.1.1.le, hω.1.2⟩ n]

/-- First continued-fraction denominator $q_1(\omega) = a_1(\omega)$ for $\omega \in (0, 1)
\setminus \mathbb{Q}$. -/
theorem convDen_one {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) :
    convDen ω 1 = GenContFract.cfDigit ω 1 := by
  rw [convDen_eq_cfDenSeq_cfDigit hω 1, GenContFract.cfDenSeq_one]

/-- Two-step denominator recurrence $q_{n+2}(\omega) = a_{n+2}(\omega) q_{n+1}(\omega) +
q_n(\omega)$ for $\omega \in (0, 1) \setminus \mathbb{Q}$. -/
theorem convDen_add_two {ω : ℝ} (hω : ω ∈ irrationalUnitOpen) (n : ℕ) :
    convDen ω (n + 2) =
      GenContFract.cfDigit ω (n + 2) * convDen ω (n + 1) + convDen ω n := by
  rw [convDen_eq_cfDenSeq_cfDigit hω (n + 2), convDen_eq_cfDenSeq_cfDigit hω (n + 1),
    convDen_eq_cfDenSeq_cfDigit hω n, GenContFract.cfDenSeq_add_two]

/-- Finite continued-fraction cylinders form a neighborhood basis for the relative topology on
$(0, 1) \setminus \mathbb{Q}$: for every open set $U \subseteq \mathbb{R}$ containing $\omega \in
(0, 1) \setminus \mathbb{Q}$, there exists $m \ge 1$ such that every $x \in (0, 1) \setminus
\mathbb{Q}$ sharing the first $m$ partial quotients of $\omega$ lies in $U$. -/
theorem exists_irrationalCylinder_subset_of_isOpen {U : Set ℝ} (hU : IsOpen U) {ω : ℝ}
    (hω : ω ∈ irrationalUnitOpen) (hωU : ω ∈ U) :
    ∃ m : ℕ, 1 ≤ m ∧
      {x ∈ irrationalUnitOpen | ∀ j, 1 ≤ j → j ≤ m →
        GenContFract.cfDigit x j = GenContFract.cfDigit ω j} ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU ω hωU
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
  set m := m₀ + 1
  have hm1 : 1 ≤ m := Nat.succ_pos m₀
  set a := GenContFract.cfDigit ω
  have hω_Ico : ω ∈ Ico (0 : ℝ) 1 := ⟨hω.1.1.le, hω.1.2⟩
  have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j hj _ ↦
    (GenContFract.irrational_iff_forall_one_le_cfDigit hω_Ico).mp hω.2 j hj
  have hω_cyl : ω ∈ GenContFract.closedCylinder a m :=
    (GenContFract.mem_closedCylinder_iff_of_irrational hω_Ico hω.2 ha).mpr fun _ _ _ ↦ rfl
  refine ⟨m, hm1, fun x ⟨hx_irr, hdig⟩ ↦ hball (Metric.mem_ball.mpr ?_)⟩
  have hx_cyl : x ∈ GenContFract.closedCylinder a m :=
    (GenContFract.mem_closedCylinder_iff_of_irrational ⟨hx_irr.1.1.le, hx_irr.1.2⟩
      hx_irr.2 ha).mpr hdig
  have hd1 := Metric.dist_le_diam_of_mem
    (GenContFract.isCompact_closedCylinder a m).isBounded hx_cyl hω_cyl
  have hqm_ge : (m : ℝ) ≤ GenContFract.cfDenSeq a m :=
    by exact_mod_cast GenContFract.le_cfDenSeq ha
  have hqm1 : (1 : ℝ) ≤ GenContFract.cfDenSeq a m :=
    by exact_mod_cast GenContFract.one_le_cfDenSeq ha
  have hmR : (m : ℝ) = (m₀ : ℝ) + 1 := by simp [m]
  have hle : dist x ω ≤ 1 / ((m₀ : ℝ) + 1) := by
    rw [← hmR]
    exact hd1.trans ((GenContFract.diam_closedCylinder_le_one_div_sq ha).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm1) (by nlinarith)))
  exact lt_of_le_of_lt hle hm₀

private theorem log_convDen_div_nonneg (ω : ℝ) (n : ℕ) (p : ℝ) :
    0 ≤ Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_convDen ω (n + 1)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For every $\alpha \in \mathbb{R}$ and $k \in \mathbb{N}$, the set $\Delta_k^\alpha$ is nowhere
dense in $\mathbb{R}$. -/
theorem isNowhereDense_deltaClassK (α : ℝ) (k : ℕ) : IsNowhereDense (deltaClassK α k) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  have hsub_Icc : closure (deltaClassK α k) ⊆ Icc 0 1 :=
    (closure_mono fun _ (h : _ ∈ deltaClassK α k) ↦
      Ioo_subset_Icc_self h.1.1).trans isClosed_Icc.closure_eq.subset
  have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := by
    simpa only [interior_Icc] using interior_mono hsub_Icc hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  set r := min ε (min x (1 - x))
  have hr : 0 < r := lt_min hε (lt_min hx_Ioo.1 (sub_pos.mpr hx_Ioo.2))
  obtain ⟨ω₀, hω₀_ball, hω₀_irr⟩ :=
    dense_irrational.inter_open_nonempty (Metric.ball x r) Metric.isOpen_ball
      (Metric.nonempty_ball.mpr hr)
  have hω₀_Ioo : ω₀ ∈ Ioo (0 : ℝ) 1 := by
    have hd : |ω₀ - x| < min x (1 - x) :=
      (Metric.mem_ball.mp hω₀_ball).trans_le (min_le_right _ _)
    rw [abs_lt] at hd
    exact ⟨by linarith [min_le_left x (1 - x)], by linarith [min_le_right x (1 - x)]⟩
  have hω₀_Ico : ω₀ ∈ Ico (0 : ℝ) 1 := ⟨hω₀_Ioo.1.le, hω₀_Ioo.2⟩
  set a := GenContFract.cfDigit ω₀
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hω₀_Ico).mp hω₀_irr
  have hgap : 0 < r - dist ω₀ x := sub_pos.mpr (Metric.mem_ball.mp hω₀_ball)
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hgap
  set m := m₀ + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos m₀
  have han : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j hj _ ↦ ha j hj
  have hω₀_cyl : ω₀ ∈ GenContFract.closedCylinder a m :=
    (GenContFract.mem_closedCylinder_iff_of_irrational hω₀_Ico hω₀_irr han).mpr
      fun _ _ _ ↦ rfl
  have hcyl_sub : GenContFract.closedCylinder a m ⊆ closure (deltaClassK α k) := by
    intro y hy
    refine hball (Metric.mem_ball.mpr ?_)
    have hdiam : dist y ω₀ ≤ 1 / ((m₀ : ℝ) + 1) := by
      have hd1 := Metric.dist_le_diam_of_mem
        (GenContFract.isCompact_closedCylinder a m).isBounded hy hω₀_cyl
      have hqm_ge : (m : ℝ) ≤ GenContFract.cfDenSeq a m :=
        by exact_mod_cast GenContFract.le_cfDenSeq han
      have hqm1 : (1 : ℝ) ≤ GenContFract.cfDenSeq a m :=
        by exact_mod_cast GenContFract.one_le_cfDenSeq han
      have hmR : (m : ℝ) = (m₀ : ℝ) + 1 := by simp [m]
      rw [← hmR]
      exact hd1.trans ((GenContFract.diam_closedCylinder_le_one_div_sq han).trans
        (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm_pos) (by nlinarith)))
    have hr_le : r ≤ ε := min_le_left _ _
    linarith [dist_triangle y ω₀ x]
  set qm := GenContFract.cfDenSeq a m
  have hqm_pos : 1 ≤ qm := GenContFract.one_le_cfDenSeq han
  have hqmR_pos : (0 : ℝ) < qm := Nat.cast_pos.mpr hqm_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.exp ((k : ℝ) * (qm : ℝ) ^ (1 / α)))
  set M := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM_gt : Real.exp ((k : ℝ) * (qm : ℝ) ^ (1 / α)) < (M : ℝ) * (qm : ℝ) := by
    have h1 : (1 : ℝ) ≤ qm := by exact_mod_cast hqm_pos
    have h2 : Real.exp ((k : ℝ) * (qm : ℝ) ^ (1 / α)) < (M : ℝ) :=
      hM₀.trans_le (by exact_mod_cast le_max_left M₀ 1)
    nlinarith
  let a' : ℕ → ℕ := fun j ↦ if j = m + 1 then M else a j
  have ha' : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ a' j := fun j hj1 _ ↦ by
    dsimp only [a']; split_ifs with hjm
    · exact hM1
    · exact ha j hj1
  have hU_sub : GenContFract.openCylinder a' (m + 1) ⊆ closure (deltaClassK α k) := by
    have h1 := GenContFract.openCylinder_succ_subset ha'
    have h2 : GenContFract.openCylinder a' m = GenContFract.openCylinder a m :=
      GenContFract.openCylinder_congr fun j _ hjm ↦ by
        dsimp only [a']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    exact (h1.trans (h2.trans_subset (GenContFract.openCylinder_subset_closedCylinder a m))).trans
      hcyl_sub
  obtain ⟨u₀, hu₀⟩ := GenContFract.openCylinder_nonempty ha'
  obtain ⟨ω, hω_U, hω_K⟩ := mem_closure_iff.mp (hU_sub hu₀) (GenContFract.openCylinder a' (m + 1))
    (GenContFract.isOpen_openCylinder a' (m + 1)) hu₀
  have hdig := (GenContFract.cfDigit_eq_of_mem_openCylinder ha' hω_U).2
  have hqm_eq : convDen ω m = qm := by
    rw [convDen_eq_cfDenSeq_cfDigit hω_K.1]
    refine GenContFract.cfDenSeq_congr fun j hj1 hjm ↦ ?_
    rw [hdig j hj1 (by omega)]
    dsimp only [a']
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hqm1_ge : M * qm ≤ convDen ω (m + 1) := by
    rw [convDen_eq_cfDenSeq_cfDigit hω_K.1,
      GenContFract.cfDenSeq_congr (b := a') fun j hj1 hjm ↦ hdig j hj1 hjm,
      GenContFract.cfDenSeq_succ_eq_mul_add_prev]
    have ha'm1 : a' (m + 1) = M := by simp [a']
    have hqm'_eq : GenContFract.cfDenSeq a' m = qm :=
      GenContFract.cfDenSeq_congr fun j _ hjm ↦ by
        dsimp only [a']; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [ha'm1, hqm'_eq]
    exact Nat.le_add_right _ _
  have hlog_gt : (k : ℝ) * (qm : ℝ) ^ (1 / α) < Real.log (convDen ω (m + 1) : ℝ) := by
    have hleR : (M : ℝ) * (qm : ℝ) ≤ (convDen ω (m + 1) : ℝ) := by exact_mod_cast hqm1_ge
    have hlt_exp : Real.exp ((k : ℝ) * (qm : ℝ) ^ (1 / α)) < (convDen ω (m + 1) : ℝ) :=
      hM_gt.trans_le hleR
    rw [← Real.log_exp ((k : ℝ) * (qm : ℝ) ^ (1 / α))]
    exact Real.log_lt_log (Real.exp_pos _) hlt_exp
  obtain ⟨hsum, htsum_le⟩ := hω_K.2 m
  have hfirst_le : Real.log (convDen ω (m + 1) : ℝ) / (convDen ω m : ℝ) ≤
      ∑' j : ℕ, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) := by
    simpa using Summable.le_tsum hsum 0 fun j _ ↦
      by simpa using log_convDen_div_nonneg ω (m + j) 1
  have hbound : Real.log (convDen ω (m + 1) : ℝ) / (qm : ℝ) ≤
      (k : ℝ) * (qm : ℝ) ^ (1 / α) / (qm : ℝ) := by
    rw [hqm_eq] at hfirst_le htsum_le
    exact (hfirst_le.trans htsum_le).trans_eq <| by
      rw [Real.rpow_sub_one hqmR_pos.ne', mul_div_assoc]
  exact not_lt_of_ge hbound (div_lt_div_of_pos_right hlog_gt hqmR_pos)

/-- For every $\alpha \in \mathbb{R}$, the frequency class $\Delta^\alpha$ is meager in
$\mathbb{R}$. -/
theorem isMeagre_deltaClass (α : ℝ) : IsMeagre (deltaClass α) := by
  rw [isMeagre_iff_countable_union_isNowhereDense]
  refine ⟨range (deltaClassK α), ?_, countable_range _, ?_⟩
  · rintro _ ⟨k, rfl⟩; exact isNowhereDense_deltaClassK α k
  · intro ω hω
    rw [mem_deltaClass_iff] at hω
    obtain ⟨k, -, hk⟩ := hω
    exact mem_sUnion.mpr ⟨deltaClassK α k, ⟨k, rfl⟩, hk⟩

/-! ### 4. Geometric tail bound on negative powers of convergent denominators -/

private theorem sum_range_two_mul_div_two (r : ℝ) (M : ℕ) :
    (∑ j ∈ Finset.range (2 * M), r ^ (j / 2)) = 2 * ∑ i ∈ Finset.range M, r ^ i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, show (2 * M) / 2 = M by omega,
      show (2 * M + 1) / 2 = M by omega]
    ring

private theorem sum_range_convDen_rpow_neg_le {ω : ℝ} (hω : Irrational ω) {d : ℝ} (hd : 0 < d)
    (m M : ℕ) :
    (∑ j ∈ Finset.range M, ((convDen ω (m + j) : ℝ)) ^ (-d)) ≤
      (2 / (1 - (2 : ℝ) ^ (-d))) * ((convDen ω m : ℝ)) ^ (-d) := by
  set r : ℝ := (2 : ℝ) ^ (-d)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two (-d)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd)
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hqm_pos : (0 : ℝ) < convDen ω m := Nat.cast_pos.mpr (convDen_pos ω m)
  have hterm : ∀ j : ℕ, ((convDen ω (m + j) : ℝ)) ^ (-d) ≤
      r ^ (j / 2) * ((convDen ω m : ℝ)) ^ (-d) := fun j ↦ by
    have hle : (2 : ℝ) ^ (j / 2) * (convDen ω m : ℝ) ≤ (convDen ω (m + j) : ℝ) :=
      by exact_mod_cast two_pow_div_two_mul_convDen_le hω m j
    calc ((convDen ω (m + j) : ℝ)) ^ (-d)
        ≤ ((2 : ℝ) ^ (j / 2) * (convDen ω m : ℝ)) ^ (-d) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hd.le)
      _ = ((2 : ℝ) ^ (j / 2)) ^ (-d) * ((convDen ω m : ℝ)) ^ (-d) :=
          Real.mul_rpow (by positivity) hqm_pos.le
      _ = r ^ (j / 2) * ((convDen ω m : ℝ)) ^ (-d) := by
          congr 1
          rw [← Real.rpow_natCast 2 (j / 2), ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hgeom : ∑ i ∈ Finset.range M, r ^ i ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1mr_pos]
    have hid := geom_sum_mul_neg r M
    have hrM : 0 ≤ r ^ M := pow_nonneg hr_pos.le M
    linarith
  calc ∑ j ∈ Finset.range M, ((convDen ω (m + j) : ℝ)) ^ (-d)
      ≤ ∑ j ∈ Finset.range M, r ^ (j / 2) * ((convDen ω m : ℝ)) ^ (-d) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ ≤ ∑ j ∈ Finset.range (2 * M), r ^ (j / 2) * ((convDen ω m : ℝ)) ^ (-d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun j _ _ ↦ by positivity
    _ = (∑ j ∈ Finset.range (2 * M), r ^ (j / 2)) * ((convDen ω m : ℝ)) ^ (-d) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 * ∑ i ∈ Finset.range M, r ^ i) * ((convDen ω m : ℝ)) ^ (-d) := by
        rw [sum_range_two_mul_div_two]
    _ ≤ (2 * (1 / (1 - r))) * ((convDen ω m : ℝ)) ^ (-d) := by gcongr
    _ = (2 / (1 - r)) * ((convDen ω m : ℝ)) ^ (-d) := by ring

/-- Summability of the negative-power denominator tail $\sum_{j=0}^\infty q_{m+j}(\omega)^{-d}$ for
irrational $\omega$ and $d > 0$. -/
theorem summable_convDen_rpow_neg {ω : ℝ} (hω : Irrational ω) {d : ℝ} (hd : 0 < d) (m : ℕ) :
    Summable fun j : ℕ ↦ ((convDen ω (m + j) : ℝ)) ^ (-d) :=
  summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (sum_range_convDen_rpow_neg_le hω hd m)

/-- Quantitative tail bound $\sum_{j=0}^\infty q_{m+j}(\omega)^{-d} \le \frac{2}{1 - 2^{-d}}
q_m(\omega)^{-d}$ for irrational $\omega$ and $d > 0$. -/
theorem tsum_convDen_rpow_neg_le {ω : ℝ} (hω : Irrational ω) {d : ℝ} (hd : 0 < d) (m : ℕ) :
    (∑' j : ℕ, ((convDen ω (m + j) : ℝ)) ^ (-d)) ≤
      (2 / (1 - (2 : ℝ) ^ (-d))) * ((convDen ω m : ℝ)) ^ (-d) :=
  (summable_convDen_rpow_neg hω hd m).tsum_le_of_sum_range_le
    (sum_range_convDen_rpow_neg_le hω hd m)

/-! ### 5. Pointwise growth characterization of $\Delta^\alpha$ and class inclusions -/

/-- For $\alpha > 1$ and $\omega \in (0, 1) \setminus \mathbb{Q}$, membership $\omega \in
\Delta^\alpha$ is equivalent to the existence of a constant $H \in \mathbb{R}$ such that
$\log q_{n+1}(\omega) \le H q_n(\omega)^{1/\alpha}$ for every $n \ge 0$. -/
theorem mem_deltaClass_iff_exists_log_convDen_le {α : ℝ} (hα : 1 < α) {ω : ℝ}
    (hω : ω ∈ irrationalUnitOpen) :
    ω ∈ deltaClass α ↔
      ∃ H : ℝ, ∀ n : ℕ, Real.log (convDen ω (n + 1) : ℝ) ≤ H * (convDen ω n : ℝ) ^ (1 / α) := by
  constructor
  · intro hmem
    rw [mem_deltaClass_iff] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    refine ⟨(k : ℝ), fun n ↦ ?_⟩
    obtain ⟨hsum, htsum⟩ := hk.2 n
    have hqn_pos : (0 : ℝ) < convDen ω n := Nat.cast_pos.mpr (convDen_pos ω n)
    have hfirst : Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ≤
        ∑' j : ℕ, Real.log (convDen ω (n + j + 1) : ℝ) / (convDen ω (n + j) : ℝ) := by
      simpa using Summable.le_tsum hsum 0 fun j _ ↦
        by simpa using log_convDen_div_nonneg ω (n + j) 1
    have h0 : Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ≤
        (k : ℝ) * (convDen ω n : ℝ) ^ (1 / α) / (convDen ω n : ℝ) :=
      (hfirst.trans htsum).trans_eq <| by
        rw [Real.rpow_sub_one hqn_pos.ne', mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hqn_pos).mp h0
  · rintro ⟨H, hH⟩
    set H' : ℝ := max H 0
    have hH'_nn : 0 ≤ H' := le_max_right H 0
    set d : ℝ := 1 - 1 / α
    have hd : 0 < d := by
      have : 1 / α < 1 := div_lt_one (zero_lt_one.trans hα) |>.mpr hα
      linarith
    have h1m2 : 0 < 1 - (2 : ℝ) ^ (-d) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd))
    set C : ℝ := 2 * H' / (1 - (2 : ℝ) ^ (-d))
    let k : ℕ := max 1 ⌈C⌉₊
    rw [mem_deltaClass_iff]
    refine ⟨k, le_max_left 1 _, hω, fun m ↦ ?_⟩
    have hdom_sum : Summable (fun j : ℕ ↦ H' * ((convDen ω (m + j) : ℝ)) ^ (-d)) :=
      (summable_convDen_rpow_neg hω.2 hd m).mul_left H'
    have hle_dom : ∀ j : ℕ,
        Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ≤
          H' * ((convDen ω (m + j) : ℝ)) ^ (-d) := fun j ↦ by
      have hq_pos : (0 : ℝ) < convDen ω (m + j) := Nat.cast_pos.mpr (convDen_pos ω (m + j))
      have hlog : Real.log (convDen ω (m + j + 1) : ℝ) ≤
          H' * (convDen ω (m + j) : ℝ) ^ (1 / α) :=
        (hH (m + j)).trans (mul_le_mul_of_nonneg_right (le_max_left H 0) (by positivity))
      calc Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)
          ≤ (H' * (convDen ω (m + j) : ℝ) ^ (1 / α)) / (convDen ω (m + j) : ℝ) :=
            div_le_div_of_nonneg_right hlog hq_pos.le
        _ = H' * ((convDen ω (m + j) : ℝ) ^ (1 / α) / (convDen ω (m + j) : ℝ)) :=
            mul_div_assoc _ _ _
        _ = H' * ((convDen ω (m + j) : ℝ)) ^ (-d) := by
            rw [← Real.rpow_sub_one hq_pos.ne']
            congr 2; dsimp only [d]; ring
    have hsum : Summable (fun j : ℕ ↦
        Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) :=
      Summable.of_nonneg_of_le (fun j ↦ by simpa using log_convDen_div_nonneg ω (m + j) 1)
        hle_dom hdom_sum
    refine ⟨hsum, ?_⟩
    have hC_le_k : C ≤ (k : ℝ) :=
      (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 1 ⌈C⌉₊)
    have hexp_eq : -d = 1 / α - 1 := by dsimp only [d]; ring
    calc (∑' j : ℕ, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ))
        ≤ ∑' j : ℕ, H' * ((convDen ω (m + j) : ℝ)) ^ (-d) :=
          Summable.tsum_le_tsum hle_dom hsum hdom_sum
      _ = H' * ∑' j : ℕ, ((convDen ω (m + j) : ℝ)) ^ (-d) := tsum_mul_left
      _ ≤ H' * ((2 / (1 - (2 : ℝ) ^ (-d))) * ((convDen ω m : ℝ)) ^ (-d)) :=
          mul_le_mul_of_nonneg_left (tsum_convDen_rpow_neg_le hω.2 hd m) hH'_nn
      _ = C * ((convDen ω m : ℝ)) ^ (-d) := by dsimp only [C]; ring
      _ = C * ((convDen ω m : ℝ)) ^ (1 / α - 1) := by rw [hexp_eq]
      _ ≤ (k : ℝ) * ((convDen ω m : ℝ)) ^ (1 / α - 1) :=
          mul_le_mul_of_nonneg_right hC_le_k (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Full membership characterization of $\Delta^\alpha$ for $\alpha > 1$. -/
theorem mem_deltaClass_iff_log_convDen_le {α : ℝ} (hα : 1 < α) {ω : ℝ} :
    ω ∈ deltaClass α ↔ ω ∈ irrationalUnitOpen ∧
      ∃ H : ℝ, ∀ n : ℕ, Real.log (convDen ω (n + 1) : ℝ) ≤ H * (convDen ω n : ℝ) ^ (1 / α) :=
  ⟨fun h ↦
    have hω := deltaClass_subset_irrationalUnitOpen α h
    ⟨hω, (mem_deltaClass_iff_exists_log_convDen_le hα hω).mp h⟩,
    fun ⟨hω, hH⟩ ↦ (mem_deltaClass_iff_exists_log_convDen_le hα hω).mpr hH⟩

/-- Inclusion $\mathcal{BR}_\alpha \subseteq \Delta^\alpha$ for $\alpha > 1$. -/
theorem brjunoRussmannClass_subset_deltaClass {α : ℝ} (hα : 1 < α) :
    brjunoRussmannClass α ⊆ deltaClass α := by
  intro ω ⟨hω, hsum⟩
  set S : ℝ := ∑' n : ℕ, Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α)
  let k : ℕ := max 1 ⌈S⌉₊
  have hSk : S ≤ (k : ℝ) := (Nat.le_ceil S).trans (by exact_mod_cast le_max_right 1 ⌈S⌉₊)
  rw [mem_deltaClass_iff]
  refine ⟨k, le_max_left 1 _, hω, fun m ↦ ?_⟩
  have hpart : ∀ M : ℕ,
      (∑ j ∈ Finset.range M, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) ≤
        (k : ℝ) * (convDen ω m : ℝ) ^ (1 / α - 1) := fun M ↦ by
    have hterm : ∀ j : ℕ,
        Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ≤
          (Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ^ (1 / α)) *
            (convDen ω m : ℝ) ^ (1 / α - 1) := fun j ↦ by
      have hqm_pos : (0 : ℝ) < convDen ω m := Nat.cast_pos.mpr (convDen_pos ω m)
      have hqmj_pos : (0 : ℝ) < convDen ω (m + j) := Nat.cast_pos.mpr (convDen_pos ω (m + j))
      have hmono : (convDen ω m : ℝ) ≤ (convDen ω (m + j) : ℝ) :=
        by exact_mod_cast monotone_convDen ω (Nat.le_add_right m j)
      have hexp_neg : 1 / α - 1 ≤ 0 := by
        have : 1 / α < 1 := (div_lt_one (zero_lt_one.trans hα)).mpr hα
        linarith
      have hrpow_le : (convDen ω (m + j) : ℝ) ^ (1 / α - 1) ≤ (convDen ω m : ℝ) ^ (1 / α - 1) :=
        Real.rpow_le_rpow_of_nonpos hqm_pos hmono hexp_neg
      have hid : Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) =
          (Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ^ (1 / α)) *
            (convDen ω (m + j) : ℝ) ^ (1 / α - 1) := by
        rw [Real.rpow_sub_one hqmj_pos.ne', div_mul_div_cancel₀
          (Real.rpow_pos_of_pos hqmj_pos _).ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_left hrpow_le (log_convDen_div_nonneg ω (m + j) (1 / α))
    have hshift_le : (∑ j ∈ Finset.range M,
        Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ^ (1 / α)) ≤ S := by
      have himg : (∑ j ∈ Finset.range M,
          Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ^ (1 / α)) =
          ∑ n ∈ (Finset.range M).image (m + ·),
            Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α) :=
        (Finset.sum_image (f := fun n : ℕ ↦
          Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α))
          fun _ _ _ _ h ↦ Nat.add_left_cancel h).symm
      rw [himg]
      exact hsum.sum_le_tsum _ fun n _ ↦ log_convDen_div_nonneg ω n (1 / α)
    calc ∑ j ∈ Finset.range M, Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)
        ≤ ∑ j ∈ Finset.range M,
            (Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ^ (1 / α)) *
              (convDen ω m : ℝ) ^ (1 / α - 1) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j ∈ Finset.range M,
            Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ) ^ (1 / α)) *
            (convDen ω m : ℝ) ^ (1 / α - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ S * (convDen ω m : ℝ) ^ (1 / α - 1) :=
          mul_le_mul_of_nonneg_right hshift_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ (k : ℝ) * (convDen ω m : ℝ) ^ (1 / α - 1) :=
          mul_le_mul_of_nonneg_right hSk (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum_m : Summable (fun j : ℕ ↦
      Real.log (convDen ω (m + j + 1) : ℝ) / (convDen ω (m + j) : ℝ)) :=
    summable_of_sum_range_le (fun j ↦ by simpa using log_convDen_div_nonneg ω (m + j) 1) hpart
  exact ⟨hsum_m, hsum_m.tsum_le_of_sum_range_le hpart⟩

/-- Inclusion $\Delta^\alpha \subseteq \mathcal{BR}_1$ into the Brjuno class. -/
theorem deltaClass_subset_brjunoClass (α : ℝ) : deltaClass α ⊆ brjunoClass := by
  intro ω hω
  rw [mem_deltaClass_iff] at hω
  obtain ⟨k, -, hω_irr, hk⟩ := hω
  rw [mem_brjunoClass_iff]
  refine ⟨hω_irr, ?_⟩
  simpa using (hk 0).1

/-! ### 6. Full Lebesgue measure and Hausdorff dimension one -/

private theorem log_le_mul_rpow {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ (1 / c) * x ^ c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  calc Real.log x = (1 / c) * (c * Real.log x) := by field_simp [hc.ne']
    _ ≤ (1 / c) * x ^ c := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem mem_brjunoRussmannClass_of_eventually_approx_lower {α : ℝ} (hα : 1 < α) {ω : ℝ}
    (hω : ω ∈ irrationalUnitOpen) {τ : ℝ} (hτ : 2 < τ) {Q : ℕ}
    (happrox : ∀ q : ℕ, Q ≤ q → 1 ≤ q → ∀ p : ℤ, (q : ℝ) ^ (-τ) ≤ |ω - (p : ℝ) / (q : ℝ)|) :
    ω ∈ brjunoRussmannClass α := by
  rw [mem_brjunoRussmannClass_iff]
  refine ⟨hω, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_convDen hω.2).eventually_ge_atTop (max Q 1))
  have hα_pos : 0 < α := zero_lt_one.trans hα
  set c : ℝ := 1 / (2 * α)
  have hc_pos : 0 < c := by positivity
  set C : ℝ := (τ - 1) * (1 / c)
  have hdom : Summable (fun j : ℕ ↦ C * ((convDen ω (N₀ + j) : ℝ)) ^ (-c)) :=
    (summable_convDen_rpow_neg hω.2 hc_pos N₀).mul_left C
  have hbound : ∀ j : ℕ,
      Real.log (convDen ω (N₀ + j + 1) : ℝ) / (convDen ω (N₀ + j) : ℝ) ^ (1 / α) ≤
        C * ((convDen ω (N₀ + j) : ℝ)) ^ (-c) := fun j ↦ by
    set n := N₀ + j
    have hqn_ge : max Q 1 ≤ convDen ω n := hN₀ n (Nat.le_add_right N₀ j)
    have hqn1_pos : (0 : ℝ) < convDen ω (n + 1) := Nat.cast_pos.mpr (convDen_pos ω (n + 1))
    have hqn_pos : (0 : ℝ) < convDen ω n := Nat.cast_pos.mpr (convDen_pos ω n)
    have hlow := happrox (convDen ω n) ((le_max_left Q 1).trans hqn_ge) (convDen_pos ω n)
      (convNum ω n)
    have hup := abs_sub_convNum_div_convDen_lt hω n
    have hlt := hlow.trans_lt hup
    rw [Real.rpow_neg hqn_pos.le, one_div,
      inv_lt_inv₀ (Real.rpow_pos_of_pos hqn_pos τ) (mul_pos hqn_pos hqn1_pos)] at hlt
    have hq_pow : (convDen ω (n + 1) : ℝ) < (convDen ω n : ℝ) ^ (τ - 1) := by
      have hsplit : (convDen ω n : ℝ) ^ τ = (convDen ω n : ℝ) * (convDen ω n : ℝ) ^ (τ - 1) := by
        rw [Real.rpow_sub_one hqn_pos.ne', mul_div_cancel₀ _ hqn_pos.ne']
      rw [hsplit] at hlt
      exact lt_of_mul_lt_mul_left hlt hqn_pos.le
    have hlog1 : Real.log (convDen ω (n + 1) : ℝ) ≤ (τ - 1) * Real.log (convDen ω n : ℝ) :=
      (Real.log_le_log hqn1_pos hq_pow.le).trans_eq (Real.log_rpow hqn_pos (τ - 1))
    have hlog2 : (τ - 1) * Real.log (convDen ω n : ℝ) ≤ C * (convDen ω n : ℝ) ^ c := by
      calc (τ - 1) * Real.log (convDen ω n : ℝ)
          ≤ (τ - 1) * ((1 / c) * (convDen ω n : ℝ) ^ c) :=
            mul_le_mul_of_nonneg_left (log_le_mul_rpow hqn_pos hc_pos) (by linarith)
        _ = C * (convDen ω n : ℝ) ^ c := by dsimp only [C]; ring
    calc Real.log (convDen ω (n + 1) : ℝ) / (convDen ω n : ℝ) ^ (1 / α)
        ≤ (C * (convDen ω n : ℝ) ^ c) / (convDen ω n : ℝ) ^ (1 / α) :=
          div_le_div_of_nonneg_right (hlog1.trans hlog2) (by positivity)
      _ = C * ((convDen ω n : ℝ) ^ c / (convDen ω n : ℝ) ^ (1 / α)) := mul_div_assoc _ _ _
      _ = C * ((convDen ω n : ℝ)) ^ (-c) := by
          rw [← Real.rpow_sub hqn_pos]
          congr 2; dsimp only [c]; field_simp [hα_pos.ne']; ring
  have htail : Summable (fun j : ℕ ↦
      Real.log (convDen ω (N₀ + j + 1) : ℝ) / (convDen ω (N₀ + j) : ℝ) ^ (1 / α)) :=
    Summable.of_nonneg_of_le (fun j ↦ log_convDen_div_nonneg ω (N₀ + j) (1 / α)) hbound hdom
  have hshift : (fun j : ℕ ↦
      Real.log (convDen ω (j + N₀ + 1) : ℝ) / (convDen ω (j + N₀) : ℝ) ^ (1 / α)) =
      (fun j : ℕ ↦
      Real.log (convDen ω (N₀ + j + 1) : ℝ) / (convDen ω (N₀ + j) : ℝ) ^ (1 / α)) := by
    ext j; simp [Nat.add_comm N₀ j]
  exact (summable_nat_add_iff N₀).mp (hshift ▸ htail)

/-- For $\alpha > 1$, the complement $(0, 1) \setminus \mathcal{BR}_\alpha$ has Lebesgue measure
zero. -/
theorem volume_Ioo_diff_brjunoRussmannClass {α : ℝ} (hα : 1 < α) :
    volume (Ioo (0 : ℝ) 1 \ brjunoRussmannClass α) = 0 := by
  have hae_irr : ∀ᵐ x : ℝ, Irrational x :=
    measure_eq_zero_iff_ae_notMem.mp ((countable_range ((↑) : ℚ → ℝ)).measure_zero _)
  have hae : ∀ᵐ x : ℝ, x ∈ Ioo (0 : ℝ) 1 → x ∈ brjunoRussmannClass α := by
    filter_upwards [hae_irr, ae_not_liouvilleWith] with ω hω_irr hnotL hω_Ioo
    have hnot3 : ¬ LiouvilleWith 3 ω := hnotL 3 (by norm_num)
    have hnot_freq : ¬ ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
        ω ≠ (p : ℝ) / (q : ℝ) ∧ |ω - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ (3 : ℝ) :=
      fun hf ↦ hnot3 ⟨1, hf⟩
    rw [Filter.not_frequently] at hnot_freq
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp hnot_freq
    refine mem_brjunoRussmannClass_of_eventually_approx_lower hα ⟨hω_Ioo, hω_irr⟩
      (τ := (3 : ℝ)) (by norm_num) (Q := Q) fun q hqQ _ p ↦ ?_
    have hne : ω ≠ (p : ℝ) / (q : ℝ) := by
      simpa using hω_irr.ne_rat ((p : ℚ) / (q : ℚ))
    have hge : 1 / (q : ℝ) ^ (3 : ℝ) ≤ |ω - (p : ℝ) / (q : ℝ)| := by
      by_contra! hlt; exact hQ q hqQ ⟨p, hne, hlt⟩
    rwa [Real.rpow_neg (Nat.cast_nonneg q), ← one_div]
  exact measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ fun h ↦ hx2 (h hx1)) (ae_iff.mp hae)

private theorem volume_eq_one_of_subset_Ioo_of_diff_null {s : Set ℝ} (hsub : s ⊆ Ioo (0 : ℝ) 1)
    (hdiff : volume (Ioo (0 : ℝ) 1 \ s) = 0) : volume s = 1 := by
  have hvol_Ioo : volume (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  refine le_antisymm ((measure_mono hsub).trans_eq hvol_Ioo) ?_
  calc (1 : ℝ≥0∞) = volume (Ioo (0 : ℝ) 1) := hvol_Ioo.symm
    _ = volume (s ∪ (Ioo (0 : ℝ) 1 \ s)) := by rw [union_sdiff_cancel hsub]
    _ ≤ volume s + volume (Ioo (0 : ℝ) 1 \ s) := measure_union_le _ _
    _ = volume s := by rw [hdiff, add_zero]

private theorem dimH_eq_one_of_volume_eq_one {s : Set ℝ} (hv : volume s = 1) : dimH s = 1 := by
  have hH : μH[(1 : ℝ≥0)] s = 1 := by simpa [hausdorffMeasure_real] using hv
  simpa using dimH_of_hausdorffMeasure_ne_zero_ne_top (d := (1 : ℝ≥0))
    (by rw [hH]; exact one_ne_zero) (by rw [hH]; exact ENNReal.one_ne_top)

/-- For $\alpha > 1$, $\mathcal{BR}_\alpha$ has Lebesgue measure $1$. -/
theorem volume_brjunoRussmannClass {α : ℝ} (hα : 1 < α) :
    volume (brjunoRussmannClass α) = 1 :=
  volume_eq_one_of_subset_Ioo_of_diff_null (fun _ h ↦ h.1.1)
    (volume_Ioo_diff_brjunoRussmannClass hα)

/-- For $\alpha > 1$, the complement $(0, 1) \setminus \Delta^\alpha$ has Lebesgue measure zero. -/
theorem volume_Ioo_diff_deltaClass {α : ℝ} (hα : 1 < α) :
    volume (Ioo (0 : ℝ) 1 \ deltaClass α) = 0 :=
  measure_mono_null (sdiff_subset_sdiff_right (brjunoRussmannClass_subset_deltaClass hα))
    (volume_Ioo_diff_brjunoRussmannClass hα)

/-- For $\alpha > 1$, $\Delta^\alpha$ has Lebesgue measure $1$. -/
theorem volume_deltaClass {α : ℝ} (hα : 1 < α) : volume (deltaClass α) = 1 :=
  volume_eq_one_of_subset_Ioo_of_diff_null (fun _ h ↦ (deltaClass_subset_irrationalUnitOpen α h).1)
    (volume_Ioo_diff_deltaClass hα)

/-- For $\alpha > 1$, $\mathcal{BR}_\alpha$ has Hausdorff dimension $1$. -/
theorem dimH_brjunoRussmannClass {α : ℝ} (hα : 1 < α) : dimH (brjunoRussmannClass α) = 1 :=
  dimH_eq_one_of_volume_eq_one (volume_brjunoRussmannClass hα)

/-- For $\alpha > 1$, $\Delta^\alpha$ has Hausdorff dimension $1$. -/
theorem dimH_deltaClass {α : ℝ} (hα : 1 < α) : dimH (deltaClass α) = 1 :=
  dimH_eq_one_of_volume_eq_one (volume_deltaClass hα)

/-! ### 7. Explicit $2^{\aleph_0}$ separation in $\Delta^\alpha \setminus \mathcal{BR}_\alpha$ -/

private noncomputable def qStarExp (α : ℝ) : ℕ := 2 * (⌊α⌋₊ + 1)

private noncomputable def qStar (α : ℝ) : ℕ := 2 * (qStarExp α) ^ (qStarExp α) + 2

private theorem two_le_qStar (α : ℝ) : 2 ≤ qStar α := Nat.le_add_left 2 _

private theorem two_mul_le_exp_rpow_of_qStar_le {α : ℝ} (hα : 1 < α) {x : ℝ}
    (hx : (qStar α : ℝ) ≤ x) : 2 * x ≤ Real.exp (x ^ (1 / α)) := by
  set m := qStarExp α
  have hm_pos : 1 ≤ m := by dsimp only [m, qStarExp]; omega
  have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hx1 : 1 ≤ x := by
    have : (2 : ℝ) ≤ qStar α := by exact_mod_cast two_le_qStar α
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have h2_lt_div : 2 < (m : ℝ) / α := by
    rw [lt_div_iff₀ hα_pos]
    have hfl : α < (⌊α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one α
    have hm_eq : (m : ℝ) = 2 * ((⌊α⌋₊ : ℝ) + 1) := by dsimp only [m, qStarExp]; push_cast; ring
    linarith
  set t : ℝ := x ^ (1 / α)
  have ht_nn : 0 ≤ t := Real.rpow_nonneg (zero_le_one.trans hx1) _
  have hstep : t / (m : ℝ) ≤ Real.exp (t / (m : ℝ)) :=
    (by linarith : t / (m : ℝ) ≤ t / (m : ℝ) + 1).trans (Real.add_one_le_exp (t / (m : ℝ)))
  have hpow_exp : (t / (m : ℝ)) ^ m ≤ Real.exp t := by
    calc (t / (m : ℝ)) ^ m
        ≤ (Real.exp (t / (m : ℝ))) ^ m := pow_le_pow_left₀ (div_nonneg ht_nn hmR_pos.le) hstep m
      _ = Real.exp ((m : ℝ) * (t / (m : ℝ))) := (Real.exp_nat_mul (t / (m : ℝ)) m).symm
      _ = Real.exp t := by rw [mul_div_cancel₀ t hmR_pos.ne']
  have htm_ge : x ^ 2 ≤ t ^ m := by
    have htm_eq : t ^ m = x ^ ((m : ℝ) / α) := by
      rw [← Real.rpow_natCast t m, ← Real.rpow_mul (zero_le_one.trans hx1)]
      congr 1; ring
    rw [htm_eq, ← Real.rpow_two x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 h2_lt_div.le
  have hx_ge_mm : 2 * ((m : ℝ) ^ m) ≤ x := by
    have hq : 2 * ((m : ℝ) ^ m) ≤ (qStar α : ℝ) := by
      dsimp only [qStar]; push_cast; linarith
    exact hq.trans hx
  have h2x_le : 2 * x ≤ x ^ 2 / (m : ℝ) ^ m := by
    rw [le_div_iff₀ (pow_pos hmR_pos m)]
    nlinarith
  exact h2x_le.trans ((div_le_div_of_nonneg_right htm_ge (by positivity)).trans
    ((div_pow t (m : ℝ) m).symm.trans_le hpow_exp))

private noncomputable def stepQuot (α : ℝ) (q : ℕ) (bit : Bool) : ℕ :=
  ⌊Real.exp ((q : ℝ) ^ (1 / α)) / (q : ℝ)⌋₊ + bit.toNat

private noncomputable def denPair (α : ℝ) (b : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (1, qStar α)
  | k + 1 =>
    let p := denPair α b k
    (p.2, stepQuot α p.2 (b k) * p.2 + p.1)

/-- Partial-quotient sequence $a : \mathbb{N} \to \mathbb{N}$ of the explicit frequency
$\omega_{\alpha, b}$, satisfying $a_0 = 0$ and $a_{n+1} = \lfloor \exp(q_n^{1/\alpha}) / q_n
\rfloor + b_{n-1}$ for $n \ge 1$. -/
noncomputable def explicitDeltaMinusBRSeq (α : ℝ) (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => qStar α
  | k + 2 => stepQuot α (denPair α b k).2 (b k)

/-- At index $0$, `explicitDeltaMinusBRSeq α b 0 = 0`. -/
@[simp, grind =] theorem explicitDeltaMinusBRSeq_zero (α : ℝ) (b : ℕ → Bool) :
    explicitDeltaMinusBRSeq α b 0 = 0 := by rfl

private theorem denPair_eq_cfDenSeq (α : ℝ) (b : ℕ → Bool) (k : ℕ) :
    denPair α b k = (GenContFract.cfDenSeq (explicitDeltaMinusBRSeq α b) k,
      GenContFract.cfDenSeq (explicitDeltaMinusBRSeq α b) (k + 1)) := by
  induction k with
  | zero => simp [denPair, explicitDeltaMinusBRSeq]
  | succ k ih =>
    simp [denPair, ih, explicitDeltaMinusBRSeq, GenContFract.cfDenSeq_add_two]

private theorem cfSeq_add_two (α : ℝ) (b : ℕ → Bool) (k : ℕ) :
    explicitDeltaMinusBRSeq α b (k + 2) =
      stepQuot α (GenContFract.cfDenSeq (explicitDeltaMinusBRSeq α b) (k + 1)) (b k) := by
  change stepQuot α (denPair α b k).2 (b k) = _
  rw [denPair_eq_cfDenSeq]

private theorem two_le_cfSeq_and_qStar_le_cfDenSeq {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) :
    ∀ k : ℕ, 2 ≤ explicitDeltaMinusBRSeq α b (k + 1) ∧
      qStar α ≤ GenContFract.cfDenSeq (explicitDeltaMinusBRSeq α b) (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨two_le_qStar α, by simp [explicitDeltaMinusBRSeq]⟩
  | succ k ih =>
    set q := GenContFract.cfDenSeq (explicitDeltaMinusBRSeq α b) (k + 1)
    have hq_ge : qStar α ≤ q := ih.2
    have hq_pos : (0 : ℝ) < q :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_two ((two_le_qStar α).trans hq_ge))
    have hexp : 2 * (q : ℝ) ≤ Real.exp ((q : ℝ) ^ (1 / α)) :=
      two_mul_le_exp_rpow_of_qStar_le hα (by exact_mod_cast hq_ge)
    have hdiv : (2 : ℝ) ≤ Real.exp ((q : ℝ) ^ (1 / α)) / (q : ℝ) :=
      (le_div_iff₀ hq_pos).mpr hexp
    have hfl : 2 ≤ ⌊Real.exp ((q : ℝ) ^ (1 / α)) / (q : ℝ)⌋₊ := Nat.le_floor hdiv
    have ha2 : 2 ≤ explicitDeltaMinusBRSeq α b (k + 2) := by
      rw [cfSeq_add_two]; dsimp only [stepQuot]
      exact hfl.trans (Nat.le_add_right _ _)
    refine ⟨ha2, ?_⟩
    rw [GenContFract.cfDenSeq_add_two]
    have hmul : q ≤ explicitDeltaMinusBRSeq α b (k + 2) * q :=
      Nat.le_mul_of_pos_left q (by omega)
    exact hq_ge.trans (hmul.trans (Nat.le_add_right _ _))

private theorem one_le_cfSeq {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) :
    ∀ j : ℕ, 1 ≤ j → 1 ≤ explicitDeltaMinusBRSeq α b j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have := (two_le_cfSeq_and_qStar_le_cfDenSeq hα b k).1
  omega

/-- Explicit irrational frequency $\omega_{\alpha, b} = [0; a_1, a_2, \ldots] \in (0, 1)$
associated with $\alpha > 1$ and a binary sequence $b : \mathbb{N} \to \mathrm{Bool}$, defined via
$a_{n+1} = \lfloor \exp(q_n^{1/\alpha}) / q_n \rfloor + b_{n-1}$. -/
noncomputable def explicitDeltaMinusBR (α : ℝ) (b : ℕ → Bool) : ℝ :=
  GenContFract.infEvalInt 0 (explicitDeltaMinusBRSeq α b)
/-- Definitional formula for `explicitDeltaMinusBR`. -/
theorem explicitDeltaMinusBR_def (α : ℝ) (b : ℕ → Bool) :
    explicitDeltaMinusBR α b = GenContFract.infEvalInt 0 (explicitDeltaMinusBRSeq α b) := by rfl

private theorem explicitDeltaMinusBR_mem_irrationalUnitOpen {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) :
    explicitDeltaMinusBR α b ∈ irrationalUnitOpen := by
  have ha := one_le_cfSeq hα b
  rw [explicitDeltaMinusBR_def]
  exact ⟨⟨GenContFract.infEvalInt_zero_pos ha, GenContFract.infEvalInt_zero_lt_one ha⟩,
    GenContFract.irrational_infEvalInt 0 ha⟩

private theorem convDen_explicitDeltaMinusBR {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) (n : ℕ) :
    convDen (explicitDeltaMinusBR α b) n =
      GenContFract.cfDenSeq (explicitDeltaMinusBRSeq α b) n := by
  have hmem := explicitDeltaMinusBR_mem_irrationalUnitOpen hα b
  have ha := one_le_cfSeq hα b
  rw [convDen_eq_cfDenSeq_cfDigit hmem n, explicitDeltaMinusBR_def]
  exact GenContFract.cfDenSeq_congr fun j hj1 _ ↦ GenContFract.cfDigit_infEvalInt_zero ha hj1

/-- Recurrence $a_{k+2} = \lfloor \exp(q_{k+1}^{1/\alpha}) / q_{k+1} \rfloor + b_k$ for the
partial quotients of `explicitDeltaMinusBR α b` when $\alpha > 1$. -/
theorem explicitDeltaMinusBRSeq_add_two {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) (k : ℕ) :
    explicitDeltaMinusBRSeq α b (k + 2) =
      ⌊Real.exp ((convDen (explicitDeltaMinusBR α b) (k + 1) : ℝ) ^ (1 / α)) /
        (convDen (explicitDeltaMinusBR α b) (k + 1) : ℝ)⌋₊ + (b k).toNat := by
  rw [convDen_explicitDeltaMinusBR hα b (k + 1), cfSeq_add_two]
  rfl

private theorem abs_log_convDen_sub_rpow_explicitDeltaMinusBR {α : ℝ} (hα : 1 < α)
    (b : ℕ → Bool) (k : ℕ) :
    |Real.log (convDen (explicitDeltaMinusBR α b) (k + 2) : ℝ) -
        (convDen (explicitDeltaMinusBR α b) (k + 1) : ℝ) ^ (1 / α)| ≤ Real.log 2 := by
  rw [convDen_explicitDeltaMinusBR hα b (k + 2), convDen_explicitDeltaMinusBR hα b (k + 1)]
  set a := explicitDeltaMinusBRSeq α b
  have ha := one_le_cfSeq hα b
  set q := GenContFract.cfDenSeq a (k + 1)
  set qp := GenContFract.cfDenSeq a k
  have hq_ge : qStar α ≤ q := (two_le_cfSeq_and_qStar_le_cfDenSeq hα b k).2
  have hq2 : 2 ≤ q := (two_le_qStar α).trans hq_ge
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqp_pos : (1 : ℝ) ≤ qp :=
    by exact_mod_cast GenContFract.one_le_cfDenSeq (a := a) (n := k) fun j hj _ ↦ ha j hj
  have hqp_lt_q : (qp : ℝ) < q := by
    cases k with
    | zero =>
      have hqp0 : qp = 1 := GenContFract.cfDenSeq_zero a
      rw [hqp0, Nat.cast_one]
      exact_mod_cast (by omega : 1 < q)
    | succ m =>
      exact_mod_cast GenContFract.cfDenSeq_strictMono_of_pos
        (fun j hj _ ↦ ha j hj) (Nat.succ_pos m) (Nat.lt_succ_self (m + 1))
  set E : ℝ := Real.exp ((q : ℝ) ^ (1 / α))
  have hE_ge : 2 * (q : ℝ) ≤ E := two_mul_le_exp_rpow_of_qStar_le hα (by exact_mod_cast hq_ge)
  have hrec : (GenContFract.cfDenSeq a (k + 2) : ℝ) = (a (k + 2) : ℝ) * q + qp := by
    rw [GenContFract.cfDenSeq_add_two]; push_cast; rfl
  have ha_eq : a (k + 2) = ⌊E / (q : ℝ)⌋₊ + (b k).toNat := cfSeq_add_two α b k
  have ha_lo : E / (q : ℝ) - 1 < (a (k + 2) : ℝ) := by
    have hfl : E / (q : ℝ) - 1 < (⌊E / (q : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hge : (⌊E / (q : ℝ)⌋₊ : ℝ) ≤ (a (k + 2) : ℝ) := by
      rw [ha_eq]; exact_mod_cast Nat.le_add_right _ _
    exact hfl.trans_le hge
  have ha_hi : (a (k + 2) : ℝ) ≤ E / (q : ℝ) + 1 := by
    have hfl : (⌊E / (q : ℝ)⌋₊ : ℝ) ≤ E / (q : ℝ) := Nat.floor_le (by positivity)
    have hbit : ((b k).toNat : ℝ) ≤ 1 := by cases b k <;> simp
    have heq : (a (k + 2) : ℝ) = (⌊E / (q : ℝ)⌋₊ : ℝ) + ((b k).toNat : ℝ) := by
      rw [ha_eq]; push_cast; rfl
    linarith
  have hqnext_lo : (1 / 2 : ℝ) * E < (GenContFract.cfDenSeq a (k + 2) : ℝ) := by
    have h1 : (E / (q : ℝ) - 1) * (q : ℝ) < (a (k + 2) : ℝ) * (q : ℝ) :=
      mul_lt_mul_of_pos_right ha_lo hq_pos
    have h2 : (E / (q : ℝ) - 1) * (q : ℝ) = E - q := by field_simp [hq_pos.ne']
    linarith
  have hqnext_hi : (GenContFract.cfDenSeq a (k + 2) : ℝ) < 2 * E := by
    have h1 : (a (k + 2) : ℝ) * (q : ℝ) ≤ (E / (q : ℝ) + 1) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right ha_hi hq_pos.le
    have h2 : (E / (q : ℝ) + 1) * (q : ℝ) = E + q := by field_simp [hq_pos.ne']
    linarith
  have hlog_lo : (q : ℝ) ^ (1 / α) - Real.log 2 ≤
      Real.log (GenContFract.cfDenSeq a (k + 2) : ℝ) := by
    have h := Real.log_le_log (by positivity) hqnext_lo.le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', one_div, Real.log_inv,
      Real.log_exp] at h
    linarith
  have hlog_hi : Real.log (GenContFract.cfDenSeq a (k + 2) : ℝ) ≤
      (q : ℝ) ^ (1 / α) + Real.log 2 := by
    have h := Real.log_le_log (lt_trans (by positivity) hqnext_lo) hqnext_hi.le
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic limit $\frac{\log q_{n+1}(\omega_{\alpha, b})}{q_n(\omega_{\alpha, b})^{1/\alpha}}
\to 1$ as $n \to \infty$ for $\alpha > 1$. -/
theorem tendsto_log_convDen_div_explicitDeltaMinusBR {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) :
    Tendsto (fun n : ℕ ↦ Real.log (convDen (explicitDeltaMinusBR α b) (n + 1) : ℝ) /
      (convDen (explicitDeltaMinusBR α b) n : ℝ) ^ (1 / α)) atTop (𝓝 1) := by
  set ω := explicitDeltaMinusBR α b
  have hmem := explicitDeltaMinusBR_mem_irrationalUnitOpen hα b
  have h1α_pos : 0 < 1 / α := one_div_pos.mpr (zero_lt_one.trans hα)
  have htend_zero : Tendsto (fun n : ℕ ↦
      Real.log 2 / (convDen ω n : ℝ) ^ (1 / α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop h1α_pos).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_convDen hmem.2)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_zero
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hq_pos : 0 < (convDen ω (k + 1) : ℝ) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (convDen_pos ω (k + 1))) _
  rw [Real.norm_eq_abs, show Real.log (convDen ω (k + 1 + 1) : ℝ) /
      (convDen ω (k + 1) : ℝ) ^ (1 / α) - 1 =
      (Real.log (convDen ω (k + 2) : ℝ) - (convDen ω (k + 1) : ℝ) ^ (1 / α)) /
        (convDen ω (k + 1) : ℝ) ^ (1 / α) by rw [div_sub_one hq_pos.ne'],
    abs_div, abs_of_pos hq_pos]
  exact div_le_div_of_nonneg_right (abs_log_convDen_sub_rpow_explicitDeltaMinusBR hα b k) hq_pos.le

/-- Every parameter `explicitDeltaMinusBR α b` ($\alpha > 1$) lies in
$\Delta^\alpha \setminus \mathcal{BR}_\alpha$. -/
theorem explicitDeltaMinusBR_mem {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) :
    explicitDeltaMinusBR α b ∈ deltaClass α \ brjunoRussmannClass α := by
  set ω := explicitDeltaMinusBR α b
  have hmem := explicitDeltaMinusBR_mem_irrationalUnitOpen hα b
  refine ⟨?_, ?_⟩
  · rw [mem_deltaClass_iff_exists_log_convDen_le hα hmem]
    refine ⟨max (Real.log (qStar α : ℝ)) (1 + Real.log 2), fun n ↦ ?_⟩
    cases n with
    | zero =>
      rw [convDen_zero, Nat.cast_one, Real.one_rpow, mul_one,
        convDen_explicitDeltaMinusBR hα b 1, GenContFract.cfDenSeq_one]
      exact le_max_left _ _
    | succ k =>
      have habs := abs_log_convDen_sub_rpow_explicitDeltaMinusBR hα b k
      have h1 : (1 : ℝ) ≤ (convDen ω (k + 1) : ℝ) ^ (1 / α) :=
        Real.one_le_rpow (by exact_mod_cast one_le_convDen ω (k + 1))
          (one_div_nonneg.mpr (zero_lt_one.trans hα).le)
      have hhi : Real.log (convDen ω (k + 2) : ℝ) ≤
          (1 + Real.log 2) * (convDen ω (k + 1) : ℝ) ^ (1 / α) := by
        have hsub := (abs_sub_le_iff.mp habs).1
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · intro hbr
    have ht1 := tendsto_log_convDen_div_explicitDeltaMinusBR hα b
    have ht0 := hbr.2.tendsto_atTop_zero
    exact one_ne_zero (tendsto_nhds_unique ht1 ht0)

private theorem denPair_congr {α : ℝ} {b₁ b₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, b₁ j = b₂ j) : denPair α b₁ k = denPair α b₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [denPair, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]

/-- For $\alpha > 1$, the binary-sequence map $b \mapsto \omega_{\alpha, b}$ is injective. -/
theorem injective_explicitDeltaMinusBR {α : ℝ} (hα : 1 < α) :
    Function.Injective (explicitDeltaMinusBR α) := by
  intro b₁ b₂ heq
  by_contra hne
  classical
  have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := Function.ne_iff.mp hne
  set k₀ := Nat.find hex
  have hk₀_ne : b₁ k₀ ≠ b₂ k₀ := Nat.find_spec hex
  have hk₀_eq : ∀ j < k₀, b₁ j = b₂ j := fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj)
  have hdp := denPair_congr (α := α) hk₀_eq
  have hk2 : 1 ≤ k₀ + 2 := by omega
  have hdig₁ : GenContFract.cfDigit (explicitDeltaMinusBR α b₁) (k₀ + 2) =
      explicitDeltaMinusBRSeq α b₁ (k₀ + 2) := by
    rw [explicitDeltaMinusBR_def]
    exact GenContFract.cfDigit_infEvalInt_zero (one_le_cfSeq hα b₁) hk2
  have hdig₂ : GenContFract.cfDigit (explicitDeltaMinusBR α b₂) (k₀ + 2) =
      explicitDeltaMinusBRSeq α b₂ (k₀ + 2) := by
    rw [explicitDeltaMinusBR_def]
    exact GenContFract.cfDigit_infEvalInt_zero (one_le_cfSeq hα b₂) hk2
  have hcf_eq : explicitDeltaMinusBRSeq α b₁ (k₀ + 2) = explicitDeltaMinusBRSeq α b₂ (k₀ + 2) := by
    rw [← hdig₁, heq, hdig₂]
  change stepQuot α (denPair α b₁ k₀).2 (b₁ k₀) = stepQuot α (denPair α b₂ k₀).2 (b₂ k₀) at hcf_eq
  rw [hdp] at hcf_eq
  dsimp only [stepQuot] at hcf_eq
  have hbit_eq : (b₁ k₀).toNat = (b₂ k₀).toNat := Nat.add_left_cancel hcf_eq
  cases hb₁ : b₁ k₀ <;> cases hb₂ : b₂ k₀ <;> simp_all

/-- For $\alpha > 1$, the difference $\Delta^\alpha \setminus \mathcal{BR}_\alpha$ has continuum
cardinality $2^{\aleph_0}$. -/
theorem cardinal_mk_deltaClass_diff_brjunoRussmannClass {α : ℝ} (hα : 1 < α) :
    #↥(deltaClass α \ brjunoRussmannClass α) = 𝔠 := by
  refine le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) ?_
  classical
  let f : Set ℕ → ↥(deltaClass α \ brjunoRussmannClass α) :=
    fun s ↦ ⟨explicitDeltaMinusBR α (fun n ↦ decide (n ∈ s)), explicitDeltaMinusBR_mem hα _⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ hs ↦ by
    have hfun := injective_explicitDeltaMinusBR hα (congrArg Subtype.val hs)
    ext n
    have hn := congr_fun hfun n
    simp only [decide_eq_decide] at hn
    exact hn
  exact Cardinal.mk_set_nat ▸ Cardinal.mk_le_of_injective hf_inj

/-- For $\alpha > 1$, the difference $\Delta^\alpha \setminus \mathcal{BR}_\alpha$ has Lebesgue
measure zero. -/
theorem volume_deltaClass_diff_brjunoRussmannClass {α : ℝ} (hα : 1 < α) :
    volume (deltaClass α \ brjunoRussmannClass α) = 0 :=
  measure_mono_null
    (sdiff_subset_sdiff_left fun _ h ↦ (deltaClass_subset_irrationalUnitOpen α h).1)
    (volume_Ioo_diff_brjunoRussmannClass hα)

private theorem irrationalUnitOpen_diff_brjunoRussmannClass_subset_liouville {α : ℝ}
    (hα : 1 < α) : irrationalUnitOpen \ brjunoRussmannClass α ⊆ {x : ℝ | Liouville x} := by
  rintro x ⟨hx_irr, hx_not⟩
  rw [mem_ofPred_eq]
  by_contra hnotL
  unfold Liouville at hnotL
  push Not at hnotL
  obtain ⟨n, hn⟩ := hnotL
  refine hx_not <| mem_brjunoRussmannClass_of_eventually_approx_lower hα hx_irr
    (τ := max (n : ℝ) 3) (lt_of_lt_of_le (by norm_num) (le_max_right (n : ℝ) 3)) (Q := 2)
    fun q hq2 _ p ↦ ?_
  have hne : x ≠ (p : ℝ) / ((q : ℤ) : ℝ) := by
    simpa using hx_irr.2.ne_rat ((p : ℚ) / (q : ℚ))
  have hge : 1 / (q : ℝ) ^ n ≤ |x - (p : ℝ) / (q : ℝ)| := by
    simpa using hn p (q : ℤ) (by exact_mod_cast hq2) hne
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  calc (q : ℝ) ^ (-max (n : ℝ) 3)
      ≤ (q : ℝ) ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg (le_max_left (n : ℝ) 3))
    _ = 1 / (q : ℝ) ^ n := by rw [Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_natCast, one_div]
    _ ≤ |x - (p : ℝ) / (q : ℝ)| := hge

/-- For $\alpha > 1$, the difference $\Delta^\alpha \setminus \mathcal{BR}_\alpha$ has Hausdorff
dimension zero. -/
theorem dimH_deltaClass_diff_brjunoRussmannClass {α : ℝ} (hα : 1 < α) :
    dimH (deltaClass α \ brjunoRussmannClass α) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hsub : deltaClass α \ brjunoRussmannClass α ⊆ {x : ℝ | Liouville x} :=
    (sdiff_subset_sdiff_left (deltaClass_subset_irrationalUnitOpen α)).trans
      (irrationalUnitOpen_diff_brjunoRussmannClass_subset_liouville hα)
  exact (dimH_mono hsub).trans_eq TauCeti.dimH_setOf_liouville

/-- Strict inclusion $\mathcal{BR}_\alpha \subsetneq \Delta^\alpha$ for $\alpha > 1$. -/
theorem brjunoRussmannClass_ssubset_deltaClass {α : ℝ} (hα : 1 < α) :
    brjunoRussmannClass α ⊂ deltaClass α := by
  refine ⟨brjunoRussmannClass_subset_deltaClass hα, fun hsub ↦ ?_⟩
  have hmem := explicitDeltaMinusBR_mem hα (fun _ ↦ false)
  exact hmem.2 (hsub hmem.1)

/-- Combined cardinality, measure, and Hausdorff-dimension properties of
$\Delta^\alpha \setminus \mathcal{BR}_\alpha$ for $\alpha > 1$. -/
theorem deltaClass_diff_brjunoRussmannClass_properties {α : ℝ} (hα : 1 < α) :
    #↥(deltaClass α \ brjunoRussmannClass α) = 𝔠 ∧
      volume (deltaClass α \ brjunoRussmannClass α) = 0 ∧
      dimH (deltaClass α \ brjunoRussmannClass α) = 0 :=
  ⟨cardinal_mk_deltaClass_diff_brjunoRussmannClass hα,
    volume_deltaClass_diff_brjunoRussmannClass hα,
    dimH_deltaClass_diff_brjunoRussmannClass hα⟩

/-! ### 8. Stretched-exponential small-divisor bounds on $\Delta^\alpha$ -/

private theorem distInt_intCast_mul_eq_natAbs (ω : ℝ) (j : ℤ) :
    Real.distInt ((j : ℝ) * ω) = Real.distInt ((j.natAbs : ℝ) * ω) := by
  rcases le_or_gt 0 j with hj | hj
  · rw [← Int.cast_natCast j.natAbs, Int.natAbs_of_nonneg hj]
  · have hz : j = -(j.natAbs : ℤ) := by omega
    have hcast : (j : ℝ) = -(j.natAbs : ℝ) := by
      rw [← Int.cast_natCast j.natAbs, ← Int.cast_neg, ← hz]
    rw [hcast, neg_mul, Real.distInt_neg]

/-- Quantitative small-divisor lower bound: if $\alpha > 1$, $\omega \in (0, 1) \setminus
\mathbb{Q}$, $H \ge 1$, and $\log q_{n+1}(\omega) \le H q_n(\omega)^{1/\alpha}$ for every
$n \ge 0$, then every nonzero integer $j \in \mathbb{Z} \setminus \{0\}$ satisfies
$\frac{1}{2} \exp(-H |j|^{1/\alpha}) < \|j \omega\|_{\mathbb{R}/\mathbb{Z}}$. -/
theorem distInt_mul_gt_of_log_convDen_le {α : ℝ} (hα : 1 < α) {ω : ℝ}
    (hω : ω ∈ irrationalUnitOpen) {H : ℝ} (hH1 : 1 ≤ H)
    (hlog : ∀ n : ℕ, Real.log (convDen ω (n + 1) : ℝ) ≤ H * (convDen ω n : ℝ) ^ (1 / α))
    {j : ℤ} (hj : j ≠ 0) :
    (1 / 2 : ℝ) * Real.exp (-H * |(j : ℝ)| ^ (1 / α)) < Real.distInt ((j : ℝ) * ω) := by
  classical
  set k : ℕ := j.natAbs
  have hk1 : 1 ≤ k := Int.natAbs_pos.mpr hj
  have hkR : (k : ℝ) = |(j : ℝ)| := by
    dsimp only [k]; rw [← Int.cast_natCast j.natAbs, Int.natCast_natAbs, Int.cast_abs]
  have hex : ∃ m : ℕ, k < convDen ω m :=
    ((tendsto_convDen hω.2).eventually_gt_atTop k).exists
  set m₀ := Nat.find hex
  have hm₀_spec : k < convDen ω m₀ := Nat.find_spec hex
  have hm₀_ne0 : m₀ ≠ 0 := fun h0 ↦ by rw [h0, convDen_zero] at hm₀_spec; omega
  obtain ⟨n, hm₀_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hm₀_ne0
  have hkn1 : k < convDen ω (n + 1) := hm₀_eq ▸ hm₀_spec
  have hqn_le : convDen ω n ≤ k := not_lt.mp (Nat.find_min hex (by omega : n < m₀))
  obtain ⟨ℓ, hℓ⟩ := Real.exists_int_distInt_eq ((k : ℝ) * ω)
  have hdist_ge : |convError ω n| ≤ Real.distInt ((j : ℝ) * ω) := by
    rw [distInt_intCast_mul_eq_natAbs, hℓ]
    exact abs_convError_le_of_lt_convDen_succ hω hqn_le hkn1 hk1 ℓ
  have hconv_gt := one_div_convDen_add_lt_abs_convError hω n
  have hqn1_pos : (0 : ℝ) < convDen ω (n + 1) := Nat.cast_pos.mpr (convDen_pos ω (n + 1))
  have hqn_pos : (0 : ℝ) < convDen ω n := Nat.cast_pos.mpr (convDen_pos ω n)
  have hqn1_le_exp : (convDen ω (n + 1) : ℝ) ≤ Real.exp (H * |(j : ℝ)| ^ (1 / α)) := by
    have h1 : (convDen ω (n + 1) : ℝ) ≤ Real.exp (H * (convDen ω n : ℝ) ^ (1 / α)) := by
      rw [← Real.exp_log hqn1_pos]
      exact Real.exp_le_exp.mpr (hlog n)
    have hrpow : (convDen ω n : ℝ) ^ (1 / α) ≤ |(j : ℝ)| ^ (1 / α) := by
      rw [← hkR]
      exact Real.rpow_le_rpow hqn_pos.le (by exact_mod_cast hqn_le)
        (one_div_nonneg.mpr (zero_lt_one.trans hα).le)
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow (zero_le_one.trans hH1)))
  have hsum_le : (convDen ω (n + 1) : ℝ) + (convDen ω n : ℝ) ≤
      2 * Real.exp (H * |(j : ℝ)| ^ (1 / α)) := by
    have hmono : (convDen ω n : ℝ) ≤ (convDen ω (n + 1) : ℝ) :=
      by exact_mod_cast monotone_convDen ω (Nat.le_succ n)
    linarith
  have hexp_le : (1 / 2 : ℝ) * Real.exp (-H * |(j : ℝ)| ^ (1 / α)) ≤
      1 / ((convDen ω (n + 1) : ℝ) + (convDen ω n : ℝ)) := by
    have hrew : (1 / 2 : ℝ) * Real.exp (-H * |(j : ℝ)| ^ (1 / α)) =
        1 / (2 * Real.exp (H * |(j : ℝ)| ^ (1 / α))) := by
      rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    rw [hrew]
    exact one_div_le_one_div_of_le (by positivity) hsum_le
  exact (hexp_le.trans_lt hconv_gt).trans_le hdist_ge

/-- Pointwise denominator bound $\log q_{n+1}(\omega) \le H q_n(\omega)^{1/\alpha}$ ($H \ge 1$,
$\alpha > 1$) implies `StretchedDivisorBound ω (1 / α) 2 H`. -/
theorem stretchedDivisorBound_of_log_convDen_le {α : ℝ} (hα : 1 < α) {ω : ℝ}
    (hω : ω ∈ irrationalUnitOpen) {H : ℝ} (hH1 : 1 ≤ H)
    (hlog : ∀ n : ℕ, Real.log (convDen ω (n + 1) : ℝ) ≤ H * (convDen ω n : ℝ) ^ (1 / α)) :
    StretchedDivisorBound ω (1 / α) 2 H := by
  intro j hj
  have hgt := distInt_mul_gt_of_log_convDen_le hα hω hH1 hlog hj
  have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-H * |(j : ℝ)| ^ (1 / α)) := by positivity
  refine ⟨hpos.trans hgt, ?_⟩
  have hrew : 2 * Real.exp (H * |(j : ℝ)| ^ (1 / α)) =
      ((1 / 2 : ℝ) * Real.exp (-H * |(j : ℝ)| ^ (1 / α)))⁻¹ := by
    rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
  rw [hrew]
  exact inv_anti₀ hpos hgt.le

/-- Every frequency $\omega \in \Delta^\alpha$ ($\alpha > 1$) admits a constant $H \ge 1$
satisfying `StretchedDivisorBound ω (1 / α) 2 H` and
$\|j \omega\|_{\mathbb{R}/\mathbb{Z}} \ge \frac{1}{2} \exp(-H |j|^{1/\alpha})$ for all
$j \in \mathbb{Z} \setminus \{0\}$. -/
theorem exists_stretchedDivisorBound_of_mem_deltaClass {α : ℝ} (hα : 1 < α) {ω : ℝ}
    (hω : ω ∈ deltaClass α) :
    ∃ H : ℝ, 1 ≤ H ∧ StretchedDivisorBound ω (1 / α) 2 H ∧
      ∀ j : ℤ, j ≠ 0 →
        (1 / 2 : ℝ) * Real.exp (-H * |(j : ℝ)| ^ (1 / α)) ≤ Real.distInt ((j : ℝ) * ω) := by
  obtain ⟨hω_irr, H₀, hH₀⟩ := (mem_deltaClass_iff_log_convDen_le hα).mp hω
  set H : ℝ := max H₀ 1
  have hH1 : 1 ≤ H := le_max_right H₀ 1
  have hlog : ∀ n : ℕ, Real.log (convDen ω (n + 1) : ℝ) ≤ H * (convDen ω n : ℝ) ^ (1 / α) :=
    fun n ↦ (hH₀ n).trans (mul_le_mul_of_nonneg_right (le_max_left H₀ 1) (by positivity))
  exact ⟨H, hH1, stretchedDivisorBound_of_log_convDen_le hα hω_irr hH1 hlog,
    fun _ hj ↦ (distInt_mul_gt_of_log_convDen_le hα hω_irr hH1 hlog hj).le⟩

/-- For $\alpha > 1$, the stretched-divisor exponent $p = 1/\alpha$ lies in $(0, 1)$ and its
cohomological dual exponent $\frac{p}{1 - p}$ equals $\frac{1}{\alpha - 1}$. -/
theorem cohomologicalExponent_eq_of_one_lt {α : ℝ} (hα : 1 < α) :
    1 / α ∈ Ioo (0 : ℝ) 1 ∧ (1 / α) / (1 - 1 / α) = 1 / (α - 1) := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hsub_pos : 0 < α - 1 := sub_pos.mpr hα
  refine ⟨⟨one_div_pos.mpr hα_pos, (div_lt_one hα_pos).mpr hα⟩, ?_⟩
  field_simp [hα_pos.ne', hsub_pos.ne']

/-- Concrete non-Brjuno–Rüssmann witness: for every $\alpha > 1$ and $b : \mathbb{N} \to
\mathrm{Bool}$, `explicitDeltaMinusBR α b` lies in $\Delta^\alpha \setminus \mathcal{BR}_\alpha$
and satisfies `StretchedDivisorBound _ (1 / α) 2 H` for some $H \ge 1$. -/
theorem exists_stretchedDivisorBound_explicitDeltaMinusBR {α : ℝ} (hα : 1 < α) (b : ℕ → Bool) :
    explicitDeltaMinusBR α b ∈ deltaClass α \ brjunoRussmannClass α ∧
      ∃ H : ℝ, 1 ≤ H ∧ StretchedDivisorBound (explicitDeltaMinusBR α b) (1 / α) 2 H := by
  have hmem := explicitDeltaMinusBR_mem hα b
  obtain ⟨H, hH1, hSDB, -⟩ := exists_stretchedDivisorBound_of_mem_deltaClass hα hmem.1
  exact ⟨hmem, H, hH1, hSDB⟩

end Papers.arxiv_2608_05239
