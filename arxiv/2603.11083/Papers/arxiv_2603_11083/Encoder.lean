module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kuznetsov, "Probabilistic
   Disjunctive Normal Forms in Temporal Logic and Automata Theory", arXiv:2603.11083 (v1),
   https://arxiv.org/abs/2603.11083v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2603_11083.Basic
public import Papers.arxiv_2603_11083.Measure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.Covariance

/-!
# Continuous PDNF Encoders, Bochner Probability Mixtures, and Random Walk Processes

Formalizes the continuous step-function encoding of probabilistic disjunctive normal forms on the
partitioned interval $[0, nm)$, the $L^1$ norm isometry between `PDNF m n` and piecewise-constant
signals in $L^1([0, nm))$, the integral literal probability mapping, the two-stage Bochner mixture
probability measure in the total-variation Banach space `RadonSignedMeasure (Venjunction m n)`,
and the mean, variance, and Bochner integrability of random-walk encoder processes under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2603_11083.subinterval`: half-open unit cells
  $\Delta_{ij} = [j + im, j + 1 + im)$ partitioning $[0, nm)$.
- `Papers.arxiv_2603_11083.piecewiseConstEncoder`, `Papers.arxiv_2603_11083.encoderLp`, and
  `Papers.arxiv_2603_11083.encoderLinearIsometry`: linear $L^1$-isometric embedding of
  `PDNF m n` into $L^1([0, nm))$.
- `Papers.arxiv_2603_11083.integralProbs` and `Papers.arxiv_2603_11083.integralWeightFamily`:
  literal realization probabilities induced by subinterval integrals.
- `Papers.arxiv_2603_11083.radonMeasureOfPMF` and
  `Papers.arxiv_2603_11083.integrable_radonMeasureOfPMF`: embedding of venjunction laws into
  `RadonSignedMeasure (Venjunction m n)` and Bochner integrability of two-stage mixtures.
- `Papers.arxiv_2603_11083.integral_piecewiseConstEncoder_apply`,
  `Papers.arxiv_2603_11083.variance_piecewiseConstEncoder_apply`, and
  `Papers.arxiv_2603_11083.variance_randomWalkWeight`: pointwise mean and variance formulas for
  random encoders and random-walk weights.
- `Papers.arxiv_2603_11083.integrable_encoderProcess` and
  `Papers.arxiv_2603_11083.integrable_encoderLp`: Bochner integrability of $L^1([0, nm))$-valued
  encoder processes under finite first moments of the weight coordinates.

## Source correspondence

In `author220226.tex` (`arXiv:2603.11083v1`):
- Subsection 2.1 (`\label{ss:cont}`, lines 134–185, `\label{eq:cont01}`–`\label{eq:cont03}`):
  `subinterval`, `pairwise_disjoint_subinterval`, `volume_subinterval`, `subinterval_subset_Ico`,
  `iUnion_subinterval`, `piecewiseConstEncoder`, `piecewiseConstEncoder_add`,
  `piecewiseConstEncoder_smul`, `integral_abs_piecewiseConstEncoder`, `encoderLp`,
  `norm_encoderLp_eq`, `encoderLinearIsometry`, `integralProbs`, `integralProbs_nonneg`,
  `sum_integralProbs_eq_one`, `integralWeightFamily`.
- Subsection 3.1 (`\label{ssec:probmeasure}`, lines 213–236):
  `radonMeasureOfPMF`, `norm_radonMeasureOfPMF`, `radonMeasureOfPMF_apply_univ`,
  `integrable_radonMeasureOfPMF`, `bochnerMixture_apply`, `bochnerMixture_apply_univ`.
- Section 6 (`\label{sec:Markov}`, lines 470–565, Theorem 2 `\label{eq:RWass}` and
  `\label{eq:sumRW}`):
  `integral_piecewiseConstEncoder_apply`, `variance_piecewiseConstEncoder_apply`,
  `randomWalkPDNF`, `integral_randomWalkPDNF_weights`, `variance_randomWalkWeight`,
  `variance_piecewiseConstEncoder_randomWalk`, `integrable_encoderProcess`,
  `integral_norm_encoderProcess_le`, `integrable_encoderLp`, `integral_encoderLp_eq`,
  `PDNF.posPart`, `PDNF.negPart`, `integrable_encoderLp_posPart`,
  `integrable_encoderLp_negPart`.

## Formalization Notes

- Subsection 2.1 (line 136) defines closed cells $\Delta_{ij} = [j - 1 + (i - 1)m, j + (i - 1)m]$,
  whereas Section 6 (line 500) uses pointwise disjointness of $\mathbf{1}_{\Delta_{tj}}$ to deduce
  the pointwise variance formula for every $x$. Closed cells overlap at interior integer points
  (e.g., at $x = 1$ for $m = 2, n = 1$, independent unit-variance weights yield
  $\mathrm{Var}(\xi_{11} + \xi_{12}) = 2$ and double the indicator sum). Half-open cells
  `subinterval m i j = [j + im, j + 1 + im)` make distinct cells strictly disjoint everywhere
  while preserving unit Lebesgue measure and $L^1$ equivalence.
- Equations– (lines 137–154) omit the minus sign in the
  branch $-1 \le I < 0$ for $\mathbb{P}\{x_j^{\xi_j} \sim \overline{x}_j\}$ (giving $-1/2 < 0$ at
  $I = -1/2$) and leave $I = 0$ unassigned in the signed branches while setting
  $\mathbb{P}\{x_j^{\xi_j} \sim \varepsilon\} = 0$ at $I = 0$ (sum $0 \neq 1$). `integralProbs`
  repairs this via `pos ↦ min 1 (max I 0)`, `neg ↦ min 1 (max (-I) 0)`, `absent ↦ 1 - min 1 |I|`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_11083

/-! ### 1. Partitioned Subintervals and Piecewise-Constant Encoders -/

section ContinuousEncoders

variable {m n : ℕ}

/-- Half-open unit subinterval $\Delta_{ij} = [j + im, j + 1 + im)$ assigned to conjunction index
$i \in \{0, \dots, n - 1\}$ and variable index $j \in \{0, \dots, m - 1\}$. -/
def subinterval (m : ℕ) (i : Fin n) (j : Fin m) : Set ℝ :=
  Set.Ico ((j : ℝ) + (i : ℝ) * (m : ℝ)) ((j : ℝ) + 1 + (i : ℝ) * (m : ℝ))

/-- Definitional unfolding of `subinterval`. -/
lemma subinterval_def (m : ℕ) (i : Fin n) (j : Fin m) :
    subinterval m i j =
      Set.Ico ((j : ℝ) + (i : ℝ) * (m : ℝ)) ((j : ℝ) + 1 + (i : ℝ) * (m : ℝ)) := rfl

/-- Every cell `subinterval m i j` is Borel measurable. -/
theorem measurableSet_subinterval (m : ℕ) (i : Fin n) (j : Fin m) :
    MeasurableSet (subinterval m i j) :=
  measurableSet_Ico

/-- Distinct index pairs `(i₁, j₁) ≠ (i₂, j₂)` have disjoint subintervals. -/
theorem pairwise_disjoint_subinterval {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (subinterval m i₁ j₁) (subinterval m i₂ j₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [subinterval, Set.mem_Ico] at hx₁ hx₂
  have hm : 0 < m := Nat.zero_lt_of_lt j₁.2
  have hnat_ne : j₁.1 + i₁.1 * m ≠ j₂.1 + i₂.1 * m := fun heq ↦ hne <| by
    have hi : i₁.1 = i₂.1 := by
      have h₁ : (j₁.1 + i₁.1 * m) / m = i₁.1 := by
        rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j₁.2, zero_add]
      have h₂ : (j₂.1 + i₂.1 * m) / m = i₂.1 := by
        rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j₂.2, zero_add]
      rw [← h₁, ← h₂, heq]
    exact Prod.ext (Fin.ext hi) (Fin.ext (Nat.add_right_cancel (hi ▸ heq)))
  rcases lt_or_gt_of_ne hnat_ne with hlt | hgt
  · have hle : (j₁ : ℝ) + 1 + (i₁ : ℝ) * (m : ℝ) ≤ (j₂ : ℝ) + (i₂ : ℝ) * (m : ℝ) := by
      exact_mod_cast (show j₁.1 + 1 + i₁.1 * m ≤ j₂.1 + i₂.1 * m by omega)
    linarith [hx₁.2, hx₂.1]
  · have hle : (j₂ : ℝ) + 1 + (i₂ : ℝ) * (m : ℝ) ≤ (j₁ : ℝ) + (i₁ : ℝ) * (m : ℝ) := by
      exact_mod_cast (show j₂.1 + 1 + i₂.1 * m ≤ j₁.1 + i₁.1 * m by omega)
    linarith [hx₂.2, hx₁.1]

/-- Every cell `subinterval m i j` has Lebesgue measure `1`. -/
@[simp] theorem volume_subinterval (m : ℕ) (i : Fin n) (j : Fin m) :
    volume (subinterval m i j) = 1 := by
  rw [subinterval, Real.volume_Ico]
  ring_nf
  exact ENNReal.ofReal_one

/-- Real-valued Lebesgue measure of `subinterval m i j` equals `1`. -/
@[simp] theorem volume_real_subinterval (m : ℕ) (i : Fin n) (j : Fin m) :
    volume.real (subinterval m i j) = 1 := by
  simp [Measure.real]

/-- Every cell `subinterval m i j` is contained in $[0, nm)$. -/
theorem subinterval_subset_Ico (m : ℕ) (i : Fin n) (j : Fin m) :
    subinterval m i j ⊆ Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ) := by
  intro x hx
  simp only [subinterval, Set.mem_Ico] at hx ⊢
  have hlow : (0 : ℝ) ≤ (j : ℝ) + (i : ℝ) * (m : ℝ) := by positivity
  have hup_nat : j.1 + 1 + i.1 * m ≤ n * m :=
    calc j.1 + 1 + i.1 * m ≤ m + i.1 * m := by omega
      _ = (i.1 + 1) * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.2)
  have hup_real : (j : ℝ) + 1 + (i : ℝ) * (m : ℝ) ≤ ((n * m : ℕ) : ℝ) := by
    exact_mod_cast hup_nat
  exact ⟨hlow.trans hx.1, hx.2.trans_le hup_real⟩

/-- The subintervals `subinterval m i j` partition the full interval $[0, nm)$. -/
theorem iUnion_subinterval (m n : ℕ) :
    (⋃ (i : Fin n) (j : Fin m), subinterval m i j) = Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ) := by
  ext x
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, j, hx⟩ ↦ subinterval_subset_Ico m i j hx, fun hx ↦ ?_⟩
  simp only [Set.mem_Ico] at hx
  have hnm_pos : 0 < n * m := by
    by_contra hle
    push Not at hle
    simp only [Nat.le_zero.mp hle, Nat.cast_zero] at hx
    linarith
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    simp only [hm0, mul_zero, lt_self_iff_false] at hnm_pos
  let k : ℕ := ⌊x⌋₊
  have hk_lt : k < n * m := (Nat.floor_lt hx.1).mpr hx.2
  have hi_lt : k / m < n := (Nat.div_lt_iff_lt_mul hm_pos).mpr hk_lt
  have hj_lt : k % m < m := Nat.mod_lt k hm_pos
  refine ⟨⟨k / m, hi_lt⟩, ⟨k % m, hj_lt⟩, ?_⟩
  simp only [subinterval, Set.mem_Ico]
  have hk_nat : k % m + (k / m) * m = k := by rw [mul_comm, Nat.mod_add_div]
  have hk_decomp : ((k % m : ℕ) : ℝ) + ((k / m : ℕ) : ℝ) * (m : ℝ) = (k : ℝ) := by
    exact_mod_cast hk_nat
  exact ⟨by linarith [hk_decomp, Nat.floor_le hx.1],
    by linarith [hk_decomp, Nat.lt_floor_add_one x]⟩

private lemma sum_subinterval_indicator_of_mem {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin m → M) {i₀ : Fin n} {j₀ : Fin m} {x : ℝ}
    (hx : x ∈ subinterval m i₀ j₀) :
    (∑ i : Fin n, ∑ j : Fin m, (subinterval m i j).indicator (fun _ ↦ g i j) x) = g i₀ j₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · exact Set.indicator_of_mem hx _
    · intro j _ hj
      have hdisj := pairwise_disjoint_subinterval (m := m)
        (i₁ := i₀) (j₁ := j₀) (i₂ := i₀) (j₂ := j) (fun h ↦ hj (Prod.mk.inj h).2.symm)
      exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx) _
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hdisj := pairwise_disjoint_subinterval (m := m)
      (i₁ := i₀) (j₁ := j₀) (i₂ := i) (j₂ := j) (fun h ↦ hi (Prod.mk.inj h).1.symm)
    exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx) _
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

private lemma sum_subinterval_indicator_of_notMem {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin m → M) {x : ℝ}
    (hx : ∀ i : Fin n, ∀ j : Fin m, x ∉ subinterval m i j) :
    (∑ i : Fin n, ∑ j : Fin m, (subinterval m i j).indicator (fun _ ↦ g i j) x) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hx i j) _

/-- Piecewise-constant continuous encoder
$Z_\Xi(x) = \sum_{i=1}^n \sum_{j=1}^m \xi_{ij} \mathbf{1}_{\Delta_{ij}}(x)$ associated with a
PDNF $Z \in \mathcal{B}^m_{\mathbf{F}}(n)$. -/
noncomputable def piecewiseConstEncoder (Z : PDNF m n) : ℝ → ℝ :=
  fun x ↦ ∑ i : Fin n, ∑ j : Fin m, (subinterval m i j).indicator (fun _ ↦ Z.weights i j) x

/-- Definitional unfolding of `piecewiseConstEncoder`. -/
lemma piecewiseConstEncoder_def (Z : PDNF m n) :
    piecewiseConstEncoder Z =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin m,
        (subinterval m i j).indicator (fun _ ↦ Z.weights i j) x := rfl

/-- On cell `subinterval m i j`, `piecewiseConstEncoder Z` takes the value `Z.weights i j`. -/
theorem piecewiseConstEncoder_apply_of_mem (Z : PDNF m n) {i : Fin n} {j : Fin m} {x : ℝ}
    (hx : x ∈ subinterval m i j) :
    piecewiseConstEncoder Z x = Z.weights i j :=
  sum_subinterval_indicator_of_mem Z.weights hx

/-- Outside all cells `subinterval m i j`, `piecewiseConstEncoder Z` vanishes. -/
theorem piecewiseConstEncoder_apply_of_notMem (Z : PDNF m n) {x : ℝ}
    (hx : ∀ i : Fin n, ∀ j : Fin m, x ∉ subinterval m i j) :
    piecewiseConstEncoder Z x = 0 :=
  sum_subinterval_indicator_of_notMem Z.weights hx

/-- Encoding the zero PDNF gives the zero function. -/
@[simp] theorem piecewiseConstEncoder_zero :
    piecewiseConstEncoder (0 : PDNF m n) = 0 := by
  ext x; simp [piecewiseConstEncoder]

/-- Additivity of `piecewiseConstEncoder` with respect to PDNF addition. -/
@[simp] theorem piecewiseConstEncoder_add (Z₁ Z₂ : PDNF m n) :
    piecewiseConstEncoder (Z₁ + Z₂) = piecewiseConstEncoder Z₁ + piecewiseConstEncoder Z₂ := by
  ext x; classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩; simp [piecewiseConstEncoder_apply_of_mem _ hx]
  · push Not at hmem; simp [piecewiseConstEncoder_apply_of_notMem _ hmem]

/-- Homogeneity of `piecewiseConstEncoder` with respect to real scalar multiplication. -/
@[simp] theorem piecewiseConstEncoder_smul (α : ℝ) (Z : PDNF m n) :
    piecewiseConstEncoder (α • Z) = α • piecewiseConstEncoder Z := by
  ext x; classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩; simp [piecewiseConstEncoder_apply_of_mem _ hx]
  · push Not at hmem; simp [piecewiseConstEncoder_apply_of_notMem _ hmem]

/-- Pointwise absolute value of `piecewiseConstEncoder Z` decomposes into disjoint cell
indicators of `|Z.weights i j|`. -/
theorem abs_piecewiseConstEncoder_apply (Z : PDNF m n) (x : ℝ) :
    |piecewiseConstEncoder Z x| =
      ∑ i : Fin n, ∑ j : Fin m, (subinterval m i j).indicator (fun _ ↦ |Z.weights i j|) x := by
  classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩
    rw [piecewiseConstEncoder_apply_of_mem Z hx,
      sum_subinterval_indicator_of_mem (fun i' j' ↦ |Z.weights i' j'|) hx]
  · push Not at hmem
    rw [piecewiseConstEncoder_apply_of_notMem Z hmem, abs_zero,
      sum_subinterval_indicator_of_notMem (fun i' j' ↦ |Z.weights i' j'|) hmem]

/-- `piecewiseConstEncoder Z` is Lebesgue integrable on the whole real line. -/
theorem integrable_piecewiseConstEncoder (Z : PDNF m n) :
    Integrable (piecewiseConstEncoder Z) volume := by
  rw [piecewiseConstEncoder_def]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  rw [integrable_indicator_iff (measurableSet_subinterval m i j)]
  exact integrableOn_const (hs := by simp)

/-- `piecewiseConstEncoder Z` is Lebesgue integrable on $[0, nm)$. -/
theorem integrableOn_piecewiseConstEncoder (Z : PDNF m n) :
    Integrable (piecewiseConstEncoder Z)
      (volume.restrict (Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ))) :=
  (integrable_piecewiseConstEncoder Z).restrict

/-- Integrating `piecewiseConstEncoder Z` over cell $\Delta_{ij}$ recovers the weight $\xi_{ij}$. -/
@[simp] theorem setIntegral_piecewiseConstEncoder_subinterval (Z : PDNF m n)
    (i : Fin n) (j : Fin m) :
    (∫ x in subinterval m i j, piecewiseConstEncoder Z x) = Z.weights i j := by
  have heq : EqOn (piecewiseConstEncoder Z) (fun _ ↦ Z.weights i j) (subinterval m i j) :=
    fun _ hx ↦ piecewiseConstEncoder_apply_of_mem Z hx
  rw [setIntegral_congr_fun (measurableSet_subinterval m i j) heq, setIntegral_const,
    volume_real_subinterval, one_smul]

/-- $L^1$ norm isometry at the level of Lebesgue integrals:
$\int_0^{nm} |Z_\Xi(x)|\,dx = \|Z\|_1$. -/
theorem integral_abs_piecewiseConstEncoder (Z : PDNF m n) :
    (∫ x in Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ), |piecewiseConstEncoder Z x|) = ‖Z‖ := by
  have hfun : (fun x ↦ |piecewiseConstEncoder Z x|) = fun x ↦ ∑ i : Fin n, ∑ j : Fin m,
      (subinterval m i j).indicator (fun _ ↦ |Z.weights i j|) x :=
    funext (abs_piecewiseConstEncoder_apply Z)
  have hint : ∀ i : Fin n, ∀ j : Fin m,
      Integrable ((subinterval m i j).indicator (fun _ ↦ |Z.weights i j|))
        (volume.restrict (Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ))) := fun i j ↦
    ((integrable_indicator_iff (measurableSet_subinterval m i j)).mpr
      (integrableOn_const (hs := by simp))).restrict
  rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hint i j, PDNF.norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_indicator (measurableSet_subinterval m i j),
    Set.inter_eq_right.mpr (subinterval_subset_Ico m i j),
    setIntegral_const, volume_real_subinterval, one_smul]

/-- Class of `piecewiseConstEncoder Z` in the Banach space $L^1([0, nm), \mathrm{Leb})$. -/
noncomputable def encoderLp (Z : PDNF m n) :
    MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ))) :=
  (memLp_one_iff_integrable.mpr (integrableOn_piecewiseConstEncoder Z)).toLp
    (piecewiseConstEncoder Z)

/-- Definitional unfolding of `encoderLp`. -/
lemma encoderLp_def (Z : PDNF m n) :
    encoderLp Z =
      (memLp_one_iff_integrable.mpr (integrableOn_piecewiseConstEncoder Z)).toLp
        (piecewiseConstEncoder Z) := rfl

/-- `encoderLp` preserves addition in $L^1([0, nm))$. -/
@[simp] theorem encoderLp_add (Z₁ Z₂ : PDNF m n) :
    encoderLp (Z₁ + Z₂) = encoderLp Z₁ + encoderLp Z₂ := by
  have h₁ := memLp_one_iff_integrable.mpr (integrableOn_piecewiseConstEncoder Z₁)
  have h₂ := memLp_one_iff_integrable.mpr (integrableOn_piecewiseConstEncoder Z₂)
  rw [encoderLp_def, encoderLp_def, encoderLp_def, ← MemLp.toLp_add h₁ h₂]
  exact MemLp.toLp_congr _ _
    (Filter.Eventually.of_forall fun x ↦ by simp [piecewiseConstEncoder_add])

/-- `encoderLp` preserves real scalar multiplication in $L^1([0, nm))$. -/
@[simp] theorem encoderLp_smul (α : ℝ) (Z : PDNF m n) :
    encoderLp (α • Z) = α • encoderLp Z := by
  have h := memLp_one_iff_integrable.mpr (integrableOn_piecewiseConstEncoder Z)
  rw [encoderLp_def, encoderLp_def, ← MemLp.toLp_const_smul α h]
  exact MemLp.toLp_congr _ _
    (Filter.Eventually.of_forall fun x ↦ by simp [piecewiseConstEncoder_smul])

/-- `encoderLp` maps `0` to `0`. -/
@[simp] theorem encoderLp_zero : encoderLp (0 : PDNF m n) = 0 := by
  have h := encoderLp_smul 0 (0 : PDNF m n)
  simp only [zero_smul] at h
  exact h

/-- The $L^1([0, nm))$ norm of `encoderLp Z` equals the $\ell^1$ PDNF norm `‖Z‖`. -/
@[simp] theorem norm_encoderLp_eq (Z : PDNF m n) : ‖encoderLp Z‖ = ‖Z‖ := by
  let h := memLp_one_iff_integrable.mpr (integrableOn_piecewiseConstEncoder Z)
  rw [encoderLp_def, Lp.norm_toLp, eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm h.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]
  exact integral_abs_piecewiseConstEncoder Z

/-- Canonical linear isometric embedding of `PDNF m n` into $L^1([0, nm))$. -/
noncomputable def encoderLinearIsometry :
    PDNF m n →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ))) where
  toFun := encoderLp
  map_add' := encoderLp_add
  map_smul' := encoderLp_smul
  norm_map' := norm_encoderLp_eq

@[simp] theorem encoderLinearIsometry_apply (Z : PDNF m n) :
    encoderLinearIsometry Z = encoderLp Z := rfl

/-- Literal realization probabilities extracted from a subinterval integral $I \in \mathbb{R}$:
`pos ↦ min 1 (max I 0)`, `neg ↦ min 1 (max (-I) 0)`, `absent ↦ 1 - min 1 |I|`. -/
def integralProbs (I : ℝ) : Literal → ℝ
  | .pos => min 1 (max I 0)
  | .neg => min 1 (max (-I) 0)
  | .absent => 1 - min 1 |I|

/-- Definitional unfolding of `integralProbs`. -/
lemma integralProbs_def (I : ℝ) (ℓ : Literal) :
    integralProbs I ℓ =
      match ℓ with
      | .pos => min 1 (max I 0)
      | .neg => min 1 (max (-I) 0)
      | .absent => 1 - min 1 |I| := rfl

@[simp] theorem integralProbs_pos (I : ℝ) : integralProbs I .pos = min 1 (max I 0) := rfl
@[simp] theorem integralProbs_neg (I : ℝ) : integralProbs I .neg = min 1 (max (-I) 0) := rfl
@[simp] theorem integralProbs_absent (I : ℝ) : integralProbs I .absent = 1 - min 1 |I| := rfl

/-- All three integral realization probabilities are nonnegative. -/
theorem integralProbs_nonneg (I : ℝ) (ℓ : Literal) : 0 ≤ integralProbs I ℓ := by
  cases ℓ
  · exact le_min zero_le_one (le_max_right (-I) 0)
  · exact sub_nonneg.mpr (min_le_left 1 |I|)
  · exact le_min zero_le_one (le_max_right I 0)

/-- The three integral realization probabilities sum to `1` for every $I \in \mathbb{R}$. -/
theorem sum_integralProbs_eq_one (I : ℝ) : ∑ ℓ : Literal, integralProbs I ℓ = 1 := by
  rw [Literal.sum_literal]
  simp only [integralProbs_neg, integralProbs_absent, integralProbs_pos]
  rcases le_or_gt 0 I with hI | hI
  · rw [max_eq_right (by linarith), max_eq_left hI, abs_of_nonneg hI, min_eq_right zero_le_one]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (le_of_lt hI), abs_of_neg hI,
      min_eq_right zero_le_one]
    ring

/-- Canonical `WeightFamily` generated by `integralProbs`, witnessing that the integral literal
probabilities satisfy monotonicity, zero-centering, normalization, and continuity. -/
def integralWeightFamily (m : ℕ) : WeightFamily m where
  prob ℓ _ I := integralProbs I ℓ
  nonneg ℓ _ I := integralProbs_nonneg I ℓ
  sum_eq_one _ I := by
    have h := sum_integralProbs_eq_one I
    rwa [Literal.sum_literal] at h
  monotone_pos _ _ _ hab := min_le_min_left 1 (max_le_max_right 0 hab)
  antitone_neg _ _ _ hab := min_le_min_left 1 (max_le_max_right 0 (neg_le_neg hab))
  zero_pos _ := by simp
  zero_neg _ := by simp
  finite_discontinuities ℓ _ := Set.Finite.subset Set.finite_empty fun I hI ↦ False.elim <| hI <| by
    cases ℓ
    · exact (continuous_const.min (continuous_id.neg.max continuous_const)).continuousAt
    · exact (continuous_const.sub (continuous_const.min continuous_abs)).continuousAt
    · exact (continuous_const.min (continuous_id.max continuous_const)).continuousAt

end ContinuousEncoders

/-! ### 2. Bochner Mixture Probability Measure in `RadonSignedMeasure` -/

namespace PDNF

variable {m n : ℕ}

/-- Borel measurable space structure on `PDNF m n` induced by its $\ell^1$ norm topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (PDNF m n) := borel (PDNF m n)

instance instBorelSpace : BorelSpace (PDNF m n) := ⟨rfl⟩

/-- Elementary basis PDNF with weight `1` at `(i₀, j₀)` and `0` elsewhere. -/
def single (i₀ : Fin n) (j₀ : Fin m) : PDNF m n :=
  ⟨fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0⟩

@[simp] theorem single_weights (i₀ i : Fin n) (j₀ j : Fin m) :
    (single i₀ j₀).weights i j = if i = i₀ ∧ j = j₀ then 1 else 0 := rfl

/-- Basis expansion of any PDNF into coordinate weights along `PDNF.single i j`. -/
theorem eq_sum_single (Z : PDNF m n) :
    Z = ∑ i : Fin n, ∑ j : Fin m, Z.weights i j • single i j := by
  ext i₀ j₀; classical
  have hw : ∀ (s : Finset (Fin n)) (f : Fin n → PDNF m n),
      (∑ i ∈ s, f i).weights i₀ j₀ = ∑ i ∈ s, (f i).weights i₀ j₀ := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hw' : ∀ (s : Finset (Fin m)) (f : Fin m → PDNF m n),
      (∑ j ∈ s, f j).weights i₀ j₀ = ∑ j ∈ s, (f j).weights i₀ j₀ := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hw, Finset.sum_eq_single i₀]
  · rw [hw', Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  · intro i _ hi; rw [hw']; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem

/-- Coordinate evaluation `Z ↦ Z.weights i j` is continuous on `PDNF m n`. -/
theorem continuous_weights (i : Fin n) (j : Fin m) :
    Continuous (fun Z : PDNF m n ↦ Z.weights i j) := by
  refine continuous_iff_continuousAt.mpr fun Z₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {Z} hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have hle : |Z.weights i j - Z₀.weights i j| ≤ ‖Z - Z₀‖ := by
    rw [PDNF.norm_def]
    calc |Z.weights i j - Z₀.weights i j| = |(Z - Z₀).weights i j| := rfl
      _ ≤ ∑ j' : Fin m, |(Z - Z₀).weights i j'| :=
          Finset.single_le_sum (f := fun j' : Fin m ↦ |(Z - Z₀).weights i j'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin n, ∑ j' : Fin m, |(Z - Z₀).weights i' j'| :=
          Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j' : Fin m, |(Z - Z₀).weights i' j'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact lt_of_le_of_lt hle hdist

/-- Coordinate evaluation `Z ↦ Z.weights i j` is Borel measurable on `PDNF m n`. -/
theorem measurable_weights (i : Fin n) (j : Fin m) :
    Measurable (fun Z : PDNF m n ↦ Z.weights i j) :=
  (continuous_weights i j).measurable

end PDNF

namespace WeightFamily

variable {m : ℕ}

/-- Every realization probability map `F.prob ℓ j` of a `WeightFamily` is Borel measurable. -/
theorem measurable_prob (F : WeightFamily m) (ℓ : Literal) (j : Fin m) :
    Measurable (F.prob ℓ j) := by
  cases ℓ
  · exact (F.antitone_neg j).measurable
  · have heq : F.prob .absent j = fun ξ ↦ 1 - F.prob .neg j ξ - F.prob .pos j ξ :=
      funext fun ξ ↦ by linarith [F.sum_eq_one j ξ]
    rw [heq]
    exact (measurable_const.sub (F.antitone_neg j).measurable).sub (F.monotone_pos j).measurable
  · exact (F.monotone_pos j).measurable

end WeightFamily

section BochnerProbabilityMeasure

variable {m n : ℕ}

/-- Embedding of a discrete probability mass function on `Venjunction m n` into the Banach space
`RadonSignedMeasure (Venjunction m n)` equipped with the total-variation norm. -/
noncomputable def radonMeasureOfPMF (p : PMF (Venjunction m n)) :
    MeasureTheory.RadonSignedMeasure (Venjunction m n) :=
  MeasureTheory.RadonSignedMeasure.ofMeasure p.toMeasure

/-- Definitional unfolding of `radonMeasureOfPMF`. -/
lemma radonMeasureOfPMF_def (p : PMF (Venjunction m n)) :
    radonMeasureOfPMF p = MeasureTheory.RadonSignedMeasure.ofMeasure p.toMeasure := rfl

/-- Every subset of the finite discrete space `Venjunction m n` is measurable. -/
theorem measurableSet_venjunction (s : Set (Venjunction m n)) : MeasurableSet s :=
  s.toFinite.measurableSet

/-- Setwise evaluation of `radonMeasureOfPMF p` on any subset `s ⊆ Venjunction m n`. -/
@[simp] theorem radonMeasureOfPMF_apply (p : PMF (Venjunction m n))
    (s : Set (Venjunction m n)) :
    radonMeasureOfPMF p s = p.toMeasure.real s :=
  MeasureTheory.RadonSignedMeasure.ofMeasure_apply (measurableSet_venjunction s)

/-- Total-variation norm of `radonMeasureOfPMF p` equals `1`. -/
@[simp] theorem norm_radonMeasureOfPMF (p : PMF (Venjunction m n)) :
    ‖radonMeasureOfPMF p‖ = 1 := by
  rw [radonMeasureOfPMF_def, MeasureTheory.RadonSignedMeasure.norm_ofMeasure]
  simp [Measure.real]

/-- Evaluating `radonMeasureOfPMF p` on `Set.univ` gives `1`. -/
theorem radonMeasureOfPMF_apply_univ (p : PMF (Venjunction m n)) :
    radonMeasureOfPMF p Set.univ = 1 := by
  rw [radonMeasureOfPMF_apply]
  simp [Measure.real]

private lemma radonSignedMeasure_sum_apply {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) (f : ι → MeasureTheory.RadonSignedMeasure α) (s : Set α) :
    (∑ i ∈ t, f i) s = ∑ i ∈ t, f i s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite basis expansion of `radonMeasureOfPMF p` into point-mass signed measures
`RadonSignedMeasure.dirac v`. -/
theorem radonMeasureOfPMF_eq_sum_dirac (p : PMF (Venjunction m n)) :
    radonMeasureOfPMF p =
      ∑ v : Venjunction m n, (p v).toReal • MeasureTheory.RadonSignedMeasure.dirac v := by
  apply DFunLike.ext; intro s
  rw [radonMeasureOfPMF_apply, Measure.real, radonSignedMeasure_sum_apply]
  have hs_coe : (s.toFinite.toFinset : Set (Venjunction m n)) = s := s.toFinite.coe_toFinset
  conv_lhs => rw [← hs_coe]
  rw [PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun v _ ↦ p.apply_ne_top v)]
  have hterm : ∀ v : Venjunction m n,
      ((p v).toReal • MeasureTheory.RadonSignedMeasure.dirac v) s =
        if v ∈ s.toFinite.toFinset then (p v).toReal else 0 := fun v ↦ by
    rw [MeasureTheory.RadonSignedMeasure.smul_apply,
      MeasureTheory.RadonSignedMeasure.dirac_apply v (measurableSet_venjunction s)]
    by_cases hv : v ∈ s
    · have hv' : v ∈ s.toFinite.toFinset := s.toFinite.mem_toFinset.mpr hv
      simp [hv, hv']
    · have hv' : v ∉ s.toFinite.toFinset := fun h ↦ hv (s.toFinite.mem_toFinset.mp h)
      simp [hv, hv']
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private noncomputable def evalVenjunctionSetCLM (A : Set (Venjunction m n)) :
    MeasureTheory.RadonSignedMeasure (Venjunction m n) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun μ ↦ μ A, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun μ ↦ by
      change ‖μ A‖ ≤ 1 * ‖μ‖
      rw [Real.norm_eq_abs, one_mul]
      exact μ.abs_apply_le_norm A

/-- Bochner integrability of the random signed measure `ω ↦ radonMeasureOfPMF (pdnfPMF F (Ξ ω))`
for a general parametric weight family with measurable realization probabilities. -/
theorem integrable_radonMeasureOfPMF_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ParametricWeightFamily m) (hF : ∀ ℓ j, Measurable (F.prob ℓ j))
    {Ξ : Ω → PDNF m n} (hΞ : Measurable Ξ) :
    Integrable (fun ω ↦ radonMeasureOfPMF (pdnfPMF F (Ξ ω))) P := by
  have hexp : (fun ω ↦ radonMeasureOfPMF (pdnfPMF F (Ξ ω))) = fun ω ↦ ∑ v : Venjunction m n,
      (pdnfPMF F (Ξ ω) v).toReal • MeasureTheory.RadonSignedMeasure.dirac v :=
    funext fun ω ↦ radonMeasureOfPMF_eq_sum_dirac _
  rw [hexp]
  refine integrable_finsetSum Finset.univ fun v _ ↦ Integrable.smul_const ?_ _
  have hmeas_scalar : Measurable (fun ω ↦ (pdnfPMF F (Ξ ω) v).toReal) := by
    have hprod : (fun ω ↦ (pdnfPMF F (Ξ ω) v).toReal) =
        fun ω ↦ ∏ i : Fin n, ∏ j : Fin m, F.prob (v i j) j ((Ξ ω).weights i j) :=
      funext fun ω ↦ pdnfPMF_apply_toReal F (Ξ ω) v
    rw [hprod]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      Finset.measurable_prod Finset.univ fun j _ ↦
        (hF (v i j) j).comp ((PDNF.measurable_weights i j).comp hΞ)
  refine Integrable.of_mem_Icc 0 1 hmeas_scalar.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ ⟨ENNReal.toReal_nonneg, ?_⟩)
  calc (pdnfPMF F (Ξ ω) v).toReal ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ v)
    _ = 1 := ENNReal.toReal_one

/-- For a probability space `(Ω, P)` and any measurable random PDNF `Ξ : Ω → PDNF m n`, the
induced family `ω ↦ radonMeasureOfPMF (pdnfPMF F.toParametricWeightFamily (Ξ ω))` is Bochner
integrable in `RadonSignedMeasure (Venjunction m n)`. -/
theorem integrable_radonMeasureOfPMF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (F : WeightFamily m) {Ξ : Ω → PDNF m n} (hΞ : Measurable Ξ) :
    Integrable (fun ω ↦ radonMeasureOfPMF (pdnfPMF F.toParametricWeightFamily (Ξ ω))) P :=
  integrable_radonMeasureOfPMF_of_measurable F.toParametricWeightFamily F.measurable_prob hΞ

/-- Setwise evaluation of the Bochner mixture equals the Lebesgue–Stieltjes integral of the
conditional probabilities $\mu_{\Xi(\omega)}(A)$. -/
theorem bochnerMixture_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ParametricWeightFamily m) {Ξ : Ω → PDNF m n}
    (hint : Integrable (fun ω ↦ radonMeasureOfPMF (pdnfPMF F (Ξ ω))) P)
    (A : Set (Venjunction m n)) :
    (∫ ω, radonMeasureOfPMF (pdnfPMF F (Ξ ω)) ∂P) A =
      ∫ ω, (pdnfMeasure F (Ξ ω)).real A ∂P := by
  have hclm := (evalVenjunctionSetCLM A).integral_comp_comm hint
  have happly : ∀ μ : MeasureTheory.RadonSignedMeasure (Venjunction m n),
      evalVenjunctionSetCLM A μ = μ A := fun _ ↦ rfl
  rw [happly] at hclm
  rw [← hclm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only
    rw [happly, radonMeasureOfPMF_apply]
    rfl)

/-- Total mass normalization of the Bochner mixture probability distribution on
`Venjunction m n`: $(\int_\Omega \mu_{\Xi(\omega)}\,dP(\omega))(\mathcal{V}(m, n)) = 1$. -/
theorem bochnerMixture_apply_univ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (F : WeightFamily m) {Ξ : Ω → PDNF m n} (hΞ : Measurable Ξ) :
    (∫ ω, radonMeasureOfPMF (pdnfPMF F.toParametricWeightFamily (Ξ ω)) ∂P) Set.univ = 1 := by
  rw [bochnerMixture_apply F.toParametricWeightFamily (integrable_radonMeasureOfPMF F hΞ)]
  simp [Measure.real]

/-- Nonnegativity of the Bochner mixture probability distribution on every event
$A \subseteq \mathcal{V}(m, n)$. -/
theorem bochnerMixture_apply_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ParametricWeightFamily m) {Ξ : Ω → PDNF m n}
    (hint : Integrable (fun ω ↦ radonMeasureOfPMF (pdnfPMF F (Ξ ω))) P)
    (A : Set (Venjunction m n)) :
    0 ≤ (∫ ω, radonMeasureOfPMF (pdnfPMF F (Ξ ω)) ∂P) A := by
  rw [bochnerMixture_apply F hint A]
  exact integral_nonneg fun _ ↦ measureReal_nonneg

end BochnerProbabilityMeasure

/-! ### 3. Random Walk Encoder Process: Mean, Variance, and Bochner Integrability -/

section RandomWalkProcess

variable {m n : ℕ}

/-- Pointwise expectation of `piecewiseConstEncoder (Ξ ω) x` is piecewise constant on the cells
`subinterval m i j`, with step heights equal to the expected weights. -/
theorem integral_piecewiseConstEncoder_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ξ : Ω → PDNF m n) (x : ℝ) :
    ∫ ω, piecewiseConstEncoder (Ξ ω) x ∂P =
      ∑ i : Fin n, ∑ j : Fin m,
        (subinterval m i j).indicator (fun _ ↦ ∫ ω, (Ξ ω).weights i j ∂P) x := by
  classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩
    have hfun : (fun ω ↦ piecewiseConstEncoder (Ξ ω) x) = fun ω ↦ (Ξ ω).weights i j :=
      funext fun ω ↦ piecewiseConstEncoder_apply_of_mem (Ξ ω) hx
    rw [hfun, sum_subinterval_indicator_of_mem (fun i' j' ↦ ∫ ω, (Ξ ω).weights i' j' ∂P) hx]
  · push Not at hmem
    have hfun : (fun ω ↦ piecewiseConstEncoder (Ξ ω) x) = fun _ ↦ 0 :=
      funext fun ω ↦ piecewiseConstEncoder_apply_of_notMem (Ξ ω) hmem
    rw [hfun, integral_zero,
      sum_subinterval_indicator_of_notMem (fun i' j' ↦ ∫ ω, (Ξ ω).weights i' j' ∂P) hmem]

/-- Pointwise variance of `piecewiseConstEncoder (Ξ ω) x` decomposes over the pairwise disjoint
cells `subinterval m i j` into the variances of the individual coordinate weights. -/
theorem variance_piecewiseConstEncoder_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Ξ : Ω → PDNF m n) (x : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ piecewiseConstEncoder (Ξ ω) x) P =
      ∑ i : Fin n, ∑ j : Fin m,
        (subinterval m i j).indicator
          (fun _ ↦ ProbabilityTheory.variance (fun ω ↦ (Ξ ω).weights i j) P) x := by
  classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩
    have hfun : (fun ω ↦ piecewiseConstEncoder (Ξ ω) x) = fun ω ↦ (Ξ ω).weights i j :=
      funext fun ω ↦ piecewiseConstEncoder_apply_of_mem (Ξ ω) hx
    rw [hfun, sum_subinterval_indicator_of_mem
      (fun i' j' ↦ ProbabilityTheory.variance (fun ω ↦ (Ξ ω).weights i' j') P) hx]
  · push Not at hmem
    have hfun : (fun ω ↦ piecewiseConstEncoder (Ξ ω) x) = 0 :=
      funext fun ω ↦ piecewiseConstEncoder_apply_of_notMem (Ξ ω) hmem
    rw [hfun, ProbabilityTheory.variance_zero,
      sum_subinterval_indicator_of_notMem
        (fun i' j' ↦ ProbabilityTheory.variance (fun ω ↦ (Ξ ω).weights i' j') P) hmem]

/-- Random-walk PDNF trajectory
$W_{ij}(\omega) = W_{0,j}(\omega) + \sum_{s=0}^{i} \eta_{s,j}(\omega)$ accumulating $i + 1$
increments at step $i \in \mathrm{Fin}\,n$ for each variable $j$. -/
def randomWalkPDNF {Ω : Type*} (W₀ : Fin m → Ω → ℝ) (η : ℕ → Fin m → Ω → ℝ) (ω : Ω) :
    PDNF m n :=
  ⟨fun i j ↦ W₀ j ω + ∑ s ∈ Finset.range (i.1 + 1), η s j ω⟩

/-- Definitional unfolding of `randomWalkPDNF`. -/
lemma randomWalkPDNF_def {Ω : Type*} (W₀ : Fin m → Ω → ℝ) (η : ℕ → Fin m → Ω → ℝ) (ω : Ω) :
    randomWalkPDNF (n := n) W₀ η ω =
      ⟨fun i j ↦ W₀ j ω + ∑ s ∈ Finset.range (i.1 + 1), η s j ω⟩ := rfl

@[simp] theorem randomWalkPDNF_weights {Ω : Type*} (W₀ : Fin m → Ω → ℝ)
    (η : ℕ → Fin m → Ω → ℝ) (ω : Ω) (i : Fin n) (j : Fin m) :
    (randomWalkPDNF (n := n) W₀ η ω).weights i j =
      W₀ j ω + ∑ s ∈ Finset.range (i.1 + 1), η s j ω := rfl

/-- Linear drift formula for the expected random-walk weight:
$\mathbb{E}[W_{ij}] = \mathbb{E}[W_{0,j}] + (i + 1)\mu$. -/
theorem integral_randomWalkPDNF_weights {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W₀ : Fin m → Ω → ℝ} {η : ℕ → Fin m → Ω → ℝ}
    (i : Fin n) (j : Fin m) {μ : ℝ}
    (hW₀ : Integrable (W₀ j) P)
    (hη : ∀ s ∈ Finset.range (i.1 + 1), Integrable (η s j) P)
    (hmean : ∀ s ∈ Finset.range (i.1 + 1), ∫ ω, η s j ω ∂P = μ) :
    ∫ ω, (randomWalkPDNF (n := n) W₀ η ω).weights i j ∂P =
      ∫ ω, W₀ j ω ∂P + ((i.1 + 1 : ℕ) : ℝ) * μ := by
  simp only [randomWalkPDNF_weights]
  rw [integral_add hW₀ (integrable_finsetSum _ hη), integral_finsetSum _ hη,
    Finset.sum_congr rfl hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Linear variance growth for a random walk $W_{ij} = W_{0,j} + \sum_{s=0}^{i} \eta_{s,j}$ with
pairwise independent increments of variance $\sigma^2$ independent of the initial state $W_{0,j}$:
$\mathrm{Var}(W_{ij}) = \mathrm{Var}(W_{0,j}) + (i + 1)\sigma^2$. -/
theorem variance_randomWalkWeight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin n → Fin m → Ω → ℝ} {W₀ : Fin m → Ω → ℝ} {η : ℕ → Fin m → Ω → ℝ}
    {i : Fin n} {j : Fin m} {σ : ℝ}
    (hW : ∀ ω, W i j ω = W₀ j ω + ∑ s ∈ Finset.range (i.1 + 1), η s j ω)
    (hW₀ : MemLp (W₀ j) 2 P)
    (hη : ∀ s ∈ Finset.range (i.1 + 1), MemLp (η s j) 2 P)
    (hind_init : ∀ s ∈ Finset.range (i.1 + 1), ProbabilityTheory.IndepFun (W₀ j) (η s j) P)
    (hind_step : Pairwise fun s₁ s₂ ↦ ProbabilityTheory.IndepFun (η s₁ j) (η s₂ j) P)
    (hvar : ∀ s ∈ Finset.range (i.1 + 1), ProbabilityTheory.variance (η s j) P = σ ^ 2) :
    ProbabilityTheory.variance (fun ω ↦ W i j ω) P =
      ProbabilityTheory.variance (fun ω ↦ W₀ j ω) P + ((i.1 + 1 : ℕ) : ℝ) * σ ^ 2 := by
  have hfun : (fun ω ↦ W i j ω) = fun ω ↦ W₀ j ω + ∑ s ∈ Finset.range (i.1 + 1), η s j ω :=
    funext hW
  have hsum_lp : MemLp (fun ω ↦ ∑ s ∈ Finset.range (i.1 + 1), η s j ω) 2 P :=
    memLp_finsetSum (Finset.range (i.1 + 1)) hη
  rw [hfun, ProbabilityTheory.variance_fun_add hW₀ hsum_lp,
    ProbabilityTheory.covariance_fun_sum_right' hη hW₀]
  have hcov_init : ∑ s ∈ Finset.range (i.1 + 1), cov[W₀ j, η s j; P] = 0 :=
    Finset.sum_eq_zero fun s hs ↦ (hind_init s hs).covariance_eq_zero hW₀ (hη s hs)
  rw [hcov_init, mul_zero, add_zero, ProbabilityTheory.variance_fun_sum' hη]
  have hinner : ∀ s₁ ∈ Finset.range (i.1 + 1),
      (∑ s₂ ∈ Finset.range (i.1 + 1), cov[η s₁ j, η s₂ j; P]) = σ ^ 2 := fun s₁ hs₁ ↦ by
    rw [Finset.sum_eq_single s₁]
    · rw [ProbabilityTheory.covariance_self (hη s₁ hs₁).aemeasurable, hvar s₁ hs₁]
    · intro s₂ hs₂ hne; exact (hind_step hne.symm).covariance_eq_zero (hη s₁ hs₁) (hη s₂ hs₂)
    · intro hmem; exact absurd hs₁ hmem
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Pointwise variance formula for the piecewise-constant encoder of a random-walk PDNF:
$\mathrm{Var}(\Pi_Z(\xi)(x)) = \sum_{i,j} (\mathrm{Var}(W_{0,j}) + (i + 1)\sigma^2)
\mathbf{1}_{\Delta_{ij}}(x)$. -/
theorem variance_piecewiseConstEncoder_randomWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W₀ : Fin m → Ω → ℝ} {η : ℕ → Fin m → Ω → ℝ} {σ : ℝ}
    (hW₀ : ∀ j : Fin m, MemLp (W₀ j) 2 P)
    (hη : ∀ s : ℕ, ∀ j : Fin m, MemLp (η s j) 2 P)
    (hind_init : ∀ s : ℕ, ∀ j : Fin m, ProbabilityTheory.IndepFun (W₀ j) (η s j) P)
    (hind_step : ∀ j : Fin m, Pairwise fun s₁ s₂ ↦ ProbabilityTheory.IndepFun (η s₁ j) (η s₂ j) P)
    (hvar : ∀ s : ℕ, ∀ j : Fin m, ProbabilityTheory.variance (η s j) P = σ ^ 2) (x : ℝ) :
    ProbabilityTheory.variance
        (fun ω ↦ piecewiseConstEncoder (randomWalkPDNF (n := n) W₀ η ω) x) P =
      ∑ i : Fin n, ∑ j : Fin m,
        (subinterval m i j).indicator
          (fun _ ↦ ProbabilityTheory.variance (fun ω ↦ W₀ j ω) P +
            ((i.1 + 1 : ℕ) : ℝ) * σ ^ 2) x := by
  rw [variance_piecewiseConstEncoder_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [variance_randomWalkWeight
    (W := fun i' j' ω ↦ (randomWalkPDNF (n := n) W₀ η ω).weights i' j')
    (i := i) (j := j) (fun _ ↦ rfl) (hW₀ j) (fun s _ ↦ hη s j)
    (fun s _ ↦ hind_init s j) (hind_step j) (fun s _ ↦ hvar s j)]

/-- Bochner integrability of a general $L^1([0, nm))$-valued encoder process $\Phi$ satisfying the
linear $\ell^1$ growth bound $\|\Phi(\omega)\|_{L^1} \le C \|\Xi(\omega)\|_1$ whenever every weight
coordinate $\omega \mapsto \Xi_{ij}(\omega)$ has finite first moment. -/
theorem integrable_encoderProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ξ : Ω → PDNF m n}
    {Φ : Ω → MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ)))} {C : ℝ}
    (hmeas : AEStronglyMeasurable Φ P)
    (hbound : ∀ ω, ‖Φ ω‖ ≤ C * ‖Ξ ω‖)
    (hmom : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ (Ξ ω).weights i j) P) :
    Integrable Φ P := by
  have hnorm_Ξ : Integrable (fun ω ↦ ‖Ξ ω‖) P := by
    rw [show (fun ω ↦ ‖Ξ ω‖) = fun ω ↦ ∑ i : Fin n, ∑ j : Fin m, |(Ξ ω).weights i j| from
      funext fun ω ↦ PDNF.norm_def (Ξ ω)]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hmom i j).abs
  exact Integrable.mono' (hnorm_Ξ.const_mul C) hmeas (Filter.Eventually.of_forall hbound)

/-- Expected $L^1$ norm bound
$\mathbb{E}[\|\Phi(\omega)\|_{L^1}] \le C \sum_{i,j} \mathbb{E}[|\Xi_{ij}(\omega)|]$ accompanying
Bochner integrability of $\Phi$. -/
theorem integral_norm_encoderProcess_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ξ : Ω → PDNF m n}
    {Φ : Ω → MeasureTheory.Lp ℝ 1 (volume.restrict (Set.Ico (0 : ℝ) ((n * m : ℕ) : ℝ)))} {C : ℝ}
    (hmeas : AEStronglyMeasurable Φ P)
    (hbound : ∀ ω, ‖Φ ω‖ ≤ C * ‖Ξ ω‖)
    (hmom : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ (Ξ ω).weights i j) P) :
    ∫ ω, ‖Φ ω‖ ∂P ≤ C * ∑ i : Fin n, ∑ j : Fin m, ∫ ω, |(Ξ ω).weights i j| ∂P := by
  have hint_Φ : Integrable Φ P := integrable_encoderProcess hmeas hbound hmom
  have hint_abs : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ |(Ξ ω).weights i j|) P :=
    fun i j ↦ (hmom i j).abs
  have hexp : (fun ω ↦ ‖Ξ ω‖) = fun ω ↦ ∑ i : Fin n, ∑ j : Fin m, |(Ξ ω).weights i j| :=
    funext fun ω ↦ PDNF.norm_def (Ξ ω)
  have hint_norm : Integrable (fun ω ↦ ‖Ξ ω‖) P := by
    rw [hexp]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_abs i j
  calc ∫ ω, ‖Φ ω‖ ∂P ≤ ∫ ω, C * ‖Ξ ω‖ ∂P :=
        integral_mono hint_Φ.norm (hint_norm.const_mul C) hbound
    _ = C * ∫ ω, ‖Ξ ω‖ ∂P := integral_const_mul C _
    _ = C * ∑ i : Fin n, ∑ j : Fin m, ∫ ω, |(Ξ ω).weights i j| ∂P := by
        congr 1
        rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_abs i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_abs i j

private lemma encoderLp_eq_sum_single (Z : PDNF m n) :
    encoderLp Z = ∑ i : Fin n, ∑ j : Fin m, Z.weights i j • encoderLp (PDNF.single i j) := by
  conv_lhs =>
    change encoderLinearIsometry.toLinearMap Z
    rw [PDNF.eq_sum_single Z, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Specialization of Bochner integrability to the canonical piecewise-constant encoder
`ω ↦ encoderLp (Ξ ω)` (with constant $C = 1$). -/
theorem integrable_encoderLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ξ : Ω → PDNF m n}
    (hmom : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ (Ξ ω).weights i j) P) :
    Integrable (fun ω ↦ encoderLp (Ξ ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ encoderLp (Ξ ω)) P := by
    rw [show (fun ω ↦ encoderLp (Ξ ω)) = fun ω ↦ ∑ i : Fin n, ∑ j : Fin m,
        (Ξ ω).weights i j • encoderLp (PDNF.single i j) from
      funext fun ω ↦ encoderLp_eq_sum_single (Ξ ω)]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (hmom i j).smul_const (encoderLp (PDNF.single i j))).aestronglyMeasurable
  refine integrable_encoderProcess (C := 1) hmeas (fun ω ↦ ?_) hmom
  rw [one_mul, norm_encoderLp_eq]

/-- The Bochner integral of `encoderLp (Ξ ω)` in $L^1([0, nm))$ equals `encoderLp` of the PDNF of
expected coordinate weights. -/
theorem integral_encoderLp_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Ξ : Ω → PDNF m n}
    (hmom : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ (Ξ ω).weights i j) P) :
    ∫ ω, encoderLp (Ξ ω) ∂P = encoderLp ⟨fun i j ↦ ∫ ω, (Ξ ω).weights i j ∂P⟩ := by
  rw [show (fun ω ↦ encoderLp (Ξ ω)) = fun ω ↦ ∑ i : Fin n, ∑ j : Fin m,
      (Ξ ω).weights i j • encoderLp (PDNF.single i j) from
    funext fun ω ↦ encoderLp_eq_sum_single (Ξ ω),
    encoderLp_eq_sum_single ⟨fun i j ↦ ∫ ω, (Ξ ω).weights i j ∂P⟩,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (hmom i j).smul_const (encoderLp (PDNF.single i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (hmom i j).smul_const (encoderLp (PDNF.single i j))]
  exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _

/-- Positive part $Z_+ = \max(Z, 0)$ of a PDNF, retaining positive coordinate tendencies. -/
def PDNF.posPart (Z : PDNF m n) : PDNF m n := ⟨fun i j ↦ max (Z.weights i j) 0⟩

/-- Negative part $Z_- = \min(Z, 0)$ of a PDNF, retaining negative coordinate tendencies. -/
def PDNF.negPart (Z : PDNF m n) : PDNF m n := ⟨fun i j ↦ min (Z.weights i j) 0⟩

@[simp] theorem PDNF.posPart_weights (Z : PDNF m n) (i : Fin n) (j : Fin m) :
    Z.posPart.weights i j = max (Z.weights i j) 0 := rfl

@[simp] theorem PDNF.negPart_weights (Z : PDNF m n) (i : Fin n) (j : Fin m) :
    Z.negPart.weights i j = min (Z.weights i j) 0 := rfl

/-- Additive decomposition $Z = Z_+ + Z_-$ of a PDNF into its positive and negative parts. -/
@[simp] theorem PDNF.posPart_add_negPart (Z : PDNF m n) : Z.posPart + Z.negPart = Z := by
  ext i j; simp [max_add_min]

/-- Pointwise positive-part identity `piecewiseConstEncoder Z.posPart x = max (Z(x)) 0`. -/
theorem piecewiseConstEncoder_posPart (Z : PDNF m n) (x : ℝ) :
    piecewiseConstEncoder Z.posPart x = max (piecewiseConstEncoder Z x) 0 := by
  classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩; simp [piecewiseConstEncoder_apply_of_mem _ hx]
  · push Not at hmem; simp [piecewiseConstEncoder_apply_of_notMem _ hmem]

/-- Pointwise negative-part identity `piecewiseConstEncoder Z.negPart x = min (Z(x)) 0`. -/
theorem piecewiseConstEncoder_negPart (Z : PDNF m n) (x : ℝ) :
    piecewiseConstEncoder Z.negPart x = min (piecewiseConstEncoder Z x) 0 := by
  classical
  by_cases hmem : ∃ i : Fin n, ∃ j : Fin m, x ∈ subinterval m i j
  · rcases hmem with ⟨i, j, hx⟩; simp [piecewiseConstEncoder_apply_of_mem _ hx]
  · push Not at hmem; simp [piecewiseConstEncoder_apply_of_notMem _ hmem]

/-- Bochner integrability of the positive-part encoder `ω ↦ encoderLp (Ξ ω).posPart` under finite
first moments of the coordinate weights. -/
theorem integrable_encoderLp_posPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ξ : Ω → PDNF m n}
    (hmom : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ (Ξ ω).weights i j) P) :
    Integrable (fun ω ↦ encoderLp (Ξ ω).posPart) P :=
  integrable_encoderLp fun i j ↦ (hmom i j).sup (integrable_const (0 : ℝ))

/-- Bochner integrability of the negative-part encoder `ω ↦ encoderLp (Ξ ω).negPart` under finite
first moments of the coordinate weights. -/
theorem integrable_encoderLp_negPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ξ : Ω → PDNF m n}
    (hmom : ∀ i : Fin n, ∀ j : Fin m, Integrable (fun ω ↦ (Ξ ω).weights i j) P) :
    Integrable (fun ω ↦ encoderLp (Ξ ω).negPart) P :=
  integrable_encoderLp fun i j ↦ (hmom i j).inf (integrable_const (0 : ℝ))

end RandomWalkProcess

end Papers.arxiv_2603_11083
