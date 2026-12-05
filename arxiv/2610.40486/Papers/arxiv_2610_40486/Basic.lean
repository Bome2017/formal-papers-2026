module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Fang, Hao Huang, "Average pairwise
   Hamming distance of a subset in a hypercube", arXiv:2610.40486,
   https://arxiv.org/abs/2610.40486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Shared Hypercube Carriers, Average Hamming Distance, and Fourier Reduction

Core definitions and foundational identities for `arXiv:2610.40486v1`: average pairwise Hamming
distance on a subset of the Boolean hypercube $\{0, 1\}^n$ under the uniform product measure,
the subcube characterization via `Subcube`, level-$1$ Walsh–Fourier weight of the indicator
function, and the Xia–Fu / Fang–Huang reduction expressing average pairwise Hamming distance in
terms of level-$1$ Fourier weight.

## Main declarations

- `Papers.arxiv_2610_40486.avgHammingDist`: average pairwise Hamming distance of
  $\mathcal{F} \subseteq \{0, 1\}^n$ under the product of uniform measures on $\mathcal{F}$.
- `Papers.arxiv_2610_40486.avgHammingDist_subcube`: every $d$-dimensional subcube of
  $\{0, 1\}^n$ has average pairwise Hamming distance $d / 2$.
- `Papers.arxiv_2610_40486.indicatorReal`, `Papers.arxiv_2610_40486.levelOneFourierWeight`:
  real indicator function $1_{\mathcal{F}}$ and its level-$1$ Fourier weight
  $W_1[f] = \sum_{i} \widehat{f}(\{i\})^2$.
- `Papers.arxiv_2610_40486.IsSubcubeWithDim`: predicate identifying subsets of $\{0, 1\}^n$
  equal to the vertex set of a $d$-dimensional `Subcube`.
- `Papers.arxiv_2610_40486.avgHammingDist_eq_of_density_one_eighth`: Fourier reduction identity
  for subsets of density $1 / 8$.

## Source correspondence

- `main.tex` (`arXiv:2610.40486v1`):
  - Section 1 (`main.tex:71-74`): `avgHammingDist`, `avgHammingDist_subcube`, `minAvgHammingDist`.
  - Section 2 (`main.tex:88-96`, ): `indicatorReal`,
    `levelOneFourierWeight`, `avgHammingDist_eq_of_nonempty`,
    `avgHammingDist_eq_of_density_one_eighth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_40486

open CommunicationComplexity MeasureTheory ProbabilityTheory

section AverageHammingDistance

/-- Average pairwise Hamming distance $\mathbb{E}_{X, Y \sim \mathrm{Unif}(\mathcal{F})}
d_H(X, Y)$ of a finite subset $\mathcal{F} \subseteq \{0, 1\}^n$. -/
noncomputable def avgHammingDist {n : ℕ} (F : Finset (Fin n → Bool)) : ℝ :=
  ∫ p, (hammingDist p.1 p.2 : ℝ)
    ∂((Measure.uniformOfFinset F).prod (Measure.uniformOfFinset F))

/-- Definitional unfolding of `avgHammingDist`. -/
lemma avgHammingDist_def {n : ℕ} (F : Finset (Fin n → Bool)) :
    avgHammingDist F =
      ∫ p, (hammingDist p.1 p.2 : ℝ)
        ∂((Measure.uniformOfFinset F).prod (Measure.uniformOfFinset F)) := by
  unfold avgHammingDist
  rfl

/-- Average pairwise Hamming distance is non-negative. -/
lemma avgHammingDist_nonneg {n : ℕ} (F : Finset (Fin n → Bool)) : 0 ≤ avgHammingDist F := by
  rw [avgHammingDist_def]
  exact integral_nonneg fun p ↦ Nat.cast_nonneg _

/-- Expressing `avgHammingDist` using conditional uniform counting measure `uniformOn`. -/
lemma avgHammingDist_eq_integral_uniformOn {n : ℕ} (F : Finset (Fin n → Bool)) :
    avgHammingDist F =
      ∫ p, (hammingDist p.1 p.2 : ℝ)
        ∂((uniformOn (F : Set (Fin n → Bool))).prod (uniformOn (F : Set (Fin n → Bool)))) := by
  rw [avgHammingDist_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset]

private lemma isProbabilityMeasure_uniformOfFinset_of_nonempty {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact isProbabilityMeasure_uniformOn s.finite_toSet hs

private lemma integral_uniformOfFinset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α) (f : α → E) :
    ∫ x, f x ∂(Measure.uniformOfFinset s) = (s.card : ℝ)⁻¹ • ∑ x ∈ s, f x := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
  exact Finset.integral_uniformOn_finset s f

/-- Finite-sum formula for `avgHammingDist`:
$\mathbb{E}_{X, Y \sim \mathrm{Unif}(\mathcal{F})} d_H(X, Y) =
|\mathcal{F}|^{-2} \sum_{x \in \mathcal{F}} \sum_{y \in \mathcal{F}} d_H(x, y)$. -/
theorem avgHammingDist_eq_sum {n : ℕ} (F : Finset (Fin n → Bool)) :
    avgHammingDist F =
      ((F.card : ℝ) ^ 2)⁻¹ * ∑ x ∈ F, ∑ y ∈ F, (hammingDist x y : ℝ) := by
  rw [avgHammingDist_def]
  by_cases hF : F.Nonempty
  · have : IsProbabilityMeasure (Measure.uniformOfFinset F) :=
      isProbabilityMeasure_uniformOfFinset_of_nonempty hF
    have hint : Integrable (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ (hammingDist p.1 p.2 : ℝ))
        ((Measure.uniformOfFinset F).prod (Measure.uniformOfFinset F)) :=
      Integrable.of_finite
    rw [integral_prod _ hint]
    simp_rw [integral_uniformOfFinset, smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
    simp [Measure.uniformOfFinset]

/-- Minimum average pairwise Hamming distance $\beta(n, M)$ over all subsets of $\{0, 1\}^n$ of
size $M$ (returning $0$ when $M > 2^n$). -/
noncomputable def minAvgHammingDist (n M : ℕ) : ℝ :=
  sInf (avgHammingDist '' {F : Finset (Fin n → Bool) | F.card = M})

/-- Definitional unfolding of `minAvgHammingDist`. -/
lemma minAvgHammingDist_def (n M : ℕ) :
    minAvgHammingDist n M =
      sInf (avgHammingDist '' {F : Finset (Fin n → Bool) | F.card = M}) := by
  unfold minAvgHammingDist
  rfl

/-- Every subset $\mathcal{F} \subseteq \{0, 1\}^n$ of size $M$ has average pairwise Hamming
distance at least $\beta(n, M)$. -/
theorem minAvgHammingDist_le {n M : ℕ} {F : Finset (Fin n → Bool)} (hF : F.card = M) :
    minAvgHammingDist n M ≤ avgHammingDist F := by
  rw [minAvgHammingDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨F, hF, rfl⟩
  rintro _ ⟨G, _, rfl⟩
  exact avgHammingDist_nonneg G

end AverageHammingDistance

section IndicatorAndFourier

/-- Real-valued indicator function $1_{\mathcal{F}} : \{0, 1\}^n \to \mathbb{R}$ of a finite
subset $\mathcal{F} \subseteq \{0, 1\}^n$. -/
def indicatorReal {n : ℕ} (F : Finset (Hypercube n)) (x : Hypercube n) : ℝ :=
  if x ∈ F then 1 else 0

/-- Definitional unfolding of `indicatorReal`. -/
lemma indicatorReal_def {n : ℕ} (F : Finset (Hypercube n)) :
    indicatorReal F = fun x ↦ if x ∈ F then (1 : ℝ) else 0 := by
  unfold indicatorReal
  rfl

/-- Pointwise evaluation of `indicatorReal`. -/
@[simp, grind =]
lemma indicatorReal_apply {n : ℕ} (F : Finset (Hypercube n)) (x : Hypercube n) :
    indicatorReal F x = if x ∈ F then 1 else 0 := by
  unfold indicatorReal
  rfl

/-- Evaluation of `indicatorReal` on members of $\mathcal{F}$. -/
lemma indicatorReal_of_mem {n : ℕ} {F : Finset (Hypercube n)} {x : Hypercube n} (hx : x ∈ F) :
    indicatorReal F x = 1 := by
  simp [hx]

/-- Evaluation of `indicatorReal` outside $\mathcal{F}$. -/
lemma indicatorReal_of_notMem {n : ℕ} {F : Finset (Hypercube n)} {x : Hypercube n} (hx : x ∉ F) :
    indicatorReal F x = 0 := by
  simp [hx]

/-- Level-$1$ Walsh–Fourier weight $W_1[f] = \sum_{i = 1}^n \widehat{f}(\{i\})^2$ of a function
$f : \{0, 1\}^n \to \mathbb{R}$. -/
noncomputable def levelOneFourierWeight {n : ℕ} (f : Hypercube n → ℝ) : ℝ :=
  ∑ i : Fin n, (fourierCoeff f {i}) ^ 2

/-- Definitional unfolding of `levelOneFourierWeight`. -/
lemma levelOneFourierWeight_def {n : ℕ} (f : Hypercube n → ℝ) :
    levelOneFourierWeight f = ∑ i : Fin n, (fourierCoeff f {i}) ^ 2 := by
  unfold levelOneFourierWeight
  rfl

/-- Level-$1$ Fourier weight is non-negative. -/
lemma levelOneFourierWeight_nonneg {n : ℕ} (f : Hypercube n → ℝ) :
    0 ≤ levelOneFourierWeight f := by
  rw [levelOneFourierWeight_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expectation of `indicatorReal F` under the uniform hypercube measure equals $|F| / 2^n$. -/
theorem integral_indicatorReal_uniformBoolCubeMeasure {n : ℕ} (F : Finset (Hypercube n)) :
    ∫ x, indicatorReal F x ∂(uniformBoolCubeMeasure (Fin n)) = (F.card : ℝ) / (2 : ℝ) ^ n := by
  rw [integral_uniformBoolCubeMeasure, Fintype.card_fin, smul_eq_mul]
  have hsum : ∑ x : Hypercube n, indicatorReal F x = (F.card : ℝ) := by
    simp only [indicatorReal_apply, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hsum, div_eq_inv_mul]

/-- Singleton Fourier coefficient of `indicatorReal F`:
$\widehat{1_{\mathcal{F}}}(\{i\}) = 2^{-n} \sum_{x \in \mathcal{F}} (-1)^{x_i}$. -/
theorem fourierCoeff_singleton_indicatorReal {n : ℕ} (F : Finset (Hypercube n)) (i : Fin n) :
    fourierCoeff (indicatorReal F) {i} = ((2 : ℝ) ^ n)⁻¹ * ∑ x ∈ F, boolSign (x i) := by
  rw [fourierCoeff_def, walshCoeff_def]
  congr 1
  have hterm : ∀ x : Hypercube n,
      indicatorReal F x * walshChar {i} x = if x ∈ F then boolSign (x i) else 0 := by
    intro x
    rw [indicatorReal_apply, walshChar_singleton]
    split_ifs <;> simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Triangle-inequality bound $|\widehat{1_{\mathcal{F}}}(\{i\})| \le |\mathcal{F}| / 2^n$. -/
theorem abs_fourierCoeff_singleton_indicatorReal_le {n : ℕ} (F : Finset (Hypercube n))
    (i : Fin n) :
    |fourierCoeff (indicatorReal F) {i}| ≤ (F.card : ℝ) / (2 : ℝ) ^ n := by
  rw [fourierCoeff_singleton_indicatorReal, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc
    ((2 : ℝ) ^ n)⁻¹ * |∑ x ∈ F, boolSign (x i)|
        ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x ∈ F, |boolSign (x i)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ = (F.card : ℝ) / (2 : ℝ) ^ n := by
          simp [abs_boolSign, div_eq_inv_mul]

/-- Equivalent characterizations of density $1 / 8$ for $\mathcal{F} \subseteq \{0, 1\}^n$. -/
lemma density_one_eighth_iff_nat {n : ℕ} (F : Finset (Hypercube n)) :
    (F.card : ℝ) / (2 : ℝ) ^ n = 1 / 8 ↔ 8 * F.card = 2 ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [div_eq_div_iff h2 (by norm_num)]
  norm_cast
  omega

/-- Equivalent characterization of density $1 / 8$ via $|\mathcal{F}| = 2^{n - 3}$ and $n \ge 3$. -/
lemma density_one_eighth_iff_three_le {n : ℕ} (F : Finset (Hypercube n)) :
    8 * F.card = 2 ^ n ↔ 3 ≤ n ∧ F.card = 2 ^ (n - 3) := by
  constructor
  · intro h
    have hn : 3 ≤ n := by
      by_contra! hlt
      interval_cases n <;> omega
    refine ⟨hn, ?_⟩
    have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
      calc
        2 ^ n = 2 ^ (3 + (n - 3)) := by rw [Nat.add_sub_cancel' hn]
        _ = 8 * 2 ^ (n - 3) := by rw [pow_add]; norm_num
    omega
  · rintro ⟨hn, hcard⟩
    rw [hcard]
    calc
      8 * 2 ^ (n - 3) = 2 ^ 3 * 2 ^ (n - 3) := by norm_num
      _ = 2 ^ (3 + (n - 3)) := (pow_add 2 3 (n - 3)).symm
      _ = 2 ^ n := by rw [Nat.add_sub_cancel' hn]

/-- Density $1 / 8$ implies $\mathcal{F}$ is nonempty. -/
lemma nonempty_of_density_one_eighth {n : ℕ} {F : Finset (Hypercube n)} (hF : 8 * F.card = 2 ^ n) :
    F.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h0
  rw [h0, Finset.card_empty, mul_zero] at hF
  exact absurd hF.symm (by positivity)

end IndicatorAndFourier

section SubcubePredicate

/-- Predicate stating that $\mathcal{F} \subseteq \{0, 1\}^n$ is the vertex set of a
$d$-dimensional subcube `Subcube (Fin n)`. -/
def IsSubcubeWithDim {n : ℕ} (d : ℕ) (F : Finset (Fin n → Bool)) : Prop :=
  ∃ c : Subcube (Fin n), c.dim = d ∧ c.verts = (F : Set (Fin n → Bool))

/-- Definitional unfolding of `IsSubcubeWithDim`. -/
lemma isSubcubeWithDim_def {n : ℕ} (d : ℕ) (F : Finset (Fin n → Bool)) :
    IsSubcubeWithDim d F =
      (∃ c : Subcube (Fin n), c.dim = d ∧ c.verts = (F : Set (Fin n → Bool))) := by
  unfold IsSubcubeWithDim
  rfl

/-- Characterization of `IsSubcubeWithDim`. -/
@[simp, grind =]
lemma isSubcubeWithDim_iff {n : ℕ} (d : ℕ) (F : Finset (Fin n → Bool)) :
    IsSubcubeWithDim d F ↔
      ∃ c : Subcube (Fin n), c.dim = d ∧ c.verts = (F : Set (Fin n → Bool)) := by
  unfold IsSubcubeWithDim
  rfl

/-- A $d$-dimensional subcube of $\{0, 1\}^n$ has cardinality $2^d$. -/
theorem IsSubcubeWithDim.card_eq {n d : ℕ} {F : Finset (Fin n → Bool)}
    (hF : IsSubcubeWithDim d F) : F.card = 2 ^ d := by
  rcases hF with ⟨c, rfl, hc⟩
  have hfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hncard := hfin.ncard_verts
  rw [hc, Set.ncard_coe_finset] at hncard
  exact hncard

/-- Bit-pattern characterization of $d$-dimensional subcubes when $d \le n$. -/
theorem isSubcubeWithDim_iff_exists_fixed {n d : ℕ} (hd : d ≤ n) (F : Finset (Fin n → Bool)) :
    IsSubcubeWithDim d F ↔
      ∃ (Q : Finset (Fin n)) (b : Q → Bool),
        Q.card = n - d ∧ (F : Set (Fin n → Bool)) = {x : Fin n → Bool | ∀ i : Q, x i.1 = b i} :=
  PaperLib.Subcube.exists_dim_eq_and_verts_eq_iff hd (F : Set (Fin n → Bool))

private lemma card_filter_eq_half_of_subcube {n : ℕ} {c : Subcube (Fin n)}
    {F : Finset (Fin n → Bool)} (hF : c.verts = (F : Set (Fin n → Bool)))
    {i : Fin n} (hi : i ∈ (Subcube.isFiniteDim_of_finite c).freeFinset) (x : Fin n → Bool) :
    (∑ y ∈ F, if x i ≠ y i then (1 : ℝ) else 0) = (F.card : ℝ) / 2 := by
  have hflip_mem : ∀ y, y ∈ F → flipCoord i y ∈ F := by
    intro y hy
    rw [← Finset.mem_coe, ← hF, Subcube.mem_verts_iff] at hy ⊢
    intro j b hcj
    by_cases hji : j = i
    · subst hji
      rw [Subcube.mem_freeFinset_iff] at hi
      rw [hi] at hcj
      cases hcj
    · rw [flipCoord_ne hji]
      exact hy j b hcj
  have hsum_eq : (∑ y ∈ F, if x i ≠ y i then (1 : ℝ) else 0) =
      ∑ y ∈ F, if x i ≠ flipCoord i y i then (1 : ℝ) else 0 := by
    refine Finset.sum_bij (fun y _ ↦ flipCoord i y) hflip_mem ?_ ?_ ?_
    · intro y₁ _ y₂ _ h
      exact (flipCoordEquiv i).injective h
    · intro y hy
      refine ⟨flipCoord i y, hflip_mem y hy, flipCoord_flipCoord i y⟩
    · intro y _
      simp
  have hsum_add : (∑ y ∈ F, if x i ≠ y i then (1 : ℝ) else 0) +
      (∑ y ∈ F, if x i ≠ flipCoord i y i then (1 : ℝ) else 0) = (F.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ y : Fin n → Bool,
        (if x i ≠ y i then (1 : ℝ) else 0) + (if x i ≠ flipCoord i y i then (1 : ℝ) else 0) = 1 :=
      fun y ↦ by
        rw [flipCoord_same]
        cases x i <;> cases y i <;> norm_num
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Every $d$-dimensional subcube of $\{0, 1\}^n$ has average pairwise Hamming distance $d / 2$. -/
theorem avgHammingDist_subcube {n d : ℕ} {F : Finset (Fin n → Bool)}
    (hF : IsSubcubeWithDim d F) : avgHammingDist F = (d : ℝ) / 2 := by
  rcases hF with ⟨c, hdim, hc⟩
  have hfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  let S : Finset (Fin n) := hfin.freeFinset
  have hScard : S.card = d := hfin.card_freeFinset.trans hdim
  have hFcard : F.card = 2 ^ d := IsSubcubeWithDim.card_eq ⟨c, hdim, hc⟩
  have hFpos : (F.card : ℝ) ≠ 0 := by rw [hFcard]; positivity
  rw [avgHammingDist_eq_sum]
  have hhamm : ∀ x y : Fin n → Bool,
      (hammingDist x y : ℝ) = ∑ i : Fin n, if x i ≠ y i then (1 : ℝ) else 0 := fun x y ↦ by
    simp [hammingDist, Finset.card_filter]
  simp_rw [hhamm]
  have hswap : (∑ x ∈ F, ∑ y ∈ F, ∑ i : Fin n, if x i ≠ y i then (1 : ℝ) else 0) =
      ∑ i : Fin n, ∑ x ∈ F, ∑ y ∈ F, if x i ≠ y i then (1 : ℝ) else 0 := by
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  have hcoord : ∀ i : Fin n,
      (∑ x ∈ F, ∑ y ∈ F, if x i ≠ y i then (1 : ℝ) else 0) =
        if i ∈ S then (F.card : ℝ) ^ 2 / 2 else 0 := by
    intro i
    split_ifs with hi
    · have hin : ∀ x ∈ F,
          (∑ y ∈ F, if x i ≠ y i then (1 : ℝ) else 0) = (F.card : ℝ) / 2 :=
        fun x _ ↦ card_filter_eq_half_of_subcube hc hi x
      rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
      ring
    · refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
      have hcnot : c i ≠ none := by simpa [S, Subcube.mem_freeFinset_iff] using hi
      cases hci : c i with
      | none => exact absurd hci hcnot
      | some b =>
        have hx' : x ∈ c.verts := hc ▸ Finset.mem_coe.mpr hx
        have hy' : y ∈ c.verts := hc ▸ Finset.mem_coe.mpr hy
        have hxi : x i = b := Subcube.mem_verts_iff.mp hx' i b hci
        have hyi : y i = b := Subcube.mem_verts_iff.mp hy' i b hci
        simp [hxi, hyi]
  simp_rw [hcoord, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hScard]
  field_simp [hFpos]

end SubcubePredicate

section FourierReduction

private lemma ite_ne_eq_boolSign (a b : Bool) :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - boolSign a * boolSign b) / 2 := by
  cases a <;> cases b <;> norm_num

/-- General Xia–Fu Fourier identity relating average pairwise Hamming distance of any nonempty
subset $\mathcal{F} \subseteq \{0, 1\}^n$ to its level-$1$ Fourier weight:
$\mathbb{E}_{X, Y \sim \mathrm{Unif}(\mathcal{F})} d_H(X, Y) =
\frac{n}{2} - \frac{1}{2}\left(\frac{2^n}{|\mathcal{F}|}\right)^2 W_1[1_{\mathcal{F}}]$. -/
theorem avgHammingDist_eq_of_nonempty {n : ℕ} {F : Finset (Hypercube n)} (hF : F.Nonempty) :
    avgHammingDist F =
      (n : ℝ) / 2 -
        (1 / 2 : ℝ) * (((2 : ℝ) ^ n / (F.card : ℝ)) ^ 2) *
          levelOneFourierWeight (indicatorReal F) := by
  have hFpos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
  rw [avgHammingDist_eq_sum]
  have hhamm : ∀ x y : Hypercube n,
      (hammingDist x y : ℝ) =
        ∑ i : Fin n, (1 - boolSign (x i) * boolSign (y i)) / 2 := fun x y ↦ by
    simp only [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using ite_ne_eq_boolSign (x i) (y i)
  simp_rw [hhamm]
  have hswap : (∑ x ∈ F, ∑ y ∈ F, ∑ i : Fin n, (1 - boolSign (x i) * boolSign (y i)) / 2) =
      ∑ i : Fin n, ∑ x ∈ F, ∑ y ∈ F, (1 - boolSign (x i) * boolSign (y i)) / 2 := by
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  have hcoord : ∀ i : Fin n,
      (∑ x ∈ F, ∑ y ∈ F, (1 - boolSign (x i) * boolSign (y i)) / 2) =
        (F.card : ℝ) ^ 2 / 2 -
          (1 / 2 : ℝ) * ((2 : ℝ) ^ n * fourierCoeff (indicatorReal F) {i}) ^ 2 := by
    intro i
    have hcoeff : (2 : ℝ) ^ n * fourierCoeff (indicatorReal F) {i} = ∑ x ∈ F, boolSign (x i) := by
      rw [fourierCoeff_singleton_indicatorReal, mul_inv_cancel_left₀ (by positivity)]
    rw [hcoeff]
    simp_rw [sub_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hprod' : (∑ x ∈ F, ∑ y ∈ F, boolSign (x i) * boolSign (y i) / 2) =
        (1 / 2 : ℝ) * (∑ x ∈ F, boolSign (x i)) ^ 2 := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hprod']
    ring
  have hsum_coord :
      (∑ i : Fin n, ∑ x ∈ F, ∑ y ∈ F, (1 - boolSign (x i) * boolSign (y i)) / 2) =
        (n : ℝ) * (F.card : ℝ) ^ 2 / 2 -
          (1 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ 2 * levelOneFourierWeight (indicatorReal F) := by
    simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, levelOneFourierWeight_def]
    congr 1
    · ring
    · simp_rw [mul_pow, ← Finset.mul_sum]
      ring
  rw [hsum_coord]
  field_simp [hFpos]

/-- **Fourier Reduction Lemma**: for $\mathcal{F} \subseteq \{0, 1\}^n$ with density $1 / 8$,
$\mathbb{E}_{X, Y \sim \mathrm{Unif}(\mathcal{F})} d_H(X, Y) =
\frac{n}{2} - 32 \sum_{i = 1}^n \widehat{f}(\{i\})^2$. -/
theorem avgHammingDist_eq_of_density_one_eighth {n : ℕ} {F : Finset (Hypercube n)}
    (hF : 8 * F.card = 2 ^ n) :
    avgHammingDist F = (n : ℝ) / 2 - 32 * levelOneFourierWeight (indicatorReal F) := by
  have hne : F.Nonempty := nonempty_of_density_one_eighth hF
  have hratio : (2 : ℝ) ^ n / (F.card : ℝ) = 8 := by
    have hFpos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
    have hcast : (8 : ℝ) * (F.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hF
    field_simp [hFpos]
    linarith
  rw [avgHammingDist_eq_of_nonempty hne, hratio]
  ring

end FourierReduction

end Papers.arxiv_2610_40486
