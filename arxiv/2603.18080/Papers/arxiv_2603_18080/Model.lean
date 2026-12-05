module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Shuffle Model, Pure Local Differential Privacy, and Privacy Curves

This module formalizes Section 2 of Alex Shvets, *"Growing Alphabets in Canonical Shuffle
Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`):

1. **Probability simplex and pure LDP channels**: probability simplex $\Delta_d$ (`SimplexSet`),
   $\varepsilon_0$-locally differentially private discrete Markov channels (`IsLDP`), common
   support preservation (`HasFullSupport`, `common_support_of_isLDP`),
   pairwise likelihood ratios $w_{ab,d}(y) = W_d(y \mid b) / W_d(y \mid a)$ (`pairwiseLR`), and
   pairwise / worst-case Pearson $\chi^2$ divergences (`pairwiseChiSq`, `maxPairwiseChiSq`).
2. **Canonical neighboring shuffle experiments and privacy curves**: $n$-user output histograms
   (`ValidHist`, `tupleToHist`), null and single-user-changed alternative tuple and histogram laws
   (`nullTupleDist`, `altTupleDistAt`, `nullHistDist`, `altHistDist`), and one-sided, two-sided,
   and Gaussian differential privacy curves (`oneSidedPrivacyCurve`, `twoSidedPrivacyCurve`,
   `stdNormalCdf`, `gdpPrivacyCurve`).

## Main declarations

- `Papers.arxiv_2603_18080.SimplexSet`, `Papers.arxiv_2603_18080.IsLDP`,
  `Papers.arxiv_2603_18080.HasFullSupport`, `Papers.arxiv_2603_18080.HasCommonSupport`,
  `Papers.arxiv_2603_18080.common_support_of_isLDP`
- `Papers.arxiv_2603_18080.pairwiseLR`, `Papers.arxiv_2603_18080.pairwiseChiSq`,
  `Papers.arxiv_2603_18080.maxPairwiseChiSq`
- `Papers.arxiv_2603_18080.ValidHist`, `Papers.arxiv_2603_18080.tupleToHist`,
  `Papers.arxiv_2603_18080.nullHistDist`, `Papers.arxiv_2603_18080.altHistDist`
- `Papers.arxiv_2603_18080.oneSidedPrivacyCurve`,
  `Papers.arxiv_2603_18080.twoSidedPrivacyCurve`,
  `Papers.arxiv_2603_18080.gdpPrivacyCurve`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 2 (Definition 2.1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Section 2: Model, Local Differential Privacy, Common Support, and Pairwise Divergences -/

section ModelAndNotation

variable {X Y : Type*}

/-- The probability simplex $\Delta_d = \{\theta \in [0, 1]^d : \sum_{x=1}^d \theta_x = 1\}$ on a
finite alphabet $X$. -/
def SimplexSet [Fintype X] : Set (X → ℝ) :=
  {θ | (∀ x, 0 ≤ θ x) ∧ ∑ x : X, θ x = 1}

/-- Unfolding formula for `SimplexSet`. -/
lemma simplexSet_def [Fintype X] :
    (SimplexSet : Set (X → ℝ)) = {θ | (∀ x, 0 ≤ θ x) ∧ ∑ x : X, θ x = 1} := by
  rfl

/-- Membership in `SimplexSet` is equivalent to `ProbabilityTheory.IsProbDist`. -/
@[simp, grind =]
lemma mem_simplexSet_iff [Fintype X] {θ : X → ℝ} :
    θ ∈ SimplexSet ↔ IsProbDist θ := by
  rw [simplexSet_def, isProbDist_iff]
  rfl

/-- A channel $W : X \to Y \to \mathbb{R}$ is $\varepsilon_0$-locally differentially private
(`IsLDP`) if it is a discrete Markov kernel and satisfies $W(x, y) \le e^{\varepsilon_0} W(x', y)$
for all inputs $x, x' \in X$ and outputs $y \in Y$ (Definition 2.1). -/
def IsLDP [Fintype Y] (W : X → Y → ℝ) (ε₀ : ℝ) : Prop :=
  IsDiscreteMarkovKernel W ∧ ∀ x x' : X, ∀ y : Y, W x y ≤ Real.exp ε₀ * W x' y

/-- Unfolding formula for `IsLDP`. -/
lemma isLDP_def [Fintype Y] (W : X → Y → ℝ) (ε₀ : ℝ) :
    IsLDP W ε₀ =
      (IsDiscreteMarkovKernel W ∧ ∀ x x' : X, ∀ y : Y, W x y ≤ Real.exp ε₀ * W x' y) := by
  rfl

/-- Characterization of `IsLDP` via `IsDiscreteMarkovKernel` and pointwise likelihood-ratio
bounds. -/
@[simp, grind =]
lemma isLDP_iff [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} :
    IsLDP W ε₀ ↔ IsDiscreteMarkovKernel W ∧ ∀ x x' : X, ∀ y : Y, W x y ≤ Real.exp ε₀ * W x' y := by
  rfl

/-- Equivalence between `IsLDP` and `InformationTheory.IsPureDP` with the universal adjacency
relation `fun _ _ ↦ True`. -/
lemma isLDP_iff_isPureDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} :
    IsLDP W ε₀ ↔ IsDiscreteMarkovKernel W ∧ IsPureDP (fun _ _ : X ↦ True) W ε₀ := by
  rw [isLDP_iff, isPureDP_iff_pointwise]
  simp

/-- Extract the discrete Markov kernel property from `IsLDP`. -/
lemma IsLDP.isDiscreteMarkovKernel [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) :
    IsDiscreteMarkovKernel W := by
  exact hW.1

/-- Extract the pointwise bound $W(x, y) \le e^{\varepsilon_0} W(x', y)$ from `IsLDP`. -/
lemma IsLDP.le_exp_mul [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀)
    (x x' : X) (y : Y) : W x y ≤ Real.exp ε₀ * W x' y := by
  exact hW.2 x x' y

/-- **Common support under pure LDP** (Lemma 2.2): if $W$ is
$\varepsilon_0$-LDP, then for each output symbol $y \in Y$, either $W(x, y) = 0$ for every input
$x \in X$, or $W(x, y) > 0$ for every input $x \in X$. -/
theorem common_support_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (y : Y) :
    (∀ x : X, W x y = 0) ∨ (∀ x : X, 0 < W x y) := by
  by_cases hzero : ∃ x₀ : X, W x₀ y = 0
  · refine Or.inl fun x ↦ ?_
    rcases hzero with ⟨x₀, hx₀⟩
    have hle : W x y ≤ Real.exp ε₀ * W x₀ y := hW.le_exp_mul x x₀ y
    rw [hx₀, mul_zero] at hle
    exact le_antisymm hle (hW.1.nonneg x y)
  · push Not at hzero
    refine Or.inr fun x ↦ lt_of_le_of_ne (hW.1.nonneg x y) (hzero x).symm

/-- A channel $W : X \to Y \to \mathbb{R}$ has full support (after discarding common-zero outputs)
if $W(x, y) > 0$ for all $x \in X$ and $y \in Y$. -/
def HasFullSupport (W : X → Y → ℝ) : Prop :=
  ∀ x : X, ∀ y : Y, 0 < W x y

/-- Unfolding formula for `HasFullSupport`. -/
lemma hasFullSupport_def (W : X → Y → ℝ) :
    HasFullSupport W = ∀ x : X, ∀ y : Y, 0 < W x y := by
  rfl

/-- Extract pointwise strict positivity from `HasFullSupport`. -/
lemma HasFullSupport.apply {W : X → Y → ℝ} (hpos : HasFullSupport W) (x : X) (y : Y) :
    0 < W x y := by
  exact hpos x y

/-- Pointwise characterization of `HasFullSupport`. -/
@[simp, grind =]
lemma hasFullSupport_iff {W : X → Y → ℝ} :
    HasFullSupport W ↔ ∀ x : X, ∀ y : Y, 0 < W x y := by
  rfl

/-- Under `HasFullSupport`, `IsLDP W ε₀` is equivalent to the ratio condition
$\max_{x, x', y} W(x, y) / W(x', y) \le e^{\varepsilon_0}$ of Definition 2.1. -/
theorem isLDP_iff_div_le_exp [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} (hpos : HasFullSupport W) :
    IsLDP W ε₀ ↔
      IsDiscreteMarkovKernel W ∧ ∀ x x' : X, ∀ y : Y, W x y / W x' y ≤ Real.exp ε₀ := by
  rw [isLDP_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun x' ↦
    forall_congr' fun y ↦ ?_
  rw [div_le_iff₀ (hpos x' y)]

/-- For an $\varepsilon_0$-LDP channel on a nonempty finite input alphabet $X$, `HasFullSupport W`
holds if and only if every output symbol $y \in Y$ has strictly positive row sum
$\sum_{x \in X} W(x, y) > 0$. -/
theorem hasFullSupport_iff_sum_pos_of_isLDP [Fintype X] [Nonempty X] [Fintype Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) :
    HasFullSupport W ↔ ∀ y : Y, 0 < ∑ x : X, W x y := by
  refine ⟨fun h y ↦ Finset.sum_pos (fun x _ ↦ h x y) Finset.univ_nonempty, fun h x y ↦ ?_⟩
  rcases common_support_of_isLDP hW y with hzero | hpos
  · exfalso
    have hsum : ∑ x' : X, W x' y = 0 := Finset.sum_eq_zero fun x' _ ↦ hzero x'
    linarith [h y]
  · exact hpos x

/-- Common row support: if row $b$ assigns nonzero mass to $y$, then every row $a$ assigns
nonzero mass to $y$. Unlike `HasFullSupport`, this allows common-zero outputs across all rows. -/
def HasCommonSupport (W : X → Y → ℝ) : Prop :=
  ∀ a b : X, ∀ y : Y, W b y ≠ 0 → W a y ≠ 0

/-- Unfolding formula for `HasCommonSupport`. -/
lemma hasCommonSupport_def (W : X → Y → ℝ) :
    HasCommonSupport W = ∀ a b : X, ∀ y : Y, W b y ≠ 0 → W a y ≠ 0 := by
  rfl

/-- Pointwise characterization of `HasCommonSupport`. -/
@[simp, grind =]
lemma hasCommonSupport_iff {W : X → Y → ℝ} :
    HasCommonSupport W ↔ ∀ a b : X, ∀ y : Y, W b y ≠ 0 → W a y ≠ 0 := by
  rfl

/-- Every `HasFullSupport` channel satisfies `HasCommonSupport`. -/
lemma HasFullSupport.hasCommonSupport {W : X → Y → ℝ} (h : HasFullSupport W) :
    HasCommonSupport W :=
  fun a _ y _ ↦ (h a y).ne'

/-- Every $\varepsilon_0$-LDP channel satisfies `HasCommonSupport`. -/
lemma IsLDP.hasCommonSupport [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) :
    HasCommonSupport W := by
  intro a b y hby
  rcases common_support_of_isLDP hW y with hzero | hpos
  · exact absurd (hzero b) hby
  · exact (hpos a).ne'

/-- An $\varepsilon_0$-LDP channel on nonempty finite alphabets with full support satisfies
$0 \le \varepsilon_0$. -/
lemma nonneg_of_isLDP [Nonempty X] [Fintype Y] [Nonempty Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) : 0 ≤ ε₀ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h1 : W x y ≤ Real.exp ε₀ * W x y := hW.le_exp_mul x x y
  have hexp : 1 ≤ Real.exp ε₀ := le_of_mul_le_mul_right (by simpa using h1) (hpos x y)
  exact Real.one_le_exp_iff.mp hexp

/-- The pairwise likelihood-ratio function $w_{ab}(y) := W(b, y) / W(a, y)$ for inputs $a, b \in X$
and output $y \in Y$. -/
noncomputable def pairwiseLR (W : X → Y → ℝ) (a b : X) (y : Y) : ℝ :=
  W b y / W a y

/-- Unfolding formula for `pairwiseLR`. -/
lemma pairwiseLR_def (W : X → Y → ℝ) (a b : X) (y : Y) :
    pairwiseLR W a b y = W b y / W a y := by
  rfl

/-- Pointwise evaluation of `pairwiseLR`. -/
@[simp, grind =]
lemma pairwiseLR_apply (W : X → Y → ℝ) (a b : X) (y : Y) :
    pairwiseLR W a b y = W b y / W a y := by
  rfl

/-- Under `HasFullSupport`, `pairwiseLR W a b y > 0`. -/
lemma pairwiseLR_pos {W : X → Y → ℝ} (hpos : HasFullSupport W) (a b : X) (y : Y) :
    0 < pairwiseLR W a b y :=
  div_pos (hpos b y) (hpos a y)

/-- Under $\varepsilon_0$-LDP and full support, $e^{-\varepsilon_0} \le w_{ab}(y) \le
e^{\varepsilon_0}$ for every $y \in Y$. -/
theorem pairwiseLR_mem_Icc_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) (y : Y) :
    pairwiseLR W a b y ∈ Set.Icc (Real.exp (-ε₀)) (Real.exp ε₀) := by
  refine ⟨?_, ?_⟩
  · rw [pairwiseLR_apply, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos ε₀) (hpos a y)]
    simpa [mul_comm] using hW.le_exp_mul a b y
  · rw [pairwiseLR_apply, div_le_iff₀ (hpos a y)]
    exact hW.le_exp_mul b a y

/-- Under the null row $P^a = W(a, \cdot)$, the pairwise likelihood ratio has unit expectation:
$\mathbb{E}_{P^a}[w_{ab}(Y)] = \sum_{y \in Y} W(a, y) w_{ab}(y) = 1$. -/
theorem sum_mul_pairwiseLR [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (a b : X) :
    ∑ y : Y, W a y * pairwiseLR W a b y = 1 := by
  have hcongr : ∑ y : Y, W a y * pairwiseLR W a b y = ∑ y : Y, W b y :=
    Finset.sum_congr rfl fun y _ ↦ by rw [pairwiseLR_apply, mul_div_cancel₀ _ (hpos a y).ne']
  rw [hcongr, hW.sum_eq_one b]

/-- The pairwise Pearson chi-square divergence
$I_0(W, a, b) := \chi^2(W(b, \cdot) \,\|\, W(a, \cdot)) =
\sum_{y \in Y} \frac{(W(b, y) - W(a, y))^2}{W(a, y)}$. -/
noncomputable def pairwiseChiSq [Fintype Y] (W : X → Y → ℝ) (a b : X) : ℝ :=
  ∑ y : Y, (W b y - W a y) ^ 2 / W a y

/-- Unfolding formula for `pairwiseChiSq`. -/
lemma pairwiseChiSq_def [Fintype Y] (W : X → Y → ℝ) (a b : X) :
    pairwiseChiSq W a b = ∑ y : Y, (W b y - W a y) ^ 2 / W a y := by
  rfl

/-- Diagonal evaluation `pairwiseChiSq W a a = 0`. -/
@[simp, grind =]
lemma pairwiseChiSq_self [Fintype Y] (W : X → Y → ℝ) (a : X) :
    pairwiseChiSq W a a = 0 := by
  simp [pairwiseChiSq_def]

/-- Nonnegativity of `pairwiseChiSq` for any discrete Markov kernel. -/
lemma pairwiseChiSq_nonneg [Fintype Y] {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) (a b : X) :
    0 ≤ pairwiseChiSq W a b :=
  Finset.sum_nonneg fun y _ ↦ div_nonneg (sq_nonneg _) (hW.nonneg a y)

/-- Likelihood-ratio second-moment representation of the pairwise chi-square divergence:
$I_0(W, a, b) = \mathbb{E}_{P^a}[(w_{ab}(Y) - 1)^2] = \sum_{y \in Y} W(a, y) (w_{ab}(y) - 1)^2$. -/
theorem pairwiseChiSq_eq_sum_mul_sq_sub_one [Fintype Y] {W : X → Y → ℝ}
    (hpos : HasFullSupport W) (a b : X) :
    pairwiseChiSq W a b = ∑ y : Y, W a y * (pairwiseLR W a b y - 1) ^ 2 := by
  rw [pairwiseChiSq_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hay : W a y ≠ 0 := (hpos a y).ne'
  rw [pairwiseLR_apply]
  field_simp

/-- Variance representation of the pairwise chi-square divergence:
$I_0(W, a, b) = \mathrm{Var}_{P^a}(w_{ab}(Y))$ because $\mathbb{E}_{P^a}[w_{ab}(Y)] = 1$. -/
theorem pairwiseChiSq_eq_finset_variance [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (a b : X) :
    pairwiseChiSq W a b =
      ∑ y : Y, W a y * (pairwiseLR W a b y - ∑ z : Y, W a z * pairwiseLR W a b z) ^ 2 := by
  rw [sum_mul_pairwiseLR hW hpos a b, pairwiseChiSq_eq_sum_mul_sq_sub_one hpos a b]

/-- Second raw moment identity $\sum_{y \in Y} W(a, y) w_{ab}(y)^2 = 1 + I_0(W, a, b)$. -/
theorem sum_mul_pairwiseLR_sq_eq_one_add_pairwiseChiSq [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (a b : X) :
    ∑ y : Y, W a y * pairwiseLR W a b y ^ 2 = 1 + pairwiseChiSq W a b := by
  rw [pairwiseChiSq_eq_sum_mul_sq_sub_one hpos a b]
  have hexpand : ∑ y : Y, W a y * (pairwiseLR W a b y - 1) ^ 2 =
      (∑ y : Y, W a y * pairwiseLR W a b y ^ 2) -
        2 * (∑ y : Y, W a y * pairwiseLR W a b y) + ∑ y : Y, W a y := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hexpand, sum_mul_pairwiseLR hW hpos a b, hW.sum_eq_one a]
  ring

/-- Mean of $w_{ab}(Y) - 1$ under the alternative row $P^b = W(b, \cdot)$ equals $I_0(W, a, b)$
(Equation `\label{eq:special-mean}`). -/
theorem sum_alt_mul_pairwiseLR_sub_one [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (hpos : HasFullSupport W) (a b : X) :
    ∑ y : Y, W b y * (pairwiseLR W a b y - 1) = pairwiseChiSq W a b := by
  rw [pairwiseChiSq_eq_sum_mul_sq_sub_one hpos a b]
  have h1 : ∑ y : Y, W b y * (pairwiseLR W a b y - 1) =
      ∑ y : Y, W a y * pairwiseLR W a b y * (pairwiseLR W a b y - 1) :=
    Finset.sum_congr rfl fun y _ ↦ by rw [pairwiseLR_apply, mul_div_cancel₀ _ (hpos a y).ne']
  have h2 : ∑ y : Y, W a y * (pairwiseLR W a b y - 1) ^ 2 =
      ∑ y : Y, W a y * pairwiseLR W a b y * (pairwiseLR W a b y - 1) -
        ((∑ y : Y, W a y * pairwiseLR W a b y) - ∑ y : Y, W a y) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h1, h2, sum_mul_pairwiseLR hW hpos a b, hW.sum_eq_one a, sub_self, sub_zero]

/-- Worst-case pairwise chi-square divergence
$I^\star(W) = \chi_\ast(W) := \max_{a \neq b} I_0(W, a, b)$. -/
noncomputable def maxPairwiseChiSq [Fintype Y] (W : X → Y → ℝ) : ℝ :=
  sSup {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b}

/-- Unfolding formula for `maxPairwiseChiSq`. -/
lemma maxPairwiseChiSq_def [Fintype Y] (W : X → Y → ℝ) :
    maxPairwiseChiSq W = sSup {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b} := by
  rfl

private lemma bddAbove_pairwiseChiSq_set [Finite X] [Fintype Y] (W : X → Y → ℝ) :
    BddAbove {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hsub : {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b} ⊆
      ((Finset.univ ×ˢ Finset.univ).image fun p : X × X ↦ pairwiseChiSq W p.1 p.2 : Set ℝ) := by
    rintro c ⟨a, b, -, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
  exact (Finset.bddAbove _).mono hsub

private lemma nonempty_pairwiseChiSq_set [Nontrivial X] [Fintype Y] (W : X → Y → ℝ) :
    {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b}.Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact ⟨pairwiseChiSq W a b, a, b, hab, rfl⟩

/-- Every distinct pair $a \neq b$ has $I_0(W, a, b) \le I^\star(W)$. -/
theorem pairwiseChiSq_le_maxPairwiseChiSq [Finite X] [Fintype Y] (W : X → Y → ℝ)
    {a b : X} (hab : a ≠ b) :
    pairwiseChiSq W a b ≤ maxPairwiseChiSq W :=
  le_csSup (bddAbove_pairwiseChiSq_set W) ⟨a, b, hab, rfl⟩

/-- On a nontrivial finite input alphabet $X$, `maxPairwiseChiSq W ≤ B` holds if and only if
`pairwiseChiSq W a b ≤ B` for all $a \neq b$. -/
theorem maxPairwiseChiSq_le_iff [Finite X] [Nontrivial X] [Fintype Y]
    {W : X → Y → ℝ} {B : ℝ} :
    maxPairwiseChiSq W ≤ B ↔ ∀ a b : X, a ≠ b → pairwiseChiSq W a b ≤ B := by
  refine ⟨fun h a b hab ↦ (pairwiseChiSq_le_maxPairwiseChiSq W hab).trans h, fun h ↦ ?_⟩
  refine csSup_le (nonempty_pairwiseChiSq_set W) ?_
  rintro c ⟨a, b, hab, rfl⟩
  exact h a b hab

/-- Nonnegativity of `maxPairwiseChiSq` on a nontrivial finite input alphabet. -/
lemma maxPairwiseChiSq_nonneg [Finite X] [Nontrivial X] [Fintype Y]
    {W : X → Y → ℝ} (hW : IsDiscreteMarkovKernel W) :
    0 ≤ maxPairwiseChiSq W := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact (pairwiseChiSq_nonneg hW a b).trans (pairwiseChiSq_le_maxPairwiseChiSq W hab)

/-- Attainment of `maxPairwiseChiSq W` by some distinct pair $a \neq b$ on a nontrivial finite
input alphabet $X$. -/
theorem exists_eq_maxPairwiseChiSq [Finite X] [Nontrivial X] [Fintype Y] (W : X → Y → ℝ) :
    ∃ a b : X, a ≠ b ∧ pairwiseChiSq W a b = maxPairwiseChiSq W := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let S : Finset (X × X) := (Finset.univ ×ˢ Finset.univ).filter fun p : X × X ↦ p.1 ≠ p.2
  have hS_ne : S.Nonempty :=
    let ⟨a, b, hab⟩ := exists_pair_ne X
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  let T : Finset ℝ := S.image fun p : X × X ↦ pairwiseChiSq W p.1 p.2
  have hT_ne : T.Nonempty := hS_ne.image _
  have hset : {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b} = (T : Set ℝ) := by
    ext c; simp [T, S, eq_comm]
  have hsup : sSup (T : Set ℝ) = T.max' hT_ne :=
    le_antisymm (csSup_le hT_ne fun c hc ↦ T.le_max' c hc)
      (le_csSup (Finset.bddAbove T) (T.max'_mem hT_ne))
  have hmem : maxPairwiseChiSq W ∈ {c : ℝ | ∃ a b : X, a ≠ b ∧ c = pairwiseChiSq W a b} := by
    rw [maxPairwiseChiSq_def, hset, hsup]; exact Finset.mem_coe.mpr (T.max'_mem hT_ne)
  rcases hmem with ⟨a, b, hab, heq⟩
  exact ⟨a, b, hab, heq.symm⟩

end ModelAndNotation

/-! ### Canonical Neighboring Shuffle Histograms and Privacy Curves -/

section HistogramsAndPrivacyCurves

variable {X Y Ω : Type*}

/-- The space `ValidHist n` of $n$-user histograms $N : Y \to \mathbb{N}$ satisfying
$\sum_{y \in Y} N_y = n$. -/
def ValidHist [Fintype Y] (n : ℕ) : Type _ :=
  {N : Y → ℕ // ∑ y : Y, N y = n}

/-- Two histograms in `ValidHist n` are equal if and only if all their counts agree. -/
@[ext]
lemma ValidHist.ext [Fintype Y] {n : ℕ} {N₁ N₂ : ValidHist (Y := Y) n}
    (h : ∀ y : Y, N₁.1 y = N₂.1 y) : N₁ = N₂ :=
  Subtype.ext (funext h)

/-- Decidable equality on `ValidHist n` induced from finite coordinate equality on `Y → ℕ`. -/
scoped instance instDecidableEqValidHist [Fintype Y] (n : ℕ) :
    DecidableEq (ValidHist (Y := Y) n) :=
  fun N₁ N₂ ↦ decidable_of_iff (∀ y : Y, N₁.1 y = N₂.1 y)
    ⟨fun h ↦ ValidHist.ext h, fun h _ ↦ h ▸ rfl⟩

/-- Finiteness of the space `ValidHist n` of $n$-user histograms on a finite alphabet $Y$, via its
injection into `Y → Fin (n + 1)`. -/
noncomputable scoped instance instFintypeValidHist [Fintype Y] (n : ℕ) :
    Fintype (ValidHist (Y := Y) n) := by
  classical
  refine Fintype.ofInjective
    (fun N : ValidHist (Y := Y) n ↦ fun y : Y ↦
      (⟨N.1 y, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans N.2.le)⟩ :
        Fin (n + 1)))
    fun N₁ N₂ h ↦ ValidHist.ext fun y ↦ Fin.ext_iff.mp (congr_fun h y)

/-- Count of occurrences of output symbol $z \in Y$ in an $n$-user output tuple
$y : \mathrm{Fin}\,n \to Y$. -/
def histOfTuple [DecidableEq Y] {n : ℕ} (y : Fin n → Y) (z : Y) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ y i = z).card

/-- Unfolding formula for `histOfTuple`. -/
lemma histOfTuple_def [DecidableEq Y] {n : ℕ} (y : Fin n → Y) (z : Y) :
    histOfTuple y z = (Finset.univ.filter fun i : Fin n ↦ y i = z).card := by
  rfl

/-- The histogram counts of any tuple $y : \mathrm{Fin}\,n \to Y$ sum to $n$. -/
lemma sum_histOfTuple [Fintype Y] [DecidableEq Y] {n : ℕ} (y : Fin n → Y) :
    ∑ z : Y, histOfTuple y z = n := by
  simp only [histOfTuple]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := y) (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset Y))
    (fun i _ ↦ Finset.mem_univ (y i))
  simpa using h.symm

/-- The shuffle histogram map sending an $n$-tuple $y : \mathrm{Fin}\,n \to Y$ to its released
histogram $N \in \mathrm{ValidHist}\,n$. -/
def tupleToHist [Fintype Y] [DecidableEq Y] {n : ℕ} (y : Fin n → Y) : ValidHist (Y := Y) n :=
  ⟨histOfTuple y, sum_histOfTuple y⟩

/-- Unfolding formula for `tupleToHist`. -/
lemma tupleToHist_def [Fintype Y] [DecidableEq Y] {n : ℕ} (y : Fin n → Y) :
    tupleToHist y = ⟨histOfTuple y, sum_histOfTuple y⟩ := by
  rfl

/-- Coordinatewise evaluation of `tupleToHist y`. -/
@[simp, grind =]
lemma tupleToHist_apply [Fintype Y] [DecidableEq Y] {n : ℕ} (y : Fin n → Y) (z : Y) :
    (tupleToHist y).1 z = histOfTuple y z := by
  rfl

/-- Permuting the user indices of a tuple preserves its released histogram. -/
@[simp, grind =]
lemma tupleToHist_comp_perm [Fintype Y] [DecidableEq Y] {n : ℕ}
    (y : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    tupleToHist (y ∘ σ) = tupleToHist y := by
  ext z
  simp only [tupleToHist, histOfTuple, Function.comp_apply]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simpa using hi)
    (fun i₁ _ i₂ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)

/-- Summing a function $g : Y \to \mathbb{R}$ over a tuple $y : \mathrm{Fin}\,n \to Y$ equals
summing $N_z g(z)$ over the histogram $N = \mathrm{tupleToHist}(y)$. -/
lemma sum_tuple_eq_sum_tupleToHist [Fintype Y] [DecidableEq Y] {n : ℕ}
    (y : Fin n → Y) (g : Y → ℝ) :
    ∑ i : Fin n, g (y i) = ∑ z : Y, ((tupleToHist y).1 z : ℝ) * g z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i = z), g (y i) =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ y i = z), g z :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Null $n$-tuple distribution under which all $n$ users hold input $a$ and draw independent
outputs from $W(a, \cdot)$. -/
def nullTupleDist (W : X → Y → ℝ) (a : X) (n : ℕ) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, W a (y i)

/-- Unfolding formula for `nullTupleDist`. -/
lemma nullTupleDist_def (W : X → Y → ℝ) (a : X) (n : ℕ) (y : Fin n → Y) :
    nullTupleDist W a n y = ∏ i : Fin n, W a (y i) := by
  rfl

/-- Alternative $n$-tuple distribution under which user $i_0 \in \mathrm{Fin}\,n$ holds input $b$
and the remaining $n - 1$ users hold input $a$. -/
def altTupleDistAt (W : X → Y → ℝ) (a b : X) {n : ℕ} (i₀ : Fin n) (y : Fin n → Y) : ℝ :=
  W b (y i₀) * ∏ i ∈ Finset.univ.erase i₀, W a (y i)

/-- Unfolding formula for `altTupleDistAt`. -/
lemma altTupleDistAt_def (W : X → Y → ℝ) (a b : X) {n : ℕ} (i₀ : Fin n) (y : Fin n → Y) :
    altTupleDistAt W a b i₀ y = W b (y i₀) * ∏ i ∈ Finset.univ.erase i₀, W a (y i) := by
  rfl

/-- Null shuffled histogram law $P_{n,d}^{ab}$ on `ValidHist n`. -/
def nullHistDist [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a : X) (n : ℕ)
    (N : ValidHist (Y := Y) n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N), nullTupleDist W a n y

/-- Unfolding formula for `nullHistDist`. -/
lemma nullHistDist_def [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a : X) (n : ℕ)
    (N : ValidHist (Y := Y) n) :
    nullHistDist W a n N =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N), nullTupleDist W a n y := by
  rfl

/-- Alternative shuffled histogram law $Q_{n,d}^{ab}$ on `ValidHist n`. -/
def altHistDist [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a b : X) {n : ℕ} (i₀ : Fin n)
    (N : ValidHist (Y := Y) n) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N), altTupleDistAt W a b i₀ y

/-- Unfolding formula for `altHistDist`. -/
lemma altHistDist_def [Fintype Y] [DecidableEq Y] (W : X → Y → ℝ) (a b : X) {n : ℕ} (i₀ : Fin n)
    (N : ValidHist (Y := Y) n) :
    altHistDist W a b i₀ N =
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
        altTupleDistAt W a b i₀ y := by
  rfl

/-- For any tuple $y$ with $\mathrm{tupleToHist}(y) = N$, the null tuple probability factors as
$\prod_{z \in Y} W(a, z)^{N_z}$. -/
theorem nullTupleDist_eq_prod_pow_of_tupleToHist_eq [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a : X) {n : ℕ} {y : Fin n → Y} {N : ValidHist (Y := Y) n}
    (hy : tupleToHist y = N) :
    nullTupleDist W a n y = ∏ z : Y, W a z ^ N.1 z := by
  rw [nullTupleDist_def,
    ← Finset.prod_fiberwise_of_maps_to (g := y) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun z _ ↦ ?_
  have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ y i = z), W a (y i) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ y i = z), W a z :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.prod_const, ← hy]
  rfl

/-- Closed-form multinomial formula for the null histogram law:
$P_n^{ab}(N) = |\{y : \mathrm{tupleToHist}(y) = N\}| \cdot \prod_{z \in Y} W(a, z)^{N_z}$. -/
theorem nullHistDist_eq_card_mul_prod_pow [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a : X) (n : ℕ) (N : ValidHist (Y := Y) n) :
    nullHistDist W a n N =
      ((Finset.univ.filter fun y : Fin n → Y ↦ tupleToHist y = N).card : ℝ) *
        ∏ z : Y, W a z ^ N.1 z := by
  rw [nullHistDist_def]
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : Fin n → Y ↦ tupleToHist y = N),
      nullTupleDist W a n y = ∏ z : Y, W a z ^ N.1 z := fun y hy ↦
    nullTupleDist_eq_prod_pow_of_tupleToHist_eq W a (Finset.mem_filter.mp hy).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- The alternative tuple probability at user $i_0$ equals $w_{ab}(y_{i_0})$ times the null tuple
probability whenever $W(a, y_{i_0}) > 0$. -/
lemma altTupleDistAt_eq_pairwiseLR_mul_nullTupleDist {W : X → Y → ℝ}
    (hpos : HasFullSupport W) (a b : X) {n : ℕ} (i₀ : Fin n) (y : Fin n → Y) :
    altTupleDistAt W a b i₀ y = pairwiseLR W a b (y i₀) * nullTupleDist W a n y := by
  rw [altTupleDistAt_def, nullTupleDist_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), pairwiseLR_apply]
  have ha : W a (y i₀) ≠ 0 := (hpos a (y i₀)).ne'
  field_simp

/-- The alternative shuffled histogram law `altHistDist W a b i₀` is independent of which
user index $i_0 \in \mathrm{Fin}\,n$ holds the distinguished input $b$. -/
theorem altHistDist_congr_index [Fintype Y] [DecidableEq Y]
    (W : X → Y → ℝ) (a b : X) {n : ℕ} (i₀ i₁ : Fin n) (N : ValidHist (Y := Y) n) :
    altHistDist W a b i₀ N = altHistDist W a b i₁ N := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  rw [altHistDist_def, altHistDist_def]
  refine Finset.sum_bij (fun y _ ↦ y ∘ σ)
    (fun y hy ↦ by
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, (tupleToHist_comp_perm y σ).trans hy.2⟩)
    (fun y₁ _ y₂ _ h ↦ by
      ext i
      have hi := congr_fun h (σ.symm i)
      simpa [Function.comp_apply] using hi)
    (fun y hy ↦ ⟨y ∘ σ.symm, by
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, (tupleToHist_comp_perm y σ.symm).trans hy.2⟩, by
      ext i
      simp [Function.comp_apply]⟩)
    (fun y _ ↦ ?_)
  simp only [altTupleDistAt_def, Function.comp_apply]
  have hσ₁ : σ i₁ = i₀ := Equiv.swap_apply_right i₀ i₁
  have hσ₀ : σ.symm i₀ = i₁ := by
    rw [← hσ₁, σ.symm_apply_apply]
  rw [hσ₁]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ σ.symm i)
    (fun i hi ↦ by
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨by rw [← hσ₀]; exact σ.symm.injective.ne hi.1, Finset.mem_univ _⟩)
    (fun i _ j _ h ↦ σ.symm.injective h)
    (fun j hj ↦ ⟨σ j, by
      rw [Finset.mem_erase] at hj ⊢
      exact ⟨by rw [← hσ₁]; exact σ.injective.ne hj.1, Finset.mem_univ _⟩,
      σ.symm_apply_apply j⟩)
    (fun i _ ↦ by rw [σ.apply_symm_apply])

/-- For a discrete Markov kernel $W$, the null tuple distribution `nullTupleDist W a n` is a
valid probability distribution on $\mathrm{Fin}\,n \to Y$. -/
theorem isProbDist_nullTupleDist [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    IsProbDist (nullTupleDist W a n) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ Finset.prod_nonneg fun i _ ↦ hW.nonneg a (y i), ?_⟩
  simp only [nullTupleDist_def]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ ↦ hW.sum_eq_one a

/-- For a discrete Markov kernel $W$, the alternative tuple distribution `altTupleDistAt W a b i₀`
is a valid probability distribution on $\mathrm{Fin}\,n \to Y$. -/
theorem isProbDist_altTupleDistAt [Fintype Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    IsProbDist (altTupleDistAt W a b i₀) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun y ↦ mul_nonneg (hW.nonneg b (y i₀))
    (Finset.prod_nonneg fun i _ ↦ hW.nonneg a (y i)), ?_⟩
  let f : Fin n → Y → ℝ := fun i z ↦ if i = i₀ then W b z else W a z
  have hf_eq : ∀ y : Fin n → Y, altTupleDistAt W a b i₀ y = ∏ i : Fin n, f i (y i) := by
    intro y
    rw [altTupleDistAt_def,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ f i (y i)) (Finset.mem_univ i₀)]
    congr 1
    · simp [f]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [f, hne]
  simp_rw [hf_eq]
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  dsimp [f]
  split_ifs
  · exact hW.sum_eq_one b
  · exact hW.sum_eq_one a

/-- Pushforward of any finite probability distribution along a map $T : \alpha \to \beta$ is a
valid probability distribution on $\beta$. -/
theorem isProbDist_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {P : α → ℝ} (hP : IsProbDist P) (T : α → β) :
    IsProbDist (fun b : β ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ T a = b), P a) := by
  rw [isProbDist_iff]
  refine ⟨fun b ↦ Finset.sum_nonneg fun a _ ↦ hP.nonneg a, ?_⟩
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  exact hP.sum_eq_one

/-- For a discrete Markov kernel $W$, the null shuffled histogram law `nullHistDist W a n` is a
valid probability distribution on `ValidHist n`. -/
theorem isProbDist_nullHistDist [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a : X) (n : ℕ) :
    IsProbDist (nullHistDist W a n) :=
  isProbDist_pushforward (isProbDist_nullTupleDist hW a n) tupleToHist

/-- For a discrete Markov kernel $W$, the alternative shuffled histogram law
`altHistDist W a b i₀` is a valid probability distribution on `ValidHist n`. -/
theorem isProbDist_altHistDist [Fintype Y] [DecidableEq Y] {W : X → Y → ℝ}
    (hW : IsDiscreteMarkovKernel W) (a b : X) {n : ℕ} (i₀ : Fin n) :
    IsProbDist (altHistDist W a b i₀) :=
  isProbDist_pushforward (isProbDist_altTupleDistAt hW a b i₀) tupleToHist

/-- The one-sided privacy curve
$\delta_{Q\|P}(\varepsilon) := \sup_{A} \{Q(A) - e^\varepsilon P(A)\}$ for discrete distributions
$P, Q$ on a finite space $\Omega$. -/
noncomputable def oneSidedPrivacyCurve (P Q : Ω → ℝ) (ε : ℝ) : ℝ :=
  sSup (Set.range fun A : Finset Ω ↦ (∑ ω ∈ A, Q ω) - Real.exp ε * (∑ ω ∈ A, P ω))

/-- Unfolding formula for `oneSidedPrivacyCurve`. -/
lemma oneSidedPrivacyCurve_def (P Q : Ω → ℝ) (ε : ℝ) :
    oneSidedPrivacyCurve P Q ε =
      sSup (Set.range fun A : Finset Ω ↦ (∑ ω ∈ A, Q ω) - Real.exp ε * (∑ ω ∈ A, P ω)) := by
  rfl

/-- Positive-part expectation identity for the one-sided privacy curve:
$\delta_{Q\|P}(\varepsilon) = \sum_{\omega} (Q(\omega) - e^\varepsilon P(\omega))_+$. -/
theorem oneSidedPrivacyCurve_eq_sum_max_sub [Fintype Ω] (P Q : Ω → ℝ) (ε : ℝ) :
    oneSidedPrivacyCurve P Q ε = ∑ ω : Ω, max (Q ω - Real.exp ε * P ω) 0 := by
  classical
  rw [oneSidedPrivacyCurve_def]
  let Astar : Finset Ω := Finset.univ.filter fun ω ↦ 0 ≤ Q ω - Real.exp ε * P ω
  have hAstar : (∑ ω ∈ Astar, Q ω) - Real.exp ε * (∑ ω ∈ Astar, P ω) =
      ∑ ω : Ω, max (Q ω - Real.exp ε * P ω) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hcongr : ∑ ω ∈ Astar, (Q ω - Real.exp ε * P ω) =
        ∑ ω ∈ Astar, max (Q ω - Real.exp ε * P ω) 0 :=
      Finset.sum_congr rfl fun ω hω ↦ (max_eq_left (Finset.mem_filter.mp hω).2).symm
    rw [hcongr]
    refine Finset.sum_subset (Finset.subset_univ Astar) fun ω _ hω ↦ ?_
    have hlt : Q ω - Real.exp ε * P ω < 0 := by simpa [Astar] using hω
    exact max_eq_right hlt.le
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨A, rfl⟩
    change (∑ ω ∈ A, Q ω) - Real.exp ε * (∑ ω ∈ A, P ω) ≤ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      ∑ ω ∈ A, (Q ω - Real.exp ε * P ω)
          ≤ ∑ ω ∈ A, max (Q ω - Real.exp ε * P ω) 0 :=
            Finset.sum_le_sum fun ω _ ↦ le_max_left _ _
      _ ≤ ∑ ω : Ω, max (Q ω - Real.exp ε * P ω) 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun ω ↦ le_max_right _ _
  · rw [← hAstar]
    exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨Astar, rfl⟩

/-- Likelihood-ratio positive-part expectation formula for the one-sided privacy curve:
$\delta_{Q\|P}(\varepsilon) = \mathbb{E}_P[(L - e^\varepsilon)_+]$. -/
theorem oneSidedPrivacyCurve_eq_sum_mul_posPart [Fintype Ω]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (Q : Ω → ℝ)
    {L : Ω → ℝ} (hQ : ∀ ω, Q ω = L ω * P ω) (ε : ℝ) :
    oneSidedPrivacyCurve P Q ε = ∑ ω : Ω, P ω * max (L ω - Real.exp ε) 0 := by
  rw [oneSidedPrivacyCurve_eq_sum_max_sub]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have h1 : Q ω - Real.exp ε * P ω = P ω * (L ω - Real.exp ε) := by rw [hQ ω]; ring
  calc
    max (Q ω - Real.exp ε * P ω) 0
        = max (P ω * (L ω - Real.exp ε)) (P ω * 0) := by rw [h1, mul_zero]
    _ = P ω * max (L ω - Real.exp ε) 0 := (mul_max_of_nonneg _ _ (hP ω)).symm

/-- Reverse one-sided privacy curve representation:
$\delta_{P\|Q}(\varepsilon) = \mathbb{E}_P[(1 - e^\varepsilon L)_+] =
\mathbb{E}_Q[(L^{-1} - e^\varepsilon)_+]$. -/
theorem revOneSidedPrivacyCurve_eq_sum_mul_posPart [Fintype Ω]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (Q : Ω → ℝ)
    {L : Ω → ℝ} (hQ : ∀ ω, Q ω = L ω * P ω) (ε : ℝ) :
    oneSidedPrivacyCurve Q P ε = ∑ ω : Ω, P ω * max (1 - Real.exp ε * L ω) 0 := by
  rw [oneSidedPrivacyCurve_eq_sum_max_sub]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have h1 : P ω - Real.exp ε * Q ω = P ω * (1 - Real.exp ε * L ω) := by rw [hQ ω]; ring
  calc
    max (P ω - Real.exp ε * Q ω) 0
        = max (P ω * (1 - Real.exp ε * L ω)) (P ω * 0) := by rw [h1, mul_zero]
    _ = P ω * max (1 - Real.exp ε * L ω) 0 := (mul_max_of_nonneg _ _ (hP ω)).symm

/-- The two-sided privacy curve
$\delta_{P,Q}(\varepsilon) := \max\{\delta_{Q\|P}(\varepsilon), \delta_{P\|Q}(\varepsilon)\}$. -/
noncomputable def twoSidedPrivacyCurve (P Q : Ω → ℝ) (ε : ℝ) : ℝ :=
  max (oneSidedPrivacyCurve P Q ε) (oneSidedPrivacyCurve Q P ε)

/-- Unfolding formula for `twoSidedPrivacyCurve`. -/
lemma twoSidedPrivacyCurve_def (P Q : Ω → ℝ) (ε : ℝ) :
    twoSidedPrivacyCurve P Q ε =
      max (oneSidedPrivacyCurve P Q ε) (oneSidedPrivacyCurve Q P ε) := by
  rfl

/-- Standard normal cumulative distribution function
$\Phi(t) := \mathrm{cdf}(\mathcal{N}(0, 1))(t)$. -/
noncomputable def stdNormalCdf (t : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t

/-- Unfolding formula for `stdNormalCdf`. -/
lemma stdNormalCdf_def (t : ℝ) :
    stdNormalCdf t = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rfl

/-- The Gaussian differential privacy curve
$\delta_{\mathrm{GDP}(\mu)}(\varepsilon) := \Phi(-\varepsilon / \mu + \mu / 2) -
e^\varepsilon \Phi(-\varepsilon / \mu - \mu / 2)$. -/
noncomputable def gdpPrivacyCurve (μ ε : ℝ) : ℝ :=
  stdNormalCdf (-ε / μ + μ / 2) - Real.exp ε * stdNormalCdf (-ε / μ - μ / 2)

/-- Unfolding formula for `gdpPrivacyCurve`. -/
lemma gdpPrivacyCurve_def (μ ε : ℝ) :
    gdpPrivacyCurve μ ε =
      stdNormalCdf (-ε / μ + μ / 2) - Real.exp ε * stdNormalCdf (-ε / μ - μ / 2) := by
  rfl

end HistogramsAndPrivacyCurves

end Papers.arxiv_2603_18080
