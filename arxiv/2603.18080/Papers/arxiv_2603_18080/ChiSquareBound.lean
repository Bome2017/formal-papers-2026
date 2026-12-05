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

public import Papers.arxiv_2603_18080.Model
public import PaperLib.Probability.PopoviciuVariance

/-!
# Universal Chi-Square Bound and Extremal Channels

This module formalizes Section 4 of Alex Shvets, *"Growing Alphabets in Canonical Shuffle
Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"*
(`arXiv:2603.18080v2`):

1. **Bhatia–Davis variance bound (Lemma 4.1)**:
   for a real random variable $X \in [m, M]$ a.s. with mean $\mu$,
   $\mathrm{Var}(X) \le (M - \mu)(\mu - m)$ with equality iff $X \in \{m, M\}$ a.s.
   (`bhatia_davis_variance_le`, `bhatia_davis_variance_eq_iff`).
2. **Universal chi-square bound and extremizers (Theorem 4.2)**:
   for every $\varepsilon_0$-LDP channel $W$ with $\lambda = e^{\varepsilon_0}$ and every pair
   $a \neq b$, $0 \le I_0(W, a, b) \le (\lambda - 1)^2 / \lambda$, with equality iff
   $w_{ab}(Y) \in \{\lambda^{-1}, \lambda\}$ with null endpoint masses $\lambda / (1 + \lambda)$
   and $1 / (1 + \lambda)$ (`pairwiseChiSq_le_of_isLDP`, `maxPairwiseChiSq_le_of_isLDP`,
   `pairwiseChiSq_eq_bound_iff_of_isLDP`, `pairwiseChiSq_eq_bound_iff_exists_partition`).
3. **Universal upper bound on the Gaussian scale (Corollary 4.3)**:
   $\mu_{n,d}(a, b) = \sqrt{I_{0,d}(a, b) / n} \le (\lambda - 1) / \sqrt{\lambda n}$ and
   $\mu_{n,d}^\star \le (\lambda - 1) / \sqrt{\lambda n}$ (`canonicalGaussianScale`,
   `maxCanonicalGaussianScale`, `canonicalGaussianScale_le_of_isLDP`,
   `maxCanonicalGaussianScale_le_of_isLDP`).

## Main declarations

- `Papers.arxiv_2603_18080.bhatia_davis_variance_le`,
  `Papers.arxiv_2603_18080.bhatia_davis_variance_eq_iff`
- `Papers.arxiv_2603_18080.pairwiseChiSq_le_of_isLDP`,
  `Papers.arxiv_2603_18080.maxPairwiseChiSq_le_of_isLDP`,
  `Papers.arxiv_2603_18080.pairwiseChiSq_eq_bound_iff_of_isLDP`,
  `Papers.arxiv_2603_18080.pairwiseChiSq_eq_bound_iff_exists_partition`
- `Papers.arxiv_2603_18080.canonicalGaussianScale`,
  `Papers.arxiv_2603_18080.maxCanonicalGaussianScale`,
  `Papers.arxiv_2603_18080.canonicalGaussianScale_le_of_isLDP`,
  `Papers.arxiv_2603_18080.maxCanonicalGaussianScale_le_of_isLDP`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`):
  Section 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2603_18080

/-! ### Section 4: Universal Chi-Square Bound and Extremal Channels -/

section UniversalChiSquareBound

variable {X Y : Type*}

/-- **Bhatia–Davis variance bound** (Lemma 4.1, `\label{lem:bhatia-davis}` and Equation
`\label{eq:bd}`): for a real random variable $X$ satisfying $m \le X \le M$ almost surely with
$\mu = \mathbb{E}[X]$, $\mathrm{Var}(X) \le (M - \mu)(\mu - m)$. -/
theorem bhatia_davis_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m M : ℝ} {X : Ω → ℝ} (h : ∀ᵐ ω ∂P, X ω ∈ Set.Icc m M) (hX : AEMeasurable X P) :
    Var[X; P] ≤ (M - P[X]) * (P[X] - m) :=
  ProbabilityTheory.variance_le_sub_mul_sub h hX

/-- **Bhatia–Davis equality characterization** (Lemma 4.1):
$\mathrm{Var}(X) = (M - \mu)(\mu - m)$ if and only if $X \in \{m, M\}$ almost surely. -/
theorem bhatia_davis_variance_eq_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m M : ℝ} {X : Ω → ℝ} (h : ∀ᵐ ω ∂P, X ω ∈ Set.Icc m M) (hX : AEMeasurable X P) :
    Var[X; P] = (M - P[X]) * (P[X] - m) ↔ ∀ᵐ ω ∂P, X ω = m ∨ X ω = M :=
  ProbabilityTheory.variance_eq_sub_mul_sub_iff h hX

/-- **Universal chi-square bound** (Theorem 4.2, `\label{thm:chi2-bound}` and Equation
`\label{eq:chi-bound}`): for every $\varepsilon_0$-LDP channel $W$ with full support and
$\lambda = e^{\varepsilon_0}$, and every pair $a, b \in X$,
$0 \le I_{0,d}(a, b) = \chi^2(P_d^b \,\|\, P_d^a) \le (\lambda - 1)^2 / \lambda$. -/
theorem pairwiseChiSq_le_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) :
    0 ≤ pairwiseChiSq W a b ∧
      pairwiseChiSq W a b ≤ (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
  refine ⟨pairwiseChiSq_nonneg hW.isDiscreteMarkovKernel a b, ?_⟩
  have hbd := ProbabilityTheory.finset_variance_le_sub_mul_sub
    (s := (Finset.univ : Finset Y)) (p := W a) (X := pairwiseLR W a b)
    (a := Real.exp (-ε₀)) (b := Real.exp ε₀)
    (fun y _ ↦ hW.isDiscreteMarkovKernel.nonneg a y) (hW.isDiscreteMarkovKernel.sum_eq_one a)
    (fun y _ ↦ pairwiseLR_mem_Icc_of_isLDP hW hpos a b y)
  rw [← pairwiseChiSq_eq_finset_variance hW.isDiscreteMarkovKernel hpos a b,
    sum_mul_pairwiseLR hW.isDiscreteMarkovKernel hpos a b, Real.exp_neg] at hbd
  have hexp_ne : Real.exp ε₀ ≠ 0 := (Real.exp_pos ε₀).ne'
  have hring : (Real.exp ε₀ - 1) * (1 - (Real.exp ε₀)⁻¹) =
      (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ := by
    field_simp
  rwa [hring] at hbd

/-- Worst-case pairwise chi-square upper bound $I_d^\star \le (\lambda - 1)^2 / \lambda$ for any
$\varepsilon_0$-LDP channel on a nontrivial finite input alphabet. -/
theorem maxPairwiseChiSq_le_of_isLDP [Finite X] [Nontrivial X] [Fintype Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hW : IsLDP W ε₀) (hpos : HasFullSupport W) :
    maxPairwiseChiSq W ≤ (Real.exp ε₀ - 1) ^ 2 / Real.exp ε₀ :=
  maxPairwiseChiSq_le_iff.mpr fun a b _ ↦ (pairwiseChiSq_le_of_isLDP hW hpos a b).2

/-- **Universal chi-square bound equality characterization (endpoint masses)**
(Theorem 4.2, `\label{thm:chi2-bound}` and Equation `\label{eq:endpoint-masses}`): for an
$\varepsilon_0$-LDP channel with $\varepsilon_0 > 0$ and $\lambda = e^{\varepsilon_0}$, equality
$I_{0,d}(a, b) = (\lambda - 1)^2 / \lambda$ holds if and only if $w_{ab,d}(y) \in
\{\lambda^{-1}, \lambda\}$ for every $y \in Y$, with null endpoint probabilities
$P_d^a(w_{ab,d}(Y) = \lambda^{-1}) = \lambda / (1 + \lambda)$ and
$P_d^a(w_{ab,d}(Y) = \lambda) = 1 / (1 + \lambda)$. -/
theorem pairwiseChiSq_eq_bound_iff_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (a b : X) :
    let _ := Classical.decEq ℝ
    let lam := Real.exp ε₀
    pairwiseChiSq W a b = (lam - 1) ^ 2 / lam ↔
      (∀ y : Y, pairwiseLR W a b y = lam⁻¹ ∨ pairwiseLR W a b y = lam) ∧
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ pairwiseLR W a b y = lam⁻¹), W a y =
          lam / (1 + lam)) ∧
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ pairwiseLR W a b y = lam), W a y =
          1 / (1 + lam)) := by
  classical
  set lam := Real.exp ε₀
  have hlam_gt : 1 < lam := Real.one_lt_exp_iff.mpr hε₀
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hinv_lt : lam⁻¹ < lam := (inv_lt_iff_one_lt_mul₀ hlam_pos).mpr (by nlinarith)
  have hbd_iff := ProbabilityTheory.finset_variance_eq_sub_mul_sub_iff
    (s := (Finset.univ : Finset Y)) (p := W a) (X := pairwiseLR W a b)
    (a := Real.exp (-ε₀)) (b := Real.exp ε₀)
    (fun y _ ↦ hW.isDiscreteMarkovKernel.nonneg a y) (hW.isDiscreteMarkovKernel.sum_eq_one a)
    (fun y _ ↦ pairwiseLR_mem_Icc_of_isLDP hW hpos a b y)
  rw [← pairwiseChiSq_eq_finset_variance hW.isDiscreteMarkovKernel hpos a b,
    sum_mul_pairwiseLR hW.isDiscreteMarkovKernel hpos a b, Real.exp_neg] at hbd_iff
  have hring : (lam - 1) * (1 - lam⁻¹) = (lam - 1) ^ 2 / lam := by field_simp
  rw [hring] at hbd_iff
  constructor
  · intro hEq
    have htwo_pt : ∀ y : Y, pairwiseLR W a b y = lam⁻¹ ∨ pairwiseLR W a b y = lam :=
      fun y ↦ hbd_iff.mp hEq y (Finset.mem_univ y) (HasFullSupport.apply hpos a y)
    let Bminus : Finset Y := Finset.univ.filter fun y : Y ↦ pairwiseLR W a b y = lam⁻¹
    let Bplus : Finset Y := Finset.univ.filter fun y : Y ↦ pairwiseLR W a b y = lam
    have hdisj : Disjoint Bminus Bplus :=
      Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ hinv_lt.ne (h1.symm.trans h2)
    have hunion : Bminus ∪ Bplus = Finset.univ := by
      ext y
      simp only [Bminus, Bplus, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact htwo_pt y
    have hsum_prob : (∑ y ∈ Bminus, W a y) + (∑ y ∈ Bplus, W a y) = 1 := by
      rw [← Finset.sum_union hdisj, hunion, hW.1.sum_eq_one a]
    have hsum_lr : lam⁻¹ * (∑ y ∈ Bminus, W a y) + lam * (∑ y ∈ Bplus, W a y) = 1 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ y ∈ Bminus, lam⁻¹ * W a y = ∑ y ∈ Bminus, W a y * pairwiseLR W a b y :=
        Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, mul_comm]
      have h2 : ∑ y ∈ Bplus, lam * W a y = ∑ y ∈ Bplus, W a y * pairwiseLR W a b y :=
        Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2, mul_comm]
      rw [h1, h2, ← Finset.sum_union hdisj, hunion, sum_mul_pairwiseLR hW.1 hpos a b]
    have hp_plus : ∑ y ∈ Bplus, W a y = 1 / (1 + lam) := by
      rw [eq_div_iff h1lam_pos.ne']
      have h3 : (∑ y ∈ Bplus, W a y) * (1 + lam) =
          (lam * (lam⁻¹ * (∑ y ∈ Bminus, W a y) + lam * (∑ y ∈ Bplus, W a y)) -
            ((∑ y ∈ Bminus, W a y) + (∑ y ∈ Bplus, W a y))) / (lam - 1) := by
        have hsub_ne : lam - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [h3, hsum_lr, hsum_prob, mul_one, div_self (by linarith)]
    have hp_minus : ∑ y ∈ Bminus, W a y = lam / (1 + lam) := by
      have h4 : ∑ y ∈ Bminus, W a y = 1 - 1 / (1 + lam) := by linarith
      rw [h4]; field_simp; ring
    exact ⟨htwo_pt, hp_minus, hp_plus⟩
  · rintro ⟨htwo_pt, -, -⟩
    exact hbd_iff.mpr fun y _ _ ↦ htwo_pt y

/-- **Universal chi-square bound equality characterization (block partition)**
(Theorem 4.2, `\label{thm:chi2-bound}` and Equation `\label{eq:block-masses}`): equality
$I_{0,d}(a, b) = (\lambda - 1)^2 / \lambda$ holds if and only if the output alphabet can be
partitioned into disjoint blocks $Y = B_- \sqcup B_+$ such that $w_{ab,d}(y) = \lambda^{-1}$ on
$B_-$, $w_{ab,d}(y) = \lambda$ on $B_+$, $P_d^a(B_-) = \lambda / (1 + \lambda)$, and
$P_d^a(B_+) = 1 / (1 + \lambda)$. -/
theorem pairwiseChiSq_eq_bound_iff_exists_partition [Fintype Y] [DecidableEq Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hW : IsLDP W ε₀) (hpos : HasFullSupport W)
    (a b : X) :
    let lam := Real.exp ε₀
    pairwiseChiSq W a b = (lam - 1) ^ 2 / lam ↔
      ∃ Bminus Bplus : Finset Y,
        Disjoint Bminus Bplus ∧ Bminus ∪ Bplus = Finset.univ ∧
        (∀ y ∈ Bminus, pairwiseLR W a b y = lam⁻¹) ∧
        (∀ y ∈ Bplus, pairwiseLR W a b y = lam) ∧
        (∑ y ∈ Bminus, W a y = lam / (1 + lam)) ∧
        (∑ y ∈ Bplus, W a y = 1 / (1 + lam)) := by
  classical
  intro lam
  have hlam_gt : 1 < lam := Real.one_lt_exp_iff.mpr hε₀
  have hlam_pos : 0 < lam := by linarith
  have hinv_lt : lam⁻¹ < lam := (inv_lt_iff_one_lt_mul₀ hlam_pos).mpr (by nlinarith)
  have hiff : pairwiseChiSq W a b = (lam - 1) ^ 2 / lam ↔
      (∀ y : Y, pairwiseLR W a b y = lam⁻¹ ∨ pairwiseLR W a b y = lam) ∧
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ pairwiseLR W a b y = lam⁻¹), W a y =
          lam / (1 + lam)) ∧
        (∑ y ∈ Finset.univ.filter (fun y : Y ↦ pairwiseLR W a b y = lam), W a y =
          1 / (1 + lam)) :=
    pairwiseChiSq_eq_bound_iff_of_isLDP hε₀ hW hpos a b
  rw [hiff]
  constructor
  · rintro ⟨htwo_pt, hminus, hplus⟩
    refine ⟨Finset.univ.filter (fun y ↦ pairwiseLR W a b y = lam⁻¹),
      Finset.univ.filter (fun y ↦ pairwiseLR W a b y = lam),
      Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ hinv_lt.ne (h1.symm.trans h2), ?_,
      fun y hy ↦ (Finset.mem_filter.mp hy).2,
      fun y hy ↦ (Finset.mem_filter.mp hy).2, hminus, hplus⟩
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact htwo_pt y
  · rintro ⟨Bminus, Bplus, hdisj, hunion, hLR_minus, hLR_plus, hmass_minus, hmass_plus⟩
    have htwo_pt : ∀ y : Y, pairwiseLR W a b y = lam⁻¹ ∨ pairwiseLR W a b y = lam := by
      intro y
      rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ y) with hm | hp
      · exact Or.inl (hLR_minus y hm)
      · exact Or.inr (hLR_plus y hp)
    have hBminus_eq : Finset.univ.filter (fun y : Y ↦ pairwiseLR W a b y = lam⁻¹) = Bminus := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hLR_minus y hy⟩
      rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ y) with hm | hp
      · exact hm
      · exact (hinv_lt.ne (hy.symm.trans (hLR_plus y hp))).elim
    have hBplus_eq : Finset.univ.filter (fun y : Y ↦ pairwiseLR W a b y = lam) = Bplus := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hy ↦ ?_, fun hy ↦ hLR_plus y hy⟩
      rcases Finset.mem_union.mp (hunion.symm ▸ Finset.mem_univ y) with hm | hp
      · exact (hinv_lt.ne ((hLR_minus y hm).symm.trans hy)).elim
      · exact hp
    rw [hBminus_eq, hBplus_eq]
    exact ⟨htwo_pt, hmass_minus, hmass_plus⟩

/-- The canonical Gaussian parameter $\mu_{n,d}(a, b) := \sqrt{I_{0,d}(a, b) / n}$
(Corollary 4.3). -/
noncomputable def canonicalGaussianScale [Fintype Y] (W : X → Y → ℝ) (n : ℕ) (a b : X) : ℝ :=
  √(pairwiseChiSq W a b / (n : ℝ))

/-- Unfolding formula for `canonicalGaussianScale`. -/
lemma canonicalGaussianScale_def [Fintype Y] (W : X → Y → ℝ) (n : ℕ) (a b : X) :
    canonicalGaussianScale W n a b = √(pairwiseChiSq W a b / (n : ℝ)) :=
  rfl

/-- Worst-case canonical Gaussian parameter
$\mu_{n,d}^\star := \max_{a \neq b} \mu_{n,d}(a, b) = \sqrt{I_d^\star / n}$. -/
noncomputable def maxCanonicalGaussianScale [Fintype Y] (W : X → Y → ℝ) (n : ℕ) : ℝ :=
  √(maxPairwiseChiSq W / (n : ℝ))

/-- Unfolding formula for `maxCanonicalGaussianScale`. -/
lemma maxCanonicalGaussianScale_def [Fintype Y] (W : X → Y → ℝ) (n : ℕ) :
    maxCanonicalGaussianScale W n = √(maxPairwiseChiSq W / (n : ℝ)) :=
  rfl

/-- **Universal upper bound on the Gaussian scale** (Corollary 4.3, `\label{cor:mu-bound}` and
Equation `\label{eq:mu-universal}`): for every $\varepsilon_0$-LDP channel ($\varepsilon_0 \ge 0$,
$\lambda = e^{\varepsilon_0}$), every pair $(a, b)$, and every $n \ge 1$,
$\mu_{n,d}(a, b) \le (\lambda - 1) / \sqrt{\lambda n}$. -/
theorem canonicalGaussianScale_le_of_isLDP [Fintype Y] {W : X → Y → ℝ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (n : ℕ) (a b : X) :
    canonicalGaussianScale W n a b ≤
      (Real.exp ε₀ - 1) / √(Real.exp ε₀ * (n : ℝ)) := by
  rw [canonicalGaussianScale_def]
  have hchi := (pairwiseChiSq_le_of_isLDP hW hpos a b).2
  have hlam_ge : 1 ≤ Real.exp ε₀ := Real.one_le_exp hε₀
  have hle : pairwiseChiSq W a b / (n : ℝ) ≤
      (Real.exp ε₀ - 1) ^ 2 / (Real.exp ε₀ * (n : ℝ)) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hchi (Nat.cast_nonneg n)
  calc
    √(pairwiseChiSq W a b / (n : ℝ))
        ≤ √((Real.exp ε₀ - 1) ^ 2 / (Real.exp ε₀ * (n : ℝ))) := Real.sqrt_le_sqrt hle
    _ = (Real.exp ε₀ - 1) / √(Real.exp ε₀ * (n : ℝ)) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- Worst-case Gaussian scale upper bound $\mu_{n,d}^\star \le (\lambda - 1) / \sqrt{\lambda n}$
(Corollary 4.3). -/
theorem maxCanonicalGaussianScale_le_of_isLDP [Finite X] [Nontrivial X] [Fintype Y]
    {W : X → Y → ℝ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hW : IsLDP W ε₀) (hpos : HasFullSupport W) (n : ℕ) :
    maxCanonicalGaussianScale W n ≤
      (Real.exp ε₀ - 1) / √(Real.exp ε₀ * (n : ℝ)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨a, b, -, hmax⟩ := exists_eq_maxPairwiseChiSq W
  rw [maxCanonicalGaussianScale_def, ← hmax, ← canonicalGaussianScale_def]
  exact canonicalGaussianScale_le_of_isLDP hε₀ hW hpos n a b

end UniversalChiSquareBound

end Papers.arxiv_2603_18080
