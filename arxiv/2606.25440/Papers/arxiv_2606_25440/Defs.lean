module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Oren Yakir, "Dragon curves
   in Littlewood roots", arXiv:2606.25440, https://arxiv.org/abs/2606.25440. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Probability.AntiConcentration.ComplexLittlewoodOfford
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dragon Curves in Littlewood Roots: Core Definitions and Structural Identities

This module defines the fundamental deterministic and analytic objects for Marcus Michelen and
Oren Yakir, *"Dragon curves in Littlewood roots"* (`arXiv:2606.25440`), built on canonical
`Mathlib` and `PaperLib` carriers:

- `littlewoodSign` ($\pm 1 \in \mathbb{C}$ via `ProbabilityTheory.rademacherBoolSign`),
  `littlewoodPolyEval` ($P_n(z) = \sum_{k=0}^n \varepsilon_k z^k \in \mathcal{L}_n$),
  `littlewoodSeriesEval` ($P(z) = \sum_{k=0}^\infty \varepsilon_k z^k \in \mathcal{L}_\infty$), and
  `littlewoodExtensionEval` ($G_{P_n, f}(z) = P_n(z) + z^{n+1} f(z)$).
- Root sets `littlewoodPolyRoots` ($\mathcal{Z}_n$), `littlewoodSeriesRoots` ($\mathcal{Z}_\infty$),
  and `extensionRootSet` ($R(P_n)$), together with the annulus inclusion
  $\mathcal{Z}_\infty \subseteq \{1/2 \le \|z\| < 1\}$, inversion symmetry for $\mathcal{Z}_n$,
  strict inclusion $\bigcup_{n \ge 1} \mathcal{Z}_n \subsetneq \mathcal{Z}_\infty$ (witnessed by
  $1/2$), nestedness $R(P_{n+1}) \subseteq R(P_n)$, and the intersection identity
  $\{\alpha \in \mathbb{D} : P(\alpha) = 0\} = \bigcap_{n \ge 1} R(P_n)$.
- Iterated function system `dragonBranch` ($\phi_\pm(w) = \pm 1 + \alpha w$), dragon curve
  attractor `dragonCurve` ($D_\alpha \in \mathcal{K}(\mathbb{C})$ via
  `Dynamics.IsHyperbolicIFSWith.attractor`), its power-series characterization
  $D_\alpha = \{f(\alpha) : f \in \mathcal{L}_\infty\}$, and the rescaled dragon curve
  `scaledDragonCurve` ($\mathcal{D}_\alpha = P'(\alpha)^{-1} D_\alpha$).
- Regularity predicate `IsKappaGood` ($\kappa$-goodness on compact $K \subset \mathbb{D}$) and
  magnifying affine chart `magnifyMap` ($T_{n, \xi}(z) = (z - \xi) / \xi^{n+1}$).
- Analyticity on the open unit disk $\mathbb{D} = \mathrm{Metric.ball}\ (0 : \mathbb{C})\ 1$,
  uniform prefix approximation bounds, and exact formulas for all higher derivatives $P^{(j)}(z)$
  and $P_n^{(j)}(z)$ via falling factorials.

## Main declarations

* `Papers.arxiv_2606_25440.littlewoodSign`, `Papers.arxiv_2606_25440.littlewoodPolyEval`,
  `Papers.arxiv_2606_25440.littlewoodSeriesEval`,
  `Papers.arxiv_2606_25440.littlewoodExtensionEval`
* `Papers.arxiv_2606_25440.littlewoodPolyRoots`,
  `Papers.arxiv_2606_25440.littlewoodSeriesRoots`,
  `Papers.arxiv_2606_25440.extensionRootSet`
* `Papers.arxiv_2606_25440.dragonBranch`, `Papers.arxiv_2606_25440.dragonCurve`,
  `Papers.arxiv_2606_25440.scaledDragonCurve`,
  `Papers.arxiv_2606_25440.coe_dragonCurve_eq_range_littlewoodSeriesEval`
* `Papers.arxiv_2606_25440.IsKappaGood`, `Papers.arxiv_2606_25440.magnifyMap`
* `Papers.arxiv_2606_25440.analyticOnNhd_littlewoodSeriesEval`,
  `Papers.arxiv_2606_25440.iteratedDeriv_littlewoodSeriesEval`,
  `Papers.arxiv_2606_25440.iteratedDeriv_littlewoodPolyEval`

## Source correspondence

- `main.tex` (`arXiv:2606.25440`):
  - Introduction & Eq. (1) (L140–L160): `littlewoodSign`,
    `littlewoodPolyEval`, `littlewoodSeriesEval`, `littlewoodPolyRoots`,
    `littlewoodSeriesRoots`, `littlewoodSeriesRoots_subset_annulus`,
    `inv_mem_littlewoodPolyRoots`, `iUnion_littlewoodPolyRoots_ssubset_littlewoodSeriesRoots`.
  - Subsection "Dragon curves" & Eq. (2) (L164–L178): `dragonBranch`,
    `isHyperbolicIFSWith_dragonBranch`, `dragonCurve`, `dragonCurve_selfSimilar`,
    `coe_dragonCurve_eq_range_littlewoodSeriesEval`.
  - Eqs. (3), (4), (5), Definition 0, and the $j$-th derivative formula
    (L197–L240, L505–L508):
    `littlewoodExtensionEval`, `extensionRootSet`, `extensionRootSet_anti`,
    `iInter_extensionRootSet_eq_zeroSet`, `IsKappaGood`, `magnifyMap`, `scaledDragonCurve`,
    `analyticOnNhd_littlewoodSeriesEval`, `iteratedDeriv_littlewoodSeriesEval`,
    `iteratedDeriv_littlewoodPolyEval`.
-/

public section

namespace Papers.arxiv_2606_25440

open Filter Function Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Littlewood Polynomials, Littlewood Power Series, and Root Sets -/

/-- Complex Rademacher sign $\pm 1 \in \mathbb{C}$ associated with `b : Bool`. -/
@[expose] def littlewoodSign (b : Bool) : ℂ :=
  ((ProbabilityTheory.rademacherBoolSign b : ℝ) : ℂ)

/-- Definitional unfolding of `littlewoodSign`. -/
theorem littlewoodSign_def (b : Bool) :
    littlewoodSign b = ((ProbabilityTheory.rademacherBoolSign b : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem littlewoodSign_true : littlewoodSign true = 1 := by
  simp [littlewoodSign_def]

@[simp, grind =]
theorem littlewoodSign_false : littlewoodSign false = -1 := by
  simp [littlewoodSign_def]

@[simp]
theorem norm_littlewoodSign (b : Bool) : ‖littlewoodSign b‖ = 1 := by
  cases b <;> simp

@[simp]
theorem littlewoodSign_not (b : Bool) : littlewoodSign (!b) = -littlewoodSign b := by
  cases b <;> simp

theorem littlewoodSign_eq_rademacherCoeff (k : ℕ) (c : ℕ → Bool) :
    littlewoodSign (c k) = ProbabilityTheory.rademacherCoeff k c := by
  rw [littlewoodSign_def, ProbabilityTheory.rademacherCoeff_eq_ofReal]

/-- Evaluation of the degree-$n$ Littlewood polynomial $P_n(z) = \sum_{k=0}^n \varepsilon_k z^k$
associated with the sign sequence `c : ℕ → Bool`. -/
@[expose] noncomputable def littlewoodPolyEval (n : ℕ) (c : ℕ → Bool) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), littlewoodSign (c k) * z ^ k

/-- Definitional unfolding of `littlewoodPolyEval`. -/
theorem littlewoodPolyEval_def (n : ℕ) (c : ℕ → Bool) :
    littlewoodPolyEval n c =
      fun z ↦ ∑ k ∈ Finset.range (n + 1), littlewoodSign (c k) * z ^ k :=
  rfl

@[simp]
theorem littlewoodPolyEval_apply (n : ℕ) (c : ℕ → Bool) (z : ℂ) :
    littlewoodPolyEval n c z = ∑ k ∈ Finset.range (n + 1), littlewoodSign (c k) * z ^ k :=
  rfl

/-- Evaluation of the Littlewood power series $P(z) = \sum_{k=0}^\infty \varepsilon_k z^k$
associated with `c : ℕ → Bool`. -/
@[expose] noncomputable def littlewoodSeriesEval (c : ℕ → Bool) (z : ℂ) : ℂ :=
  ∑' k : ℕ, littlewoodSign (c k) * z ^ k

/-- Definitional unfolding of `littlewoodSeriesEval`. -/
theorem littlewoodSeriesEval_def (c : ℕ → Bool) :
    littlewoodSeriesEval c = fun z ↦ ∑' k : ℕ, littlewoodSign (c k) * z ^ k :=
  rfl

@[simp]
theorem littlewoodSeriesEval_apply (c : ℕ → Bool) (z : ℂ) :
    littlewoodSeriesEval c z = ∑' k : ℕ, littlewoodSign (c k) * z ^ k :=
  rfl

/-- Extension of the degree-$n$ prefix of `p` by a Littlewood series `f`:
$G_{P_n, f}(z) = P_n(z) + z^{n+1} f(z)$. -/
@[expose] noncomputable def littlewoodExtensionEval (n : ℕ) (p f : ℕ → Bool) (z : ℂ) : ℂ :=
  littlewoodPolyEval n p z + z ^ (n + 1) * littlewoodSeriesEval f z

/-- Definitional unfolding of `littlewoodExtensionEval`. -/
theorem littlewoodExtensionEval_def (n : ℕ) (p f : ℕ → Bool) :
    littlewoodExtensionEval n p f =
      fun z ↦ littlewoodPolyEval n p z + z ^ (n + 1) * littlewoodSeriesEval f z :=
  rfl

@[simp]
theorem littlewoodExtensionEval_apply (n : ℕ) (p f : ℕ → Bool) (z : ℂ) :
    littlewoodExtensionEval n p f z =
      littlewoodPolyEval n p z + z ^ (n + 1) * littlewoodSeriesEval f z :=
  rfl

/-- Splicing `p` up to degree `n` with shifted coefficients of `f` produces `G_{P_n, f}`. -/
@[expose] def spliceSigns (n : ℕ) (p f : ℕ → Bool) (k : ℕ) : Bool :=
  if k ≤ n then p k else f (k - (n + 1))

theorem summable_littlewoodSeries (c : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ littlewoodSign (c k) * z ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖z‖ ^ k) (summable_geometric_of_lt_one
    (norm_nonneg z) hz) fun k ↦ ?_
  simp [norm_pow]

theorem littlewoodExtensionEval_eq_littlewoodSeriesEval (n : ℕ) (p f : ℕ → Bool)
    {z : ℂ} (hz : ‖z‖ < 1) :
    littlewoodExtensionEval n p f z = littlewoodSeriesEval (spliceSigns n p f) z := by
  rw [littlewoodSeriesEval_apply,
    ← (summable_littlewoodSeries (spliceSigns n p f) hz).sum_add_tsum_nat_add (n + 1)]
  rw [littlewoodExtensionEval_apply, littlewoodPolyEval_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [spliceSigns, hkn]
  · rw [littlewoodSeriesEval_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hk : ¬ k + (n + 1) ≤ n := by omega
    simp only [spliceSigns, hk, ↓reduceIte, add_tsub_cancel_right, pow_add]
    ring

theorem littlewoodSeriesEval_eq_littlewoodExtensionEval (n : ℕ) (c : ℕ → Bool)
    {z : ℂ} (hz : ‖z‖ < 1) :
    littlewoodSeriesEval c z = littlewoodExtensionEval n c (fun k ↦ c (k + (n + 1))) z := by
  rw [littlewoodExtensionEval_eq_littlewoodSeriesEval n c _ hz]
  congr 1
  funext k
  by_cases hkn : k ≤ n
  · simp [spliceSigns, hkn]
  · have hsub : k - (n + 1) + (n + 1) = k := Nat.sub_add_cancel (by omega)
    simp [spliceSigns, hkn, hsub]

theorem littlewoodPolyEval_zero (n : ℕ) (c : ℕ → Bool) :
    littlewoodPolyEval n c 0 = littlewoodSign (c 0) := by
  rw [littlewoodPolyEval_apply, Finset.sum_range_succ']
  simp

theorem littlewoodSeriesEval_zero (c : ℕ → Bool) :
    littlewoodSeriesEval c 0 = littlewoodSign (c 0) := by
  rw [littlewoodSeriesEval_apply, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

theorem norm_littlewoodSeriesEval_le {c : ℕ → Bool} {z : ℂ} (hz : ‖z‖ < 1) :
    ‖littlewoodSeriesEval c z‖ ≤ (1 - ‖z‖)⁻¹ := by
  calc
    ‖littlewoodSeriesEval c z‖
      ≤ ∑' k : ℕ, ‖littlewoodSign (c k) * z ^ k‖ :=
        norm_tsum_le_tsum_norm (summable_littlewoodSeries c hz).norm
    _ = ∑' k : ℕ, ‖z‖ ^ k := by
        refine tsum_congr fun k ↦ ?_
        simp [norm_pow]
    _ = (1 - ‖z‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg z) hz

theorem norm_littlewoodSeriesEval_sub_poly_le (n : ℕ) (c : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖littlewoodSeriesEval c z - littlewoodPolyEval n c z‖ ≤ ‖z‖ ^ (n + 1) * (1 - ‖z‖)⁻¹ := by
  have heq : littlewoodSeriesEval c z - littlewoodPolyEval n c z =
      z ^ (n + 1) * littlewoodSeriesEval (fun k ↦ c (k + (n + 1))) z := by
    rw [littlewoodSeriesEval_eq_littlewoodExtensionEval n c hz, littlewoodExtensionEval_apply]
    ring
  rw [heq, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_littlewoodSeriesEval_le hz) (pow_nonneg (norm_nonneg z) _)

/-- The set $\mathcal{Z}_n$ of roots in the open unit disk $\mathbb{D}$ of all degree-$n$
Littlewood polynomials ($n \ge 1$). -/
@[expose] def littlewoodPolyRoots (n : ℕ) : Set ℂ :=
  {α ∈ Metric.ball (0 : ℂ) 1 | ∃ c : ℕ → Bool, littlewoodPolyEval n c α = 0}

/-- The set $\mathcal{Z}_\infty$ of roots in the open unit disk $\mathbb{D}$ of all Littlewood
power series. -/
@[expose] def littlewoodSeriesRoots : Set ℂ :=
  {α ∈ Metric.ball (0 : ℂ) 1 | ∃ c : ℕ → Bool, littlewoodSeriesEval c α = 0}

/-- Every Littlewood series root in $\mathbb{D}$ satisfies $1/2 \le \|z\| < 1$. -/
theorem littlewoodSeriesRoots_subset_annulus :
    littlewoodSeriesRoots ⊆ {z : ℂ | (1 / 2 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 1} := by
  rintro z ⟨hzD, c, hcz⟩
  simp only [Metric.mem_ball, dist_zero_right] at hzD
  refine ⟨?_, hzD⟩
  by_contra hlt
  push Not at hlt
  have h0 : littlewoodSeriesEval c z = littlewoodSign (c 0) +
      z * littlewoodSeriesEval (fun k ↦ c (k + 1)) z := by
    simpa [littlewoodPolyEval_apply] using littlewoodSeriesEval_eq_littlewoodExtensionEval 0 c hzD
  have htail : ‖z * littlewoodSeriesEval (fun k ↦ c (k + 1)) z‖ < 1 := by
    rw [norm_mul]
    have h1 : (1 - ‖z‖)⁻¹ < 2 := by
      have hpos : 0 < 1 - ‖z‖ := by linarith
      rw [inv_lt_comm₀ hpos (by norm_num)]
      linarith
    have h2 : ‖littlewoodSeriesEval (fun k ↦ c (k + 1)) z‖ ≤ 2 :=
      (norm_littlewoodSeriesEval_le hzD).trans h1.le
    nlinarith [norm_nonneg z]
  have hne : littlewoodSeriesEval c z ≠ 0 := by
    intro hzero
    have hsign : littlewoodSign (c 0) = -(z * littlewoodSeriesEval (fun k ↦ c (k + 1)) z) :=
      eq_neg_of_add_eq_zero_left (h0.symm.trans hzero)
    have hnorm : ‖littlewoodSign (c 0)‖ = ‖z * littlewoodSeriesEval (fun k ↦ c (k + 1)) z‖ := by
      rw [hsign, norm_neg]
    rw [norm_littlewoodSign] at hnorm
    linarith
  exact hne hcz

/-- Inversion symmetry: if $\alpha \neq 0$ is a root of a degree-$n$ Littlewood polynomial, then
$\alpha^{-1}$ is also a root of a degree-$n$ Littlewood polynomial (the reciprocal polynomial). -/
theorem inv_mem_littlewoodPolyRoots {n : ℕ} {α : ℂ} (hα0 : α ≠ 0) (c : ℕ → Bool)
    (hc : littlewoodPolyEval n c α = 0) :
    littlewoodPolyEval n (fun k ↦ c (n - k)) α⁻¹ = 0 := by
  have hsum : littlewoodPolyEval n (fun k ↦ c (n - k)) α⁻¹ =
      (α⁻¹) ^ n * littlewoodPolyEval n c α := by
    rw [littlewoodPolyEval_apply, littlewoodPolyEval_apply, Finset.mul_sum, ← Finset.sum_flip]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n - (n - k) = k := Nat.sub_sub_self hkn
    rw [hsub]
    have hpow : (α⁻¹) ^ (n - k) = (α⁻¹) ^ n * α ^ k := by
      rw [inv_pow, inv_pow]
      field_simp [hα0]
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow]
    ring
  rw [hsum, hc, mul_zero]

/-- Periodic extension of a degree-$n$ Littlewood polynomial `p` via $p(z)(1 - z^{n+1})^{-1}$
realizes every root in $\mathcal{Z}_n$ as a root in $\mathcal{Z}_\infty$. -/
theorem littlewoodPolyRoots_subset_littlewoodSeriesRoots (n : ℕ) :
    littlewoodPolyRoots n ⊆ littlewoodSeriesRoots := by
  rintro α ⟨hαD, p, hp⟩
  simp only [Metric.mem_ball, dist_zero_right] at hαD
  refine ⟨by simpa using hαD, fun k ↦ p (k % (n + 1)), ?_⟩
  let q : ℕ → Bool := fun k ↦ p (k % (n + 1))
  have hrec : littlewoodSeriesEval q α =
      littlewoodPolyEval n p α + α ^ (n + 1) * littlewoodSeriesEval q α := by
    have h1 := littlewoodSeriesEval_eq_littlewoodExtensionEval n q hαD
    rw [littlewoodExtensionEval_apply] at h1
    have hpref : littlewoodPolyEval n q α = littlewoodPolyEval n p α := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < n + 1 := Finset.mem_range.mp hk
      simp [q, Nat.mod_eq_of_lt hlt]
    have hshift : (fun k ↦ q (k + (n + 1))) = q := by
      funext k
      simp [q]
    rw [hpref, hshift] at h1
    exact h1
  have hne : (1 : ℂ) - α ^ (n + 1) ≠ 0 := by
    intro h0
    have hnorm : ‖α‖ ^ (n + 1) = 1 := by
      rw [← norm_pow]
      have : α ^ (n + 1) = 1 := (sub_eq_zero.mp h0).symm
      simp [this]
    have hlt : ‖α‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg α) hαD (Nat.succ_ne_zero n)
    linarith
  have hmul : (1 - α ^ (n + 1)) * littlewoodSeriesEval q α = 0 := by
    calc
      (1 - α ^ (n + 1)) * littlewoodSeriesEval q α
        = littlewoodSeriesEval q α - α ^ (n + 1) * littlewoodSeriesEval q α := by ring
      _ = littlewoodPolyEval n p α := by linear_combination hrec
      _ = 0 := hp
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Strict inclusion $\bigcup_{n \ge 1} \mathcal{Z}_n \subsetneq \mathcal{Z}_\infty$:
$1/2 \in \mathcal{Z}_\infty$ (as a root of $1 - \sum_{k=1}^\infty z^k$) whereas $1/2 \notin
\mathcal{Z}_n$ for every $n \ge 1$. -/
theorem half_mem_littlewoodSeriesRoots_and_not_polyRoots :
    ((1 / 2 : ℂ) ∈ littlewoodSeriesRoots) ∧ ∀ n : ℕ, (1 / 2 : ℂ) ∉ littlewoodPolyRoots n := by
  refine ⟨⟨?_, fun k ↦ k == 0, ?_⟩, ?_⟩
  · norm_num [Metric.mem_ball]
  · have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    rw [littlewoodSeriesEval_eq_littlewoodExtensionEval 0 (fun k ↦ k == 0) hhalf,
      littlewoodExtensionEval_apply, littlewoodPolyEval_apply, Finset.sum_range_one]
    have htail : littlewoodSeriesEval (fun k ↦ (k + 1) == 0) (1 / 2 : ℂ) = -2 := by
      have hcongr : littlewoodSeriesEval (fun k ↦ (k + 1) == 0) (1 / 2 : ℂ) =
          -((1 : ℂ) - (1 / 2 : ℂ))⁻¹ := by
        rw [littlewoodSeriesEval_apply, ← tsum_geometric_of_norm_lt_one hhalf, ← tsum_neg]
        refine tsum_congr fun k ↦ ?_
        simp
      rw [hcongr]
      norm_num
    rw [htail]
    norm_num
  · intro n ⟨_, c, hc⟩
    have h2 : (2 : ℂ) ^ n * littlewoodPolyEval n c (1 / 2 : ℂ) = 0 := by
      rw [hc, mul_zero]
    rw [littlewoodPolyEval_apply, Finset.mul_sum] at h2
    have hodd : ∀ m : ℕ, ∃ z : ℤ,
        ∑ k ∈ Finset.range (m + 1), (2 : ℂ) ^ m * (littlewoodSign (c k) * (1 / 2 : ℂ) ^ k) =
          (2 * z + 1 : ℤ) := by
      intro m
      induction m with
      | zero =>
        rw [Finset.sum_range_one]
        rcases c 0 with _ | _
        · exact ⟨-1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        rw [Finset.sum_range_succ]
        have hprefix : ∑ k ∈ Finset.range (m + 1),
            (2 : ℂ) ^ (m + 1) * (littlewoodSign (c k) * (1 / 2 : ℂ) ^ k) =
            2 * ∑ k ∈ Finset.range (m + 1),
              (2 : ℂ) ^ m * (littlewoodSign (c k) * (1 / 2 : ℂ) ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ']
          ring
        have hlast : (2 : ℂ) ^ (m + 1) * (littlewoodSign (c (m + 1)) * (1 / 2 : ℂ) ^ (m + 1)) =
            littlewoodSign (c (m + 1)) := by
          calc
            (2 : ℂ) ^ (m + 1) * (littlewoodSign (c (m + 1)) * (1 / 2 : ℂ) ^ (m + 1))
              = littlewoodSign (c (m + 1)) * ((2 : ℂ) * (1 / 2 : ℂ)) ^ (m + 1) := by
                rw [mul_pow]; ring
            _ = littlewoodSign (c (m + 1)) := by norm_num
        rw [hprefix, hz, hlast]
        rcases c (m + 1) with _ | _
        · refine ⟨2 * z, ?_⟩
          push_cast
          norm_num
          ring
        · refine ⟨2 * z + 1, ?_⟩
          push_cast
          norm_num
    obtain ⟨z, hz⟩ := hodd n
    rw [hz] at h2
    have hint : (2 * z + 1 : ℤ) = 0 := Int.cast_eq_zero.mp h2
    omega

/-- The union $\bigcup_{n \ge 1} \mathcal{Z}_n$ of polynomial root sets is a strict subset of
the power-series root set $\mathcal{Z}_\infty$ (`main.tex:150–151`). -/
theorem iUnion_littlewoodPolyRoots_ssubset_littlewoodSeriesRoots :
    (⋃ n : ℕ, littlewoodPolyRoots (n + 1)) ⊂ littlewoodSeriesRoots := by
  refine ssubset_iff_subset_ne.mpr ⟨iUnion_subset fun n ↦
    littlewoodPolyRoots_subset_littlewoodSeriesRoots (n + 1), fun heq ↦ ?_⟩
  obtain ⟨hhalf_in, hhalf_out⟩ := half_mem_littlewoodSeriesRoots_and_not_polyRoots
  rw [← heq, mem_iUnion] at hhalf_in
  obtain ⟨n, hn⟩ := hhalf_in
  exact hhalf_out (n + 1) hn

/-- The set $R(P_n)$ of roots in $\mathbb{D}$ of all Littlewood extensions $G_{P_n, f}$ of the
degree-$n$ prefix of `p`. -/
@[expose] def extensionRootSet (n : ℕ) (p : ℕ → Bool) : Set ℂ :=
  {z ∈ Metric.ball (0 : ℂ) 1 | ∃ f : ℕ → Bool, littlewoodExtensionEval n p f z = 0}

/-- The extension root sets $R(P_n)$ form a decreasing sequence in $n$. -/
theorem extensionRootSet_anti (p : ℕ → Bool) :
    Antitone fun n : ℕ ↦ extensionRootSet n p := by
  intro m n hmn z ⟨hzD, f, hf⟩
  simp only [Metric.mem_ball, dist_zero_right] at hzD
  refine ⟨by simpa using hzD, fun k ↦ if k < n - m then p (m + 1 + k) else f (k - (n - m)), ?_⟩
  have h1 := littlewoodExtensionEval_eq_littlewoodSeriesEval m p
    (fun k ↦ if k < n - m then p (m + 1 + k) else f (k - (n - m))) hzD
  have h2 := littlewoodExtensionEval_eq_littlewoodSeriesEval n p f hzD
  rw [h1, ← hf, h2]
  congr 1
  funext k
  by_cases hkm : k ≤ m
  · have hkn : k ≤ n := hkm.trans hmn
    simp [spliceSigns, hkm, hkn]
  · by_cases hkn : k ≤ n
    · have hlt : k - (m + 1) < n - m := by omega
      have hidx : m + 1 + (k - (m + 1)) = k := by omega
      simp [spliceSigns, hkm, hkn, hlt, hidx]
    · have hnlt : ¬ k - (m + 1) < n - m := by omega
      have hidx : k - (m + 1) - (n - m) = k - (n + 1) := by omega
      simp [spliceSigns, hkm, hkn, hnlt, hidx]

/-- The zero set of a Littlewood series $P$ in $\mathbb{D}$ equals $\bigcap_{n \ge 1} R(P_n)$. -/
theorem iInter_extensionRootSet_eq_zeroSet (p : ℕ → Bool) :
    (⋂ n : ℕ, extensionRootSet (n + 1) p) =
      {α ∈ Metric.ball (0 : ℂ) 1 | littlewoodSeriesEval p α = 0} := by
  ext α
  simp only [mem_iInter, extensionRootSet, mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  refine ⟨fun h ↦ ⟨(h 0).1, ?_⟩, fun ⟨hαD, hp⟩ n ↦ ⟨hαD, fun k ↦ p (k + (n + 2)), ?_⟩⟩
  · have hαD : ‖α‖ < 1 := (h 0).1
    refine tendsto_nhds_unique (f := fun n ↦ littlewoodPolyEval (n + 1) p α) (l := atTop) ?_ ?_
    · have hbound : ∀ n : ℕ,
          ‖littlewoodPolyEval (n + 1) p α - littlewoodSeriesEval p α‖ ≤
            ‖α‖ ^ (n + 2) * (1 - ‖α‖)⁻¹ := fun n ↦ by
        rw [norm_sub_rev]
        exact norm_littlewoodSeriesEval_sub_poly_le (n + 1) p hαD
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      have hpow : Tendsto (fun n : ℕ ↦ ‖α‖ ^ (n + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hαD).comp (tendsto_add_atTop_nat 2)
      simpa using hpow.mul_const (1 - ‖α‖)⁻¹
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n : ℕ,
          ‖littlewoodPolyEval (n + 1) p α - 0‖ ≤ ‖α‖ ^ (n + 2) * (1 - ‖α‖)⁻¹ := fun n ↦ by
        obtain ⟨_, f, hf⟩ := h n
        have heq : littlewoodPolyEval (n + 1) p α =
            -(α ^ (n + 2) * littlewoodSeriesEval f α) := by
          rw [littlewoodExtensionEval_apply] at hf
          have hpow : α ^ (n + 1 + 1) = α ^ (n + 2) := rfl
          rw [hpow] at hf
          linear_combination hf
        rw [sub_zero, heq, norm_neg, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (norm_littlewoodSeriesEval_le hαD)
          (pow_nonneg (norm_nonneg α) _)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      have hpow : Tendsto (fun n : ℕ ↦ ‖α‖ ^ (n + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hαD).comp (tendsto_add_atTop_nat 2)
      simpa using hpow.mul_const (1 - ‖α‖)⁻¹
  · rw [← littlewoodSeriesEval_eq_littlewoodExtensionEval (n + 1) p hαD, hp]

/-! ### 2. Dragon Curves as IFS Attractors and Values of Littlewood Series -/

/-- The two similarity contractions $\phi_\pm(w) = \pm 1 + \alpha w$ generating the dragon curve
associated with $\alpha \in \mathbb{D}$. -/
@[expose] def dragonBranch (α : ℂ) (b : Bool) (w : ℂ) : ℂ :=
  littlewoodSign b + α * w

/-- Definitional unfolding of `dragonBranch`. -/
theorem dragonBranch_def (α : ℂ) :
    dragonBranch α = fun b w ↦ littlewoodSign b + α * w :=
  rfl

@[simp]
theorem dragonBranch_apply (α : ℂ) (b : Bool) (w : ℂ) :
    dragonBranch α b w = littlewoodSign b + α * w :=
  rfl

/-- For $\alpha \in \mathbb{D}$ (`‖α‖ < 1`), `dragonBranch α` is a hyperbolic IFS with
contraction factor `‖α‖`. -/
theorem isHyperbolicIFSWith_dragonBranch {α : ℂ} (hα : ‖α‖ < 1) :
    Dynamics.IsHyperbolicIFSWith ⟨‖α‖, norm_nonneg α⟩ (dragonBranch α) := by
  refine Dynamics.isHyperbolicIFSWith_of_dist_le (norm_nonneg α) hα fun b x y ↦ ?_
  simp [dist_eq_norm, ← mul_sub]

/-- The dragon curve $D_\alpha \in \mathcal{K}(\mathbb{C})$ associated with $\alpha \in \mathbb{D}$,
defined as the unique nonempty compact attractor of $\phi_\pm(w) = \pm 1 + \alpha w$. -/
noncomputable def dragonCurve {α : ℂ} (hα : ‖α‖ < 1) : TopologicalSpace.NonemptyCompacts ℂ :=
  (isHyperbolicIFSWith_dragonBranch hα).attractor

/-- Self-similarity of the dragon curve: $D_\alpha = \phi_+(D_\alpha) \cup \phi_-(D_\alpha)$. -/
theorem dragonCurve_selfSimilar {α : ℂ} (hα : ‖α‖ < 1) :
    (dragonBranch α true '' (dragonCurve hα : Set ℂ)) ∪
      (dragonBranch α false '' (dragonCurve hα : Set ℂ)) = (dragonCurve hα : Set ℂ) := by
  have hunion :=
    Dynamics.iUnion_image_attractor (isHyperbolicIFSWith_dragonBranch hα).isHyperbolicIFS
  rw [← (isHyperbolicIFSWith_dragonBranch hα).attractor_eq] at hunion
  change (⋃ b : Bool, dragonBranch α b '' (dragonCurve hα : Set ℂ)) = (dragonCurve hα : Set ℂ)
    at hunion
  conv_rhs => rw [← hunion]
  ext z
  simp only [mem_union, mem_iUnion, Bool.exists_bool]
  tauto

/-- Characterization of the dragon curve $D_\alpha$ as the set of values $\{f(\alpha) : f \in
\mathcal{L}_\infty\}$ of all Littlewood power series at $\alpha$. -/
theorem coe_dragonCurve_eq_range_littlewoodSeriesEval {α : ℂ} (hα : ‖α‖ < 1) :
    (dragonCurve hα : Set ℂ) = Set.range (fun f : ℕ → Bool ↦ littlewoodSeriesEval f α) := by
  have hcont : Continuous (fun f : ℕ → Bool ↦ littlewoodSeriesEval f α) := by
    have hunif : TendstoUniformly (fun (n : ℕ) (f : ℕ → Bool) ↦ littlewoodPolyEval n f α)
        (fun f : ℕ → Bool ↦ littlewoodSeriesEval f α) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have htend : Tendsto (fun n : ℕ ↦ ‖α‖ ^ (n + 1) * (1 - ‖α‖)⁻¹) atTop (𝓝 0) := by
        have hpow : Tendsto (fun n : ℕ ↦ ‖α‖ ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα).comp (tendsto_add_atTop_nat 1)
        simpa using hpow.mul_const (1 - ‖α‖)⁻¹
      filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn f
      rw [dist_eq_norm]
      exact (norm_littlewoodSeriesEval_sub_poly_le n f hα).trans_lt hn
    refine hunif.continuous (Filter.Frequently.of_forall fun n ↦ ?_)
    simp_rw [littlewoodPolyEval_apply]
    have hsum : Continuous (∑ k ∈ Finset.range (n + 1),
        fun f : ℕ → Bool ↦ littlewoodSign (f k) * α ^ k) :=
      Finset.sum_induction _ (fun g ↦ Continuous g) (fun _ _ ha hb ↦ ha.add hb)
        (continuous_const : Continuous fun _ : ℕ → Bool ↦ (0 : ℂ)) fun k _ ↦
          ((continuous_of_discreteTopology (f := littlewoodSign)).comp
            (continuous_apply k)).mul continuous_const
    exact hsum.congr fun f ↦ Finset.sum_apply f _ _
  let K : TopologicalSpace.NonemptyCompacts ℂ :=
    ⟨⟨Set.range (fun f : ℕ → Bool ↦ littlewoodSeriesEval f α), isCompact_range hcont⟩,
      Set.range_nonempty _⟩
  have hfix : (⋃ b : Bool, dragonBranch α b '' (K : Set ℂ)) = (K : Set ℂ) := by
    ext w
    simp only [K, NonemptyCompacts.coe_mk, mem_iUnion, mem_image, dragonBranch_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, _, ⟨f, rfl⟩, rfl⟩
      refine ⟨fun k ↦ match k with | 0 => b | k + 1 => f k, ?_⟩
      have hsplit := littlewoodSeriesEval_eq_littlewoodExtensionEval 0
        (fun k ↦ match k with | 0 => b | k + 1 => f k) hα
      simp only [littlewoodExtensionEval_apply, littlewoodPolyEval_apply, Finset.sum_range_one,
        pow_zero, mul_one, zero_add, pow_one] at hsplit
      exact hsplit
    · rintro ⟨f, rfl⟩
      refine ⟨f 0, littlewoodSeriesEval (fun k ↦ f (k + 1)) α, ⟨fun k ↦ f (k + 1), rfl⟩, ?_⟩
      have hsplit := littlewoodSeriesEval_eq_littlewoodExtensionEval 0 f hα
      simp only [littlewoodExtensionEval_apply, littlewoodPolyEval_apply, Finset.sum_range_one,
        pow_zero, mul_one, zero_add, pow_one] at hsplit
      dsimp only
      exact hsplit.symm
  have hKeq : K = (isHyperbolicIFSWith_dragonBranch hα).isHyperbolicIFS.attractor :=
    Dynamics.eq_attractor_of_iUnion_image_eq _ hfix
  rw [dragonCurve, (isHyperbolicIFSWith_dragonBranch hα).attractor_eq, ← hKeq]
  rfl

/-- The rescaled and rotated dragon curve $\mathcal{D}_\alpha = P'(\alpha)^{-1} D_\alpha$
associated with a Littlewood series `c` at $\alpha \in \mathbb{D}$. -/
noncomputable def scaledDragonCurve (c : ℕ → Bool) {α : ℂ} (hα : ‖α‖ < 1) :
    TopologicalSpace.NonemptyCompacts ℂ :=
  (dragonCurve hα).map (fun w ↦ (deriv (littlewoodSeriesEval c) α)⁻¹ * w)
    (continuous_const.mul continuous_id)

theorem coe_scaledDragonCurve_eq (c : ℕ → Bool) {α : ℂ} (hα : ‖α‖ < 1) :
    (scaledDragonCurve c hα : Set ℂ) =
      Set.range (fun f : ℕ → Bool ↦
        (deriv (littlewoodSeriesEval c) α)⁻¹ * littlewoodSeriesEval f α) := by
  rw [scaledDragonCurve, NonemptyCompacts.coe_map, coe_dragonCurve_eq_range_littlewoodSeriesEval hα,
    ← Set.range_comp]
  rfl

/-! ### 3. Regularity ($\kappa$-Goodness), Magnifying Affine Map, and Derivatives -/

/-- A Littlewood series `c` is $\kappa$-good with respect to $K \subset \mathbb{D}$ if every
root $\alpha \in K$ of `littlewoodSeriesEval c` satisfies
`κ ≤ ‖deriv (littlewoodSeriesEval c) α‖`. -/
@[expose] def IsKappaGood (K : Set ℂ) (κ : ℝ) (c : ℕ → Bool) : Prop :=
  ∀ α ∈ K, littlewoodSeriesEval c α = 0 → κ ≤ ‖deriv (littlewoodSeriesEval c) α‖

/-- Definitional unfolding of `IsKappaGood`. -/
theorem isKappaGood_def (K : Set ℂ) (κ : ℝ) (c : ℕ → Bool) :
    IsKappaGood K κ c =
      ∀ α ∈ K, littlewoodSeriesEval c α = 0 → κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ :=
  rfl

@[simp, grind =]
theorem isKappaGood_iff (K : Set ℂ) (κ : ℝ) (c : ℕ → Bool) :
    IsKappaGood K κ c ↔
      ∀ α ∈ K, littlewoodSeriesEval c α = 0 → κ ≤ ‖deriv (littlewoodSeriesEval c) α‖ :=
  Iff.rfl

/-- The magnifying affine transformation $T_{n, \xi}(z) = (z - \xi) / \xi^{n+1}$. -/
@[expose] noncomputable def magnifyMap (n : ℕ) (ξ z : ℂ) : ℂ :=
  (z - ξ) / ξ ^ (n + 1)

/-- Definitional unfolding of `magnifyMap`. -/
theorem magnifyMap_def (n : ℕ) (ξ : ℂ) :
    magnifyMap n ξ = fun z ↦ (z - ξ) / ξ ^ (n + 1) :=
  rfl

@[simp]
theorem magnifyMap_apply (n : ℕ) (ξ z : ℂ) :
    magnifyMap n ξ z = (z - ξ) / ξ ^ (n + 1) :=
  rfl

/-- Summability of the differentiated series $\sum_k (k)_j r^k$ for $0 \le r < 1$. -/
theorem summable_descFactorial_mul_pow (j : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ (Nat.descFactorial (k + j) j : ℝ) * r ^ k := by
  by_cases hr : r = 0
  · subst hr
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [hk0]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    refine summable_of_ratio_test_tendsto_lt_one hr1
      (Filter.Eventually.of_forall fun k ↦ by
        have hpos : 0 < Nat.descFactorial (k + j) j := Nat.descFactorial_pos.mpr (by omega)
        positivity) ?_
    have hlim : Tendsto (fun k : ℕ ↦ (((k + 1 + j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * r)
        atTop (𝓝 (1 * r)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (((k + 1 + j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)))
          atTop (𝓝 1) := by
        have hsplit : (fun k : ℕ ↦ (((k + 1 + j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
            fun k : ℕ ↦ 1 + (j : ℝ) * (1 / ((k : ℝ) + 1)) := by
          funext k
          push_cast
          have hne : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
        rw [hsplit]
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      exact h1.mul_const r
    rw [one_mul] at hlim
    refine hlim.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
    have hpos1 : 0 < (Nat.descFactorial (k + j) j : ℝ) * r ^ k := by
      have hp : 0 < Nat.descFactorial (k + j) j := Nat.descFactorial_pos.mpr (by omega)
      positivity
    have hpos2 : 0 < (Nat.descFactorial (k + 1 + j) j : ℝ) * r ^ (k + 1) := by
      have hp : 0 < Nat.descFactorial (k + 1 + j) j := Nat.descFactorial_pos.mpr (by omega)
      positivity
    dsimp only
    rw [Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le]
    have hdesc : (Nat.descFactorial (k + 1 + j) j : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((k + 1 + j : ℕ) : ℝ) * (Nat.descFactorial (k + j) j : ℝ) := by
      have hnat :
          (k + 1 + j).descFactorial j * (k + 1) = (k + 1 + j) * (k + j).descFactorial j := by
        have h1 : (k + 1 + j).descFactorial (j + 1) = (k + 1 + j).descFactorial j * (k + 1) := by
          have hsub : k + 1 + j - j = k + 1 := by omega
          rw [Nat.descFactorial_succ, hsub]
          ring
        have h2 : (k + 1 + j).descFactorial (j + 1) = (k + 1 + j) * (k + j).descFactorial j := by
          have hadd : k + 1 + j = (k + j) + 1 := by omega
          rw [hadd]
          exact Nat.succ_descFactorial_succ (k + j) j
        linarith
      exact_mod_cast hnat
    have hden1 : (Nat.descFactorial (k + j) j : ℝ) ≠ 0 := by
      have hp : 0 < Nat.descFactorial (k + j) j := Nat.descFactorial_pos.mpr (by omega)
      positivity
    have hden2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hden1, hden2, hrpos.ne']
    linarith [mul_comm (Nat.descFactorial (k + 1 + j) j : ℝ) ((k + 1 : ℕ) : ℝ)]

/-- Explicit power series expansion for the $j$-th derivative $P^{(j)}(z)$ on $\mathbb{D}$:
$P^{(j)}(z) = \sum_{k=j}^\infty \varepsilon_k (k)_j z^{k-j}$. -/
theorem iteratedDeriv_littlewoodSeriesEval (j : ℕ) (c : ℕ → Bool) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv j (littlewoodSeriesEval c) z =
        ∑' k : ℕ, littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * z ^ k := by
  induction j with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero, littlewoodSeriesEval_apply]
  | succ j ih =>
    intro z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨r, hzr, hr1⟩ := exists_between hz
    have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
    have hball_open : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
    have hmem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hzr
    have hd : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
        HasDerivAt
          (fun u : ℂ ↦ littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * u ^ k)
          (littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) *
            ((k : ℂ) * w ^ (k - 1))) w := fun k w _ ↦
      (hasDerivAt_pow k w).const_mul
        (littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ))
    have hbound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
        ‖littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) *
          ((k : ℂ) * w ^ (k - 1))‖ ≤
          (Nat.descFactorial (k + j) j : ℝ) * ((k : ℝ) * r ^ (k - 1)) := by
      intro k w hw
      simp only [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_mul, norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_natCast,
        norm_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (Nat.cast_nonneg k))
        (Nat.cast_nonneg _)
    have hsum_bound : Summable fun k : ℕ ↦
        (Nat.descFactorial (k + j) j : ℝ) * ((k : ℝ) * r ^ (k - 1)) := by
      rw [← summable_nat_add_iff 1]
      have hsucc := summable_descFactorial_mul_pow (j + 1) hr0 hr1
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsucc
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hdesc : Nat.descFactorial (k + 1 + j) j * (k + 1) =
          Nat.descFactorial (k + (j + 1)) (j + 1) := by
        have hidx : k + 1 + j = (k + j) + 1 := by omega
        have hidx2 : k + (j + 1) = (k + j) + 1 := by omega
        have h1 : ((k + j) + 1).descFactorial (j + 1) =
            (k + 1) * ((k + j) + 1).descFactorial j := by
          rw [Nat.descFactorial_succ]
          congr 1
          omega
        rw [hidx, hidx2, mul_comm, ← h1]
      have hdescR : (Nat.descFactorial (k + 1 + j) j : ℝ) * ((k : ℝ) + 1) =
          (Nat.descFactorial (k + (j + 1)) (j + 1) : ℝ) := by
        exact_mod_cast hdesc
      calc
        (Nat.descFactorial (k + 1 + j) j : ℝ) * (((k : ℝ) + 1) * r ^ k)
          = ((Nat.descFactorial (k + 1 + j) j : ℝ) * ((k : ℝ) + 1)) * r ^ k := by ring
        _ ≤ (Nat.descFactorial (k + (j + 1)) (j + 1) : ℝ) * r ^ k := by rw [hdescR]
    have hsum_at : Summable fun k : ℕ ↦
        littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * z ^ k := by
      refine Summable.of_norm_bounded (g := fun k : ℕ ↦
          (Nat.descFactorial (k + j) j : ℝ) * r ^ k)
        (summable_descFactorial_mul_pow j hr0 hr1) fun k ↦ ?_
      rw [norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr.le _)
        (Nat.cast_nonneg _)
    have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hsum_bound hball_open
      (convex_ball (0 : ℂ) r).isPreconnected hd hbound (y := z) hmem hsum_at hmem
    have hcongr : ∀ᶠ w in 𝓝 z, iteratedDeriv j (littlewoodSeriesEval c) w =
        ∑' k : ℕ, littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) * w ^ k := by
      have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
      filter_upwards [Metric.isOpen_ball.mem_nhds hz1] with w hw
      exact ih w hw
    have hderiv_eq : deriv (iteratedDeriv j (littlewoodSeriesEval c)) z =
        ∑' k : ℕ, littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) *
          ((k : ℂ) * z ^ (k - 1)) :=
      (htsum_deriv.congr_of_eventuallyEq hcongr).deriv
    rw [iteratedDeriv_succ, hderiv_eq]
    have hsum_deriv : Summable fun k : ℕ ↦
        littlewoodSign (c (k + j)) * (Nat.descFactorial (k + j) j : ℂ) *
          ((k : ℂ) * z ^ (k - 1)) :=
      Summable.of_norm_bounded (g := fun k : ℕ ↦
          (Nat.descFactorial (k + j) j : ℝ) * ((k : ℝ) * r ^ (k - 1)))
        hsum_bound fun k ↦ hbound k z hmem
    rw [hsum_deriv.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hidx : k + 1 + j = (k + j) + 1 := by omega
    have hidx2 : k + (j + 1) = (k + j) + 1 := by omega
    have hdesc : Nat.descFactorial (k + (j + 1)) j * (k + 1) =
        Nat.descFactorial (k + (j + 1)) (j + 1) := by
      have h1 : ((k + j) + 1).descFactorial (j + 1) =
          (k + 1) * ((k + j) + 1).descFactorial j := by
        rw [Nat.descFactorial_succ]
        congr 1
        omega
      rw [hidx2, mul_comm, ← h1]
    have hdescC : (Nat.descFactorial (k + (j + 1)) j : ℂ) * ((k + 1 : ℕ) : ℂ) =
        (Nat.descFactorial (k + (j + 1)) (j + 1) : ℂ) := by
      exact_mod_cast hdesc
    rw [show k + 1 + j = k + (j + 1) by omega, Nat.add_sub_cancel]
    calc
      littlewoodSign (c (k + (j + 1))) * (Nat.descFactorial (k + (j + 1)) j : ℂ) *
          (((k + 1 : ℕ) : ℂ) * z ^ k)
        = littlewoodSign (c (k + (j + 1))) *
            ((Nat.descFactorial (k + (j + 1)) j : ℂ) * ((k + 1 : ℕ) : ℂ)) * z ^ k := by ring
      _ = littlewoodSign (c (k + (j + 1))) *
            (Nat.descFactorial (k + (j + 1)) (j + 1) : ℂ) * z ^ k := by rw [hdescC]

/-- Every Littlewood series is complex-analytic on the open unit disk $\mathbb{D}$. -/
theorem analyticOnNhd_littlewoodSeriesEval (c : ℕ → Bool) :
    AnalyticOnNhd ℂ (littlewoodSeriesEval c) (Metric.ball (0 : ℂ) 1) := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) Metric.isOpen_ball
  simp only [Metric.mem_ball, dist_zero_right] at hz
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  have hball_open : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hmem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hzr
  have hd : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun u : ℂ ↦ littlewoodSign (c k) * u ^ k)
        (littlewoodSign (c k) * ((k : ℂ) * w ^ (k - 1))) w := fun k w _ ↦
    (hasDerivAt_pow k w).const_mul _
  have hbound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖littlewoodSign (c k) * ((k : ℂ) * w ^ (k - 1))‖ ≤ (k : ℝ) * r ^ (k - 1) := by
    intro k w hw
    simp only [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul, norm_mul, norm_littlewoodSign, one_mul, norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw.le _) (Nat.cast_nonneg k)
  have hsum_bound : Summable fun k : ℕ ↦ (k : ℝ) * r ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    have h0 := summable_descFactorial_mul_pow 1 hr0 hr1
    simpa [Nat.descFactorial_one] using h0
  exact (hasDerivAt_tsum_of_isPreconnected hsum_bound hball_open
    (convex_ball (0 : ℂ) r).isPreconnected hd hbound (y := z) hmem
    (summable_littlewoodSeries c hz) hmem).differentiableAt.differentiableWithinAt

/-- Every Littlewood polynomial is entire. -/
theorem analyticOnNhd_littlewoodPolyEval (n : ℕ) (c : ℕ → Bool) :
    AnalyticOnNhd ℂ (littlewoodPolyEval n c) Set.univ := by
  have hd : Differentiable ℂ (littlewoodPolyEval n c) := by
    intro z
    rw [littlewoodPolyEval_def]
    fun_prop
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

/-- Explicit formula for the $j$-th derivative of a degree-$n$ Littlewood polynomial:
$P_n^{(j)}(z) = \sum_{k=j}^n \varepsilon_k (k)_j z^{k-j}$. -/
theorem iteratedDeriv_littlewoodPolyEval (j n : ℕ) (c : ℕ → Bool) (z : ℂ) :
    iteratedDeriv j (littlewoodPolyEval n c) z =
      ∑ k ∈ Finset.range (n + 1),
        littlewoodSign (c k) * (Nat.descFactorial k j : ℂ) * z ^ (k - j) := by
  have hfn : littlewoodPolyEval n c =
      ∑ k ∈ Finset.range (n + 1), fun w : ℂ ↦ littlewoodSign (c k) * w ^ k := by
    funext w
    simp [littlewoodPolyEval_apply]
  rw [hfn, iteratedDeriv_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : iteratedDeriv j (fun w : ℂ ↦ littlewoodSign (c k) * w ^ k) z =
        littlewoodSign (c k) * iteratedDeriv j (fun w : ℂ ↦ w ^ k) z :=
      iteratedDeriv_const_mul _ (differentiable_pow k).contDiff.contDiffAt
    rw [hconst, iteratedDeriv_pow]
    ring
  · intro k _
    exact ((differentiable_pow k).const_mul _).contDiff.contDiffAt

end Papers.arxiv_2606_25440
