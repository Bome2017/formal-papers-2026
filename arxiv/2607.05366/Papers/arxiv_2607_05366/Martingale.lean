module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2607_05366.Process

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted Profile Laplace Transform and Associated Martingales

This module formalizes the weighted Laplace transform of the depth profile, its one-step
conditional expectation, the normalizing product on the half-planes $\mathcal{E}$ and
$\mathcal{E}'$, the normalized profile martingale, and almost sure convergence on $(-\infty, 2)$
for depth-weighted random recursive trees following Emmanuel Kammerer (`arXiv:2607.05366v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_05366.filtrationShift`, `Papers.arxiv_2607_05366.filtrationClamp`:
  shifted filtration $n \mapsto \mathcal{F}_{k+n}$ and clamped filtration
  $n \mapsto \mathcal{F}_{\max(n, k)}$.
* `Papers.arxiv_2607_05366.RecursiveTree.profileLaplace`: weighted Laplace transform
  $\mathcal{L}_n(z) = \sum_{v \in \mathcal{T}_n} e^{z d(v) - S_{d(v)}}$, together with its
  product-form and level-profile representations, entirety, and real-axis bounds.
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.condExp_profileLaplace_succ`: one-step
  conditional expectation $\mathbb{E}[\mathcal{L}_{n+1}(z) \mid \mathcal{F}_n] =
  (1 + e^z / Z_n) \mathcal{L}_n(z)$.
* `Papers.arxiv_2607_05366.halfPlaneE`, `Papers.arxiv_2607_05366.halfPlaneEPrime`: open
  complex half-planes $\mathcal{E} = \{\mathrm{Re}(z) < 1\}$ and
  $\mathcal{E}' = \{\mathrm{Re}(z) < 2\}$.
* `Papers.arxiv_2607_05366.normProd`, `Papers.arxiv_2607_05366.profileMartingale`:
  normalizing product $C_n(z) = \prod_{k=n_0}^{n-1} (1 + e^z / Z_k)$ and normalized martingale
  $M_n(z) = \mathcal{L}_n(z) / C_n(z)$, with holomorphicity, $L^p$ integrability, martingale
  properties, and Doob almost sure convergence on $(-\infty, 2)$.

## Source correspondence

* Section 2 (`depth_weighted_trees.tex`, lines 266–270): weighted Laplace transform of the profile
  (`RecursiveTree.profileLaplace`, `RecursiveTree.profileLaplace_eq_sum_inv_prod`,
  `RecursiveTree.profileLaplace_eq_sum_levelCount`,
  `RecursiveTree.profileLaplace_eq_tsum_levelCount`).
* Section 2, Lemma 2.1 (`depth_weighted_trees.tex`, label `lemme martingale`, lines 271–287):
  `IsDepthWeightedTreeProcess.condExp_profileLaplace_succ`.
* Section 2 (`depth_weighted_trees.tex`, lines 288–302): `halfPlaneE`, `halfPlaneEPrime`,
  `one_add_cexp_div_totalWeight_ne_zero`, `normProd`, `profileMartingale`,
  `IsDepthWeightedTreeProcess.condExp_profileMartingale_succ`,
  `IsDepthWeightedTreeProcess.martingale_profileMartingale_shift`, and
  `IsDepthWeightedTreeProcess.martingale_profileMartingale_max`.
-/

public section

namespace Papers.arxiv_2607_05366

open MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-! ### Filtration shift and clamp combinators -/

/-- Shift a `ℕ`-indexed filtration forward by `k` steps:
`filtrationShift ℱ k n = ℱ (k + n)`. -/
def filtrationShift {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    Filtration ℕ mΩ where
  seq n := ℱ (k + n)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij k)
  le' n := ℱ.le (k + n)

theorem filtrationShift_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (k : ℕ) : ⇑(filtrationShift ℱ k) = fun n ↦ ℱ (k + n) := by rfl

@[simp, grind =]
theorem filtrationShift_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (k n : ℕ) : filtrationShift ℱ k n = ℱ (k + n) := by rfl

/-- Clamp a `ℕ`-indexed filtration below at index `k`:
`filtrationClamp ℱ k n = ℱ (max n k)`. -/
def filtrationClamp {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    Filtration ℕ mΩ where
  seq n := ℱ (max n k)
  mono' _ _ hij := ℱ.mono (max_le_max_right k hij)
  le' n := ℱ.le (max n k)

theorem filtrationClamp_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (k : ℕ) : ⇑(filtrationClamp ℱ k) = fun n ↦ ℱ (max n k) := by rfl

@[simp, grind =]
theorem filtrationClamp_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (k n : ℕ) : filtrationClamp ℱ k n = ℱ (max n k) := by rfl

/-! ### Weighted Laplace transform of the depth profile -/

namespace RecursiveTree

section ProfileLaplace

variable {n : ℕ}

/-- Weighted Laplace transform $\mathcal{L}_n(z) = \sum_{v \in \mathcal{T}_n} e^{z d(v) - S_{d(v)}}$
of the depth profile of `T : RecursiveTree n`. -/
noncomputable def profileLaplace (T : RecursiveTree n) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ v : Fin (n + 1), Complex.exp (z * (T.depth v : ℂ) - (logWeightSum f (T.depth v) : ℂ))

theorem profileLaplace_def (T : RecursiveTree n) (f : ℕ → ℝ) (z : ℂ) :
    T.profileLaplace f z =
      ∑ v : Fin (n + 1), Complex.exp (z * (T.depth v : ℂ) - (logWeightSum f (T.depth v) : ℂ)) := by
  rfl

@[simp, grind =]
theorem profileLaplace_root (f : ℕ → ℝ) (z : ℂ) :
    RecursiveTree.root.profileLaplace f z = 1 := by simp [profileLaplace_def]

@[simp, grind =]
theorem profileLaplace_attach (T : RecursiveTree n) (u : Fin (n + 1)) (f : ℕ → ℝ) (z : ℂ) :
    (T.attach u).profileLaplace f z =
      T.profileLaplace f z +
        Complex.exp (z * ((T.depth u + 1 : ℕ) : ℂ) - (logWeightSum f (T.depth u + 1) : ℂ)) :=
  T.sum_attach u fun d ↦ Complex.exp (z * (d : ℂ) - (logWeightSum f d : ℂ))

/-- Product-form identity $\mathcal{L}_n(z) = \sum_{v \in \mathcal{T}_n}
(\prod_{k=0}^{d(v)-1} f(k))^{-1} e^{z d(v)}$ for strictly positive weights `f`. -/
theorem profileLaplace_eq_sum_inv_prod (T : RecursiveTree n) {f : ℕ → ℝ}
    (hf : ∀ k, 0 < f k) (z : ℂ) :
    T.profileLaplace f z =
      ∑ v : Fin (n + 1),
        ((∏ k ∈ Finset.range (T.depth v), (f k : ℂ))⁻¹ * Complex.exp (z * (T.depth v : ℂ))) := by
  rw [profileLaplace_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hexp := exp_neg_logWeightSum (d := T.depth v) fun k _ ↦ hf k
  rw [sub_eq_add_neg, add_comm, Complex.exp_add]
  have hcast : Complex.exp (-(logWeightSum f (T.depth v) : ℂ)) =
      (∏ k ∈ Finset.range (T.depth v), (f k : ℂ))⁻¹ := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, hexp]; push_cast; rfl
  rw [hcast]

/-- Finite level-sum representation
$\mathcal{L}_n(z) = \sum_{k=0}^n \mathbb{L}_n(k) e^{z k - S_k}$. -/
theorem profileLaplace_eq_sum_levelCount (T : RecursiveTree n) (f : ℕ → ℝ) (z : ℂ) :
    T.profileLaplace f z =
      ∑ k ∈ Finset.range (n + 1),
        (T.levelCount k : ℂ) * Complex.exp (z * (k : ℂ) - (logWeightSum f k : ℂ)) :=
  (T.sum_levelCount_mul fun k ↦ Complex.exp (z * (k : ℂ) - (logWeightSum f k : ℂ))).symm

/-- Summability of the infinite level-profile series for $\mathcal{L}_n(z)$ (supported on
$\{0, \ldots, n\}$). -/
theorem summable_levelCount_mul_cexp (T : RecursiveTree n) (f : ℕ → ℝ) (z : ℂ) :
    Summable (fun k : ℕ ↦
      (T.levelCount k : ℂ) * Complex.exp (z * (k : ℂ) - (logWeightSum f k : ℂ))) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
  have hlt : T.treeDepth < k :=
    T.treeDepth_le.trans_lt (Nat.lt_of_not_ge fun hle ↦ hk (Finset.mem_range.mpr (by omega)))
  simp [T.levelCount_eq_zero_of_treeDepth_lt hlt]

/-- Infinite level-sum representation
$\mathcal{L}_n(z) = \sum_{k=0}^\infty \mathbb{L}_n(k) e^{z k - S_k}$. -/
theorem profileLaplace_eq_tsum_levelCount (T : RecursiveTree n) (f : ℕ → ℝ) (z : ℂ) :
    T.profileLaplace f z =
      ∑' k : ℕ, (T.levelCount k : ℂ) * Complex.exp (z * (k : ℂ) - (logWeightSum f k : ℂ)) := by
  rw [profileLaplace_eq_sum_levelCount]
  refine (tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ ?_).symm
  have hlt : T.treeDepth < k :=
    T.treeDepth_le.trans_lt (Nat.lt_of_not_ge fun hle ↦ hk (Finset.mem_range.mpr (by omega)))
  simp [T.levelCount_eq_zero_of_treeDepth_lt hlt]

/-- For every fixed tree `T`, `z ↦ T.profileLaplace f z` is an entire holomorphic function. -/
theorem differentiable_profileLaplace (T : RecursiveTree n) (f : ℕ → ℝ) :
    Differentiable ℂ (T.profileLaplace f) := by
  have heq : T.profileLaplace f = fun z : ℂ ↦
      ∑ v : Fin (n + 1), Complex.exp (z * (T.depth v : ℂ) - (logWeightSum f (T.depth v) : ℂ)) :=
    funext (T.profileLaplace_def f)
  rw [heq]; intro z; fun_prop

/-- Continuity of `z ↦ T.profileLaplace f z` on `ℂ`. -/
theorem continuous_profileLaplace (T : RecursiveTree n) (f : ℕ → ℝ) :
    Continuous (T.profileLaplace f) := (T.differentiable_profileLaplace f).continuous

@[simp, grind =]
theorem profileLaplace_ofReal (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    T.profileLaplace f (x : ℂ) =
      ((∑ v : Fin (n + 1),
        Real.exp (x * (T.depth v : ℝ) - logWeightSum f (T.depth v)) : ℝ) : ℂ) := by
  rw [profileLaplace_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Complex.ofReal_exp]; push_cast; rfl

/-- Vanishing imaginary part of $\mathcal{L}_n(x)$ on the real axis. -/
@[grind =]
theorem profileLaplace_ofReal_im (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    (T.profileLaplace f (x : ℂ)).im = 0 := by rw [profileLaplace_ofReal, Complex.ofReal_im]

/-- Explicit real-axis formula for $\mathrm{Re}(\mathcal{L}_n(x))$. -/
theorem profileLaplace_ofReal_re (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    (T.profileLaplace f (x : ℂ)).re =
      ∑ v : Fin (n + 1), Real.exp (x * (T.depth v : ℝ) - logWeightSum f (T.depth v)) := by
  rw [profileLaplace_ofReal, Complex.ofReal_re]

/-- Real-axis level-profile decomposition of $\mathrm{Re}(\mathcal{L}_n(x))$. -/
theorem profileLaplace_ofReal_re_eq_sum_levelCount (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    (T.profileLaplace f (x : ℂ)).re =
      ∑ k ∈ Finset.range (n + 1),
        (T.levelCount k : ℝ) * Real.exp (x * (k : ℝ) - logWeightSum f k) := by
  rw [profileLaplace_ofReal_re]
  exact (T.sum_levelCount_mul fun k ↦ Real.exp (x * (k : ℝ) - logWeightSum f k)).symm

/-- For every real `x`, $\mathrm{Re}(\mathcal{L}_n(x)) > 0$. -/
theorem profileLaplace_real_pos (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    0 < (T.profileLaplace f (x : ℂ)).re := by
  rw [profileLaplace_ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- On the real axis, $\|\mathcal{L}_n(x)\| = \mathrm{Re}(\mathcal{L}_n(x))$. -/
theorem norm_profileLaplace_ofReal (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    ‖T.profileLaplace f (x : ℂ)‖ = (T.profileLaplace f (x : ℂ)).re := by
  have hpos := (T.profileLaplace_real_pos f x).le
  rw [profileLaplace_ofReal_re] at hpos ⊢
  rw [profileLaplace_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos]

/-- Triangle inequality $\|\mathcal{L}_n(z)\| \le \mathrm{Re}(\mathcal{L}_n(\mathrm{Re}(z)))$. -/
theorem norm_profileLaplace_le_ofReal_re (T : RecursiveTree n) (f : ℕ → ℝ) (z : ℂ) :
    ‖T.profileLaplace f z‖ ≤ (T.profileLaplace f (z.re : ℂ)).re := by
  rw [profileLaplace_def, profileLaplace_ofReal_re]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [Complex.norm_exp]; apply le_of_eq; congr 1; simp [Complex.sub_re, Complex.mul_re]

/-- Lower bound on $\mathrm{Re}(\mathcal{L}_n(x))$ by the contribution of a single vertex `v`. -/
theorem exp_le_profileLaplace_ofReal_re (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ)
    (v : Fin (n + 1)) :
    Real.exp (x * (T.depth v : ℝ) - logWeightSum f (T.depth v)) ≤
      (T.profileLaplace f (x : ℂ)).re := by
  rw [profileLaplace_ofReal_re]
  exact Finset.single_le_sum
    (f := fun w : Fin (n + 1) ↦ Real.exp (x * (T.depth w : ℝ) - logWeightSum f (T.depth w)))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ v)

/-- Lower bound $e^{x d(\mathcal{T}_n) - S_{d(\mathcal{T}_n)}} \le \mathrm{Re}(\mathcal{L}_n(x))$
attained at a deepest vertex of `T`. -/
theorem exp_treeDepth_le_profileLaplace_ofReal_re (T : RecursiveTree n) (f : ℕ → ℝ) (x : ℝ) :
    Real.exp (x * (T.treeDepth : ℝ) - logWeightSum f T.treeDepth) ≤
      (T.profileLaplace f (x : ℂ)).re := by
  obtain ⟨v, hv⟩ := T.exists_depth_eq_treeDepth
  rw [← hv]
  exact T.exp_le_profileLaplace_ofReal_re f x v

/-- Lower bound $e^{x k - S_k} \mathbb{L}_n(k) \le \mathrm{Re}(\mathcal{L}_n(x))$ for every level
`k : ℕ`. -/
theorem exp_mul_levelCount_le_profileLaplace_ofReal_re (T : RecursiveTree n) (f : ℕ → ℝ)
    (x : ℝ) (k : ℕ) :
    Real.exp (x * (k : ℝ) - logWeightSum f k) * (T.levelCount k : ℝ) ≤
      (T.profileLaplace f (x : ℂ)).re := by
  by_cases hk : k < n + 1
  · rw [profileLaplace_ofReal_re_eq_sum_levelCount, mul_comm]
    exact Finset.single_le_sum
      (f := fun j : ℕ ↦ (T.levelCount j : ℝ) * Real.exp (x * (j : ℝ) - logWeightSum f j))
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (Finset.mem_range.mpr hk)
  · have hlt : T.treeDepth < k := T.treeDepth_le.trans_lt (by omega)
    rw [T.levelCount_eq_zero_of_treeDepth_lt hlt, Nat.cast_zero, mul_zero]
    exact (T.profileLaplace_real_pos f x).le

end ProfileLaplace

end RecursiveTree

/-! ### Adaptedness, $L^p$ integrability, and one-step conditional expectation of $\mathcal{L}_n$ -/

namespace IsDepthWeightedTreeProcess

section ProfileLaplaceProcess

variable {f : ℕ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : (k : ℕ) → Ω → RecursiveTree k}

/-- Measurability of $\mathcal{L}_n(z)$ with respect to `treeFiltration T n`. -/
theorem measurable_profileLaplace_filtration (hT : IsDepthWeightedTreeProcess f P T)
    (n : ℕ) (z : ℂ) :
    Measurable[treeFiltration T n] (fun ω ↦ (T n ω).profileLaplace f z) :=
  (measurable_of_countable fun t : RecursiveTree n ↦ t.profileLaplace f z).comp
    (hT.measurable_tree_filtration n)

/-- Strong measurability of $\mathcal{L}_n(z)$ with respect to `treeFiltration T n`. -/
theorem stronglyMeasurable_profileLaplace_filtration (hT : IsDepthWeightedTreeProcess f P T)
    (n : ℕ) (z : ℂ) :
    StronglyMeasurable[treeFiltration T n] (fun ω ↦ (T n ω).profileLaplace f z) :=
  (hT.measurable_profileLaplace_filtration n z).stronglyMeasurable

/-- Under a finite measure, $\mathcal{L}_n(z)$ belongs to $L^p(P)$ for every $p \in [0, \infty]$. -/
theorem memLp_profileLaplace [IsFiniteMeasure P] (hT : IsDepthWeightedTreeProcess f P T)
    (n : ℕ) (z : ℂ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ (T n ω).profileLaplace f z) p P := by
  refine MemLp.of_bound
    ((hT.stronglyMeasurable_profileLaplace_filtration n z).mono
      ((treeFiltration T).le n)).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun t : RecursiveTree n ↦ ‖t.profileLaplace f z‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.le_sup' (fun t : RecursiveTree n ↦ ‖t.profileLaplace f z‖)
        (Finset.mem_univ (T n ω)))

/-- Integrability of $\mathcal{L}_n(z)$ under any finite measure. -/
theorem integrable_profileLaplace [IsFiniteMeasure P] (hT : IsDepthWeightedTreeProcess f P T)
    (n : ℕ) (z : ℂ) :
    Integrable (fun ω ↦ (T n ω).profileLaplace f z) P :=
  (hT.memLp_profileLaplace n z 1).integrable le_rfl

/-- One-step conditional expectation of the weighted profile Laplace transform:
$\mathbb{E}[\mathcal{L}_{n+1}(z) \mid \mathcal{F}_n] = (1 + e^z / Z_n) \mathcal{L}_n(z)$. -/
theorem condExp_profileLaplace_succ [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : ∀ k, 0 < f k) (z : ℂ) (n : ℕ) :
    P[fun ω ↦ (T (n + 1) ω).profileLaplace f z | treeFiltration T n] =ᵐ[P]
      fun ω ↦
        (1 + Complex.exp z / ((T n ω).totalWeight f : ℂ)) * (T n ω).profileLaplace f z := by
  refine (hT.condExp_step_complex fun t' : RecursiveTree (n + 1) ↦ t'.profileLaplace f z).trans
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  set t := T n ω
  have hZpos : 0 < t.totalWeight f := t.totalWeight_pos hf
  have hZne : (t.totalWeight f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZpos.ne'
  simp_rw [RecursiveTree.profileLaplace_attach, mul_add, Finset.sum_add_distrib]
  have hsum1 : ∑ v : Fin (n + 1),
      ((f (t.depth v) / t.totalWeight f : ℝ) : ℂ) * t.profileLaplace f z =
        t.profileLaplace f z := by
    rw [← Finset.sum_mul]
    have hcoeff : ∑ v : Fin (n + 1), ((f (t.depth v) / t.totalWeight f : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, ← Finset.sum_div, ← t.totalWeight_def f, div_self hZpos.ne',
        Complex.ofReal_one]
    rw [hcoeff, one_mul]
  have hsum2 : ∑ v : Fin (n + 1),
      ((f (t.depth v) / t.totalWeight f : ℝ) : ℂ) *
        Complex.exp (z * ((t.depth v + 1 : ℕ) : ℂ) -
          (logWeightSum f (t.depth v + 1) : ℂ)) =
        (Complex.exp z / (t.totalWeight f : ℂ)) * t.profileLaplace f z := by
    rw [t.profileLaplace_def f z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    set d := t.depth v
    have hfd : 0 < f d := hf d
    have hfd_ne : (f d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfd.ne'
    have hexp_succ : Complex.exp (z * ((d + 1 : ℕ) : ℂ) - (logWeightSum f (d + 1) : ℂ)) =
        Complex.exp z * Complex.exp (z * (d : ℂ) - (logWeightSum f d : ℂ)) / (f d : ℂ) := by
      rw [logWeightSum_succ, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
        show z * ((d : ℂ) + 1) - ((logWeightSum f d : ℂ) + (Real.log (f d) : ℂ)) =
          (z + (z * (d : ℂ) - (logWeightSum f d : ℂ))) - (Real.log (f d) : ℂ) by ring,
        Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hfd]
    rw [hexp_succ, Complex.ofReal_div]
    field_simp [hZne, hfd_ne]
  rw [hsum1, hsum2, add_mul, one_mul]

end ProfileLaplaceProcess

end IsDepthWeightedTreeProcess

/-! ### Half-planes $\mathcal{E}, \mathcal{E}'$, normalizer $C_n(z)$, and martingale $M_n(z)$ -/

/-- Open complex half-plane $\mathcal{E} = \{z \in \mathbb{C} : \mathrm{Re}(z) < 1\}$. -/
def halfPlaneE : Set ℂ := {z : ℂ | z.re < 1}

theorem halfPlaneE_def : halfPlaneE = {z : ℂ | z.re < 1} := by rfl

@[simp, grind =]
theorem mem_halfPlaneE {z : ℂ} : z ∈ halfPlaneE ↔ z.re < 1 := Iff.rfl

/-- `halfPlaneE` is an open subset of `ℂ`. -/
theorem isOpen_halfPlaneE : IsOpen halfPlaneE := by
  rw [halfPlaneE_def]; exact isOpen_lt Complex.continuous_re continuous_const

/-- Open complex half-plane $\mathcal{E}' = \{z \in \mathbb{C} : \mathrm{Re}(z) < 2\}$. -/
def halfPlaneEPrime : Set ℂ := {z : ℂ | z.re < 2}

theorem halfPlaneEPrime_def : halfPlaneEPrime = {z : ℂ | z.re < 2} := by rfl

@[simp, grind =]
theorem mem_halfPlaneEPrime {z : ℂ} : z ∈ halfPlaneEPrime ↔ z.re < 2 := Iff.rfl

/-- `halfPlaneEPrime` is an open subset of `ℂ`. -/
theorem isOpen_halfPlaneEPrime : IsOpen halfPlaneEPrime := by
  rw [halfPlaneEPrime_def]; exact isOpen_lt Complex.continuous_re continuous_const

/-- Inclusion $\mathcal{E} \subseteq \mathcal{E}'$. -/
theorem halfPlaneE_subset_halfPlaneEPrime : halfPlaneE ⊆ halfPlaneEPrime :=
  fun _ hz ↦ mem_halfPlaneEPrime.mpr (lt_trans (mem_halfPlaneE.mp hz) one_lt_two)

section SlitPlaneBounds

/-- Under `IsBoundedWeight f c`, for `z ∈ halfPlaneEPrime` and `k ≥ baseStep c`,
$\|e^z / Z_k\| \le e^{\mathrm{Re}(z) - 2} < 1$. -/
theorem norm_cexp_div_totalWeight_lt_one {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {k : ℕ} (hk : baseStep c ≤ k) (T : RecursiveTree k) :
    ‖Complex.exp z / (T.totalWeight f : ℂ)‖ < 1 := by
  have hZ : Real.exp 2 < T.totalWeight f := hf.exp_two_lt_totalWeight hk T
  have hZpos : 0 < T.totalWeight f := (Real.exp_pos 2).trans hZ
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hZpos.le,
    div_lt_one hZpos]
  exact (Real.exp_lt_exp.mpr (mem_halfPlaneEPrime.mp hz)).trans hZ

/-- Under `IsBoundedWeight f c`, for `z ∈ halfPlaneEPrime` and `k ≥ baseStep c`,
$\mathrm{Re}(1 + e^z / Z_k) > 0$. -/
theorem zero_lt_re_one_add_cexp_div_totalWeight {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {k : ℕ} (hk : baseStep c ≤ k) (T : RecursiveTree k) :
    0 < (1 + Complex.exp z / (T.totalWeight f : ℂ)).re := by
  have hnorm := norm_cexp_div_totalWeight_lt_one hf hz hk T
  have hre := neg_le_of_abs_le (Complex.abs_re_le_norm (Complex.exp z / (T.totalWeight f : ℂ)))
  rw [Complex.add_re, Complex.one_re]
  linarith

/-- Under `IsBoundedWeight f c`, for `z ∈ halfPlaneEPrime` and `k ≥ baseStep c`,
$1 + e^z / Z_k$ lies in `Complex.slitPlane`. -/
theorem one_add_cexp_div_totalWeight_mem_slitPlane {f : ℕ → ℝ} {c : ℝ}
    (hf : IsBoundedWeight f c) {z : ℂ} (hz : z ∈ halfPlaneEPrime) {k : ℕ}
    (hk : baseStep c ≤ k) (T : RecursiveTree k) :
    1 + Complex.exp z / (T.totalWeight f : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_re_one_add_cexp_div_totalWeight hf hz hk T))

/-- Under `IsBoundedWeight f c`, for `z ∈ halfPlaneEPrime` and `k ≥ baseStep c`,
$1 + e^z / Z_k \neq 0$. -/
theorem one_add_cexp_div_totalWeight_ne_zero {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {k : ℕ} (hk : baseStep c ≤ k) (T : RecursiveTree k) :
    1 + Complex.exp z / (T.totalWeight f : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_cexp_div_totalWeight_mem_slitPlane hf hz hk T)

end SlitPlaneBounds

/-- Normalizing product $C_n(z) = \prod_{k=n_0}^{n-1} (1 + e^z / Z_k)$. -/
noncomputable def normProd (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Ico (baseStep c) n, (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ))

theorem normProd_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (z : ℂ) :
    normProd f c T n ω z =
      ∏ k ∈ Finset.Ico (baseStep c) n, (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) := by
  rfl

@[simp, grind =]
theorem normProd_of_le (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : n ≤ baseStep c) (ω : Ω) (z : ℂ) :
    normProd f c T n ω z = 1 := by simp [normProd_def, Finset.Ico_eq_empty_of_le hn]

/-- One-step product recurrence $C_{n+1}(z) = C_n(z) (1 + e^z / Z_n)$ for $n \ge n_0$. -/
theorem normProd_succ (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : baseStep c ≤ n) (ω : Ω) (z : ℂ) :
    normProd f c T (n + 1) ω z =
      normProd f c T n ω z * (1 + Complex.exp z / ((T n ω).totalWeight f : ℂ)) := by
  rw [normProd_def, Finset.prod_Ico_succ_top hn, ← normProd_def]

/-- Nonvanishing of $C_n(z)$ on `halfPlaneEPrime` under `IsBoundedWeight f c`. -/
theorem normProd_ne_zero {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    normProd f c T n ω z ≠ 0 := by
  rw [normProd_def]
  exact Finset.prod_ne_zero_iff.mpr fun k hk ↦
    one_add_cexp_div_totalWeight_ne_zero hf hz (Finset.mem_Ico.mp hk).1 (T k ω)

/-- For every fixed `n` and `ω`, `z ↦ normProd f c T n ω z` is an entire function. -/
theorem differentiable_normProd (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) :
    Differentiable ℂ (normProd f c T n ω) := by
  have heq : normProd f c T n ω = fun z : ℂ ↦
      ∏ k ∈ Finset.Ico (baseStep c) n, (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) :=
    funext (normProd_def f c T n ω)
  rw [heq]; intro z; fun_prop

/-- Continuity of `z ↦ normProd f c T n ω z` on `ℂ`. -/
theorem continuous_normProd (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) :
    Continuous (normProd f c T n ω) := (differentiable_normProd f c T n ω).continuous

@[simp, grind =]
theorem normProd_ofReal (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    normProd f c T n ω (x : ℂ) =
      ((∏ k ∈ Finset.Ico (baseStep c) n,
        (1 + Real.exp x / (T k ω).totalWeight f) : ℝ) : ℂ) := by
  rw [normProd_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_exp]

/-- Vanishing imaginary part of $C_n(x)$ on the real axis. -/
@[grind =]
theorem normProd_ofReal_im (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    (normProd f c T n ω (x : ℂ)).im = 0 := by rw [normProd_ofReal, Complex.ofReal_im]

/-- Real-axis product formula for $\mathrm{Re}(C_n(x))$. -/
theorem normProd_ofReal_re (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    (normProd f c T n ω (x : ℂ)).re =
      ∏ k ∈ Finset.Ico (baseStep c) n, (1 + Real.exp x / (T k ω).totalWeight f) := by
  rw [normProd_ofReal, Complex.ofReal_re]

/-- For strictly positive weights and every real `x`, $1 \le \mathrm{Re}(C_n(x))$. -/
theorem one_le_normProd_ofReal_re {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    1 ≤ (normProd f c T n ω (x : ℂ)).re := by
  rw [normProd_ofReal_re]
  exact Finset.one_le_prod₀ fun k _ ↦
    le_add_of_nonneg_right (div_nonneg (Real.exp_pos x).le ((T k ω).totalWeight_pos hf).le)

/-- For strictly positive weights and every real `x`, $0 < \mathrm{Re}(C_n(x))$. -/
theorem normProd_real_pos {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    0 < (normProd f c T n ω (x : ℂ)).re :=
  zero_lt_one.trans_le (one_le_normProd_ofReal_re hf c T n ω x)

/-- On the real axis under strictly positive weights, $\|C_n(x)\| = \mathrm{Re}(C_n(x))$. -/
theorem norm_normProd_ofReal {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    ‖normProd f c T n ω (x : ℂ)‖ = (normProd f c T n ω (x : ℂ)).re := by
  have hpos := (normProd_real_pos hf c T n ω x).le
  rw [normProd_ofReal_re] at hpos ⊢
  rw [normProd_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos]

/-- Deterministic two-sided modulus bounds on $C_n(z)$ for fixed `n` and `z ∈ halfPlaneEPrime`. -/
theorem normProd_norm_bounds {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    0 < (1 - Real.exp (z.re - 2)) ^ (n - baseStep c) ∧
      (1 - Real.exp (z.re - 2)) ^ (n - baseStep c) ≤ ‖normProd f c T n ω z‖ ∧
      ‖normProd f c T n ω z‖ ≤ (1 + Real.exp (z.re - 2)) ^ (n - baseStep c) := by
  have hexp_lt : Real.exp (z.re - 2) < 1 := by
    rw [Real.exp_lt_one_iff]; exact sub_neg.mpr (mem_halfPlaneEPrime.mp hz)
  have hbase_pos : 0 < 1 - Real.exp (z.re - 2) := sub_pos.mpr hexp_lt
  have hterm : ∀ k ∈ Finset.Ico (baseStep c) n,
      ‖Complex.exp z / ((T k ω).totalWeight f : ℂ)‖ ≤ Real.exp (z.re - 2) := fun k hk ↦ by
    have hZ : Real.exp 2 < (T k ω).totalWeight f :=
      hf.exp_two_lt_totalWeight (Finset.mem_Ico.mp hk).1 (T k ω)
    have hZpos : 0 < (T k ω).totalWeight f := (Real.exp_pos 2).trans hZ
    rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hZpos.le,
      Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos z.re).le (Real.exp_pos 2) hZ.le
  refine ⟨pow_pos hbase_pos _, ?_, ?_⟩
  · rw [normProd_def, norm_prod, ← Nat.card_Ico (baseStep c) n, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hbase_pos.le) fun k hk ↦ ?_
    have h1 := norm_sub_norm_le (1 : ℂ) (-Complex.exp z / ((T k ω).totalWeight f : ℂ))
    simp only [sub_neg_eq_add, norm_one, neg_div, norm_neg] at h1
    exact (sub_le_sub_left (hterm k hk) 1).trans h1
  · rw [normProd_def, norm_prod, ← Nat.card_Ico (baseStep c) n, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
    exact (norm_add_le 1 _).trans (by simpa using add_le_add_right (hterm k hk) 1)

/-- Normalized profile martingale $M_n(z) = \mathcal{L}_n(z) / C_n(z)$. -/
noncomputable def profileMartingale (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (z : ℂ) : ℂ :=
  (T n ω).profileLaplace f z / normProd f c T n ω z

theorem profileMartingale_def (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (z : ℂ) :
    profileMartingale f c T n ω z = (T n ω).profileLaplace f z / normProd f c T n ω z := by rfl

@[simp, grind =]
theorem profileMartingale_of_le (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) {n : ℕ} (hn : n ≤ baseStep c) (ω : Ω) (z : ℂ) :
    profileMartingale f c T n ω z = (T n ω).profileLaplace f z := by
  simp [profileMartingale_def, normProd_of_le f c T hn]

/-- Evaluation of $M_{n_0}(z) = \mathcal{L}_{n_0}(z)$ at the base index `baseStep c`. -/
@[grind =]
theorem profileMartingale_baseStep (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (ω : Ω) (z : ℂ) :
    profileMartingale f c T (baseStep c) ω z = (T (baseStep c) ω).profileLaplace f z :=
  profileMartingale_of_le f c T le_rfl ω z

/-- Product factorization $\mathcal{L}_n(z) = C_n(z) M_n(z)$ on `halfPlaneEPrime`. -/
theorem profileLaplace_eq_normProd_mul_profileMartingale {f : ℕ → ℝ} {c : ℝ}
    (hf : IsBoundedWeight f c) {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k)
    (n : ℕ) (ω : Ω) {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    (T n ω).profileLaplace f z = normProd f c T n ω z * profileMartingale f c T n ω z :=
  (mul_div_cancel₀ _ (normProd_ne_zero hf T n ω hz)).symm

/-- Holomorphicity of $z \mapsto M_n(z)$ on `halfPlaneEPrime` under `IsBoundedWeight f c`. -/
theorem differentiableOn_profileMartingale {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) :
    DifferentiableOn ℂ (profileMartingale f c T n ω) halfPlaneEPrime := by
  have heq : profileMartingale f c T n ω =
      fun z : ℂ ↦ (T n ω).profileLaplace f z / normProd f c T n ω z :=
    funext (profileMartingale_def f c T n ω)
  rw [heq]
  exact ((T n ω).differentiable_profileLaplace f).differentiableOn.div
    (differentiable_normProd f c T n ω).differentiableOn
    fun _ hz ↦ normProd_ne_zero hf T n ω hz

/-- Continuity of $z \mapsto M_n(z)$ on `halfPlaneEPrime` under `IsBoundedWeight f c`. -/
theorem continuousOn_profileMartingale {f : ℕ → ℝ} {c : ℝ} (hf : IsBoundedWeight f c)
    {Ω : Type*} (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) :
    ContinuousOn (profileMartingale f c T n ω) halfPlaneEPrime :=
  (differentiableOn_profileMartingale hf T n ω).continuousOn

@[simp, grind =]
theorem profileMartingale_ofReal (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    profileMartingale f c T n ω (x : ℂ) =
      ((((T n ω).profileLaplace f (x : ℂ)).re /
        (normProd f c T n ω (x : ℂ)).re : ℝ) : ℂ) := by
  rw [profileMartingale_def, RecursiveTree.profileLaplace_ofReal_re, normProd_ofReal_re,
    RecursiveTree.profileLaplace_ofReal, normProd_ofReal, ← Complex.ofReal_div]

/-- Vanishing imaginary part of $M_n(x)$ on the real axis. -/
@[grind =]
theorem profileMartingale_ofReal_im (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    (profileMartingale f c T n ω (x : ℂ)).im = 0 := by
  rw [profileMartingale_ofReal, Complex.ofReal_im]

/-- Real-axis quotient formula $\mathrm{Re}(M_n(x)) = \mathrm{Re}(\mathcal{L}_n(x)) /
\mathrm{Re}(C_n(x))$. -/
theorem profileMartingale_ofReal_re (f : ℕ → ℝ) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    (profileMartingale f c T n ω (x : ℂ)).re =
      ((T n ω).profileLaplace f (x : ℂ)).re / (normProd f c T n ω (x : ℂ)).re := by
  rw [profileMartingale_ofReal, Complex.ofReal_re]

/-- Strict positivity $\mathrm{Re}(M_n(x)) > 0$ on the entire real line under positive weights. -/
theorem profileMartingale_real_pos {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    0 < (profileMartingale f c T n ω (x : ℂ)).re := by
  rw [profileMartingale_ofReal_re]
  exact div_pos ((T n ω).profileLaplace_real_pos f x) (normProd_real_pos hf c T n ω x)

/-- On the real axis under strictly positive weights, $\|M_n(x)\| = \mathrm{Re}(M_n(x))$. -/
theorem norm_profileMartingale_ofReal {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (c : ℝ) {Ω : Type*}
    (T : (k : ℕ) → Ω → RecursiveTree k) (n : ℕ) (ω : Ω) (x : ℝ) :
    ‖profileMartingale f c T n ω (x : ℂ)‖ = (profileMartingale f c T n ω (x : ℂ)).re := by
  have hpos := (profileMartingale_real_pos hf c T n ω x).le
  rw [profileMartingale_ofReal_re] at hpos ⊢
  rw [profileMartingale_ofReal, Complex.norm_real,
    RecursiveTree.profileLaplace_ofReal_re, normProd_ofReal_re]
  rw [RecursiveTree.profileLaplace_ofReal_re, normProd_ofReal_re] at hpos
  exact Real.norm_of_nonneg hpos

/-! ### Martingale properties and real-axis convergence of $M_n(z)$ -/

namespace IsDepthWeightedTreeProcess

section MartingaleProcess

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {T : (k : ℕ) → Ω → RecursiveTree k}

/-- Predictability of $C_{n+1}(z)$: `ω ↦ normProd f c T (n + 1) ω z` is
`treeFiltration T n`-measurable for every `n : ℕ`. -/
theorem measurable_normProd_succ_filtration (hT : IsDepthWeightedTreeProcess f P T)
    (c : ℝ) (n : ℕ) (z : ℂ) :
    Measurable[treeFiltration T n] (fun ω ↦ normProd f c T (n + 1) ω z) := by
  have heq : (fun ω ↦ normProd f c T (n + 1) ω z) =
      fun ω ↦ ∏ k ∈ Finset.Ico (baseStep c) (n + 1),
        (1 + Complex.exp z / ((T k ω).totalWeight f : ℂ)) :=
    funext fun ω ↦ normProd_def f c T (n + 1) ω z
  rw [heq]
  refine Finset.measurable_prod (Finset.Ico (baseStep c) (n + 1)) fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
  exact ((measurable_of_countable fun t : RecursiveTree k ↦
    1 + Complex.exp z / (t.totalWeight f : ℂ)).comp
      (hT.measurable_tree_filtration k)).mono ((treeFiltration T).mono hkn) le_rfl

/-- Adaptedness of $C_n(z)$ to `treeFiltration T n`. -/
theorem measurable_normProd_filtration (hT : IsDepthWeightedTreeProcess f P T)
    (c : ℝ) (n : ℕ) (z : ℂ) :
    Measurable[treeFiltration T n] (fun ω ↦ normProd f c T n ω z) := by
  rcases n with _ | m
  · simp only [normProd_of_le f c T (Nat.zero_le (baseStep c))]
    exact measurable_const
  · exact (hT.measurable_normProd_succ_filtration c m z).mono
      ((treeFiltration T).mono (Nat.le_succ m)) le_rfl

/-- Measurability of $M_n(z)$ with respect to `treeFiltration T n`. -/
theorem measurable_profileMartingale_filtration (hT : IsDepthWeightedTreeProcess f P T)
    (c : ℝ) (n : ℕ) (z : ℂ) :
    Measurable[treeFiltration T n] (fun ω ↦ profileMartingale f c T n ω z) := by
  have heq : (fun ω ↦ profileMartingale f c T n ω z) =
      fun ω ↦ (T n ω).profileLaplace f z / normProd f c T n ω z :=
    funext fun ω ↦ profileMartingale_def f c T n ω z
  rw [heq]
  exact (hT.measurable_profileLaplace_filtration n z).div (hT.measurable_normProd_filtration c n z)

/-- Strong measurability of $M_n(z)$ with respect to `treeFiltration T n`. -/
theorem stronglyMeasurable_profileMartingale_filtration
    (hT : IsDepthWeightedTreeProcess f P T) (c : ℝ) (n : ℕ) (z : ℂ) :
    StronglyMeasurable[treeFiltration T n] (fun ω ↦ profileMartingale f c T n ω z) :=
  (hT.measurable_profileMartingale_filtration c n z).stronglyMeasurable

/-- Under a finite measure and `IsBoundedWeight f c`, $M_n(z) \in L^p(P)$ for every
`p : ℝ≥0∞` and `z ∈ halfPlaneEPrime`. -/
theorem memLp_profileMartingale [IsFiniteMeasure P] (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (n : ℕ) {z : ℂ} (hz : z ∈ halfPlaneEPrime) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ profileMartingale f c T n ω z) p P := by
  let Lsup : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun t : RecursiveTree n ↦ ‖t.profileLaplace f z‖
  let Cinf : ℝ := (1 - Real.exp (z.re - 2)) ^ (n - baseStep c)
  refine MemLp.of_bound
    ((hT.stronglyMeasurable_profileMartingale_filtration c n z).mono
      ((treeFiltration T).le n)).aestronglyMeasurable
    (Lsup / Cinf) (Filter.Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨hCpos, hCle, _⟩ := normProd_norm_bounds hf T n ω hz
  rw [profileMartingale_def, norm_div]
  exact div_le_div₀ (le_trans (norm_nonneg ((T n ω).profileLaplace f z))
    (Finset.le_sup' (fun t : RecursiveTree n ↦ ‖t.profileLaplace f z‖)
      (Finset.mem_univ (T n ω))))
    (Finset.le_sup' (fun t : RecursiveTree n ↦ ‖t.profileLaplace f z‖)
      (Finset.mem_univ (T n ω))) hCpos hCle

/-- Integrability of $M_n(z)$ for `z ∈ halfPlaneEPrime` under any finite measure. -/
theorem integrable_profileMartingale [IsFiniteMeasure P] (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (n : ℕ) {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    Integrable (fun ω ↦ profileMartingale f c T n ω z) P :=
  (hT.memLp_profileMartingale hf n hz 1).integrable le_rfl

/-- One-step martingale identity $\mathbb{E}[M_{n+1}(z) \mid \mathcal{F}_n] = M_n(z)$ for
$n \ge n_0$ and $z \in \mathcal{E}'$. -/
theorem condExp_profileMartingale_succ [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {n : ℕ} (hn : baseStep c ≤ n) :
    P[fun ω ↦ profileMartingale f c T (n + 1) ω z | treeFiltration T n] =ᵐ[P]
      fun ω ↦ profileMartingale f c T n ω z := by
  have hinv_sm : StronglyMeasurable[treeFiltration T n]
      (fun ω ↦ (normProd f c T (n + 1) ω z)⁻¹) :=
    (hT.measurable_normProd_succ_filtration c n z).inv.stronglyMeasurable
  have hprod_int : Integrable
      (fun ω ↦ (normProd f c T (n + 1) ω z)⁻¹ * (T (n + 1) ω).profileLaplace f z) P := by
    simpa only [profileMartingale_def, div_eq_inv_mul] using
      hT.integrable_profileMartingale hf (n + 1) hz
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hinv_sm hprod_int (hT.integrable_profileLaplace (n + 1) z)
  simp only [ContinuousLinearMap.mul_apply'] at hpull
  have hrew : (fun ω ↦ profileMartingale f c T (n + 1) ω z) =
      fun ω ↦ (normProd f c T (n + 1) ω z)⁻¹ * (T (n + 1) ω).profileLaplace f z := by
    ext ω; rw [profileMartingale_def, div_eq_inv_mul]
  rw [hrew]
  filter_upwards [hpull, hT.condExp_profileLaplace_succ hf.pos z n] with ω h1 h2
  rw [h1, h2, normProd_succ f c T hn ω z, profileMartingale_def]
  have hCne := normProd_ne_zero hf T n ω hz
  have hfac_ne := one_add_cexp_div_totalWeight_ne_zero hf hz hn (T n ω)
  field_simp [hCne, hfac_ne]

/-- Shifted martingale property: $k \mapsto M_{n_0 + k}(z)$ is a `MeasureTheory.Martingale` with
respect to `filtrationShift (treeFiltration T) (baseStep c)`. -/
theorem martingale_profileMartingale_shift [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    Martingale (fun k ω ↦ profileMartingale f c T (baseStep c + k) ω z)
      (filtrationShift (treeFiltration T) (baseStep c)) P := by
  refine martingale_nat
    (fun k ↦ hT.stronglyMeasurable_profileMartingale_filtration c (baseStep c + k) z)
    (fun k ↦ hT.integrable_profileMartingale hf (baseStep c + k) hz)
    fun k ↦ ?_
  simpa only [filtrationShift_apply, Nat.add_assoc] using
    (hT.condExp_profileMartingale_succ hf hz (Nat.le_add_right (baseStep c) k)).symm

/-- Clamped martingale property: $n \mapsto M_{\max(n, n_0)}(z)$ is a `MeasureTheory.Martingale`
with respect to `filtrationClamp (treeFiltration T) (baseStep c)`, agreeing with
`profileMartingale` for all $n \ge n_0$. -/
theorem martingale_profileMartingale_max [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) :
    Martingale (fun n ω ↦ profileMartingale f c T (max n (baseStep c)) ω z)
      (filtrationClamp (treeFiltration T) (baseStep c)) P := by
  refine martingale_nat
    (fun n ↦ hT.stronglyMeasurable_profileMartingale_filtration c (max n (baseStep c)) z)
    (fun n ↦ hT.integrable_profileMartingale hf (max n (baseStep c)) hz)
    fun n ↦ ?_
  rw [filtrationClamp_apply]
  by_cases hn : n < baseStep c
  · have hm1 : max n (baseStep c) = baseStep c := max_eq_right hn.le
    have hm2 : max (n + 1) (baseStep c) = baseStep c := max_eq_right (Nat.succ_le_of_lt hn)
    rw [hm1, hm2, condExp_of_stronglyMeasurable ((treeFiltration T).le (baseStep c))
      (hT.stronglyMeasurable_profileMartingale_filtration c (baseStep c) z)
      (hT.integrable_profileMartingale hf (baseStep c) hz)]
  · push Not at hn
    have hm1 : max n (baseStep c) = n := max_eq_left hn
    have hm2 : max (n + 1) (baseStep c) = n + 1 := max_eq_left (Nat.le_succ_of_le hn)
    rw [hm1, hm2]
    exact (hT.condExp_profileMartingale_succ hf hz hn).symm

/-- Multi-step martingale identity $\mathbb{E}[M_n(z) \mid \mathcal{F}_m] = M_m(z)$ for
$n_0 \le m \le n$ and $z \in \mathcal{E}'$. -/
theorem condExp_profileMartingale_of_le [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {m n : ℕ} (hm : baseStep c ≤ m) (hmn : m ≤ n) :
    P[fun ω ↦ profileMartingale f c T n ω z | treeFiltration T m] =ᵐ[P]
      fun ω ↦ profileMartingale f c T m ω z := by
  have hmart := (hT.martingale_profileMartingale_max hf hz).condExp_ae_eq hmn
  simpa only [filtrationClamp_apply, max_eq_left hm, max_eq_left (hm.trans hmn)] using hmart

/-- Constant expectation $\mathbb{E}[M_n(z)] = \mathbb{E}[M_{n_0}(z)]$ for all $n \ge n_0$ and
$z \in \mathcal{E}'$. -/
theorem integral_profileMartingale [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {z : ℂ} (hz : z ∈ halfPlaneEPrime) {n : ℕ} (hn : baseStep c ≤ n) :
    ∫ ω, profileMartingale f c T n ω z ∂P =
      ∫ ω, profileMartingale f c T (baseStep c) ω z ∂P := by
  have hcond := hT.condExp_profileMartingale_of_le hf hz le_rfl hn
  rw [← integral_condExp ((treeFiltration T).le (baseStep c))]
  exact integral_congr_ae hcond

/-- Real-valued shifted martingale property on $(-\infty, 2)$:
$k \mapsto \mathrm{Re}(M_{n_0+k}(x))$ is a strictly positive real martingale. -/
theorem martingale_profileMartingale_re_shift [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {x : ℝ} (hx : x < 2) :
    Martingale (fun k ω ↦ (profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re)
      (filtrationShift (treeFiltration T) (baseStep c)) P := by
  have hz : (x : ℂ) ∈ halfPlaneEPrime := by simpa using hx
  have hM := hT.martingale_profileMartingale_shift hf hz
  refine ⟨fun k ↦ Complex.continuous_re.comp_stronglyMeasurable (hM.stronglyAdapted k),
    fun i j hij ↦ ?_⟩
  have hcomm := Complex.reCLM.comp_condExp_comm
    (m := filtrationShift (treeFiltration T) (baseStep c) i) (hM.integrable j)
  filter_upwards [hcomm.symm, hM.condExp_ae_eq hij] with ω h1 h2
  exact h1.trans (congrArg Complex.re h2)

/-- Real-valued clamped martingale property on $(-\infty, 2)$:
$n \mapsto \mathrm{Re}(M_{\max(n, n_0)}(x))$ is a `MeasureTheory.Martingale` with respect to
`filtrationClamp (treeFiltration T) (baseStep c)`. -/
theorem martingale_profileMartingale_re_max [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {x : ℝ} (hx : x < 2) :
    Martingale (fun n ω ↦ (profileMartingale f c T (max n (baseStep c)) ω (x : ℂ)).re)
      (filtrationClamp (treeFiltration T) (baseStep c)) P := by
  have hz : (x : ℂ) ∈ halfPlaneEPrime := by simpa using hx
  have hM := hT.martingale_profileMartingale_max hf hz
  refine ⟨fun n ↦ Complex.continuous_re.comp_stronglyMeasurable (hM.stronglyAdapted n),
    fun i j hij ↦ ?_⟩
  have hcomm := Complex.reCLM.comp_condExp_comm
    (m := filtrationClamp (treeFiltration T) (baseStep c) i) (hM.integrable j)
  filter_upwards [hcomm.symm, hM.condExp_ae_eq hij] with ω h1 h2
  exact h1.trans (congrArg Complex.re h2)

/-- For every real $x < 2$, the positive real-valued martingale $\mathrm{Re}(M_n(x))$ converges
almost surely as $n \to \infty$ to a nonnegative limit by Doob's martingale convergence theorem. -/
theorem ae_tendsto_profileMartingale_real [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {x : ℝ} (hx : x < 2) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun n ↦ (profileMartingale f c T n ω (x : ℂ)).re)
        Filter.atTop (nhds L) := by
  have hz : (x : ℂ) ∈ halfPlaneEPrime := by simpa using hx
  have hM := hT.martingale_profileMartingale_re_shift hf hx
  let I₀ : ℝ := ∫ ω, (profileMartingale f c T (baseStep c) ω (x : ℂ)).re ∂P
  let R : NNReal := ⟨max I₀ 0, le_max_right _ _⟩
  have hbdd : ∀ k : ℕ,
      eLpNorm (fun ω ↦ (profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re) 1 P ≤ R := by
    intro k
    have hint : Integrable (fun ω ↦
        (profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re) P := hM.integrable k
    have hnonneg : ∀ ω, 0 ≤ (profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re :=
      fun ω ↦ (profileMartingale_real_pos hf.pos c T (baseStep c + k) ω x).le
    rw [MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.coe_ne_top
      (memLp_one_iff_integrable.mpr hint)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hnorm_eq :
        (∫ ω, ‖(profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re‖ ∂P) = I₀ := by
      have heq1 : (∫ ω, ‖(profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re‖ ∂P) =
          ∫ ω, (profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re ∂P :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (hnonneg ω))
      have heq2 := congrArg Complex.re
        (hT.integral_profileMartingale hf hz (Nat.le_add_right (baseStep c) k))
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (hT.integrable_profileMartingale hf (baseStep c + k) hz),
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (hT.integrable_profileMartingale hf (baseStep c) hz)] at heq2
      exact heq1.trans heq2
    rw [inv_one, Real.rpow_one, hnorm_eq, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_max_left I₀ 0)
  have hbdd_sup :
      (⨆ k : ℕ,
        eLpNorm (fun ω ↦ (profileMartingale f c T (baseStep c + k) ω (x : ℂ)).re) 1 P) < ∞ :=
    (iSup_le hbdd).trans_lt (lt_top_iff_ne_top.mpr ENNReal.coe_ne_top)
  filter_upwards [hM.submartingale.exists_ae_tendsto_of_bdd hbdd_sup] with ω ⟨L, hL⟩
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL fun k ↦
    (profileMartingale_real_pos hf.pos c T (baseStep c + k) ω x).le
  have hL' : Filter.Tendsto (fun k ↦ (profileMartingale f c T (k + baseStep c) ω (x : ℂ)).re)
      Filter.atTop (nhds L) := by
    simpa only [Nat.add_comm] using hL
  exact ⟨L, hL_nonneg, (Filter.tendsto_add_atTop_iff_nat (baseStep c)).mp hL'⟩

/-- Complex-valued specialization of Doob's almost sure convergence of $M_n(x)$ for real
$x < 2$. -/
theorem ae_tendsto_profileMartingale_ofReal [IsProbabilityMeasure P]
    (hT : IsDepthWeightedTreeProcess f P T) (hf : IsBoundedWeight f c)
    {x : ℝ} (hx : x < 2) :
    ∀ᵐ ω ∂P, ∃ L : ℝ, 0 ≤ L ∧
      Filter.Tendsto (fun n ↦ profileMartingale f c T n ω (x : ℂ))
        Filter.atTop (nhds (L : ℂ)) := by
  filter_upwards [hT.ae_tendsto_profileMartingale_real hf hx] with ω ⟨L, hL0, hL⟩
  refine ⟨L, hL0, ?_⟩
  have hcast := (Complex.continuous_ofReal.tendsto L).comp hL
  refine hcast.congr fun n ↦ ?_
  rw [Function.comp_apply, profileMartingale_ofReal_re, ← profileMartingale_ofReal]

end MartingaleProcess

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
