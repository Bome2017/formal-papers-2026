/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "Hardy Subspaces with Sparse
   Fourier Spectrum and Muntz Space", arXiv:2606.01105, https://arxiv.org/abs/2606.01105.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Fourier.Hardy.Basic
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Core Definitions for Sparse Hardy Subspaces and Müntz Spaces

This module establishes the shared definitions on canonical `TauCeti.HardySpace` and
`MeasureTheory.Lp ℂ 2` carriers for the formalization of `arXiv:2606.01105` (*Hardy Subspaces
with Sparse Fourier Spectrum and Müntz Spaces* by Elias Zikkos):

* `unitIntervalMeasure`, `UnitIntervalL2`: Lebesgue measure on `(0, 1)` and $L^2(0, 1)$.
* `muntzMonomial`, `muntzMonomialLp`, `muntzClosedSpan`, `muntzClosedSpanSeq`: the monomial
  system $M_\Lambda = \{t^{\lambda_n}\}$ and its closed linear span $\overline{M_\Lambda}$ in
  $L^2(0, 1)$.
* `IsMuntzSequence`, `IsLacunaryNatSeq`: strictly increasing positive integer sequences
  satisfying the Müntz condition $\sum_{n=0}^\infty 1 / \lambda_n < \infty$ and lacunary
  sequences $\lambda_{n+1} > q \lambda_n$ ($q > 1$).
* `hardySubspaceLambda`, `hardySubspaceLambdaSeq`: the sparse Hardy subspace
  $H^2(\mathbb{D}, \Lambda) \subseteq H^2(\mathbb{D})$ of functions whose Fourier coefficients
  vanish outside $\Lambda$, together with Parseval's identity.
* `IsBiorthogonalInMuntzSpan`, `muntzAnalyticSpace`, `muntzHardyAnalyticSpace`: biorthogonal
  sequences in $\overline{M_\Lambda}$ and the spaces $\overline{M_\Lambda}(\mathbb{D})$ and
  $\overline{M^2_\Lambda}(\mathbb{D})$ of analytic functions on $\mathbb{D}$ whose restrictions to
  $(0, 1)$ lie in $\overline{M_\Lambda}$ (with square-summable biorthogonal coefficients).

## Source correspondence

In `EliasZikkos2026HardyMuntzMay31.tex`:

* Section 1: `IsMuntzSequence`, `hardySubspaceLambda`,
  `hardySubspaceLambdaSeq`, `muntzMonomialLp`, `muntzClosedSpan`, `muntzClosedSpanSeq`,
  `muntzAnalyticSpace`, `IsBiorthogonalInMuntzSpan`, `muntzHardyAnalyticSpace`.
* Section 2: `IsLacunaryNatSeq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2606_01105

/-! ### 1. Lebesgue Space $L^2(0, 1)$ and Müntz Monomial Systems -/

/-- Lebesgue measure on the open unit interval `(0, 1)`. -/
def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding for `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

/-- Lebesgue measure on `(0, 1)` is a finite measure. -/
instance isFiniteMeasure_unitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact ⟨by simp [Real.volume_Ioo]⟩

/-- The complex Hilbert space $L^2(0, 1)$ with respect to Lebesgue measure on `(0, 1)`. -/
abbrev UnitIntervalL2 := MeasureTheory.Lp ℂ 2 unitIntervalMeasure

/-- The complex-valued monomial $t \mapsto t^k$ on `ℝ`. -/
def muntzMonomial (k : ℕ) (t : ℝ) : ℂ := ((t : ℂ) ^ k)

/-- Definitional unfolding for `muntzMonomial`. -/
theorem muntzMonomial_def (k : ℕ) (t : ℝ) : muntzMonomial k t = ((t : ℂ) ^ k) := rfl

@[simp]
theorem muntzMonomial_apply (k : ℕ) (t : ℝ) : muntzMonomial k t = ((t : ℂ) ^ k) := rfl

/-- Continuity of `muntzMonomial k`. -/
theorem continuous_muntzMonomial (k : ℕ) : Continuous (muntzMonomial k) := by
  unfold muntzMonomial
  fun_prop

/-- Every monomial `t ↦ (t : ℂ) ^ k` belongs to $L^2(0, 1)$. -/
theorem memLp_muntzMonomial (k : ℕ) : MemLp (muntzMonomial k) 2 unitIntervalMeasure := by
  refine MemLp.of_bound (continuous_muntzMonomial k).aestronglyMeasurable 1 ?_
  rw [unitIntervalMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [muntzMonomial_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht.1]
  exact pow_le_one₀ ht.1.le ht.2.le

/-- The $L^2(0, 1)$ equivalence class of the monomial $t \mapsto t^k$. -/
def muntzMonomialLp (k : ℕ) : UnitIntervalL2 :=
  (memLp_muntzMonomial k).toLp (muntzMonomial k)

/-- Definitional unfolding for `muntzMonomialLp`. -/
theorem muntzMonomialLp_def (k : ℕ) :
    muntzMonomialLp k = (memLp_muntzMonomial k).toLp (muntzMonomial k) := rfl

/-- Almost-everywhere representative of `muntzMonomialLp k` on `(0, 1)`. -/
theorem coeFn_muntzMonomialLp (k : ℕ) :
    (muntzMonomialLp k : ℝ → ℂ) =ᵐ[unitIntervalMeasure] muntzMonomial k :=
  MemLp.coeFn_toLp (memLp_muntzMonomial k)

/-- The closed linear span $\overline{M_A}$ of $\{t^k : k \in A\}$ in $L^2(0, 1)$. -/
def muntzClosedSpan (A : Set ℕ) : Submodule ℂ UnitIntervalL2 :=
  (Submodule.span ℂ (muntzMonomialLp '' A)).topologicalClosure

/-- Definitional unfolding for `muntzClosedSpan`. -/
theorem muntzClosedSpan_def (A : Set ℕ) :
    muntzClosedSpan A = (Submodule.span ℂ (muntzMonomialLp '' A)).topologicalClosure := rfl

/-- `muntzClosedSpan A` is a closed subspace of $L^2(0, 1)$. -/
theorem isClosed_muntzClosedSpan (A : Set ℕ) :
    IsClosed (muntzClosedSpan A : Set UnitIntervalL2) :=
  Submodule.isClosed_topologicalClosure _

/-- Every monomial $t^k$ with $k \in A$ lies in `muntzClosedSpan A`. -/
theorem muntzMonomialLp_mem_muntzClosedSpan {A : Set ℕ} {k : ℕ} (hk : k ∈ A) :
    muntzMonomialLp k ∈ muntzClosedSpan A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- The closed linear span $\overline{M_\Lambda}$ in $L^2(0, 1)$ indexed by a sequence `Λ`. -/
def muntzClosedSpanSeq (Λ : ℕ → ℕ) : Submodule ℂ UnitIntervalL2 :=
  muntzClosedSpan (Set.range Λ)

/-- Definitional unfolding for `muntzClosedSpanSeq`. -/
theorem muntzClosedSpanSeq_def (Λ : ℕ → ℕ) :
    muntzClosedSpanSeq Λ = muntzClosedSpan (Set.range Λ) := rfl

/-- Every monomial $t^{\lambda_n}$ lies in `muntzClosedSpanSeq Λ`. -/
theorem muntzMonomialLp_apply_mem_muntzClosedSpanSeq (Λ : ℕ → ℕ) (n : ℕ) :
    muntzMonomialLp (Λ n) ∈ muntzClosedSpanSeq Λ :=
  muntzMonomialLp_mem_muntzClosedSpan ⟨n, rfl⟩

/-! ### 2. Müntz and Lacunary Integer Sequences -/

/-- A strictly increasing sequence `Λ : ℕ → ℕ` of positive integers satisfying the Müntz
convergence condition $\sum_{n=0}^\infty \frac{1}{\lambda_n} < \infty$. -/
def IsMuntzSequence (Λ : ℕ → ℕ) : Prop :=
  StrictMono Λ ∧ 1 ≤ Λ 0 ∧ Summable fun n : ℕ ↦ (1 : ℝ) / (Λ n : ℝ)

/-- Characterization of `IsMuntzSequence`. -/
theorem isMuntzSequence_iff (Λ : ℕ → ℕ) :
    IsMuntzSequence Λ ↔
      StrictMono Λ ∧ 1 ≤ Λ 0 ∧ Summable fun n : ℕ ↦ (1 : ℝ) / (Λ n : ℝ) :=
  Iff.rfl

/-- Every entry of a Müntz sequence is strictly positive. -/
theorem IsMuntzSequence.pos {Λ : ℕ → ℕ} (hΛ : IsMuntzSequence Λ) (n : ℕ) : 0 < Λ n := by
  have h1 : 1 ≤ Λ n := hΛ.2.1.trans (hΛ.1.monotone (Nat.zero_le n))
  omega

/-- A lacunary sequence `Λ : ℕ → ℕ` of positive integers: $\lambda_0 \ge 1$ and there exists
$q > 1$ such that $\lambda_{n+1} > q \lambda_n$ for all $n \in \mathbb{N}$. -/
def IsLacunaryNatSeq (Λ : ℕ → ℕ) : Prop :=
  1 ≤ Λ 0 ∧ ∃ q : ℝ, 1 < q ∧ ∀ n : ℕ, q * (Λ n : ℝ) < (Λ (n + 1) : ℝ)

/-- Characterization of `IsLacunaryNatSeq`. -/
theorem isLacunaryNatSeq_iff (Λ : ℕ → ℕ) :
    IsLacunaryNatSeq Λ ↔
      1 ≤ Λ 0 ∧ ∃ q : ℝ, 1 < q ∧ ∀ n : ℕ, q * (Λ n : ℝ) < (Λ (n + 1) : ℝ) :=
  Iff.rfl

/-- Every entry of a lacunary sequence of positive integers is strictly positive. -/
theorem IsLacunaryNatSeq.pos {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) (n : ℕ) : 0 < Λ n := by
  induction n with
  | zero => exact Nat.pos_of_ne_zero (by have := hΛ.1; omega)
  | succ n ih =>
    obtain ⟨q, hq1, hq⟩ := hΛ.2
    have hposR : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr ih
    have hlt : (Λ n : ℝ) < (Λ (n + 1) : ℝ) := by nlinarith [hq n]
    exact ih.trans (Nat.cast_lt.mp hlt)

/-- A lacunary sequence of positive integers is strictly increasing. -/
theorem IsLacunaryNatSeq.strictMono {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) : StrictMono Λ := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  obtain ⟨q, hq1, hq⟩ := hΛ.2
  have hposR : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr (hΛ.pos n)
  have hlt : (Λ n : ℝ) < (Λ (n + 1) : ℝ) := by nlinarith [hq n]
  exact Nat.cast_lt.mp hlt

/-- Geometric lower bound $\lambda_{n+j} \ge q^j \lambda_n$ for a lacunary sequence. -/
theorem geom_lower_bound_of_lacunary {Λ : ℕ → ℕ}
    {q : ℝ} (hq1 : 1 < q) (hq : ∀ n : ℕ, q * (Λ n : ℝ) < (Λ (n + 1) : ℝ)) (n j : ℕ) :
    q ^ j * (Λ n : ℝ) ≤ (Λ (n + j) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    have hstep : q * (Λ (n + j) : ℝ) ≤ (Λ (n + j + 1) : ℝ) := (hq (n + j)).le
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans hstep

/-- Every lacunary sequence of positive integers satisfies the Müntz summability condition. -/
theorem IsLacunaryNatSeq.isMuntzSequence {Λ : ℕ → ℕ} (hΛ : IsLacunaryNatSeq Λ) :
    IsMuntzSequence Λ := by
  refine ⟨hΛ.strictMono, hΛ.1, ?_⟩
  obtain ⟨q, hq1, hq⟩ := hΛ.2
  have hq0 : 0 < q := by linarith
  have h0pos : (0 : ℝ) < (Λ 0 : ℝ) := Nat.cast_pos.mpr (hΛ.pos 0)
  have hgeom : Summable fun n : ℕ ↦ (1 / (Λ 0 : ℝ)) * (q⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq1)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hlb : q ^ n * (Λ 0 : ℝ) ≤ (Λ n : ℝ) := by
    simpa using geom_lower_bound_of_lacunary hq1 hq 0 n
  have hden : 0 < q ^ n * (Λ 0 : ℝ) := by positivity
  calc (1 : ℝ) / (Λ n : ℝ) ≤ 1 / (q ^ n * (Λ 0 : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one hden hlb
    _ = (1 / (Λ 0 : ℝ)) * (q⁻¹) ^ n := by
        rw [inv_pow]; field_simp [h0pos.ne', (pow_pos hq0 n).ne']

/-! ### 3. Sparse Hardy Subspace $H^2(\mathbb{D}, \Lambda)$ and Parseval Identity -/

/-- The sparse Hardy subspace $H^2(\mathbb{D}, A) \subseteq H^2(\mathbb{D})$ consisting of Hardy
functions whose Fourier coefficients vanish for all $n \notin A$. -/
def hardySubspaceLambda (A : Set ℕ) : Submodule ℂ TauCeti.HardySpace where
  carrier := {f : TauCeti.HardySpace |
    ∀ n : ℕ, n ∉ A →
      fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) = 0}
  zero_mem' n _ := by
    rw [← TauCeti.hardyBasis_repr, map_zero, lp.coeFn_zero, Pi.zero_apply]
  add_mem' {f g} hf hg n hn := by
    rw [← TauCeti.hardyBasis_repr, map_add, lp.coeFn_add, Pi.add_apply,
      TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr, hf n hn, hg n hn, add_zero]
  smul_mem' c {f} hf n hn := by
    rw [← TauCeti.hardyBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      TauCeti.hardyBasis_repr, hf n hn, mul_zero]

/-- Membership criterion for `hardySubspaceLambda A`. -/
@[simp]
theorem mem_hardySubspaceLambda_iff {A : Set ℕ} {f : TauCeti.HardySpace} :
    f ∈ hardySubspaceLambda A ↔
      ∀ n : ℕ, n ∉ A →
        fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) = 0 :=
  Iff.rfl

/-- The sparse Hardy subspace $H^2(\mathbb{D}, \Lambda)$ associated to a sequence `Λ`. -/
def hardySubspaceLambdaSeq (Λ : ℕ → ℕ) : Submodule ℂ TauCeti.HardySpace :=
  hardySubspaceLambda (Set.range Λ)

/-- Definitional unfolding for `hardySubspaceLambdaSeq`. -/
theorem hardySubspaceLambdaSeq_def (Λ : ℕ → ℕ) :
    hardySubspaceLambdaSeq Λ = hardySubspaceLambda (Set.range Λ) := rfl

/-- Membership criterion for `hardySubspaceLambdaSeq Λ`. -/
@[simp]
theorem mem_hardySubspaceLambdaSeq_iff {Λ : ℕ → ℕ} {f : TauCeti.HardySpace} :
    f ∈ hardySubspaceLambdaSeq Λ ↔
      ∀ n : ℕ, n ∉ Set.range Λ →
        fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) = 0 :=
  Iff.rfl

/-- Parseval's identity in `TauCeti.HardySpace`:
$\|f\|_{H^2}^2 = \sum_{n=0}^\infty |c_n|^2$ and the coefficient sequence is square-summable. -/
theorem hardySpace_summable_and_norm_sq (f : TauCeti.HardySpace) :
    Summable (fun n : ℕ ↦
      ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)‖ ^ 2) ∧
    ‖f‖ ^ 2 = ∑' n : ℕ,
      ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)‖ ^ 2 := by
  have hmem := lp.memℓp (TauCeti.hardyBasis.repr f)
  have hsum : Summable fun n : ℕ ↦
      ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, TauCeti.hardyBasis_repr] using
      hmem.summable (by norm_num)
  have hnorm : ‖f‖ ^ 2 = ∑' n : ℕ,
      ‖fourierCoeff (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ)‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr f)
    rw [TauCeti.hardyBasis.repr.norm_map f] at h1
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, TauCeti.hardyBasis_repr] using h1
  exact ⟨hsum, hnorm⟩

/-! ### 4. Biorthogonal Systems and Analytic Müntz Spaces -/

/-- A sequence `r : ℕ → UnitIntervalL2` is biorthogonal to `M_Λ = {t^{λ_n}}` inside
$\overline{M_\Lambda}$ if each $r_m \in \overline{M_\Lambda}$ and
$\langle e_n, r_m \rangle_{L^2(0, 1)} = \delta_{m, n}$. -/
def IsBiorthogonalInMuntzSpan (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) : Prop :=
  (∀ n : ℕ, r n ∈ muntzClosedSpanSeq Λ) ∧
  (∀ n m : ℕ,
    @inner ℂ UnitIntervalL2 _ (r m) (muntzMonomialLp (Λ n)) = if m = n then 1 else 0)

/-- Characterization of `IsBiorthogonalInMuntzSpan`. -/
theorem isBiorthogonalInMuntzSpan_iff (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) :
    IsBiorthogonalInMuntzSpan Λ r ↔
      (∀ n : ℕ, r n ∈ muntzClosedSpanSeq Λ) ∧
      (∀ n m : ℕ,
        @inner ℂ UnitIntervalL2 _ (r m) (muntzMonomialLp (Λ n)) = if m = n then 1 else 0) :=
  Iff.rfl

/-- The space $\overline{M_\Lambda}(\mathbb{D})$ of analytic functions on the unit disk
$\mathbb{D}$ whose restriction to `(0, 1)` belongs to $\overline{M_\Lambda}$ in $L^2(0, 1)$. -/
def muntzAnalyticSpace (Λ : ℕ → ℕ) : Set (ℂ → ℂ) :=
  {f : ℂ → ℂ | AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
    ∃ hf : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 unitIntervalMeasure,
      hf.toLp (fun t : ℝ ↦ f (t : ℂ)) ∈ muntzClosedSpanSeq Λ}

/-- Membership characterization for `muntzAnalyticSpace Λ`. -/
theorem mem_muntzAnalyticSpace_iff (Λ : ℕ → ℕ) (f : ℂ → ℂ) :
    f ∈ muntzAnalyticSpace Λ ↔
      AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
      ∃ hf : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 unitIntervalMeasure,
        hf.toLp (fun t : ℝ ↦ f (t : ℂ)) ∈ muntzClosedSpanSeq Λ :=
  Iff.rfl

/-- The subspace $\overline{M^2_\Lambda}(\mathbb{D}) \subseteq \overline{M_\Lambda}(\mathbb{D})$
consisting of analytic extensions whose biorthogonal coefficient sequence
$\{\langle f|_{(0,1)}, r_n \rangle_{L^2(0, 1)}\}$ is square-summable. -/
def muntzHardyAnalyticSpace (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) : Set (ℂ → ℂ) :=
  {f : ℂ → ℂ | AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
    ∃ hf : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 unitIntervalMeasure,
      hf.toLp (fun t : ℝ ↦ f (t : ℂ)) ∈ muntzClosedSpanSeq Λ ∧
      Summable fun n : ℕ ↦
        ‖@inner ℂ UnitIntervalL2 _ (r n) (hf.toLp (fun t : ℝ ↦ f (t : ℂ)))‖ ^ 2}

/-- Membership characterization for `muntzHardyAnalyticSpace Λ r`. -/
theorem mem_muntzHardyAnalyticSpace_iff (Λ : ℕ → ℕ) (r : ℕ → UnitIntervalL2) (f : ℂ → ℂ) :
    f ∈ muntzHardyAnalyticSpace Λ r ↔
      AnalyticOnNhd ℂ f (Metric.ball 0 1) ∧
      ∃ hf : MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 unitIntervalMeasure,
        hf.toLp (fun t : ℝ ↦ f (t : ℂ)) ∈ muntzClosedSpanSeq Λ ∧
        Summable fun n : ℕ ↦
          ‖@inner ℂ UnitIntervalL2 _ (r n) (hf.toLp (fun t : ℝ ↦ f (t : ℂ)))‖ ^ 2 :=
  Iff.rfl

end Papers.arxiv_2606_01105

end
