module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18719.SamplingRecovery

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Constructive Truncation Recovery, Christoffel Sample Lower Bounds, and Mixed Smoothness

This module completes Section 5 (`CDKU.tex`, lines 1223–1569) of `arXiv:2602.18719v1`
(`arXiv:2602.18719`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.18719».orthonormalCoeff`, `Papers.«arxiv-2602.18719».orthonormalPartialSum`,
  `Papers.«arxiv-2602.18719».TruncatedSystemSpace`,
  `Papers.«arxiv-2602.18719».isTraceClassEmbeddedRKHSTruncatedSystemSpace`: Fourier
  coefficients, truncated expansions $f_\ell = \sum_{k=1}^\ell \hat f(k)\,\eta_k$, and the
  finite-dimensional truncated reproducing kernel Hilbert space
  $H_N = \mathrm{span}\{\eta_1, \dots, \eta_N\}$ with kernel
  $K(x, y) = \sum_{k=1}^N k^{-2t} \eta_k(x) \overline{\eta_k(y)}$.
- `Papers.«arxiv-2602.18719».sum_Icc_rpow_neg_two_mul_le` and
  `Papers.«arxiv-2602.18719».truncation_noisy_recovery_bound`: integral tail bound
  $\sum_{k=m+1}^N k^{-2t} \le (m+1)^{-2t}\frac{m+2t}{2t-1}$ and the truncated orthonormal
  expansion recovery inequality (`\eqref{eq:truncation}`).

## Source correspondence

- Section 5.2 (`CDKU.tex`, lines 1443–1473, `\eqref{eq:a-b-constructive}` and
  `\eqref{eq:truncation}`): `orthonormalCoeff`, `orthonormalPartialSum`,
  `IsL2OrthonormalSystem`, `TruncatedSystemSpace`, `truncatedSystemEval`,
  `IsInjectiveTruncatedSystem`, `isInjectiveTruncatedSystem_of_isL2OrthonormalSystem`,
  `isTraceClassEmbeddedRKHSTruncatedSystemSpace`, `sum_Icc_rpow_neg_two_mul_le`,
  `truncation_noisy_recovery_bound`.

-/

public section

namespace Papers.arxiv_2602_18719

open Filter Finset Function MeasureTheory Metric InnerProductSpace ProbabilityTheory
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal NNReal Matrix MatrixOrder
  InnerProductSpace lp Topology

/-! ### Orthonormal System Expansions and Truncated RKHS -/

section TruncatedSystem

/-- Fourier / orthonormal expansion coefficient
$\hat f(k) = \int_D f(x)\,\overline{\eta_k(x)}\,d\mu$ (`CDKU.tex`, line 1207). -/
@[expose] noncomputable def orthonormalCoeff {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (η : ℕ → D → ℂ) (f : D → ℂ) (k : ℕ) : ℂ :=
  ∫ x, f x * star (η k x) ∂μ

/-- Unfolding lemma for `orthonormalCoeff`. -/
theorem orthonormalCoeff_def {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (η : ℕ → D → ℂ) (f : D → ℂ) (k : ℕ) :
    orthonormalCoeff μ η f k = ∫ x, f x * star (η k x) ∂μ := rfl

/-- Truncated orthonormal expansion $f_\ell(x) = \sum_{k=1}^\ell \hat f(k)\,\eta_k(x)$ on
$I_\ell = \{1, \dots, \ell\}$ (`CDKU.tex`, lines 1205, 1446). -/
@[expose] noncomputable def orthonormalPartialSum {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (η : ℕ → D → ℂ) (ℓ : ℕ) (f : D → ℂ) (x : D) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ℓ, orthonormalCoeff μ η f k * η k x

/-- Unfolding lemma for `orthonormalPartialSum`. -/
theorem orthonormalPartialSum_def {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (η : ℕ → D → ℂ) (ℓ : ℕ) (f : D → ℂ) (x : D) :
    orthonormalPartialSum μ η ℓ f x =
      ∑ k ∈ Finset.Icc 1 ℓ, orthonormalCoeff μ η f k * η k x := rfl

/-- Predicate asserting that $(\eta_k)_{k \ge 1}$ is an $L_2(D, \mu)$-orthonormal system. -/
structure IsL2OrthonormalSystem {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (η : ℕ → D → ℂ) : Prop where
  /-- Square-integrability of each basis function $\eta_k$ ($k \ge 1$). -/
  memLp_two : ∀ k, 1 ≤ k → MemLp (η k) 2 μ
  /-- Orthonormality $\int_D \overline{\eta_j(x)}\,\eta_k(x)\,d\mu(x) = \delta_{jk}$
  ($j, k \ge 1$). -/
  integral_star_mul : ∀ j k, 1 ≤ j → 1 ≤ k →
    ∫ x, star (η j x) * η k x ∂μ = if j = k then (1 : ℂ) else 0

/-- Finite-dimensional truncated orthonormal reproducing kernel Hilbert space
$H_N = \mathrm{span}\{\eta_1, \dots, \eta_N\}$ with inner product
$\langle f, g \rangle_{H_N} = \sum_{k=1}^N k^{2t} \overline{\hat f(k)} \hat g(k)$
(`CDKU.tex`, lines 1452–1455). -/
@[ext]
structure TruncatedSystemSpace {D : Type*} (η : ℕ → D → ℂ) (t : ℝ) (N : ℕ) where
  /-- Coordinate vector $c \in \mathbb{C}^N$ representing
  $x \mapsto \sum_{i=0}^{N-1} (i+1)^{-t} c_i \eta_{i+1}(x)$. -/
  coords : EuclideanSpace ℂ (Fin N)

section TruncatedSystemVariables

variable {D : Type*} {η : ℕ → D → ℂ} {t : ℝ} {N : ℕ}

noncomputable section

instance : Zero (TruncatedSystemSpace η t N) := ⟨⟨0⟩⟩
instance : Add (TruncatedSystemSpace η t N) := ⟨fun a b ↦ ⟨a.coords + b.coords⟩⟩
instance : Sub (TruncatedSystemSpace η t N) := ⟨fun a b ↦ ⟨a.coords - b.coords⟩⟩
instance : Neg (TruncatedSystemSpace η t N) := ⟨fun a ↦ ⟨-a.coords⟩⟩
instance : SMul ℂ (TruncatedSystemSpace η t N) := ⟨fun α a ↦ ⟨α • a.coords⟩⟩
instance : SMul ℝ (TruncatedSystemSpace η t N) := ⟨fun r a ↦ ⟨r • a.coords⟩⟩
instance : SMul ℕ (TruncatedSystemSpace η t N) := ⟨fun n a ↦ ⟨n • a.coords⟩⟩
instance : SMul ℤ (TruncatedSystemSpace η t N) := ⟨fun z a ↦ ⟨z • a.coords⟩⟩
instance : Norm (TruncatedSystemSpace η t N) := ⟨fun a ↦ ‖a.coords‖⟩
instance : Dist (TruncatedSystemSpace η t N) := ⟨fun a b ↦ dist a.coords b.coords⟩
instance : Inner ℂ (TruncatedSystemSpace η t N) := ⟨fun a b ↦ ⟪a.coords, b.coords⟫_ℂ⟩

@[simp] theorem TruncatedSystemSpace.coords_zero :
    (0 : TruncatedSystemSpace η t N).coords = 0 := rfl

@[simp] theorem TruncatedSystemSpace.coords_add (a b : TruncatedSystemSpace η t N) :
    (a + b).coords = a.coords + b.coords := rfl

@[simp] theorem TruncatedSystemSpace.coords_sub (a b : TruncatedSystemSpace η t N) :
    (a - b).coords = a.coords - b.coords := rfl

@[simp] theorem TruncatedSystemSpace.coords_neg (a : TruncatedSystemSpace η t N) :
    (-a).coords = -a.coords := rfl

@[simp] theorem TruncatedSystemSpace.coords_smul (α : ℂ) (a : TruncatedSystemSpace η t N) :
    (α • a).coords = α • a.coords := rfl

@[simp] theorem TruncatedSystemSpace.norm_def (a : TruncatedSystemSpace η t N) :
    ‖a‖ = ‖a.coords‖ := rfl

@[simp] theorem TruncatedSystemSpace.inner_def (a b : TruncatedSystemSpace η t N) :
    ⟪a, b⟫_ℂ = ⟪a.coords, b.coords⟫_ℂ := rfl

instance : AddCommGroup (TruncatedSystemSpace η t N) where
  add_assoc a b c := TruncatedSystemSpace.ext (add_assoc a.coords b.coords c.coords)
  zero_add a := TruncatedSystemSpace.ext (zero_add a.coords)
  add_zero a := TruncatedSystemSpace.ext (add_zero a.coords)
  nsmul n a := n • a
  nsmul_zero a := TruncatedSystemSpace.ext (zero_nsmul a.coords)
  nsmul_succ n a := TruncatedSystemSpace.ext (succ_nsmul a.coords n)
  zsmul z a := z • a
  zsmul_zero' a := TruncatedSystemSpace.ext (zero_zsmul a.coords)
  zsmul_succ' n a := TruncatedSystemSpace.ext (SubNegMonoid.zsmul_succ' n a.coords)
  zsmul_neg' n a := TruncatedSystemSpace.ext (SubNegMonoid.zsmul_neg' n a.coords)
  neg_add_cancel a := TruncatedSystemSpace.ext (neg_add_cancel a.coords)
  add_comm a b := TruncatedSystemSpace.ext (add_comm a.coords b.coords)
  sub_eq_add_neg a b := TruncatedSystemSpace.ext (sub_eq_add_neg a.coords b.coords)

instance : Module ℂ (TruncatedSystemSpace η t N) where
  one_smul a := TruncatedSystemSpace.ext (one_smul ℂ a.coords)
  mul_smul α β a := TruncatedSystemSpace.ext (mul_smul α β a.coords)
  smul_zero α := TruncatedSystemSpace.ext (smul_zero α)
  smul_add α a b := TruncatedSystemSpace.ext (smul_add α a.coords b.coords)
  add_smul α β a := TruncatedSystemSpace.ext (add_smul α β a.coords)
  zero_smul a := TruncatedSystemSpace.ext (zero_smul ℂ a.coords)

instance : PseudoMetricSpace (TruncatedSystemSpace η t N) where
  dist_self a := dist_self a.coords
  dist_comm a b := dist_comm a.coords b.coords
  dist_triangle a b c := dist_triangle a.coords b.coords c.coords

instance : MetricSpace (TruncatedSystemSpace η t N) where
  eq_of_dist_eq_zero h := TruncatedSystemSpace.ext (eq_of_dist_eq_zero h)

instance : NormedAddCommGroup (TruncatedSystemSpace η t N) where
  dist_eq a b := by
    change dist a.coords b.coords = ‖-a.coords + b.coords‖
    rw [dist_comm, dist_eq_norm, sub_eq_neg_add]

instance : InnerProductSpace ℂ (TruncatedSystemSpace η t N) where
  norm_smul_le α a := norm_smul_le α a.coords
  norm_sq_eq_re_inner a := InnerProductSpace.norm_sq_eq_re_inner a.coords
  conj_inner_symm a b := InnerProductSpace.conj_inner_symm a.coords b.coords
  add_left a b c := InnerProductSpace.add_left a.coords b.coords c.coords
  smul_left a b α := InnerProductSpace.smul_left a.coords b.coords α

/-- Linear isometry equivalence identifying `TruncatedSystemSpace η t N` with
`EuclideanSpace ℂ (Fin N)`. -/
def TruncatedSystemSpace.coordsLinearIsometryEquiv :
    TruncatedSystemSpace η t N ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun := TruncatedSystemSpace.coords
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (TruncatedSystemSpace η t N) := by
  refine ⟨fun {u} hu ↦ ?_⟩
  let e := TruncatedSystemSpace.coordsLinearIsometryEquiv (η := η) (t := t) (N := N)
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hu.map e.isometry.uniformContinuous)
  exact ⟨e.symm y, (e.symm.continuous.tendsto y).comp hy⟩

instance : FiniteDimensional ℂ (TruncatedSystemSpace η t N) :=
  Module.Finite.of_surjective
    (TruncatedSystemSpace.coordsLinearIsometryEquiv (η := η) (t := t) (N := N)).symm.toLinearMap
    (TruncatedSystemSpace.coordsLinearIsometryEquiv (η := η) (t := t) (N := N)).symm.surjective

end

/-- Function evaluation map sending $a \in H_N$ to
$x \mapsto \sum_{i=0}^{N-1} (i+1)^{-t} a_i \eta_{i+1}(x)$. -/
@[expose] noncomputable def truncatedSystemEval (η : ℕ → D → ℂ) (t : ℝ) (N : ℕ)
    (a : TruncatedSystemSpace η t N) (x : D) : ℂ :=
  ∑ i : Fin N, (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * a.coords i * η (i.1 + 1) x

/-- Unfolding lemma for `truncatedSystemEval`. -/
theorem truncatedSystemEval_def (η : ℕ → D → ℂ) (t : ℝ) (N : ℕ)
    (a : TruncatedSystemSpace η t N) (x : D) :
    truncatedSystemEval η t N a x =
      ∑ i : Fin N, (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * a.coords i * η (i.1 + 1) x := rfl

/-- Linear map backing `truncatedSystemEval`. -/
@[expose] noncomputable def truncatedSystemEvalLM (η : ℕ → D → ℂ) (t : ℝ) (N : ℕ) :
    TruncatedSystemSpace η t N →ₗ[ℂ] (D → ℂ) where
  toFun := truncatedSystemEval η t N
  map_add' a b := by
    ext x
    simp only [truncatedSystemEval_def, Pi.add_apply, TruncatedSystemSpace.coords_add,
      WithLp.ofLp_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  map_smul' α a := by
    ext x
    simp only [truncatedSystemEval_def, RingHom.id_apply, Pi.smul_apply,
      TruncatedSystemSpace.coords_smul, WithLp.ofLp_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Measure-independent injectivity predicate for `truncatedSystemEval η t N`. -/
@[expose] def IsInjectiveTruncatedSystem (η : ℕ → D → ℂ) (t : ℝ) (N : ℕ) : Prop :=
  Function.Injective (truncatedSystemEval η t N)

private lemma memLp_star_of_memLp_two [MeasurableSpace D] {μ : Measure D}
    {f : D → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ star (f x)) 2 μ :=
  hf.norm.mono' hf.aestronglyMeasurable.star (Filter.Eventually.of_forall fun x ↦ by simp)

private lemma integrable_star_mul_of_memLp_two [MeasurableSpace D] {μ : Measure D}
    {f g : D → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ star (f x) * g x) μ :=
  (memLp_star_of_memLp_two hf).integrable_mul hg

private lemma integrable_finset_sum_fun {ι E : Type*} [NormedAddCommGroup E] [MeasurableSpace D]
    {μ : Measure D} (s : Finset ι) {f : ι → D → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {ι : Type*} [MeasurableSpace D]
    {μ : Measure D} (s : Finset ι) {f : ι → D → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum_fun {ι : Type*} [MeasurableSpace D]
    {μ : Measure D} (s : Finset ι) {f : ι → D → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- On an $L_2(D, \mu)$-orthonormal system $(\eta_k)_{k \ge 1}$, `truncatedSystemEval η t N` is
injective for any real parameter $t \in \mathbb{R}$. -/
theorem isInjectiveTruncatedSystem_of_isL2OrthonormalSystem [MeasurableSpace D] {μ : Measure D}
    (hη : IsL2OrthonormalSystem μ η) (t : ℝ) (N : ℕ) :
    IsInjectiveTruncatedSystem η t N := by
  change Function.Injective (truncatedSystemEvalLM η t N)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  ext j
  have hj1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1
  have hzero : ∫ x, star (η (j.1 + 1) x) * truncatedSystemEval η t N c x ∂μ = 0 := by
    change ∫ x, star (η (j.1 + 1) x) * truncatedSystemEvalLM η t N c x ∂μ = 0
    rw [hc]; simp
  have hint_term : ∀ i : Fin N,
      Integrable (fun x ↦ star (η (j.1 + 1) x) *
        ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i * η (i.1 + 1) x)) μ := by
    intro i
    have hmul : Integrable (fun x ↦ star (η (j.1 + 1) x) * η (i.1 + 1) x) μ :=
      integrable_star_mul_of_memLp_two
        (hη.memLp_two (j.1 + 1) hj1)
        (hη.memLp_two (i.1 + 1) (Nat.succ_pos _))
    have hrew : (fun x ↦ star (η (j.1 + 1) x) *
          ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i * η (i.1 + 1) x)) =
        fun x ↦ ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i) *
          (star (η (j.1 + 1) x) * η (i.1 + 1) x) := by ext x; ring
    rw [hrew]; exact hmul.const_mul _
  have hsum_int : ∫ x, star (η (j.1 + 1) x) * truncatedSystemEval η t N c x ∂μ =
      (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords j := by
    have hrew : (fun x ↦ star (η (j.1 + 1) x) * truncatedSystemEval η t N c x) =
        fun x ↦ ∑ i : Fin N, star (η (j.1 + 1) x) *
          ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i * η (i.1 + 1) x) := by
      ext x; simp [truncatedSystemEval_def, Finset.mul_sum]
    rw [hrew, integral_finset_sum_fun Finset.univ fun i _ ↦ hint_term i]
    have hterm_eq : ∀ i : Fin N,
        ∫ x, star (η (j.1 + 1) x) *
          ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i * η (i.1 + 1) x) ∂μ =
          if i = j then (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords j else 0 := by
      intro i
      have hpull : (fun x ↦ star (η (j.1 + 1) x) *
            ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i * η (i.1 + 1) x)) =
          fun x ↦ ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i) *
            (star (η (j.1 + 1) x) * η (i.1 + 1) x) := by
        ext x; ring
      rw [hpull, MeasureTheory.integral_const_mul,
        hη.integral_star_mul (j.1 + 1) (i.1 + 1) hj1 (Nat.succ_pos _)]
      by_cases hij : i = j
      · subst hij; simp
      · have hval_ne : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
        simp [hij, hval_ne]
    simp_rw [hterm_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum_int] at hzero
  have hpow_ne : (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (j.1 : ℝ) + 1) (-t)).ne'
  exact (mul_eq_zero.mp hzero).resolve_left hpow_ne

/-- Canonical `RKHS` structure on `TruncatedSystemSpace η t N` whenever `truncatedSystemEval η t N`
is injective. -/
@[instance_reducible] noncomputable def rkhsTruncatedSystemSpace
    (hinj : IsInjectiveTruncatedSystem η t N) :
    RKHS ℂ (TruncatedSystemSpace η t N) D ℂ where
  coeCLM := (truncatedSystemEvalLM η t N).toContinuousLinearMap
  coeCLM_injective := hinj

private lemma truncatedSystem_kerFun_one [RKHS ℂ (TruncatedSystemSpace η t N) D ℂ]
    (hcoe : ∀ (a : TruncatedSystemSpace η t N) (x : D),
      (a : D → ℂ) x = truncatedSystemEval η t N a x) (x : D) :
    RKHS.kerFun (TruncatedSystemSpace η t N) x 1 =
      ⟨WithLp.toLp 2 (fun i : Fin N ↦
        (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * star (η (i.1 + 1) x))⟩ := by
  refine ext_inner_right ℂ fun c ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, hcoe,
    TruncatedSystemSpace.inner_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, truncatedSystemEval_def, Complex.star_def, map_mul,
    starRingEnd_self_apply, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma truncatedSystem_kernel_diag_re [RKHS ℂ (TruncatedSystemSpace η t N) D ℂ]
    (hcoe : ∀ (a : TruncatedSystemSpace η t N) (x : D),
      (a : D → ℂ) x = truncatedSystemEval η t N a x) (x : D) :
    (RKHS.kernel (TruncatedSystemSpace η t N) x x 1).re =
      ∑ i : Fin N, ((i.1 + 1 : ℝ) ^ (-2 * t)) * ‖η (i.1 + 1) x‖ ^ 2 := by
  rw [kernel_diag_re_eq_norm_kerFun_sq, truncatedSystem_kerFun_one hcoe x,
    TruncatedSystemSpace.norm_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    norm_star, mul_pow, sq, ← Real.rpow_add hpos]
  congr 2; ring

private lemma truncatedSystem_integral_norm_sq [MeasurableSpace D] {μ : Measure D}
    (hη : IsL2OrthonormalSystem μ η) (hinj : IsInjectiveTruncatedSystem η t N)
    (c : TruncatedSystemSpace η t N) :
    ∫ x, ‖truncatedSystemEval η t N c x‖ ^ 2 ∂μ =
      ∑ i : Fin N, ((i.1 + 1 : ℝ) ^ (-2 * t)) * ‖c.coords i‖ ^ 2 := by
  let : RKHS ℂ (TruncatedSystemSpace η t N) D ℂ := rkhsTruncatedSystemSpace hinj
  have horth_c : ∫ x, star ((c : D → ℂ) x) * (c : D → ℂ) x ∂μ =
      ∑ i : Fin N, (((i.1 + 1 : ℝ) ^ (-t)) ^ 2 : ℝ) * ‖c.coords i‖ ^ 2 := by
    have hrew : (fun x ↦ star ((c : D → ℂ) x) * (c : D → ℂ) x) =
        fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
          (star ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i) *
            ((((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords j)) *
            (star (η (i.1 + 1) x) * η (j.1 + 1) x) := by
      ext x
      change star (truncatedSystemEval η t N c x) * truncatedSystemEval η t N c x = _
      simp only [truncatedSystemEval_def, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hrew, integral_finset_sum_fun Finset.univ fun i _ ↦
      integrable_finset_sum_fun Finset.univ fun j _ ↦
        (integrable_star_mul_of_memLp_two
          (hη.memLp_two (i.1 + 1) (Nat.succ_pos _))
          (hη.memLp_two (j.1 + 1) (Nat.succ_pos _))).const_mul _,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_fun (Finset.univ : Finset (Fin N)) fun j _ ↦
      (integrable_star_mul_of_memLp_two
        (hη.memLp_two (i.1 + 1) (Nat.succ_pos _))
        (hη.memLp_two (j.1 + 1) (Nat.succ_pos _))).const_mul _]
    have hinner_j : ∀ j : Fin N,
        ∫ x, (star ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i) *
          ((((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords j)) *
          (star (η (i.1 + 1) x) * η (j.1 + 1) x) ∂μ =
        if j = i then (((i.1 + 1 : ℝ) ^ (-t)) ^ 2 : ℝ) * ‖c.coords i‖ ^ 2 else 0 := by
      intro j
      rw [MeasureTheory.integral_const_mul,
        hη.integral_star_mul (i.1 + 1) (j.1 + 1)
          (Nat.succ_pos _) (Nat.succ_pos _)]
      by_cases hji : j = i
      · subst hji
        simp only [ite_true, mul_one, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hcc : (starRingEnd ℂ) (c.coords j) * c.coords j =
            ((‖c.coords j‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc (starRingEnd ℂ) (c.coords j) * (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) *
              ((((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords j)
            = ((((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) ^ 2) *
                ((starRingEnd ℂ) (c.coords j) * c.coords j) := by ring
          _ = (((((j.1 + 1 : ℝ) ^ (-t)) ^ 2 : ℝ) * ‖c.coords j‖ ^ 2 : ℝ) : ℂ) := by
              rw [hcc]; push_cast; ring
      · have hne : i.1 + 1 ≠ j.1 + 1 := fun h ↦ hji (Fin.ext (by omega))
        rw [ite_eq_right (fun h ↦ (hne h).elim), mul_zero,
          ite_eq_right (fun h ↦ (hji h).elim), Complex.ofReal_zero]
    simp_rw [hinner_j]
    rw [← Complex.ofReal_sum, Finset.sum_ite_eq']
    simp
  have hre := congrArg Complex.re horth_c
  have hlhs : (∫ x, star ((c : D → ℂ) x) * (c : D → ℂ) x ∂μ).re =
      ∫ x, ‖(c : D → ℂ) x‖ ^ 2 ∂μ := by
    have heq_fn : (fun x ↦ star ((c : D → ℂ) x) * (c : D → ℂ) x) =
        fun x ↦ ((‖(c : D → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [heq_fn, integral_complex_ofReal, Complex.ofReal_re]
  rw [hlhs] at hre
  simp_rw [Complex.ofReal_re] at hre
  change ∫ x, ‖(c : D → ℂ) x‖ ^ 2 ∂μ = _
  rw [hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
  rw [sq, ← Real.rpow_add hpos]; congr 2; ring

/-- Every truncated orthonormal system space $H_N = \mathrm{span}\{\eta_1, \dots, \eta_N\}$
embeds continuously and injectively into $L_2(D, \mu)$ with finite kernel trace. -/
theorem isTraceClassEmbeddedRKHSTruncatedSystemSpace
    [MeasurableSpace D] {μ : Measure D} (hη : IsL2OrthonormalSystem μ η)
    (hinj : IsInjectiveTruncatedSystem η t N) :
    @IsTraceClassEmbeddedRKHS D _ μ (TruncatedSystemSpace η t N) _ _ _
      (rkhsTruncatedSystemSpace hinj) := by
  let : RKHS ℂ (TruncatedSystemSpace η t N) D ℂ := rkhsTruncatedSystemSpace hinj
  refine IsTraceClassEmbeddedRKHS.of_integrable μ (TruncatedSystemSpace η t N)
    (fun c ↦ ?_) (fun c hc h0 ↦ ?_) ?_
  · have hcoe : (⇑c : D → ℂ) =
        fun x ↦ ∑ i : Fin N, ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i) • η (i.1 + 1) x := by
      ext x
      change truncatedSystemEval η t N c x = _
      simp [truncatedSystemEval_def]
    rw [hcoe]
    exact memLp_finset_sum_fun Finset.univ fun i _ ↦
      (hη.memLp_two (i.1 + 1) (Nat.succ_pos _)).const_smul
        ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * c.coords i)
  · refine hc ?_
    have hae : (⇑c : D → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
    have hzero_int : ∫ x, ‖(⇑c : D → ℂ) x‖ ^ 2 ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      simp [hx]
    change ∫ x, ‖truncatedSystemEval η t N c x‖ ^ 2 ∂μ = 0 at hzero_int
    rw [truncatedSystem_integral_norm_sq hη hinj] at hzero_int
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, c.coords i₀ ≠ 0 := by
      by_contra! hall0; exact hc (TruncatedSystemSpace.ext (by ext i; exact hall0 i))
    have hpos_int : 0 < ∑ i : Fin N, ((i.1 + 1 : ℝ) ^ (-2 * t)) * ‖c.coords i‖ ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ by positivity) ⟨i₀, Finset.mem_univ _,
        mul_pos (Real.rpow_pos_of_pos (by positivity) _) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
    linarith
  · have hk_diag : ∀ x : D,
        (RKHS.kernel (TruncatedSystemSpace η t N) x x 1).re =
          ∑ i : Fin N, ((i.1 + 1 : ℝ) ^ (-2 * t)) * ‖η (i.1 + 1) x‖ ^ 2 :=
      fun x ↦ truncatedSystem_kernel_diag_re (fun _ _ ↦ rfl) x
    simp_rw [hk_diag]
    refine integrable_finset_sum_fun (Finset.univ : Finset (Fin N)) fun i _ ↦ ?_
    exact ((hη.memLp_two (i.1 + 1)
      (Nat.succ_pos _)).integrable_norm_pow two_ne_zero).const_mul _

end TruncatedSystemVariables

/-- Integral tail bound $\sum_{k=m+1}^N k^{-2t} \le (m+1)^{-2t} \frac{m + 2t}{2t - 1}$ for
$t > 1/2$ (`CDKU.tex`, line 1463). -/
theorem sum_Icc_rpow_neg_two_mul_le {m N : ℕ} {t : ℝ} (ht : 1 / 2 < t) :
    ∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (-2 * t) ≤
      ((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 2 * t) / (2 * t - 1) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2t_sub : 0 < 2 * t - 1 := by linarith
  by_cases hN : N < m + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hN
    rcases eq_or_lt_of_le hN with rfl | hlt
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one]
      have hle1 : (1 : ℝ) ≤ ((m : ℝ) + 2 * t) / (2 * t - 1) := by
        rw [le_div_iff₀ h2t_sub]; linarith
      calc ((m : ℝ) + 1) ^ (-2 * t)
          = ((m : ℝ) + 1) ^ (-2 * t) * 1 := (mul_one _).symm
        _ ≤ ((m : ℝ) + 1) ^ (-2 * t) * (((m : ℝ) + 2 * t) / (2 * t - 1)) :=
            mul_le_mul_of_nonneg_left hle1 (Real.rpow_nonneg hm1_pos.le _)
        _ = ((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 2 * t) / (2 * t - 1) := by ring
    · have hsplit : ∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (-2 * t) =
          ((m : ℝ) + 1) ^ (-2 * t) + ∑ i ∈ Finset.Ico (m + 1) N, ((i : ℝ) + 1) ^ (-2 * t) := by
        have h1 : Finset.Icc (m + 1) N = insert (m + 1) (Finset.Icc (m + 2) N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
        congr 1
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun i hi ↦ ⟨i + 1,
            by simp only [Finset.mem_Ico, Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
          (fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk
            have hksub : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
            rw [hksub])
      have hant : AntitoneOn (fun x : ℝ ↦ x ^ (-2 * t))
          (Set.Icc ((m + 1 : ℕ) : ℝ) (N : ℝ)) := by
        intro x hx y hy hxy
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hx.1) hxy (by linarith)
      have hint_le : ∑ i ∈ Finset.Ico (m + 1) N, ((i : ℝ) + 1) ^ (-2 * t) ≤
          ∫ x in ((m + 1 : ℕ) : ℝ)..(N : ℝ), x ^ (-2 * t) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          AntitoneOn.sum_le_integral_Ico (Nat.le_of_lt hlt) hant
      have hne_neg1 : -2 * t ≠ -1 := by linarith
      have hm1_nat_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hN_nat_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hint_val : ∫ x in ((m + 1 : ℕ) : ℝ)..(N : ℝ), x ^ (-2 * t) =
          ((N : ℝ) ^ (-2 * t + 1) - ((m + 1 : ℕ) : ℝ) ^ (-2 * t + 1)) / (-2 * t + 1) :=
        integral_rpow (Or.inr ⟨hne_neg1, Set.notMem_uIcc_of_lt hm1_nat_pos hN_nat_pos⟩)
      have hint_bound : ∫ x in ((m + 1 : ℕ) : ℝ)..(N : ℝ), x ^ (-2 * t) ≤
          ((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 1) / (2 * t - 1) := by
        rw [hint_val]
        have heq_neg : ((N : ℝ) ^ (-2 * t + 1) - ((m + 1 : ℕ) : ℝ) ^ (-2 * t + 1)) / (-2 * t + 1) =
            (((m + 1 : ℕ) : ℝ) ^ (-2 * t + 1) - (N : ℝ) ^ (-2 * t + 1)) / (2 * t - 1) := by
          have hden : -2 * t + 1 = -(2 * t - 1) := by ring
          rw [hden, div_neg, ← neg_div, neg_sub]
        rw [heq_neg]
        refine (div_le_div_iff_of_pos_right h2t_sub).mpr ?_
        have hpow_split : ((m + 1 : ℕ) : ℝ) ^ (-2 * t + 1) =
            ((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 1) := by
          push_cast
          rw [Real.rpow_add hm1_pos, Real.rpow_one]
        have hN_nonneg : 0 ≤ (N : ℝ) ^ (-2 * t + 1) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        linarith [hpow_split, hN_nonneg]
      calc ∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (-2 * t)
          ≤ ((m : ℝ) + 1) ^ (-2 * t) +
              ((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 1) / (2 * t - 1) := by linarith
        _ = ((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 2 * t) / (2 * t - 1) := by
            field_simp [h2t_sub.ne']; ring

end TruncatedSystem

/-! ### Truncation Recovery Inequality (`\eqref{eq:truncation}`) -/

section TruncationRecovery

/-- General truncated orthonormal expansion recovery inequality (`CDKU.tex`,
`\eqref{eq:truncation}`, lines 1451–1473): for $m \ge 2$, $n = 2 m$, $\alpha_0 > \theta \ge 1/2$,
$t = (\alpha_0 + \theta)/2$, $N \ge m + 1$, and $1 \in \mathrm{span}\{\eta_1, \dots, \eta_m\}$,
there exist $2m$ sample points $x_1, \dots, x_{2m} \in D$ and positive weights
$w_1, \dots, w_{2m} > 0$ such that for every $f : D \to \mathbb{C}$, the weighted least-squares
approximant $\tilde f \in \mathrm{span}\{\eta_1, \dots, \eta_m\}$ from $y_i = f(x_i)$ satisfies
$\|f_N - \tilde f\|_{L_2(\mu)} \le 16 \sqrt{\frac{2\alpha_0}{\alpha_0 - \theta}}
\left(2 m^{-t} \|f_N - f_m\|_H + \max_{1 \le i \le 2m} |f(x_i) - f_N(x_i)|\right)$. -/
theorem truncation_noisy_recovery_bound {D : Type*} [MeasurableSpace D] {μ : Measure D}
    [IsProbabilityMeasure μ] {η : ℕ → D → ℂ} (hη : IsL2OrthonormalSystem μ η)
    {m N : ℕ} (hm : 2 ≤ m) (hmN : m < N) {α₀ θ : ℝ} (hθ : 1 / 2 ≤ θ) (hα₀ : θ < α₀)
    (hconst : ∃ c₀ : Fin m → ℂ, ∀ x : D, ∑ i : Fin m, c₀ i * η (i.1 + 1) x = 1) :
    let t : ℝ := (α₀ + θ) / 2
    let V_fun : Submodule ℂ (D → ℂ) :=
      Submodule.span ℂ (Set.range fun i : Fin m ↦ η (i.1 + 1))
    ∃ (x : Fin (2 * m) → D) (w : Fin (2 * m) → ℝ),
      (∀ i, 0 < w i) ∧
      ∀ f : D → ℂ,
        let fN := orthonormalPartialSum μ η N f
        let fTilde := weightedLeastSquares V_fun x w (fun i ↦ f (x i))
        let hNormTail := √(∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) *
          ‖orthonormalCoeff μ η f k‖ ^ 2)
        lpNorm (fun d ↦ fN d - fTilde d) 2 μ ≤
          16 * √(2 * α₀ / (α₀ - θ)) *
            (2 * (m : ℝ) ^ (-t) * hNormTail +
              ⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) := by
  intro t V_fun
  have hinj : IsInjectiveTruncatedSystem η t N :=
    isInjectiveTruncatedSystem_of_isL2OrthonormalSystem hη t N
  let : RKHS ℂ (TruncatedSystemSpace η t N) D ℂ := rkhsTruncatedSystemSpace hinj
  let : IsTraceClassEmbeddedRKHS μ (TruncatedSystemSpace η t N) :=
    isTraceClassEmbeddedRKHSTruncatedSystemSpace hη hinj
  have ht_gt : 1 / 2 < t := by dsimp [t]; linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  let emb : Fin m → Fin N := fun i ↦ ⟨i.1, i.2.trans hmN⟩
  have hemb_inj : Function.Injective emb := fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj h)
  let basisVec : Fin N → TruncatedSystemSpace η t N := fun j ↦ ⟨EuclideanSpace.single j (1 : ℂ)⟩
  let V : Submodule ℂ (TruncatedSystemSpace η t N) :=
    Submodule.span ℂ (Set.range fun i : Fin m ↦ basisVec (emb i))
  have horth_V : Orthonormal ℂ (fun i : Fin m ↦ basisVec (emb i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp [basisVec, EuclideanSpace.inner_single_left, hemb_inj.eq_iff]
  have hdim_V : Module.finrank ℂ V = m := by
    rw [finrank_span_eq_card horth_V.linearIndependent, Fintype.card_fin]
  have hV_map : V.map (rkhsCoeLinearMap D (TruncatedSystemSpace η t N)) = V_fun := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change (⇑(basisVec (emb i)) : D → ℂ) ∈ V_fun
      have hvec : (⇑(basisVec (emb i)) : D → ℂ) =
          (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) • η (i.1 + 1) := by
        ext x
        change truncatedSystemEval η t N (basisVec (emb i)) x = _
        simp [basisVec, truncatedSystemEval_def, emb]
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨(((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) • basisVec (emb i),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
      ext x
      have hcancel : (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * (((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) = 1 := by
        norm_cast
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      change truncatedSystemEval η t N
          ((((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) • basisVec (emb i)) x = η (i.1 + 1) x
      simp only [truncatedSystemEval_def, TruncatedSystemSpace.coords_smul, basisVec,
        EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul,
        emb]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      calc (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * (((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) * η (i.1 + 1) x
          = 1 * η (i.1 + 1) x := by rw [hcancel]
        _ = η (i.1 + 1) x := one_mul _
  have hh_mem : rieszIntegralRep μ (TruncatedSystemSpace η t N) ∈ V := by
    obtain ⟨c₀, hc₀⟩ := hconst
    let u₁ : TruncatedSystemSpace η t N :=
      ∑ i : Fin m, (c₀ i * (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ)) • basisVec (emb i)
    have hu₁_mem : u₁ ∈ V := Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu₁_eq : u₁ = rieszIntegralRep μ (TruncatedSystemSpace η t N) := by
      refine ext_inner_right ℂ fun g ↦ ?_
      rw [inner_rieszIntegralRep_left]
      have hinner_u₁ : ⟪u₁, g⟫_ℂ =
          ∑ i : Fin m, star (c₀ i) * (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * g.coords (emb i) := by
        simp only [u₁, sum_inner, inner_smul_left, TruncatedSystemSpace.inner_def,
          basisVec, EuclideanSpace.inner_single_left, Complex.star_def,
          map_mul, map_one, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have h1_star : ∀ x : D, (1 : ℂ) = ∑ i : Fin m, star (c₀ i) * star (η (i.1 + 1) x) := by
        intro x
        have h := congrArg star (hc₀ x)
        simpa [star_sum, star_mul'] using h.symm
      have hint_g : ∫ x, (g : D → ℂ) x ∂μ =
          ∑ i : Fin m, star (c₀ i) * (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * g.coords (emb i) := by
        have hrew : (fun x ↦ (g : D → ℂ) x) =
            fun x ↦ ∑ i : Fin m, ∑ j : Fin N,
              (star (c₀ i) * (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * g.coords j) *
                (star (η (i.1 + 1) x) * η (j.1 + 1) x) := by
          ext x
          calc (g : D → ℂ) x = 1 * (g : D → ℂ) x := (one_mul _).symm
            _ = (∑ i : Fin m, star (c₀ i) * star (η (i.1 + 1) x)) *
                  ∑ j : Fin N, (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * g.coords j * η (j.1 + 1) x := by
                rw [← h1_star x]; rfl
            _ = ∑ i : Fin m, ∑ j : Fin N,
                  (star (c₀ i) * (((j.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * g.coords j) *
                    (star (η (i.1 + 1) x) * η (j.1 + 1) x) := by
                simp only [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
        rw [hrew, integral_finset_sum_fun Finset.univ fun i _ ↦
          integrable_finset_sum_fun Finset.univ fun j _ ↦
            (integrable_star_mul_of_memLp_two
              (hη.memLp_two (i.1 + 1) (Nat.succ_pos _))
              (hη.memLp_two (j.1 + 1) (Nat.succ_pos _))).const_mul _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finset_sum_fun Finset.univ fun j _ ↦
          (integrable_star_mul_of_memLp_two
            (hη.memLp_two (i.1 + 1) (Nat.succ_pos _))
            (hη.memLp_two (j.1 + 1) (Nat.succ_pos _))).const_mul _]
        rw [Finset.sum_eq_single (emb i)]
        · rw [MeasureTheory.integral_const_mul,
            hη.integral_star_mul (i.1 + 1) ((emb i).1 + 1)
              (Nat.succ_pos _) (Nat.succ_pos _)]
          simp [emb]
        · intro j _ hne
          have hval_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext (by dsimp [emb]; omega))
          rw [MeasureTheory.integral_const_mul,
            hη.integral_star_mul (i.1 + 1) (j.1 + 1)
              (Nat.succ_pos _) (Nat.succ_pos _)]
          simp [hval_ne]
        · intro h; exact (h (Finset.mem_univ (emb i))).elim
      rw [hinner_u₁, hint_g]
    exact hu₁_eq ▸ hu₁_mem
  obtain ⟨x, w, hw, hrec⟩ :=
    rkhs_noisy_weightedLeastSquares_recovery V (by omega : 1 ≤ m) (by omega : m ≤ 2 * m)
      hdim_V hh_mem
  refine ⟨x, w, hw, fun f ↦ ?_⟩
  intro fN fTilde hNormTail
  let cN : TruncatedSystemSpace η t N :=
    ⟨WithLp.toLp 2 (fun i : Fin N ↦
      (((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) * orthonormalCoeff μ η f (i.1 + 1))⟩
  have hcN_fun : (⇑cN : D → ℂ) = fN := by
    ext d
    change truncatedSystemEval η t N cN d = fN d
    simp only [truncatedSystemEval_def, cN, fN, orthonormalPartialSum_def]
    refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - 1, by
        have hk' := Finset.mem_Icc.mp hk
        have hklt : k < 1 + N := by
          rw [Nat.add_comm]
          exact Nat.lt_add_one_iff.mpr hk'.2
        exact Nat.sub_lt_left_of_lt_add hk'.1 hklt⟩, Finset.mem_univ _,
        by simp only [Finset.mem_Icc] at hk; exact Nat.sub_add_cancel hk.1⟩)
      (fun i _ ↦ ?_)
    have hcancel : (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * (((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) = 1 := by
      norm_cast
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    calc (((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) *
          ((((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ) * orthonormalCoeff μ η f (i.1 + 1)) *
          η (i.1 + 1) d
        = ((((i.1 + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * (((i.1 + 1 : ℝ) ^ t : ℝ) : ℂ)) *
            orthonormalCoeff μ η f (i.1 + 1) * η (i.1 + 1) d := by ring
      _ = orthonormalCoeff μ η f (i.1 + 1) * η (i.1 + 1) d := by rw [hcancel, one_mul]
  let e : Fin (2 * m) → ℂ := fun i ↦ f (x i) - fN (x i)
  have hdata : (fun i : Fin (2 * m) ↦ cN (x i) + e i) = fun i ↦ f (x i) := by
    funext i; dsimp [e]; rw [congrFun hcN_fun (x i)]; ring
  have hspec := hrec cN e
  rw [hV_map, hdata] at hspec
  simp only [hcN_fun] at hspec
  set lam_m := rkhsMaxEigenvalue μ ↥(Vᗮ)
  set r := √(((m : ℝ) - 1) / ((2 * m : ℕ) : ℝ))
  set sTilde := √(rkhsKernelTrace μ ↥(Vᗮ) / (((2 * m : ℕ) : ℝ) * lam_m))
  have hV_perp_char : ∀ g : TruncatedSystemSpace η t N,
      g ∈ Vᗮ ↔ ∀ i : Fin m, g.coords (emb i) = 0 := by
    intro g
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hg i
      have h1 := hg (basisVec (emb i)) (Submodule.subset_span ⟨i, rfl⟩)
      simpa [basisVec, EuclideanSpace.inner_single_left] using h1
    · intro hg u hu
      refine Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun α a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
      subst hi
      simp [basisVec, EuclideanSpace.inner_single_left, hg i]
  have hnt : Nontrivial ↥(Vᗮ) := by
    refine ⟨⟨basisVec ⟨m, hmN⟩, (hV_perp_char _).mpr fun i ↦ ?_⟩, 0, ?_⟩
    · simp [basisVec, emb]; omega
    · intro h
      have h1 := congrArg (fun u : ↥(Vᗮ) ↦ (u : TruncatedSystemSpace η t N).coords ⟨m, hmN⟩) h
      simp [basisVec] at h1
  have hlam_pos : 0 < lam_m := @rkhsMaxEigenvalue_pos D _ μ ↥(Vᗮ) _ _ _ _ _ hnt
  have hlam_le : lam_m ≤ ((m : ℝ) + 1) ^ (-2 * t) := by
    rw [show lam_m = rkhsMaxEigenvalue μ ↥(Vᗮ) from rfl,
      @rkhsMaxEigenvalue_eq_iSup D _ μ ↥(Vᗮ) _ _ _ _ _ hnt]
    refine ciSup_le fun g ↦ ?_
    by_cases hg0 : g = 0
    · subst hg0; simp [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) _]
    · have hg_perp : ∀ i : Fin m, (g : TruncatedSystemSpace η t N).coords (emb i) = 0 :=
        (hV_perp_char g).mp g.2
      have hterm_le : ∀ i : Fin N,
          ((i.1 + 1 : ℝ) ^ (-2 * t)) * ‖(g : TruncatedSystemSpace η t N).coords i‖ ^ 2 ≤
            ((m : ℝ) + 1) ^ (-2 * t) * ‖(g : TruncatedSystemSpace η t N).coords i‖ ^ 2 := by
        intro i
        by_cases him : i.1 < m
        · have h0 : (g : TruncatedSystemSpace η t N).coords i = 0 := by
            simpa [emb] using hg_perp ⟨i.1, him⟩
          simp [h0]
        · have hge : (m : ℝ) + 1 ≤ (i.1 : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ i.1 + 1)
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)) (sq_nonneg _)
      have hsum_le : ∫ d, ‖(g : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ ≤
          ((m : ℝ) + 1) ^ (-2 * t) * ‖g‖ ^ 2 := by
        change ∫ d, ‖truncatedSystemEval η t N (g : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ ≤ _
        rw [truncatedSystem_integral_norm_sq hη hinj (g : TruncatedSystemSpace η t N)]
        calc ∑ i : Fin N, ((i.1 + 1 : ℝ) ^ (-2 * t)) *
                ‖(g : TruncatedSystemSpace η t N).coords i‖ ^ 2
            ≤ ∑ i : Fin N, ((m : ℝ) + 1) ^ (-2 * t) *
                ‖(g : TruncatedSystemSpace η t N).coords i‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = ((m : ℝ) + 1) ^ (-2 * t) *
                ∑ i : Fin N, ‖(g : TruncatedSystemSpace η t N).coords i‖ ^ 2 := by
              rw [← Finset.mul_sum]
          _ = ((m : ℝ) + 1) ^ (-2 * t) * ‖g‖ ^ 2 := by
              rw [← EuclideanSpace.norm_sq_eq]; rfl
      have : Nonempty (g ≠ 0) := ⟨hg0⟩
      exact ciSup_le fun _ ↦
        (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hg0))).mpr hsum_le
  have htr_perp : rkhsKernelTrace μ ↥(Vᗮ) =
      ∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (-2 * t) := by
    let b_perp : Fin (N - m) → ↥(Vᗮ) := fun j ↦
      ⟨basisVec ⟨m + j.1, by omega⟩, (hV_perp_char _).mpr fun i ↦ by
        simp [basisVec, emb]; omega⟩
    have horth_perp : Orthonormal ℂ b_perp := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      simp [b_perp, basisVec, EuclideanSpace.inner_single_left, Fin.ext_iff]
    have hspan_perp : ⊤ ≤ Submodule.span ℂ (Set.range b_perp) := by
      intro g _
      have hg_eq : g = ∑ j : Fin (N - m),
          (g : TruncatedSystemSpace η t N).coords ⟨m + j.1, by omega⟩ • b_perp j := by
        ext i
        have hsum_i :
            ((∑ j : Fin (N - m),
              (g : TruncatedSystemSpace η t N).coords ⟨m + j.1, by omega⟩ • b_perp j : ↥(Vᗮ)) :
                TruncatedSystemSpace η t N).coords i =
            ∑ j : Fin (N - m),
              (g : TruncatedSystemSpace η t N).coords ⟨m + j.1, by omega⟩ *
                (if i = ⟨m + j.1, by omega⟩ then (1 : ℂ) else 0) := by
          rw [Submodule.coe_sum]
          induction (Finset.univ : Finset (Fin (N - m))) using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            simp only [Finset.sum_insert ha, TruncatedSystemSpace.coords_add, WithLp.ofLp_add,
              Pi.add_apply, ih, add_left_inj]
            simp [b_perp, basisVec]
        rw [hsum_i]
        by_cases him : i.1 < m
        · have h0 : (g : TruncatedSystemSpace η t N).coords i = 0 := by
            simpa [emb] using (hV_perp_char g).mp g.2 ⟨i.1, him⟩
          rw [h0, Eq.comm]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne_idx : i ≠ ⟨m + j.1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne_idx]
        · let j₀ : Fin (N - m) := ⟨i.1 - m, by omega⟩
          have hj₀_eq : (⟨m + j₀.1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [j₀]; omega)
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀_eq]
          · intro j _ hne
            have hne' : i ≠ ⟨m + j.1, by omega⟩ := by
              intro h; apply hne; ext; have := congrArg Fin.val h; dsimp [j₀] at *; omega
            simp [hne']
          · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hg_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hdense_perp : ⊤ ≤ (Submodule.span ℂ (Set.range b_perp)).topologicalClosure :=
      hspan_perp.trans (Submodule.le_topologicalClosure _)
    let hb_basis : HilbertBasis (Fin (N - m)) ℂ ↥(Vᗮ) :=
      HilbertBasis.mk horth_perp hdense_perp
    rw [← tsum_integral_norm_sq_eq_rkhsKernelTrace μ ↥(Vᗮ) hb_basis, tsum_fintype]
    have hterm_b : ∀ j : Fin (N - m),
        ∫ d, ‖(hb_basis j) d‖ ^ 2 ∂μ = ((m + j.1 + 1 : ℝ) ^ (-2 * t)) := by
      intro j
      have hhb_j : hb_basis j = b_perp j := by simp [hb_basis]
      rw [hhb_j]
      have hfn_eq : (fun d : D ↦ ‖(b_perp j) d‖ ^ 2) =
          fun d : D ↦ ((m + j.1 + 1 : ℝ) ^ (-2 * t)) * ‖η (m + j.1 + 1) d‖ ^ 2 := by
        ext d
        have hpos : (0 : ℝ) < ((m + j.1 : ℕ) : ℝ) + 1 := by positivity
        have hval : ((b_perp j : TruncatedSystemSpace η t N)) d =
            ((((m + j.1 : ℕ) + 1 : ℝ) ^ (-t) : ℝ) : ℂ) * η (m + j.1 + 1) d := by
          change truncatedSystemEval η t N (b_perp j : TruncatedSystemSpace η t N) d = _
          simp [b_perp, truncatedSystemEval_def, basisVec]
        change ‖((b_perp j : TruncatedSystemSpace η t N)) d‖ ^ 2 = _
        rw [hval, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), mul_pow, sq, ← Real.rpow_add hpos]
        congr 2 <;> push_cast <;> ring
      rw [hfn_eq, MeasureTheory.integral_const_mul]
      have hnorm_η : ∫ d, ‖η (m + j.1 + 1) d‖ ^ 2 ∂μ = 1 := by
        have hc := hη.integral_star_mul
          (m + j.1 + 1) (m + j.1 + 1) (by omega) (by omega)
        simp only [ite_true] at hc
        have hre := congrArg Complex.re hc
        have hfn2 : (fun d : D ↦ star (η (m + j.1 + 1) d) * η (m + j.1 + 1) d) =
            fun d : D ↦ ((‖η (m + j.1 + 1) d‖ ^ 2 : ℝ) : ℂ) := by
          ext d; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hfn2, integral_complex_ofReal, Complex.ofReal_re, Complex.one_re] at hre
        exact hre
      rw [hnorm_η, mul_one]
    simp_rw [hterm_b]
    refine Finset.sum_bij (fun j _ ↦ m + j.1 + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨k - (m + 1), by simp only [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _,
        by simp only [Finset.mem_Icc] at hk; dsimp only; omega⟩)
      (fun j _ ↦ by push_cast; ring)
  have hproj_norm : ‖cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)‖ ≤
      hNormTail := by
    have horth_cN : cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N) ∈ Vᗮ :=
      V.sub_starProjection_mem_orthogonal cN
    have hcoord_lt : ∀ i : Fin N, i.1 < m →
        (cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)).coords i = 0 :=
      fun i him ↦ by simpa [emb] using (hV_perp_char _).mp horth_cN ⟨i.1, him⟩
    have hcoord_ge : ∀ i : Fin N, m ≤ i.1 →
        (cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)).coords i =
          cN.coords i := by
      intro i him
      have hproj_i : (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N).coords i = 0 := by
        refine Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by simp [ha, hb])
          (fun α a _ ha ↦ by simp [ha]) (V.orthogonalProjectionOnto cN).2
        subst hj
        simp only [basisVec, EuclideanSpace.single, PiLp.single_apply]
        split_ifs with h
        · exfalso; have := congrArg Fin.val h; dsimp [emb] at this; omega
        · rfl
      rw [TruncatedSystemSpace.coords_sub, WithLp.ofLp_sub, Pi.sub_apply, hproj_i, sub_zero]
    refine Real.le_sqrt_of_sq_le ?_
    rw [TruncatedSystemSpace.norm_def, EuclideanSpace.norm_sq_eq]
    have hsub_sum : ∑ i : Fin N,
          ‖(cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)).coords i‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m ≤ i.1), ‖cN.coords i‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ m ≤ i.1)]
      have hzero_part : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ m ≤ i.1),
          ‖(cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)).coords i‖ ^ 2 =
            0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
        rw [hcoord_lt i hi, norm_zero, sq, zero_mul]
      rw [hzero_part, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hcoord_ge i hi]
    rw [hsub_sum]
    have hsum_split : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ m ≤ i.1), ‖cN.coords i‖ ^ 2 =
        ∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f k‖ ^ 2 := by
      refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
        (fun k hk ↦ ⟨⟨k - 1, by simp only [Finset.mem_Icc] at hk; omega⟩,
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simp only [Finset.mem_Icc] at hk; dsimp only; omega⟩,
          by simp only [Finset.mem_Icc] at hk; dsimp only; omega⟩)
        (fun i _ ↦ ?_)
      have hpos : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
      simp only [cN, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      calc (((i.1 : ℝ) + 1) ^ t * ‖orthonormalCoeff μ η f (i.1 + 1)‖) ^ 2
          = (((i.1 : ℝ) + 1) ^ t * ((i.1 : ℝ) + 1) ^ t) *
              ‖orthonormalCoeff μ η f (i.1 + 1)‖ ^ 2 := by ring
        _ = ((i.1 + 1 : ℕ) : ℝ) ^ (2 * t) * ‖orthonormalCoeff μ η f (i.1 + 1)‖ ^ 2 := by
            rw [← Real.rpow_add hpos]; push_cast; congr 2; ring
    exact hsum_split.le
  have hr_lt : r < 3 / 4 := by
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    dsimp [r]
    rw [show (3 / 4 : ℝ) = √((3 / 4 : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) h2m_pos.le) ?_
    rw [div_lt_iff₀ h2m_pos]; push_cast; nlinarith
  have h1r_le4 : 1 / (1 - r) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hαθ_pos : 0 < α₀ - θ := sub_pos.mpr hα₀
  have hα₀_pos : 0 < α₀ := by linarith
  have hsTilde_bound : 1 + sTilde ≤ 2 * √(2 * α₀ / (α₀ - θ)) := by
    have hlam_eq : lam_m = ((m : ℝ) + 1) ^ (-2 * t) := by
      refine le_antisymm hlam_le ?_
      rw [show lam_m = rkhsMaxEigenvalue μ ↥(Vᗮ) from rfl,
        @rkhsMaxEigenvalue_eq_iSup D _ μ ↥(Vᗮ) _ _ _ _ _ hnt]
      let g₀ : ↥(Vᗮ) := ⟨basisVec ⟨m, hmN⟩, (hV_perp_char _).mpr fun i ↦ by
        simp [basisVec, emb]; omega⟩
      have hg₀_ne : g₀ ≠ 0 := by
        intro h
        have h1 := congrArg (fun u : ↥(Vᗮ) ↦ (u : TruncatedSystemSpace η t N).coords ⟨m, hmN⟩) h
        simp [g₀, basisVec] at h1
      have hg₀_norm : ‖g₀‖ = 1 := by simp [g₀, basisVec, PiLp.norm_single]
      have hint_g₀ : ∫ d, ‖(g₀ : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ =
          ((m : ℝ) + 1) ^ (-2 * t) := by
        change ∫ d, ‖truncatedSystemEval η t N (g₀ : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ = _
        rw [truncatedSystem_integral_norm_sq hη hinj (g₀ : TruncatedSystemSpace η t N)]
        simp only [g₀, basisVec]
        rw [Finset.sum_eq_single ⟨m, hmN⟩]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hbdd_sup : BddAbove (Set.range fun g : ↥(Vᗮ) ↦
          ⨆ (_ : g ≠ 0), (∫ d, ‖(g : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ) / ‖g‖ ^ 2) := by
        refine ⟨((m : ℝ) + 1) ^ (-2 * t), Set.forall_mem_range.mpr fun g ↦ ?_⟩
        by_cases hg : g = 0
        · subst hg; simp [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) _]
        · rw [ciSup_pos hg]
          refine div_le_of_le_mul₀ (sq_nonneg _) (Real.rpow_nonneg (by positivity) _) ?_
          calc ∫ d, ‖(g : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ
              ≤ lam_m * ‖g‖ ^ 2 := integral_norm_sq_le_rkhsMaxEigenvalue_mul μ ↥(Vᗮ) g
            _ ≤ ((m : ℝ) + 1) ^ (-2 * t) * ‖g‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hlam_le (sq_nonneg _)
      calc ((m : ℝ) + 1) ^ (-2 * t)
          = (∫ d, ‖(g₀ : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ) / ‖g₀‖ ^ 2 := by
            rw [hint_g₀, hg₀_norm]; simp
        _ = ⨆ (_ : g₀ ≠ 0), (∫ d, ‖(g₀ : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ) / ‖g₀‖ ^ 2 :=
            Eq.symm (ciSup_pos
              (f := fun _ : g₀ ≠ 0 ↦ (∫ d, ‖(g₀ : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ) / ‖g₀‖ ^ 2)
              hg₀_ne)
        _ ≤ ⨆ g : ↥(Vᗮ), ⨆ (_ : g ≠ 0),
              (∫ d, ‖(g : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ) / ‖g‖ ^ 2 :=
            le_ciSup
              (f := fun g : ↥(Vᗮ) ↦ ⨆ (_ : g ≠ 0),
                (∫ d, ‖(g : TruncatedSystemSpace η t N) d‖ ^ 2 ∂μ) / ‖g‖ ^ 2)
              hbdd_sup g₀
    have h2t_sub : 0 < 2 * t - 1 := by linarith
    have hsTilde_le : sTilde ≤ √(2 * α₀ / (α₀ - θ)) := by
      dsimp [sTilde]
      refine Real.sqrt_le_sqrt ?_
      rw [htr_perp, hlam_eq]
      have hsum_b := sum_Icc_rpow_neg_two_mul_le (m := m) (N := N) ht_gt
      have hlam_pos' : 0 < ((m : ℝ) + 1) ^ (-2 * t) := Real.rpow_pos_of_pos (by positivity) _
      calc (∑ k ∈ Finset.Icc (m + 1) N, (k : ℝ) ^ (-2 * t)) /
              (((2 * m : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (-2 * t))
          ≤ (((m : ℝ) + 1) ^ (-2 * t) * ((m : ℝ) + 2 * t) / (2 * t - 1)) /
              (((2 * m : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (-2 * t)) :=
            div_le_div_of_nonneg_right hsum_b (by positivity)
        _ = ((m : ℝ) + 2 * t) / ((2 * (m : ℝ)) * (2 * t - 1)) := by
            push_cast; field_simp [hlam_pos'.ne', hm_pos.ne', h2t_sub.ne']
        _ ≤ (2 * t) / (2 * t - 1) := by
            rw [div_le_div_iff₀ (by positivity) h2t_sub]
            have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
            have h2t_gt1 : 1 < 2 * t := by linarith
            have hlin : (m : ℝ) + 2 * t ≤ (2 * t) * (2 * (m : ℝ)) := by nlinarith
            calc ((m : ℝ) + 2 * t) * (2 * t - 1)
                ≤ (2 * t * (2 * (m : ℝ))) * (2 * t - 1) :=
                  mul_le_mul_of_nonneg_right hlin h2t_sub.le
              _ = 2 * t * (2 * (m : ℝ) * (2 * t - 1)) := by ring
        _ ≤ (2 * α₀) / (α₀ - θ) := by
            have h2t1_eq : 2 * t - 1 = α₀ + θ - 1 := by dsimp [t]; ring
            have h2t_eq : 2 * t = α₀ + θ := by dsimp [t]; ring
            rw [h2t1_eq, h2t_eq, div_le_div_iff₀ (by linarith) hαθ_pos]
            nlinarith
    have hge1 : 1 ≤ √(2 * α₀ / (α₀ - θ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      rw [le_div_iff₀ hαθ_pos]; linarith
    linarith
  have hsqrt_lam : √lam_m ≤ (m : ℝ) ^ (-t) := by
    calc √lam_m ≤ √(((m : ℝ) + 1) ^ (-2 * t)) := Real.sqrt_le_sqrt hlam_le
      _ ≤ √((m : ℝ) ^ (-2 * t)) :=
          Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_nonpos hm_pos (by linarith) (by linarith))
      _ = (m : ℝ) ^ (-t) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos.le]; congr 1; ring
  have hsqrt_nn : 0 ≤ √(2 * α₀ / (α₀ - θ)) := Real.sqrt_nonneg _
  have hcoeff_bound : (1 + sTilde) / (1 - r) ≤ 16 * √(2 * α₀ / (α₀ - θ)) := by
    calc (1 + sTilde) / (1 - r)
        = (1 + sTilde) * (1 / (1 - r)) := div_eq_mul_one_div _ _
      _ ≤ (2 * √(2 * α₀ / (α₀ - θ))) * 4 :=
          mul_le_mul hsTilde_bound h1r_le4 (div_nonneg zero_le_one (by linarith)) (by linarith)
      _ = 8 * √(2 * α₀ / (α₀ - θ)) := by ring
      _ ≤ 16 * √(2 * α₀ / (α₀ - θ)) := by linarith
  have hsup_nonneg : 0 ≤ ⨆ i : Fin (2 * m), ‖e i‖ :=
    (norm_nonneg (e ⟨0, by omega⟩)).trans
      (le_ciSup (f := fun i : Fin (2 * m) ↦ ‖e i‖) ((Set.finite_range _).bddAbove) ⟨0, by omega⟩)
  calc lpNorm (fun d ↦ fN d - fTilde d) 2 μ
      ≤ ((1 + sTilde) / (1 - r)) *
          (2 * √lam_m * ‖cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)‖ +
            ⨆ i : Fin (2 * m), ‖e i‖) := hspec
    _ ≤ (16 * √(2 * α₀ / (α₀ - θ))) *
          (2 * (m : ℝ) ^ (-t) * hNormTail + ⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖) := by
        refine mul_le_mul hcoeff_bound ?_ (add_nonneg (by positivity) hsup_nonneg) (by linarith)
        have h1 : 2 * √lam_m *
              ‖cN - (V.orthogonalProjectionOnto cN : TruncatedSystemSpace η t N)‖ ≤
            2 * (m : ℝ) ^ (-t) * hNormTail :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_lam (by norm_num)) hproj_norm
            (norm_nonneg _) (by positivity)
        have h2 : (⨆ i : Fin (2 * m), ‖e i‖) = ⨆ i : Fin (2 * m), ‖f (x i) - fN (x i)‖ := rfl
        linarith

end TruncationRecovery

end Papers.arxiv_2602_18719
