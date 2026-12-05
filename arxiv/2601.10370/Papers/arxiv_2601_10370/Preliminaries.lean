module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Wen Peng, Jun-Jie Luo, Abubakar Adamu,
   "A two-step inertial method with a new step-size rule for variational inequalities in hilbert
   spaces", arXiv:2601.10370, https://arxiv.org/abs/2601.10370. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.GeneralizedMonotonicity
public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preliminaries for Two-Step Inertial Tseng Extragradient Method

Formalization of Section 2 of
`A_TWO-STEP_INERTIAL_METHOD-VI.tex` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_10370.IsLipschitzOperator`: Lipschitz continuity of an operator on `H`
  with a positive constant `L > 0`.
- `Papers.arxiv_2601_10370.IsWeakStrongSeqContinuous`: sequential weak-to-strong continuity
  on `H`.
- `Papers.arxiv_2601_10370.IsStronglyPseudoMonotoneOperatorOn`: `α`-strong pseudomonotonicity on
  a subset `K ⊆ H`.
- `Papers.arxiv_2601_10370.dualVISolSet`: dual (Minty) variational inequality solution set `S_D`,
  with closedness (`isClosed_dualVISolSet`), convexity (`convex_dualVISolSet`), and inclusion into
  the Stampacchia VI solution set (`dualVISolSet_subset_viSolSet`).
- `Papers.arxiv_2601_10370.norm_linear_comb_sq`: three-point squared-norm identity.
- `Papers.arxiv_2601_10370.eq_nearestPointProj_iff`, `nearestPointProj_mem`,
  `inner_nearestPointProj_sub_nonneg`: Hilbert projection variational characterization.
- `Papers.arxiv_2601_10370.two_mul_inner_eq_norm_sub`, `two_mul_inner_eq_norm_add`: inner
  product polarization identities.
- `Papers.arxiv_2601_10370.dualVISolSet_nonempty_of_pseudoMonotone`,
  `dualVISolSet_nonempty_of_hasGradientAt_quasiconvex`,
  `dualVISolSet_nonempty_of_gradient_quasiconvex`, `dualVISolSet_nonempty_of_interior_sol`,
  `dualVISolSet_nonempty_of_bounded`, `dualVISolSet_nonempty_of_coercive`: Ye–He nonemptiness
  criteria for the dual VI solution set in arbitrary real Hilbert spaces.
- `Papers.arxiv_2601_10370.yeHe_bounded_coercive_without_interior_counterexample`: Lean
  counterexample on `EuclideanSpace ℝ (Fin 3)` showing that parts (c) and (d) of the Ye–He lemma
  fail without `(interior C).Nonempty`.
- `Papers.arxiv_2601_10370.norm_sub_nearestPointProj_div_le`: step-size monotonicity of the
  scaled projected residual.

## Source correspondence

Anchored to Section 2 of `A_TWO-STEP_INERTIAL_METHOD-VI.tex`:

- Definition:
  - (i) `IsLipschitzOperator` (and bridges to `LipschitzWith` and `UniformContinuous`).
  - (ii) `UniformContinuous`.
  - (iii) `IsWeakStrongSeqContinuous`.
  - (iv) Reuses `IsWeakSeqContinuous` directly. Note that the compiled LaTeX contains a
    typographical slip in (iv), writing $x_n \rightharpoonup x$ and $Ax_k \to Ax$ instead of
    $Ax_k \rightharpoonup Ax$.
  - (v), (vii), (viii) Reuses `GameTheory.IsMonotoneOperatorOn`,
    `GameTheory.IsPseudoMonotoneOperatorOn`, and `GameTheory.IsQuasiMonotoneOperatorOn`, along with
    `GameTheory.IsMonotoneOperatorOn.isPseudoMonotoneOperatorOn` and
    `GameTheory.IsPseudoMonotoneOperatorOn.isQuasiMonotoneOperatorOn`.
  - (vi) `IsStronglyPseudoMonotoneOperatorOn` and
    `IsStronglyPseudoMonotoneOperatorOn.isPseudoMonotoneOperatorOn`.
- Dual VIP `S_D`: `dualVISolSet`, `isClosed_dualVISolSet`, `convex_dualVISolSet`,
  `dualVISolSet_subset_viSolSet`.
- Lemma: `norm_linear_comb_sq` (noting the compiled LaTeX omits the exponent on
  `‖x - y‖` in the fourth term).
- Lemma: `eq_nearestPointProj_iff`, `nearestPointProj_mem`,
  `inner_nearestPointProj_sub_nonneg` (using the standing convexity assumption on `C` from
  Section 1).
- Lemma: `two_mul_inner_eq_norm_sub`, `two_mul_inner_eq_norm_add`.
- Ye–He dual VI nonemptiness lemma (parts (a)–(e)):
  `dualVISolSet_nonempty_of_pseudoMonotone`, `dualVISolSet_nonempty_of_hasGradientAt_quasiconvex`,
  `dualVISolSet_nonempty_of_gradient_quasiconvex`, `dualVISolSet_nonempty_of_bounded`,
  `dualVISolSet_nonempty_of_coercive`, `dualVISolSet_nonempty_of_interior_sol` (in arbitrary
  complete real inner product spaces, making explicit the closedness, convexity, continuity, and
  nonempty-interior hypotheses required by (c)–(d), alongside
  `yeHe_bounded_coercive_without_interior_counterexample`).
- Step-size monotonicity lemma: `norm_sub_nearestPointProj_div_le`.
-/

@[expose] public section

open Filter Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2601_10370

section LipschitzOperator

variable {H : Type*} [NormedAddCommGroup H]

/-- An operator `A : H → H` is Lipschitz continuous with a positive constant if there exists
`L > 0` such that `‖A x - A y‖ ≤ L * ‖x - y‖` for all `x, y : H`. -/
def IsLipschitzOperator (A : H → H) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzOperator`. -/
lemma isLipschitzOperator_def (A : H → H) :
    IsLipschitzOperator A = (∃ L : ℝ, 0 < L ∧ ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Equivalence characterization of `IsLipschitzOperator`. -/
@[simp, grind =]
lemma isLipschitzOperator_iff {A : H → H} :
    IsLipschitzOperator A ↔ ∃ L : ℝ, 0 < L ∧ ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Any `K`-Lipschitz operator (`LipschitzWith K A`) satisfies `IsLipschitzOperator A`. -/
theorem isLipschitzOperator_of_lipschitzWith {K : ℝ≥0} {A : H → H} (hA : LipschitzWith K A) :
    IsLipschitzOperator A := by
  refine ⟨max (K : ℝ) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x y ↦ ?_⟩
  have hdist : ‖A x - A y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hA.dist_le_mul x y
  exact hdist.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Every operator satisfying `IsLipschitzOperator A` satisfies `LipschitzWith K A` for some
positive `K : ℝ≥0`. -/
theorem IsLipschitzOperator.exists_lipschitzWith {A : H → H} (hA : IsLipschitzOperator A) :
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzWith K A := by
  obtain ⟨L, hL, hLip⟩ := hA
  let K : ℝ≥0 := ⟨L, hL.le⟩
  refine ⟨K, NNReal.coe_pos.mp hL, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hLip x y

/-- Every Lipschitz continuous operator is uniformly continuous. -/
theorem IsLipschitzOperator.uniformContinuous {A : H → H} (hA : IsLipschitzOperator A) :
    UniformContinuous A := by
  obtain ⟨K, -, hK⟩ := hA.exists_lipschitzWith
  exact hK.uniformContinuous

end LipschitzOperator

section WeakStrongSeqContinuous

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]

/-- An operator `A : H → H` is sequentially weakly-strongly continuous if `A (x k) → A x₀` in the
norm topology whenever `x k ⇀ x₀` weakly in `H`. -/
def IsWeakStrongSeqContinuous (A : H → H) : Prop :=
  ∀ (x : ℕ → H) (x₀ : H),
    Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
      Tendsto (fun k ↦ A (x k)) atTop (𝓝 (A x₀))

/-- Definitional unfolding of `IsWeakStrongSeqContinuous`. -/
lemma isWeakStrongSeqContinuous_def (A : H → H) :
    IsWeakStrongSeqContinuous A =
      (∀ (x : ℕ → H) (x₀ : H),
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
          Tendsto (fun k ↦ A (x k)) atTop (𝓝 (A x₀))) :=
  rfl

/-- Equivalence characterization of `IsWeakStrongSeqContinuous`. -/
@[simp, grind =]
lemma isWeakStrongSeqContinuous_iff {A : H → H} :
    IsWeakStrongSeqContinuous A ↔
      ∀ (x : ℕ → H) (x₀ : H),
        Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x₀)) →
          Tendsto (fun k ↦ A (x k)) atTop (𝓝 (A x₀)) :=
  Iff.rfl

/-- Every sequentially weakly-strongly continuous operator is sequentially weakly continuous. -/
theorem IsWeakStrongSeqContinuous.isWeakSeqContinuous {A : H → H}
    (hA : IsWeakStrongSeqContinuous A) : IsWeakSeqContinuous A := by
  intro u x hu
  exact ((toWeakSpaceCLM ℝ H).continuous.tendsto (A x)).comp (hA u x hu)

end WeakStrongSeqContinuous

section StronglyPseudoMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `A : H → H` is strongly pseudomonotone on `K : Set H` if there exists `α > 0`
such that `0 ≤ ⟪A x, y - x⟫_ℝ` implies `α * ‖x - y‖ ^ 2 ≤ ⟪A y, y - x⟫_ℝ` for all
`x, y ∈ K`. -/
def IsStronglyPseudoMonotoneOperatorOn (K : Set H) (A : H → H) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪A x, y - x⟫_ℝ → α * ‖x - y‖ ^ 2 ≤ ⟪A y, y - x⟫_ℝ

/-- Definitional unfolding of `IsStronglyPseudoMonotoneOperatorOn`. -/
lemma isStronglyPseudoMonotoneOperatorOn_def (K : Set H) (A : H → H) :
    IsStronglyPseudoMonotoneOperatorOn K A =
      (∃ α : ℝ, 0 < α ∧
        ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪A x, y - x⟫_ℝ → α * ‖x - y‖ ^ 2 ≤ ⟪A y, y - x⟫_ℝ) :=
  rfl

/-- Equivalence characterization of `IsStronglyPseudoMonotoneOperatorOn`. -/
@[simp, grind =]
lemma isStronglyPseudoMonotoneOperatorOn_iff {K : Set H} {A : H → H} :
    IsStronglyPseudoMonotoneOperatorOn K A ↔
      ∃ α : ℝ, 0 < α ∧
        ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪A x, y - x⟫_ℝ → α * ‖x - y‖ ^ 2 ≤ ⟪A y, y - x⟫_ℝ :=
  Iff.rfl

/-- Every strongly pseudomonotone operator on `K` is pseudomonotone on `K`. -/
theorem IsStronglyPseudoMonotoneOperatorOn.isPseudoMonotoneOperatorOn {K : Set H} {A : H → H}
    (hA : IsStronglyPseudoMonotoneOperatorOn K A) : GameTheory.IsPseudoMonotoneOperatorOn K A := by
  obtain ⟨α, hα, h⟩ := hA
  intro x hx y hy hxy
  exact (mul_nonneg hα.le (sq_nonneg ‖x - y‖)).trans (h x hx y hy hxy)

end StronglyPseudoMonotone

section DualVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dual (Minty) variational inequality solution set
`S_D = {q ∈ C | ∀ z ∈ C, 0 ≤ ⟪A z, z - q⟫_ℝ}`. -/
def dualVISolSet (C : Set H) (A : H → H) : Set H :=
  {q ∈ C | ∀ z ∈ C, 0 ≤ ⟪A z, z - q⟫_ℝ}

/-- Definitional unfolding of `dualVISolSet`. -/
lemma dualVISolSet_def (C : Set H) (A : H → H) :
    dualVISolSet C A = {q ∈ C | ∀ z ∈ C, 0 ≤ ⟪A z, z - q⟫_ℝ} :=
  rfl

/-- Membership characterization of `dualVISolSet`. -/
@[simp, grind =]
lemma mem_dualVISolSet_iff {C : Set H} {A : H → H} {q : H} :
    q ∈ dualVISolSet C A ↔ q ∈ C ∧ ∀ z ∈ C, 0 ≤ ⟪A z, z - q⟫_ℝ :=
  Iff.rfl

/-- If `C` is closed, then `dualVISolSet C A` is closed. -/
theorem isClosed_dualVISolSet {C : Set H} (hC : IsClosed C) (A : H → H) :
    IsClosed (dualVISolSet C A) := by
  have heq : dualVISolSet C A = C ∩ ⋂ z ∈ C, {q : H | 0 ≤ ⟪A z, z - q⟫_ℝ} := by
    ext q
    simp [mem_dualVISolSet_iff]
  rw [heq]
  exact hC.inter <| isClosed_biInter fun z _ ↦
    isClosed_le continuous_const (continuous_const.inner (continuous_const.sub continuous_id))

/-- If `C` is convex, then `dualVISolSet C A` is convex. -/
theorem convex_dualVISolSet {C : Set H} (hC : Convex ℝ C) (A : H → H) :
    Convex ℝ (dualVISolSet C A) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨hC hq₁.1 hq₂.1 ha hb hab, fun z hz ↦ ?_⟩
  have hsub : z - (a • q₁ + b • q₂) = a • (z - q₁) + b • (z - q₂) := by
    have hz1 : z = (a + b) • z := by rw [hab, one_smul]
    calc z - (a • q₁ + b • q₂) = (a + b) • z - (a • q₁ + b • q₂) := by rw [← hz1]
      _ = a • (z - q₁) + b • (z - q₂) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hq₁.2 z hz)) (mul_nonneg hb (hq₂.2 z hz))

/-- If `C` is convex and `A` is continuous on `C`, every dual VI solution solves the Stampacchia
variational inequality `VI(C, A)`. -/
theorem dualVISolSet_subset_viSolSet {C : Set H} (hC : Convex ℝ C) {A : H → H}
    (hA : ContinuousOn A C) :
    dualVISolSet C A ⊆ {x | GameTheory.IsVariationalInequalitySol C A x} := by
  intro x hx
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let z : ℕ → H := fun n ↦ (1 - t n) • x + t n • y
  have ht_pos : ∀ n, 0 < t n := fun _ ↦ Nat.one_div_pos_of_nat
  have ht_le : ∀ n, t n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hz_mem : ∀ n, z n ∈ C := fun n ↦
    hC hx.1 hy (sub_nonneg.mpr (ht_le n)) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hnonneg : ∀ n, 0 ≤ ⟪A (z n), y - x⟫_ℝ := by
    intro n
    have hsub : z n - x = t n • (y - x) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hm := hx.2 (z n) (hz_mem n)
    rw [hsub, real_inner_smul_right] at hm
    exact (mul_nonneg_iff_of_pos_left (ht_pos n)).mp hm
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : Tendsto z atTop (𝓝 x) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) • x + t n • y) atTop
        (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • y)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const x).add (ht_lim.smul_const y)
    simpa using h1
  have hz_within : Tendsto z atTop (𝓝[C] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_lim, Eventually.of_forall hz_mem⟩
  have hA_lim : Tendsto (fun n ↦ A (z n)) atTop (𝓝 (A x)) :=
    (hA x hx.1).tendsto.comp hz_within
  exact ge_of_tendsto' (Tendsto.inner hA_lim tendsto_const_nhds) hnonneg

end DualVI

section NormAndProjectionLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-point squared-norm identity for affine combinations of three vectors in a real inner
product space. -/
theorem norm_linear_comb_sq (x y z : H) (a b : ℝ) :
    ‖(1 + a) • x - (a - b) • y - b • z‖ ^ 2 =
      (1 + a) * ‖x‖ ^ 2 - (a - b) * ‖y‖ ^ 2 - b * ‖z‖ ^ 2 +
        (1 + a) * (a - b) * ‖x - y‖ ^ 2 + b * (1 + a) * ‖x - z‖ ^ 2 -
        b * (a - b) * ‖y - z‖ ^ 2 := by
  have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hxz : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real x z
  have hyz : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real y z
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq]
  have h1 : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
  have h2 : ⟪z, x⟫_ℝ = ⟪x, z⟫_ℝ := real_inner_comm x z
  have h3 : ⟪z, y⟫_ℝ = ⟪y, z⟫_ℝ := real_inner_comm y z
  simp only [h1, h2, h3, hxy, hxz, hyz]
  ring

/-- Inner-product polarization identity `2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_sub (u v : H) :
    2 * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
  linarith [norm_sub_sq_real u v]

/-- Inner-product polarization identity `2 * ⟪u, v⟫_ℝ = ‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_add (u v : H) :
    2 * ⟪u, v⟫_ℝ = ‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v]

private lemma inner_inv_smul_sub_eq {a b : ℝ} (u v : H) :
    ⟪a • u - b • v, v - u⟫_ℝ = (a + b) * ⟪u, v⟫_ℝ - a * ‖u‖ ^ 2 - b * ‖v‖ ^ 2 := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v u]
  ring

section HilbertProjection

variable [CompleteSpace H]

/-- Variational characterization of the metric projection onto a nonempty closed convex subset `C`
of a Hilbert space: `z = Metric.nearestPointProj C v` if and only if `z ∈ C` and
`0 ≤ ⟪v - z, z - y⟫_ℝ` for all `y ∈ C`. -/
theorem eq_nearestPointProj_iff {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {v z : H} :
    z = Metric.nearestPointProj C v ↔ z ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪v - z, z - y⟫_ℝ := by
  have hunp : v ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    trivial
  refine ⟨fun hz ↦ ?_, fun ⟨hzC, hinner⟩ ↦ ?_⟩
  · subst hz
    refine ⟨Metric.nearestPointProj_mem_of_mem_unpSet hunp, fun y hy ↦ ?_⟩
    have hnorm := (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hC_ne hC_closed hC_conv v).2 y hy
    rw [show Metric.nearestPointProj C v - y = -(y - Metric.nearestPointProj C v) by abel,
      inner_neg_right]
    linarith
  · have hmem : v - z ∈ VariationalAnalysis.convexNormalCone C z := by
      refine ⟨hzC, fun y hy ↦ ?_⟩
      rw [show y - z = -(z - y) by abel, inner_neg_right]
      linarith [hinner y hy]
    have hproj := (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      hC_ne hC_closed hC_conv hzC).mp hmem
    simpa only [add_sub_cancel] using hproj.symm

/-- For nonempty closed convex `C` in a Hilbert space, `Metric.nearestPointProj C v ∈ C`. -/
theorem nearestPointProj_mem {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (v : H) :
    Metric.nearestPointProj C v ∈ C :=
  ((eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mp rfl).1

/-- For nonempty closed convex `C` in a Hilbert space, `0 ≤ ⟪v - P_C v, P_C v - y⟫_ℝ` for all
`y ∈ C`. -/
theorem inner_nearestPointProj_sub_nonneg {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (v : H) {y : H} (hy : y ∈ C) :
    0 ≤ ⟪v - Metric.nearestPointProj C v, Metric.nearestPointProj C v - y⟫_ℝ :=
  ((eq_nearestPointProj_iff hC_ne hC_closed hC_conv).mp rfl).2 y hy

/-- Step-size monotonicity of the scaled projected residual: for nonempty closed convex `C ⊆ H`,
any operator `A : H → H`, `x : H`, and `0 < σ ≤ ψ`,
`‖x - P_C (x - ψ • A x)‖ / ψ ≤ ‖x - P_C (x - σ • A x)‖ / σ`. -/
theorem norm_sub_nearestPointProj_div_le {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (A : H → H) (x : H) {σ ψ : ℝ} (hσ : 0 < σ) (hσψ : σ ≤ ψ) :
    ‖x - Metric.nearestPointProj C (x - ψ • A x)‖ / ψ ≤
      ‖x - Metric.nearestPointProj C (x - σ • A x)‖ / σ := by
  have hψ : 0 < ψ := lt_of_lt_of_le hσ hσψ
  set pσ : H := Metric.nearestPointProj C (x - σ • A x)
  set pψ : H := Metric.nearestPointProj C (x - ψ • A x)
  set rσ : H := x - pσ
  set rψ : H := x - pψ
  have hpσ_mem : pσ ∈ C := nearestPointProj_mem hC_ne hC_closed hC_conv _
  have hpψ_mem : pψ ∈ C := nearestPointProj_mem hC_ne hC_closed hC_conv _
  have h1 : 0 ≤ ⟪(x - σ • A x) - pσ, pσ - pψ⟫_ℝ :=
    inner_nearestPointProj_sub_nonneg hC_ne hC_closed hC_conv _ hpψ_mem
  have h2 : 0 ≤ ⟪(x - ψ • A x) - pψ, pψ - pσ⟫_ℝ :=
    inner_nearestPointProj_sub_nonneg hC_ne hC_closed hC_conv _ hpσ_mem
  have hp_diff1 : pσ - pψ = rψ - rσ := by dsimp only [rσ, rψ]; abel
  have hp_diff2 : pψ - pσ = -(rψ - rσ) := by dsimp only [rσ, rψ]; abel
  have hv1 : (x - σ • A x) - pσ = rσ - σ • A x := by dsimp only [rσ]; abel
  have hv2 : (x - ψ • A x) - pψ = rψ - ψ • A x := by dsimp only [rψ]; abel
  rw [hv1, hp_diff1] at h1
  rw [hv2, hp_diff2, inner_neg_right] at h2
  have h1_scaled : 0 ≤ ⟪σ⁻¹ • rσ - A x, rψ - rσ⟫_ℝ := by
    have hsmul : σ⁻¹ • (rσ - σ • A x) = σ⁻¹ • rσ - A x := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    rw [← hsmul, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hσ.le) h1
  have h2_scaled : ⟪ψ⁻¹ • rψ - A x, rψ - rσ⟫_ℝ ≤ 0 := by
    have hsmul : ψ⁻¹ • (rψ - ψ • A x) = ψ⁻¹ • rψ - A x := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hψ.ne', one_smul]
    rw [← hsmul, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hψ.le) (by linarith)
  have hdiff : 0 ≤ ⟪σ⁻¹ • rσ - ψ⁻¹ • rψ, rψ - rσ⟫_ℝ := by
    have hvec : σ⁻¹ • rσ - ψ⁻¹ • rψ = (σ⁻¹ • rσ - A x) - (ψ⁻¹ • rψ - A x) := by abel
    rw [hvec, inner_sub_left]
    linarith
  have hexp : ⟪σ⁻¹ • rσ - ψ⁻¹ • rψ, rψ - rσ⟫_ℝ =
      (σ⁻¹ + ψ⁻¹) * ⟪rσ, rψ⟫_ℝ - σ⁻¹ * ‖rσ‖ ^ 2 - ψ⁻¹ * ‖rψ‖ ^ 2 :=
    inner_inv_smul_sub_eq rσ rψ
  have hcs : (σ⁻¹ + ψ⁻¹) * ⟪rσ, rψ⟫_ℝ ≤ (σ⁻¹ + ψ⁻¹) * (‖rσ‖ * ‖rψ‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm rσ rψ) (by positivity)
  have hprod : (ψ⁻¹ * ‖rψ‖ - σ⁻¹ * ‖rσ‖) * (‖rψ‖ - ‖rσ‖) ≤ 0 := by
    nlinarith
  rw [div_eq_inv_mul, div_eq_inv_mul]
  by_contra! hgt
  have hinv_le : ψ⁻¹ ≤ σ⁻¹ := inv_anti₀ hσ hσψ
  have hle1 : ψ⁻¹ * ‖rσ‖ ≤ σ⁻¹ * ‖rσ‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
  have hr_lt : ‖rσ‖ < ‖rψ‖ := lt_of_mul_lt_mul_left (hle1.trans_lt hgt) (inv_nonneg.mpr hψ.le)
  have hpos : 0 < (ψ⁻¹ * ‖rψ‖ - σ⁻¹ * ‖rσ‖) * (‖rψ‖ - ‖rσ‖) :=
    mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hr_lt)
  linarith

end HilbertProjection

end NormAndProjectionLemmas

section YeHeNonemptiness

section GeneralInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `A` is pseudomonotone on `C` and `VI(C, A)` has a solution, then the dual VI solution set
`dualVISolSet C A` is nonempty. -/
theorem dualVISolSet_nonempty_of_pseudoMonotone {C : Set H} {A : H → H}
    (hpseudo : GameTheory.IsPseudoMonotoneOperatorOn C A)
    (hsol : ∃ x, GameTheory.IsVariationalInequalitySol C A x) :
    (dualVISolSet C A).Nonempty := by
  obtain ⟨x, hx⟩ := hsol
  exact ⟨x, hx.mem, fun y hy ↦ hpseudo.minty_of_isVariationalInequalitySol hx hy⟩

/-- If `A` is the gradient of a quasiconvex function `G` on `C` with `HasGradientAt G (A x) x`
for all `x ∈ C`, and `G` attains its minimum on `C`, then `dualVISolSet C A` is nonempty. -/
theorem dualVISolSet_nonempty_of_hasGradientAt_quasiconvex [CompleteSpace H]
    {C : Set H} {G : H → ℝ} {A : H → H}
    (hG : QuasiconvexOn ℝ C G) (hgrad : ∀ x ∈ C, HasGradientAt G (A x) x)
    (hmin : ∃ x₀ ∈ C, IsMinOn G C x₀) :
    (dualVISolSet C A).Nonempty := by
  obtain ⟨x₀, hx₀C, hx₀_min⟩ := hmin
  refine ⟨x₀, hx₀C, fun z hzC ↦ ?_⟩
  by_contra! hlt
  have hpos : 0 < ⟪A z, x₀ - z⟫_ℝ := by
    rw [show x₀ - z = -(z - x₀) by abel, inner_neg_right]
    linarith
  let φ : ℝ → ℝ := fun t ↦ G (z + t • (x₀ - z))
  have hderiv : HasDerivAt φ ⟪A z, x₀ - z⟫_ℝ 0 := by
    have hseg : HasDerivAt (fun t : ℝ ↦ z + t • (x₀ - z)) (x₀ - z) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (x₀ - z)).const_add z
    have hGz : HasFDerivAt G (InnerProductSpace.toDual ℝ H (A z))
        (z + (0 : ℝ) • (x₀ - z)) := by
      simpa only [zero_smul, add_zero] using (hgrad z hzC).hasFDerivAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hGz.comp_hasDerivAt (0 : ℝ) hseg
  have htend : Tendsto (slope φ 0) (𝓝[>] (0 : ℝ)) (𝓝 ⟪A z, x₀ - z⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope φ 0 t := htend.eventually (lt_mem_nhds hpos)
  obtain ⟨t, ht_slope, ht0, ht1⟩ :=
    (hev_pos.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hφ_gt : G z < G (z + t • (x₀ - z)) := by
    rw [slope_def_field, sub_zero] at ht_slope
    have hnum_pos : 0 < φ t - φ 0 := (div_pos_iff_of_pos_right ht0).mp ht_slope
    have hφ0 : φ 0 = G z := by simp [φ]
    linarith
  have hcomb : z + t • (x₀ - z) = (1 - t) • z + t • x₀ := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hle_max : G ((1 - t) • z + t • x₀) ≤ max (G z) (G x₀) :=
    (quasiconvexOn_iff_le_max.mp hG).2 hzC hx₀C (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 t)
  have hmin_le : G x₀ ≤ G z := isMinOn_iff.mp hx₀_min z hzC
  have hle_z : G (z + t • (x₀ - z)) ≤ G z := by
    rw [hcomb]
    exact hle_max.trans (max_le le_rfl hmin_le)
  exact (not_lt_of_ge hle_z) hφ_gt

/-- If `A` is the gradient of a differentiable quasiconvex function `G` on an open set `K ⊇ C`
and `G` attains its minimum on the convex set `C`, then `dualVISolSet C A` is nonempty. -/
theorem dualVISolSet_nonempty_of_gradient_quasiconvex [CompleteSpace H]
    {C K : Set H} {G : H → ℝ} {A : H → H}
    (hC : Convex ℝ C) (hCK : C ⊆ K) (hK : IsOpen K)
    (hG : QuasiconvexOn ℝ K G) (hgrad : ∀ x ∈ K, HasGradientWithinAt G (A x) K x)
    (hmin : ∃ x₀ ∈ C, IsMinOn G C x₀) :
    (dualVISolSet C A).Nonempty :=
  dualVISolSet_nonempty_of_hasGradientAt_quasiconvex (hC.quasiconvexOn_restrict hG hCK)
    (fun x hx ↦ hasGradientAt_iff_hasFDerivAt.mpr
      ((hgrad x (hCK hx)).hasFDerivWithinAt.hasFDerivAt (hK.mem_nhds (hCK hx)))) hmin

/-- If `C` is convex with nonempty interior, `A` is continuous and quasimonotone on `C`, and
there exists a solution `x_star` of `VI(C, A)` with `A x_star ≠ 0`, then `x_star ∈ dualVISolSet C A`
and hence `dualVISolSet C A` is nonempty. -/
theorem dualVISolSet_nonempty_of_interior_sol {C : Set H} {A : H → H}
    (hC : Convex ℝ C) (hcont : ContinuousOn A C)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn C A)
    (hint : (interior C).Nonempty)
    (hsol : ∃ x_star, GameTheory.IsVariationalInequalitySol C A x_star ∧ A x_star ≠ 0) :
    (dualVISolSet C A).Nonempty := by
  obtain ⟨x_star, hx_vi, hAx_ne⟩ := hsol
  obtain ⟨x₀, hx₀_int⟩ := hint
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
  have hnorm_pos : 0 < ‖A x_star‖ := norm_pos_iff.mpr hAx_ne
  set δ : ℝ := r / (2 * ‖A x_star‖)
  have hδ_pos : 0 < δ := by positivity
  have hx₀_sub_mem : x₀ - δ • A x_star ∈ C := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    have hmul : δ * ‖A x_star‖ = r / 2 := by
      dsimp only [δ]
      field_simp [hnorm_pos.ne']
    linarith
  have hx₀_inner_pos : 0 < ⟪A x_star, x₀ - x_star⟫_ℝ := by
    have hvi := hx_vi.inner_nonneg hx₀_sub_mem
    have hsub : (x₀ - δ • A x_star) - x_star = (x₀ - x_star) - δ • A x_star := by abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvi
    have hsq_pos : 0 < δ * ‖A x_star‖ ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hnorm_pos)
    linarith
  refine ⟨x_star, hx_vi.mem, fun y hyC ↦ ?_⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  let yn : ℕ → H := fun n ↦ (1 - t n) • y + t n • x₀
  have ht_pos : ∀ n, 0 < t n := fun _ ↦ by positivity
  have ht_le : ∀ n, t n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hyn_mem : ∀ n, yn n ∈ C := fun n ↦
    hC hyC (interior_subset hx₀_int) (sub_nonneg.mpr (ht_le n)) (ht_pos n).le
      (sub_add_cancel 1 (t n))
  have hyn_inner_pos : ∀ n, 0 < ⟪A x_star, yn n - x_star⟫_ℝ := by
    intro n
    have hsub : yn n - x_star = (1 - t n) • (y - x_star) + t n • (x₀ - x_star) := by
      have hx1 : x_star = (1 - t n + t n) • x_star := by rw [sub_add_cancel, one_smul]
      calc yn n - x_star = (1 - t n) • y + t n • x₀ - (1 - t n + t n) • x_star := by
            rw [← hx1]
        _ = (1 - t n) • (y - x_star) + t n • (x₀ - x_star) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : 0 ≤ (1 - t n) * ⟪A x_star, y - x_star⟫_ℝ :=
      mul_nonneg (sub_nonneg.mpr (ht_le n)) (hx_vi.inner_nonneg hyC)
    have h2 : 0 < t n * ⟪A x_star, x₀ - x_star⟫_ℝ := mul_pos (ht_pos n) hx₀_inner_pos
    linarith
  have hyn_dual : ∀ n, 0 ≤ ⟪A (yn n), yn n - x_star⟫_ℝ := fun n ↦
    hquasi x_star hx_vi.mem (yn n) (hyn_mem n) (hyn_inner_pos n)
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_add
        tendsto_const_nhds)
  have hyn_lim : Tendsto yn atTop (𝓝 y) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) • y + t n • x₀) atTop
        (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • x₀)) :=
      ((tendsto_const_nhds.sub ht_lim).smul_const y).add (ht_lim.smul_const x₀)
    simpa [yn] using h1
  have hyn_within : Tendsto yn atTop (𝓝[C] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hyn_lim, Eventually.of_forall hyn_mem⟩
  have hA_lim : Tendsto (fun n ↦ A (yn n)) atTop (𝓝 (A y)) :=
    (hcont y hyC).tendsto.comp hyn_within
  exact ge_of_tendsto' (Tendsto.inner hA_lim (hyn_lim.sub tendsto_const_nhds)) hyn_dual

end GeneralInnerProduct

section HilbertBoundedAndCoercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma interior_convex_pert {C : Set H} (hconv : Convex ℝ C) {x₀ x : H}
    (hxC : x ∈ C) {r : ℝ} (hr_pos : 0 < r) (hr_ball : Metric.ball x₀ r ⊆ C)
    {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < 1) :
    Metric.ball ((1 - t) • x + t • x₀) (t * r) ⊆ C := by
  intro z hz
  set xt : H := (1 - t) • x + t • x₀
  set u : H := x₀ + t⁻¹ • (z - xt)
  have hu_ball : u ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : u - x₀ = t⁻¹ • (z - xt) := by dsimp only [u]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hz_norm : ‖z - xt‖ < t * r := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    calc t⁻¹ * ‖z - xt‖ < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hz_norm (inv_pos.mpr ht_pos)
      _ = r := by field_simp [ht_pos.ne']
  have hz_eq : z = (1 - t) • x + t • u := by
    dsimp only [u, xt]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    abel
  rw [hz_eq]
  exact hconv hxC (hr_ball hu_ball) (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)

/-- If `C` is nonempty, closed, convex, bounded, with nonempty interior, and `A` is continuous,
quasimonotone, and nonvanishing on `C`, then `dualVISolSet C A` is nonempty (in an arbitrary
complete real inner product space). -/
theorem dualVISolSet_nonempty_of_bounded {C : Set H} {A : H → H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hbounded : Bornology.IsBounded C) (hcont : ContinuousOn A C)
    (hquasi : GameTheory.IsQuasiMonotoneOperatorOn C A)
    (hint : (interior C).Nonempty) (hnonzero : ∀ x ∈ C, A x ≠ 0) :
    (dualVISolSet C A).Nonempty := by
  classical
  let F : H → Set H := fun y ↦ {q ∈ C | 0 ≤ ⟪A y, y - q⟫_ℝ}
  have hF_closed : ∀ y : H, IsClosed (F y) := fun y ↦ by
    have heq : F y = C ∩ {q : H | 0 ≤ ⟪A y, y - q⟫_ℝ} := by ext q; simp [F]
    rw [heq]
    exact hclosed.inter <| isClosed_le continuous_const
      (continuous_const.inner (continuous_const.sub continuous_id))
  have hF_conv : ∀ y : H, Convex ℝ (F y) := fun y q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
    refine ⟨hconv hq₁.1 hq₂.1 ha hb hab, ?_⟩
    have hsub : y - (a • q₁ + b • q₂) = a • (y - q₁) + b • (y - q₂) := by
      have hy1 : y = (a + b) • y := by rw [hab, one_smul]
      calc y - (a • q₁ + b • q₂) = (a + b) • y - (a • q₁ + b • q₂) := by rw [← hy1]
        _ = a • (y - q₁) + b • (y - q₂) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hq₁.2) (mul_nonneg hb hq₂.2)
  have hKKM : IsKKMMapOn C F := by
    intro S hSC hSfin _ x hx_hull
    by_contra hx_not
    have hxC : x ∈ C := convexHull_min hSC hconv hx_hull
    have hneg : ∀ y ∈ S, 0 < ⟪A y, x - y⟫_ℝ := by
      intro y hyS
      have hnot_mem : x ∉ F y := fun hmem ↦ hx_not (Set.mem_biUnion hyS hmem)
      have hlt : ⟪A y, y - x⟫_ℝ < 0 := lt_of_not_ge fun hge ↦ hnot_mem ⟨hxC, hge⟩
      rw [show x - y = -(y - x) by abel, inner_neg_right]
      linarith
    have hx_fin : x ∈ convexHull ℝ (hSfin.toFinset : Set H) := by
      simpa only [Set.Finite.coe_toFinset] using hx_hull
    obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hx_fin
    obtain ⟨x₀, hx₀_int⟩ := hint
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀_int)
    have hx₀C : x₀ ∈ C := interior_subset hx₀_int
    let pert : ℝ → H → H := fun t v ↦ (1 - t) • v + t • x₀
    have hpert_mem : ∀ v ∈ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1, pert t v ∈ C := fun v hvC t ht ↦
      hconv hvC hx₀C (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hpert_ev : ∀ y ∈ hSfin.toFinset,
        ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪A (pert t y), pert t x - pert t y⟫_ℝ := by
      intro y hy
      have hyS : y ∈ S := hSfin.mem_toFinset.mp hy
      have hyC : y ∈ C := hSC hyS
      have hlim_pt : Tendsto (fun t : ℝ ↦ pert t y) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
        have h1 : Tendsto (fun t : ℝ ↦ (1 - t) • y + t • x₀) (𝓝[>] (0 : ℝ))
            (𝓝 ((1 - (0 : ℝ)) • y + (0 : ℝ) • x₀)) :=
          ((tendsto_const_nhds.sub continuousWithinAt_id).smul_const y).add
            (continuousWithinAt_id.smul_const x₀)
        simpa only [pert, sub_zero, one_smul, zero_smul, add_zero] using h1
      have hev_C : ∀ᶠ t in 𝓝[>] (0 : ℝ), pert t y ∈ C :=
        hIoo.mono fun t ht ↦ hpert_mem y hyC t ht
      have hlim_within : Tendsto (fun t : ℝ ↦ pert t y) (𝓝[>] (0 : ℝ)) (𝓝[C] y) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim_pt, hev_C⟩
      have hlim_A : Tendsto (fun t : ℝ ↦ A (pert t y)) (𝓝[>] (0 : ℝ)) (𝓝 (A y)) :=
        (hcont y hyC).tendsto.comp hlim_within
      have hlim_diff : Tendsto (fun t : ℝ ↦ pert t x - pert t y) (𝓝[>] (0 : ℝ)) (𝓝 (x - y)) := by
        have h1 : Tendsto (fun t : ℝ ↦ (1 - t) • (x - y)) (𝓝[>] (0 : ℝ))
            (𝓝 ((1 - (0 : ℝ)) • (x - y))) :=
          (tendsto_const_nhds.sub continuousWithinAt_id).smul_const (x - y)
        have h1' : Tendsto (fun t : ℝ ↦ (1 - t) • (x - y)) (𝓝[>] (0 : ℝ)) (𝓝 (x - y)) := by
          simpa only [sub_zero, one_smul] using h1
        exact h1'.congr fun t ↦ by dsimp only [pert]; module
      exact (Tendsto.inner hlim_A hlim_diff).eventually (lt_mem_nhds (hneg y hyS))
    have hall_t := ((eventually_all_finset hSfin.toFinset).mpr hpert_ev).and hIoo
    obtain ⟨t, ht_pos_inner, ht_pos, ht_lt⟩ := hall_t.exists
    set xt : H := pert t x
    have hball_sub : Metric.ball xt (t * r) ⊆ C :=
      interior_convex_pert hconv hxC hr_pos hr_ball ht_pos ht_lt
    have hxt_mem : xt ∈ C := hball_sub (Metric.mem_ball_self (mul_pos ht_pos hr_pos))
    have hAxt_ne : A xt ≠ 0 := hnonzero xt hxt_mem
    have hAxt_sq_pos : 0 < ‖A xt‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAxt_ne)
    let z_eps : ℝ → H := fun ε ↦ xt - ε • A xt
    have hz_lim : Tendsto z_eps (𝓝[>] (0 : ℝ)) (𝓝 xt) := by
      have h1 : Tendsto (fun ε : ℝ ↦ xt - ε • A xt) (𝓝[>] (0 : ℝ))
          (𝓝 (xt - (0 : ℝ) • A xt)) :=
        tendsto_const_nhds.sub (continuousWithinAt_id.smul_const (A xt))
      simpa only [zero_smul, sub_zero] using h1
    have hz_ev_ball : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z_eps ε ∈ Metric.ball xt (t * r) :=
      hz_lim.eventually (Metric.ball_mem_nhds xt (mul_pos ht_pos hr_pos))
    have hz_ev_C : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z_eps ε ∈ C :=
      hz_ev_ball.mono fun _ hmem ↦ hball_sub hmem
    have hz_within : Tendsto z_eps (𝓝[>] (0 : ℝ)) (𝓝[C] xt) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz_lim, hz_ev_C⟩
    have hAz_lim : Tendsto (fun ε : ℝ ↦ A (z_eps ε)) (𝓝[>] (0 : ℝ)) (𝓝 (A xt)) :=
      (hcont xt hxt_mem).tendsto.comp hz_within
    have hAz_inner_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪A (z_eps ε), A xt⟫_ℝ := by
      have hlim : Tendsto (fun ε : ℝ ↦ ⟪A (z_eps ε), A xt⟫_ℝ) (𝓝[>] (0 : ℝ))
          (𝓝 (‖A xt‖ ^ 2)) := by
        rw [← real_inner_self_eq_norm_sq]
        exact hAz_lim.inner (𝕜 := ℝ) tendsto_const_nhds
      exact hlim.eventually (lt_mem_nhds hAxt_sq_pos)
    have hpert_z_ev : ∀ y ∈ hSfin.toFinset,
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪A (pert t y), z_eps ε - pert t y⟫_ℝ := by
      intro y hy
      have hlim : Tendsto (fun ε : ℝ ↦ ⟪A (pert t y), z_eps ε - pert t y⟫_ℝ) (𝓝[>] (0 : ℝ))
          (𝓝 ⟪A (pert t y), xt - pert t y⟫_ℝ) :=
        tendsto_const_nhds.inner (hz_lim.sub tendsto_const_nhds)
      exact hlim.eventually (lt_mem_nhds (ht_pos_inner y hy))
    have hall_eps := ((eventually_all_finset hSfin.toFinset).mpr hpert_z_ev).and
      (hz_ev_C.and (hAz_inner_ev.and hIoo))
    obtain ⟨ε, hε_y, hzC, hAz_pos, hε_pos, _⟩ := hall_eps.exists
    have hquasi_y : ∀ y ∈ hSfin.toFinset, 0 ≤ ⟪A (z_eps ε), z_eps ε - pert t y⟫_ℝ := by
      intro y hy
      have hyC : y ∈ C := hSC (hSfin.mem_toFinset.mp hy)
      exact hquasi (pert t y) (hpert_mem y hyC t ⟨ht_pos, ht_lt⟩) (z_eps ε) hzC (hε_y y hy)
    have hsum_nonneg :
        0 ≤ ∑ y ∈ hSfin.toFinset, w y * ⟪A (z_eps ε), z_eps ε - pert t y⟫_ℝ :=
      Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw_nonneg y hy) (hquasi_y y hy)
    have hsum_eq :
        (∑ y ∈ hSfin.toFinset, w y * ⟪A (z_eps ε), z_eps ε - pert t y⟫_ℝ) =
          ⟪A (z_eps ε), z_eps ε - xt⟫_ℝ := by
      have hlin :
          (∑ y ∈ hSfin.toFinset, w y * ⟪A (z_eps ε), z_eps ε - pert t y⟫_ℝ) =
            ⟪A (z_eps ε), ∑ y ∈ hSfin.toFinset, w y • (z_eps ε - pert t y)⟫_ℝ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [real_inner_smul_right]
      have hvec : (∑ y ∈ hSfin.toFinset, w y • (z_eps ε - pert t y)) = z_eps ε - xt := by
        have hpert_sum : (∑ y ∈ hSfin.toFinset, w y • pert t y) = xt := by
          calc (∑ y ∈ hSfin.toFinset, w y • ((1 - t) • y + t • x₀))
              = ∑ y ∈ hSfin.toFinset, ((1 - t) • (w y • y) + (w y * t) • x₀) := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  rw [smul_add, smul_smul, smul_smul, smul_smul, mul_comm (w y) (1 - t)]
            _ = (1 - t) • (∑ y ∈ hSfin.toFinset, w y • y) +
                  (∑ y ∈ hSfin.toFinset, w y * t) • x₀ := by
                  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
            _ = (1 - t) • x + t • x₀ := by
                  rw [hw_eq, ← Finset.sum_mul, hw_sum, one_mul]
        calc (∑ y ∈ hSfin.toFinset, w y • (z_eps ε - pert t y))
            = (∑ y ∈ hSfin.toFinset, w y • z_eps ε) - (∑ y ∈ hSfin.toFinset, w y • pert t y) := by
                simp_rw [smul_sub, Finset.sum_sub_distrib]
          _ = z_eps ε - xt := by rw [← Finset.sum_smul, hw_sum, one_smul, hpert_sum]
      rw [hlin, hvec]
    have hcontr : 0 ≤ -(ε * ⟪A (z_eps ε), A xt⟫_ℝ) := by
      have hdiff : z_eps ε - xt = -(ε • A xt) := by dsimp only [z_eps]; abel
      rw [hsum_eq, hdiff, inner_neg_right, real_inner_smul_right] at hsum_nonneg
      exact hsum_nonneg
    have hprod_pos : 0 < ε * ⟪A (z_eps ε), A xt⟫_ℝ := mul_pos hε_pos hAz_pos
    linarith
  have hfip_H : ∀ S ⊆ C, S.Finite → S.Nonempty → (⋂ y ∈ S, (F y ∩ C)).Nonempty := by
    intro S hSC hSfin hSne
    obtain ⟨q, hq_inter, hq_hull⟩ :=
      hKKM.nonempty_biInter_inter_convexHull hSC hSfin hSne fun y _ ↦ hF_closed y
    have hqC : q ∈ C := convexHull_min hSC hconv hq_hull
    exact ⟨q, Set.mem_iInter₂.mpr fun y hy ↦ ⟨Set.mem_iInter₂.mp hq_inter y hy, hqC⟩⟩
  let K : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' C
  let Fw : WeakSpace ℝ H → Set (WeakSpace ℝ H) :=
    fun wy ↦ toWeakSpace ℝ H '' F ((toWeakSpace ℝ H).symm wy)
  have hK_ne : K.Nonempty := hne.image (toWeakSpace ℝ H)
  have hK_comp : IsCompact K := by
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    exact TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      hrefl hclosed hconv hbounded
  have hFw_closed : ∀ wy ∈ K, IsClosed (((↑) : K → WeakSpace ℝ H) ⁻¹' Fw wy) := by
    intro wy _
    have hcl : IsClosed (Fw wy) := by
      have hFy_cl := hF_closed ((toWeakSpace ℝ H).symm wy)
      have hFy_conv := hF_conv ((toWeakSpace ℝ H).symm wy)
      dsimp only [Fw]
      rw [← hFy_cl.closure_eq, hFy_conv.toWeakSpace_closure ℝ]
      exact isClosed_closure
    exact hcl.preimage continuous_subtype_val
  have hFw_fip : ∀ A' ⊆ K, A'.Finite → A'.Nonempty → (⋂ wy ∈ A', (Fw wy ∩ K)).Nonempty := by
    intro A' hA'K hA'fin hA'ne
    let S : Set H := (toWeakSpace ℝ H).symm '' A'
    have hSC : S ⊆ C := by
      rintro y ⟨wy, hwy, rfl⟩
      obtain ⟨y', hy'C, hy'_eq⟩ := hA'K hwy
      simpa only [← hy'_eq, LinearEquiv.symm_apply_apply] using hy'C
    obtain ⟨q, hq_inter⟩ := hfip_H S hSC (hA'fin.image _) (hA'ne.image _)
    refine ⟨toWeakSpace ℝ H q, Set.mem_iInter₂.mpr fun wy hwy ↦ ?_⟩
    have hq_mem := Set.mem_iInter₂.mp hq_inter ((toWeakSpace ℝ H).symm wy) ⟨wy, hwy, rfl⟩
    exact ⟨⟨q, hq_mem.1, rfl⟩, ⟨q, hq_mem.2, rfl⟩⟩
  obtain ⟨wq, hwqK, hwq_all⟩ :=
    exists_mem_forall_mem_of_isCompact_of_fip hK_ne hK_comp hFw_closed hFw_fip
  obtain ⟨q, hqC, hqw⟩ := hwqK
  refine ⟨q, hqC, fun z hzC ↦ ?_⟩
  have hq_mem := hwq_all (toWeakSpace ℝ H z) ⟨z, hzC, rfl⟩
  rw [← hqw] at hq_mem
  obtain ⟨q', hq'F, hqq'⟩ := hq_mem
  have heq : q' = q := (toWeakSpace ℝ H).injective hqq'
  rw [← heq]
  exact hq'F.2

/-- If `C` is nonempty, closed, convex, with nonempty interior, `A` is continuous, quasimonotone,
and nonvanishing on `C`, and satisfies the Ye–He coercivity condition with radius `r > 0`, then
`dualVISolSet C A` is nonempty (in an arbitrary complete real inner product space). -/
theorem dualVISolSet_nonempty_of_coercive {C : Set H} {A : H → H}
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hcont : ContinuousOn A C) (hquasi : GameTheory.IsQuasiMonotoneOperatorOn C A)
    (hint : (interior C).Nonempty) (hnonzero : ∀ x ∈ C, A x ≠ 0)
    (hcoerc : ∃ r > 0, ∀ x ∈ C, r ≤ ‖x‖ → ∃ y ∈ C, ‖y‖ ≤ r ∧ ⟪A x, y - x⟫_ℝ ≤ 0) :
    (dualVISolSet C A).Nonempty := by
  obtain ⟨x₁, hx₁⟩ := hne
  have ⟨x₀, hx₀_int⟩ := hint
  obtain ⟨r, hr_pos, hr_coerc⟩ := hcoerc
  set R : ℝ := max (r + 1) (max ‖x₁‖ ‖x₀‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hx₁_ball : x₁ ∈ Metric.closedBall (0 : H) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (by linarith [le_max_left ‖x₁‖ ‖x₀‖]) (le_max_right (r + 1) _)
  have hx₀_ball : x₀ ∈ Metric.ball (0 : H) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (by linarith [le_max_right ‖x₁‖ ‖x₀‖]) (le_max_right (r + 1) _)
  let C_R : Set H := C ∩ Metric.closedBall 0 R
  have hCR_ne : C_R.Nonempty := ⟨x₁, hx₁, hx₁_ball⟩
  have hCR_closed : IsClosed C_R := hclosed.inter Metric.isClosed_closedBall
  have hCR_conv : Convex ℝ C_R := hconv.inter (convex_closedBall (0 : H) R)
  have hCR_bdd : Bornology.IsBounded C_R :=
    (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : H) R)).subset
      Set.inter_subset_right
  have hCR_cont : ContinuousOn A C_R := hcont.mono Set.inter_subset_left
  have hCR_quasi : GameTheory.IsQuasiMonotoneOperatorOn C_R A := hquasi.mono Set.inter_subset_left
  have hCR_int : (interior C_R).Nonempty := by
    refine ⟨x₀, ?_⟩
    rw [interior_inter]
    exact ⟨hx₀_int, Metric.ball_subset_interior_closedBall hx₀_ball⟩
  have hCR_nonzero : ∀ x ∈ C_R, A x ≠ 0 := fun x hx ↦ hnonzero x hx.1
  obtain ⟨x_R, hx_R_dual⟩ := dualVISolSet_nonempty_of_bounded hCR_ne hCR_closed hCR_conv hCR_bdd
    hCR_cont hCR_quasi hCR_int hCR_nonzero
  have hx_R_vi : GameTheory.IsVariationalInequalitySol C_R A x_R :=
    dualVISolSet_subset_viSolSet hCR_conv hCR_cont hx_R_dual
  have hx_R_norm : ‖x_R‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx_R_vi.mem.2
  have hx_R_global : GameTheory.IsVariationalInequalitySol C A x_R := by
    refine ⟨hx_R_vi.mem.1, fun z hzC ↦ ?_⟩
    rcases lt_or_eq_of_le hx_R_norm with hlt | heq
    · set δ : ℝ := R - ‖x_R‖
      have hδ : 0 < δ := sub_pos.mpr hlt
      have hden : 0 < ‖z - x_R‖ + 1 := by linarith [norm_nonneg (z - x_R)]
      set t : ℝ := min (1 / 2 : ℝ) (δ / (‖z - x_R‖ + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hden)
      have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      set w : H := (1 - t) • x_R + t • z
      have hw_sub : w - x_R = t • (z - x_R) := by
        dsimp only [w]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hw_ball : w ∈ Metric.closedBall (0 : H) R := by
        rw [Metric.mem_closedBall, dist_zero_right, show w = x_R + (w - x_R) by abel, hw_sub]
        have hmul : t * ‖z - x_R‖ ≤ δ := by
          have h1 : t * (‖z - x_R‖ + 1) ≤ δ := (le_div_iff₀ hden).mp (min_le_right _ _)
          linarith [ht_pos]
        calc ‖x_R + t • (z - x_R)‖ ≤ ‖x_R‖ + ‖t • (z - x_R)‖ := norm_add_le _ _
          _ = ‖x_R‖ + t * ‖z - x_R‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ ‖x_R‖ + δ := by linarith
          _ = R := add_sub_cancel ‖x_R‖ R
      have hw_mem : w ∈ C_R :=
        ⟨hconv hx_R_vi.mem.1 hzC (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t),
          hw_ball⟩
      have hvi := hx_R_vi.inner_nonneg hw_mem
      rw [hw_sub, real_inner_smul_right] at hvi
      exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi
    · have hr_le : r ≤ ‖x_R‖ := by
        rw [heq]
        exact le_trans (by linarith) (le_max_left (r + 1) _)
      obtain ⟨y, hyC, hy_norm, hy_inner⟩ := hr_coerc x_R hx_R_vi.mem.1 hr_le
      have hy_lt : ‖y‖ < R := lt_of_le_of_lt hy_norm
        (lt_of_lt_of_le (by linarith) (le_max_left (r + 1) _))
      have hy_CR : y ∈ C_R := by
        refine ⟨hyC, ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hy_lt.le
      have hy_inner_nonneg : 0 ≤ ⟪A x_R, y - x_R⟫_ℝ := hx_R_vi.inner_nonneg hy_CR
      have hy_inner_zero : ⟪A x_R, y - x_R⟫_ℝ = 0 := le_antisymm hy_inner hy_inner_nonneg
      set δ : ℝ := R - ‖y‖
      have hδ : 0 < δ := sub_pos.mpr hy_lt
      have hden : 0 < ‖z - y‖ + 1 := by linarith [norm_nonneg (z - y)]
      set t : ℝ := min (1 / 2 : ℝ) (δ / (‖z - y‖ + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ hden)
      have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
      set w : H := (1 - t) • y + t • z
      have hw_ball : w ∈ Metric.closedBall (0 : H) R := by
        rw [Metric.mem_closedBall, dist_zero_right, show w = y + t • (z - y) by
          dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel]
        have hmul : t * ‖z - y‖ ≤ δ := by
          have h1 : t * (‖z - y‖ + 1) ≤ δ := (le_div_iff₀ hden).mp (min_le_right _ _)
          linarith [ht_pos]
        calc ‖y + t • (z - y)‖ ≤ ‖y‖ + ‖t • (z - y)‖ := norm_add_le _ _
          _ = ‖y‖ + t * ‖z - y‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ ‖y‖ + δ := by linarith
          _ = R := add_sub_cancel ‖y‖ R
      have hw_mem : w ∈ C_R :=
        ⟨hconv hyC hzC (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t), hw_ball⟩
      have hvi := hx_R_vi.inner_nonneg hw_mem
      have hw_sub : w - x_R = (1 - t) • (y - x_R) + t • (z - x_R) := by
        have hx1 : x_R = (1 - t + t) • x_R := by rw [sub_add_cancel, one_smul]
        calc w - x_R = (1 - t) • y + t • z - (1 - t + t) • x_R := by rw [← hx1]
          _ = (1 - t) • (y - x_R) + t • (z - x_R) := by
              rw [add_smul, smul_sub, smul_sub]
              abel
      rw [hw_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right, hy_inner_zero,
        mul_zero, zero_add] at hvi
      exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi
  exact dualVISolSet_nonempty_of_interior_sol hconv hcont hquasi hint
    ⟨x_R, hx_R_global, hnonzero x_R hx_R_global.mem⟩

end HilbertBoundedAndCoercive

section YeHeCounterexample

private noncomputable def bumpDisk (z x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  max 0 (1 / 100 - ((x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2))

private lemma continuous_bumpDisk (z : EuclideanSpace ℝ (Fin 3)) : Continuous (bumpDisk z) :=
  continuous_const.max <| continuous_const.sub <|
    ((PiLp.continuous_apply 2 _ 0).sub continuous_const).pow 2 |>.add
      (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2)

private lemma bumpDisk_nonneg (z x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ bumpDisk z x :=
  le_max_left _ _

private lemma inner_fin3_eq_sum (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, add_assoc]
  ring

/-- **Erratum 3 witness (necessity of `(interior C).Nonempty` in Ye–He parts (c) and (d))**:
on `EuclideanSpace ℝ (Fin 3)`, the planar closed disk `C = {x | x 2 = 0 ∧ ‖x‖ ≤ 2}` is nonempty,
closed, convex, and bounded, and there is a continuous operator `A` that is nonvanishing on `C`,
quasimonotone on `C`, and satisfies the coercivity condition of part (d) (with `r = 2`), yet
`dualVISolSet C A = ∅`. -/
theorem yeHe_bounded_coercive_without_interior_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3)))
      (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧
        ContinuousOn A C ∧ GameTheory.IsQuasiMonotoneOperatorOn C A ∧
        (∀ x ∈ C, A x ≠ 0) ∧
        (∃ r > 0, ∀ x ∈ C, r ≤ ‖x‖ → ∃ y ∈ C, ‖y‖ ≤ r ∧ ⟪A x, y - x⟫_ℝ ≤ 0) ∧
        dualVISolSet C A = ∅ := by
  let z₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let z₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 2, 1, 0]
  let z₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1 / 2, -1, 0]
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0 ∧ ‖x‖ ≤ 2}
  let B₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    bumpDisk z₁ x * (-1 / 10) + bumpDisk z₂ x * (-19 / 20) + bumpDisk z₃ x * (21 / 20)
  let B₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    bumpDisk z₁ x * 1 + bumpDisk z₂ x * (-3 / 5) + bumpDisk z₃ x * (-2 / 5)
  let A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    WithLp.toLp 2 ![B₀ x, B₁ x, 1]
  have hC_ne : C.Nonempty := ⟨0, rfl, by norm_num⟩
  have hC_eq : C = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} ∩ Metric.closedBall 0 2 := by
    ext x
    simp [C, Metric.mem_closedBall, dist_zero_right]
  have hC_closed : IsClosed C := by
    rw [hC_eq]
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 :=
      PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
    exact (isClosed_eq h0 continuous_const).inter Metric.isClosed_closedBall
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]
    refine Convex.inter (fun x hx y hy a b _ _ _ ↦ ?_) (convex_closedBall 0 2)
    change a * x 2 + b * y 2 = 0
    have hx2 : x 2 = 0 := hx
    have hy2 : y 2 = 0 := hy
    rw [hx2, hy2, mul_zero, mul_zero, add_zero]
  have hC_bdd : Bornology.IsBounded C :=
    (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)).subset
      fun x hx ↦ by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hA_cont : Continuous A := by
    have hpi : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ ![B₀ x, B₁ x, (1 : ℝ)] := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact (((continuous_bumpDisk z₁).mul continuous_const).add
          ((continuous_bumpDisk z₂).mul continuous_const)).add
          ((continuous_bumpDisk z₃).mul continuous_const)
      · exact (((continuous_bumpDisk z₁).mul continuous_const).add
          ((continuous_bumpDisk z₂).mul continuous_const)).add
          ((continuous_bumpDisk z₃).mul continuous_const)
      · exact continuous_const
    have htoLp : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :=
      PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)
    exact htoLp.comp hpi
  have hA_inner_C : ∀ x ∈ C, ∀ y ∈ C,
      ⟪A x, y - x⟫_ℝ = B₀ x * (y 0 - x 0) + B₁ x * (y 1 - x 1) := by
    intro x hx y hy
    rw [inner_fin3_eq_sum]
    have hx2 : x 2 = 0 := hx.1
    have hy2 : y 2 = 0 := hy.1
    have hA0 : A x 0 = B₀ x := rfl
    have hA1 : A x 1 = B₁ x := rfl
    have hA2 : A x 2 = 1 := rfl
    change A x 0 * (y 0 - x 0) + A x 1 * (y 1 - x 1) + A x 2 * (y 2 - x 2) = _
    rw [hA0, hA1, hA2, hx2, hy2]
    ring
  have hA_inner_rev : ∀ x ∈ C, ∀ y ∈ C,
      ⟪A x, x - y⟫_ℝ = B₀ x * (x 0 - y 0) + B₁ x * (x 1 - y 1) := by
    intro x hx y hy
    rw [show x - y = -(y - x) by abel, inner_neg_right, hA_inner_C x hx y hy]
    ring
  have hdisj₁₂ : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₁ x → bumpDisk z₂ x = 0 := by
    intro x hpos
    rw [bumpDisk, lt_max_iff] at hpos
    have hlt : ((x 0 - 1) ^ 2 + (x 1 - 0) ^ 2) < 1 / 100 := by
      rcases hpos with h0 | h1
      · linarith
      · change 0 < 1 / 100 - ((x 0 - 1) ^ 2 + (x 1 - 0) ^ 2) at h1
        linarith
    have hle : 1 / 100 ≤ (x 0 + 1 / 2) ^ 2 + (x 1 - 1) ^ 2 := by
      have hx0 : 9 / 10 < x 0 := by nlinarith [sq_nonneg (x 1)]
      nlinarith [sq_nonneg (x 1 - 1)]
    change max 0 (1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - 1) ^ 2)) = 0
    exact max_eq_left (by linarith)
  have hdisj₁₃ : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₁ x → bumpDisk z₃ x = 0 := by
    intro x hpos
    rw [bumpDisk, lt_max_iff] at hpos
    have hlt : ((x 0 - 1) ^ 2 + (x 1 - 0) ^ 2) < 1 / 100 := by
      rcases hpos with h0 | h1
      · linarith
      · change 0 < 1 / 100 - ((x 0 - 1) ^ 2 + (x 1 - 0) ^ 2) at h1
        linarith
    have hle : 1 / 100 ≤ (x 0 + 1 / 2) ^ 2 + (x 1 + 1) ^ 2 := by
      have hx0 : 9 / 10 < x 0 := by nlinarith [sq_nonneg (x 1)]
      nlinarith [sq_nonneg (x 1 + 1)]
    change max 0 (1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - (-1)) ^ 2)) = 0
    exact max_eq_left (by linarith)
  have hdisj₂₁ : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₂ x → bumpDisk z₁ x = 0 := by
    intro x hpos
    rw [bumpDisk, lt_max_iff] at hpos
    have hlt : ((x 0 - (-1 / 2)) ^ 2 + (x 1 - 1) ^ 2) < 1 / 100 := by
      rcases hpos with h0 | h1
      · linarith
      · change 0 < 1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - 1) ^ 2) at h1
        linarith
    have hle : 1 / 100 ≤ (x 0 - 1) ^ 2 + x 1 ^ 2 := by
      have hx0 : x 0 < -2 / 5 := by nlinarith [sq_nonneg (x 1 - 1)]
      nlinarith [sq_nonneg (x 1)]
    change max 0 (1 / 100 - ((x 0 - 1) ^ 2 + (x 1 - 0) ^ 2)) = 0
    exact max_eq_left (by linarith)
  have hdisj₂₃ : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₂ x → bumpDisk z₃ x = 0 := by
    intro x hpos
    rw [bumpDisk, lt_max_iff] at hpos
    have hlt : ((x 0 - (-1 / 2)) ^ 2 + (x 1 - 1) ^ 2) < 1 / 100 := by
      rcases hpos with h0 | h1
      · linarith
      · change 0 < 1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - 1) ^ 2) at h1
        linarith
    have hle : 1 / 100 ≤ (x 0 + 1 / 2) ^ 2 + (x 1 + 1) ^ 2 := by
      have hx1 : 9 / 10 < x 1 := by nlinarith [sq_nonneg (x 0 + 1 / 2)]
      nlinarith [sq_nonneg (x 0 + 1 / 2)]
    change max 0 (1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - (-1)) ^ 2)) = 0
    exact max_eq_left (by linarith)
  have hdisj₃₁ : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₃ x → bumpDisk z₁ x = 0 := by
    intro x hpos
    rw [bumpDisk, lt_max_iff] at hpos
    have hlt : ((x 0 - (-1 / 2)) ^ 2 + (x 1 - (-1)) ^ 2) < 1 / 100 := by
      rcases hpos with h0 | h1
      · linarith
      · change 0 < 1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - (-1)) ^ 2) at h1
        linarith
    have hle : 1 / 100 ≤ (x 0 - 1) ^ 2 + x 1 ^ 2 := by
      have hx0 : x 0 < -2 / 5 := by nlinarith [sq_nonneg (x 1 + 1)]
      nlinarith [sq_nonneg (x 1)]
    change max 0 (1 / 100 - ((x 0 - 1) ^ 2 + (x 1 - 0) ^ 2)) = 0
    exact max_eq_left (by linarith)
  have hdisj₃₂ : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₃ x → bumpDisk z₂ x = 0 := by
    intro x hpos
    rw [bumpDisk, lt_max_iff] at hpos
    have hlt : ((x 0 - (-1 / 2)) ^ 2 + (x 1 - (-1)) ^ 2) < 1 / 100 := by
      rcases hpos with h0 | h1
      · linarith
      · change 0 < 1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - (-1)) ^ 2) at h1
        linarith
    have hle : 1 / 100 ≤ (x 0 + 1 / 2) ^ 2 + (x 1 - 1) ^ 2 := by
      have hx1 : x 1 < -9 / 10 := by nlinarith [sq_nonneg (x 0 + 1 / 2)]
      nlinarith [sq_nonneg (x 0 + 1 / 2)]
    change max 0 (1 / 100 - ((x 0 - (-1 / 2)) ^ 2 + (x 1 - 1) ^ 2)) = 0
    exact max_eq_left (by linarith)
  have hA_quasi : GameTheory.IsQuasiMonotoneOperatorOn C A := by
    intro x hx y hy hxy
    rw [hA_inner_C x hx y hy] at hxy
    rw [hA_inner_rev y hy x hx]
    have hnz_x : 0 < bumpDisk z₁ x ∨ 0 < bumpDisk z₂ x ∨ 0 < bumpDisk z₃ x := by
      by_contra hnone
      push Not at hnone
      have h1 : bumpDisk z₁ x = 0 := le_antisymm hnone.1 (bumpDisk_nonneg z₁ x)
      have h2 : bumpDisk z₂ x = 0 := le_antisymm hnone.2.1 (bumpDisk_nonneg z₂ x)
      have h3 : bumpDisk z₃ x = 0 := le_antisymm hnone.2.2 (bumpDisk_nonneg z₃ x)
      simp only [B₀, B₁, h1, h2, h3, zero_mul, add_zero] at hxy
      exact lt_irrefl 0 hxy
    by_cases hy0 : bumpDisk z₁ y = 0 ∧ bumpDisk z₂ y = 0 ∧ bumpDisk z₃ y = 0
    · simp only [B₀, B₁, hy0.1, hy0.2.1, hy0.2.2, zero_mul, add_zero, le_refl]
    · have hnz_y : 0 < bumpDisk z₁ y ∨ 0 < bumpDisk z₂ y ∨ 0 < bumpDisk z₃ y := by
        by_contra hnone
        push Not at hnone
        exact hy0 ⟨le_antisymm hnone.1 (bumpDisk_nonneg _ _),
          le_antisymm hnone.2.1 (bumpDisk_nonneg _ _),
          le_antisymm hnone.2.2 (bumpDisk_nonneg _ _)⟩
      have hbd₁ : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₁ p →
          |p 0 - 1| < 1 / 10 ∧ |p 1| < 1 / 10 := fun p hp ↦ by
        rw [bumpDisk, lt_max_iff] at hp
        have hlt : (p 0 - 1) ^ 2 + (p 1 - 0) ^ 2 < 1 / 100 := by
          rcases hp with h0 | h1
          · linarith
          · change 0 < 1 / 100 - ((p 0 - 1) ^ 2 + (p 1 - 0) ^ 2) at h1
            linarith
        exact ⟨abs_lt.mpr ⟨by nlinarith [sq_nonneg (p 1)], by nlinarith [sq_nonneg (p 1)]⟩,
          abs_lt.mpr ⟨by nlinarith [sq_nonneg (p 0 - 1)], by nlinarith [sq_nonneg (p 0 - 1)]⟩⟩
      have hbd₂ : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₂ p →
          |p 0 + 1 / 2| < 1 / 10 ∧ |p 1 - 1| < 1 / 10 := fun p hp ↦ by
        rw [bumpDisk, lt_max_iff] at hp
        have hlt : (p 0 - (-1 / 2)) ^ 2 + (p 1 - 1) ^ 2 < 1 / 100 := by
          rcases hp with h0 | h1
          · linarith
          · change 0 < 1 / 100 - ((p 0 - (-1 / 2)) ^ 2 + (p 1 - 1) ^ 2) at h1
            linarith
        exact ⟨abs_lt.mpr
            ⟨by nlinarith [sq_nonneg (p 1 - 1)], by nlinarith [sq_nonneg (p 1 - 1)]⟩,
          abs_lt.mpr
            ⟨by nlinarith [sq_nonneg (p 0 + 1 / 2)], by nlinarith [sq_nonneg (p 0 + 1 / 2)]⟩⟩
      have hbd₃ : ∀ p : EuclideanSpace ℝ (Fin 3), 0 < bumpDisk z₃ p →
          |p 0 + 1 / 2| < 1 / 10 ∧ |p 1 + 1| < 1 / 10 := fun p hp ↦ by
        rw [bumpDisk, lt_max_iff] at hp
        have hlt : (p 0 - (-1 / 2)) ^ 2 + (p 1 - (-1)) ^ 2 < 1 / 100 := by
          rcases hp with h0 | h1
          · linarith
          · change 0 < 1 / 100 - ((p 0 - (-1 / 2)) ^ 2 + (p 1 - (-1)) ^ 2) at h1
            linarith
        exact ⟨abs_lt.mpr
            ⟨by nlinarith [sq_nonneg (p 1 + 1)], by nlinarith [sq_nonneg (p 1 + 1)]⟩,
          abs_lt.mpr
            ⟨by nlinarith [sq_nonneg (p 0 + 1 / 2)], by nlinarith [sq_nonneg (p 0 + 1 / 2)]⟩⟩
      rcases hnz_x with hx1 | hx2 | hx3 <;> rcases hnz_y with hy1 | hy2 | hy3
      · have hx12 := hdisj₁₂ x hx1; have hx13 := hdisj₁₃ x hx1
        have hy12 := hdisj₁₂ y hy1; have hy13 := hdisj₁₃ y hy1
        simp only [B₀, B₁, hx12, hx13, hy12, hy13, zero_mul, add_zero] at hxy ⊢
        have hpos : 0 < (-1 / 10 * (y 0 - x 0) + 1 * (y 1 - x 1)) := by
          have : bumpDisk z₁ x * (-1 / 10 * (y 0 - x 0) + 1 * (y 1 - x 1)) =
              bumpDisk z₁ x * (-1 / 10) * (y 0 - x 0) + bumpDisk z₁ x * 1 * (y 1 - x 1) := by ring
          nlinarith
        nlinarith
      · have hy21 := hdisj₂₁ y hy2; have hy23 := hdisj₂₃ y hy2
        obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₁ x hx1)
        obtain ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₂ y hy2)
        simp only [B₀, B₁, hy21, hy23, zero_mul, zero_add, add_zero]
        nlinarith
      · have hx12 := hdisj₁₂ x hx1; have hx13 := hdisj₁₃ x hx1
        obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₁ x hx1)
        obtain ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₃ y hy3)
        simp only [B₀, B₁, hx12, hx13, zero_mul, add_zero] at hxy
        nlinarith
      · have hx21 := hdisj₂₁ x hx2; have hx23 := hdisj₂₃ x hx2
        obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₂ x hx2)
        obtain ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₁ y hy1)
        simp only [B₀, B₁, hx21, hx23, zero_mul, zero_add, add_zero] at hxy
        nlinarith
      · have hx21 := hdisj₂₁ x hx2; have hx23 := hdisj₂₃ x hx2
        have hy21 := hdisj₂₁ y hy2; have hy23 := hdisj₂₃ y hy2
        simp only [B₀, B₁, hx21, hx23, hy21, hy23, zero_mul, zero_add, add_zero] at hxy ⊢
        have hpos : 0 < (-19 / 20 * (y 0 - x 0) + -3 / 5 * (y 1 - x 1)) := by
          have : bumpDisk z₂ x * (-19 / 20 * (y 0 - x 0) + -3 / 5 * (y 1 - x 1)) =
              bumpDisk z₂ x * (-19 / 20) * (y 0 - x 0) +
                bumpDisk z₂ x * (-3 / 5) * (y 1 - x 1) := by ring
          nlinarith
        nlinarith
      · have hy31 := hdisj₃₁ y hy3; have hy32 := hdisj₃₂ y hy3
        obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₂ x hx2)
        obtain ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₃ y hy3)
        simp only [B₀, B₁, hy31, hy32, zero_mul, zero_add]
        nlinarith
      · have hy12 := hdisj₁₂ y hy1; have hy13 := hdisj₁₃ y hy1
        obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₃ x hx3)
        obtain ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₁ y hy1)
        simp only [B₀, B₁, hy12, hy13, zero_mul, add_zero]
        nlinarith
      · have hx31 := hdisj₃₁ x hx3; have hx32 := hdisj₃₂ x hx3
        obtain ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₃ x hx3)
        obtain ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩⟩ := (and_congr abs_lt abs_lt).mp (hbd₂ y hy2)
        simp only [B₀, B₁, hx31, hx32, zero_mul, zero_add] at hxy
        nlinarith
      · have hx31 := hdisj₃₁ x hx3; have hx32 := hdisj₃₂ x hx3
        have hy31 := hdisj₃₁ y hy3; have hy32 := hdisj₃₂ y hy3
        simp only [B₀, B₁, hx31, hx32, hy31, hy32, zero_mul, zero_add] at hxy ⊢
        have hpos : 0 < (21 / 20 * (y 0 - x 0) + -2 / 5 * (y 1 - x 1)) := by
          have : bumpDisk z₃ x * (21 / 20 * (y 0 - x 0) + -2 / 5 * (y 1 - x 1)) =
              bumpDisk z₃ x * (21 / 20) * (y 0 - x 0) + bumpDisk z₃ x * (-2 / 5) * (y 1 - x 1) := by
            ring
          nlinarith
        nlinarith
  have hnorm_le2 : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 4 →
      ‖(WithLp.toLp 2 ![a, b, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 2 := by
    intro a b hab
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    linarith
  have hz₁C : z₁ ∈ C := ⟨rfl, hnorm_le2 1 0 (by norm_num)⟩
  have hz₂C : z₂ ∈ C := ⟨rfl, hnorm_le2 (-1 / 2) 1 (by norm_num)⟩
  have hz₃C : z₃ ∈ C := ⟨rfl, hnorm_le2 (-1 / 2) (-1) (by norm_num)⟩
  refine ⟨C, A, hC_ne, hC_closed, hC_conv, hC_bdd, hA_cont.continuousOn, hA_quasi, ?_, ?_, ?_⟩
  · intro x _ hx0
    have h2 : A x 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2 := congrArg (fun v ↦ v 2) hx0
    change (1 : ℝ) = 0 at h2
    norm_num at h2
  · refine ⟨2, by norm_num, fun x hx _ ↦ ⟨x, hx, hx.2, ?_⟩⟩
    rw [sub_self, inner_zero_right]
  · ext q
    simp only [Set.mem_empty_iff_false, iff_false, mem_dualVISolSet_iff, not_and, not_forall,
      not_le]
    intro hqC
    by_contra! hall
    have h1 := hall z₁ hz₁C
    have h2 := hall z₂ hz₂C
    have h3 := hall z₃ hz₃C
    rw [hA_inner_rev z₁ hz₁C q hqC] at h1
    rw [hA_inner_rev z₂ hz₂C q hqC] at h2
    rw [hA_inner_rev z₃ hz₃C q hqC] at h3
    have hb11 : bumpDisk z₁ z₁ = 1 / 100 := by
      simp [bumpDisk, z₁]
    have hb12 : bumpDisk z₂ z₁ = 0 := hdisj₁₂ z₁ (by rw [hb11]; norm_num)
    have hb13 : bumpDisk z₃ z₁ = 0 := hdisj₁₃ z₁ (by rw [hb11]; norm_num)
    have hb22 : bumpDisk z₂ z₂ = 1 / 100 := by
      simp [bumpDisk, z₂]
    have hb21 : bumpDisk z₁ z₂ = 0 := hdisj₂₁ z₂ (by rw [hb22]; norm_num)
    have hb23 : bumpDisk z₃ z₂ = 0 := hdisj₂₃ z₂ (by rw [hb22]; norm_num)
    have hb33 : bumpDisk z₃ z₃ = 1 / 100 := by
      simp [bumpDisk, z₃]
    have hb31 : bumpDisk z₁ z₃ = 0 := hdisj₃₁ z₃ (by rw [hb33]; norm_num)
    have hb32 : bumpDisk z₂ z₃ = 0 := hdisj₃₂ z₃ (by rw [hb33]; norm_num)
    simp only [B₀, B₁, hb11, hb12, hb13, hb21, hb22, hb23, hb31, hb32, hb33,
      zero_mul, add_zero, zero_add] at h1 h2 h3
    have hz10 : z₁ 0 = 1 := rfl
    have hz11 : z₁ 1 = 0 := rfl
    have hz20 : z₂ 0 = -1 / 2 := rfl
    have hz21 : z₂ 1 = 1 := rfl
    have hz30 : z₃ 0 = -1 / 2 := rfl
    have hz31 : z₃ 1 = -1 := rfl
    rw [hz10, hz11] at h1
    rw [hz20, hz21] at h2
    rw [hz30, hz31] at h3
    linarith

end YeHeCounterexample

end YeHeNonemptiness

end Papers.arxiv_2601_10370
