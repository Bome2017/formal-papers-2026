module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Yosida
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.ConditionalExpectation

import PaperLib.Optimization.MonotoneOperator.Perturbation
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Problem Setting, Inclusion Residuals, and Stochastic Oracle Freezing

Formalization in Lean with standard axioms of Section 2 of *Accelerated Algorithms for Stochastic
Monotone Inclusions with Fixed Queries* (`arXiv:2609.35631`):

1. **Composite inclusion and residuals**: `inclusionOp`, extended-nonnegative residual
   `edistResidual` (handling empty $A(z)$ cleanly via `⊤`), real-valued `residual`,
   nearest-point projection attainment, Yosida-supremum representation, and Borel measurability on
   arbitrary real Hilbert spaces without a separability assumption.
2. **Problem and stochastic oracle assumptions**: `IsMonotoneLipschitzInclusion`, `oracleNoise`,
   separable-slice joint strong measurability `IsSeparablyJointlyStronglyMeasurable` (with
   second-countable Borel and Carathéodory constructors), `IsUnbiasedBoundedOracle`,
   `IsMeanSquareLipschitzNoise`, `effectiveLip`, and the mean-square Lipschitz bound on $F_\xi$.
3. **Independent-seed freezing lemmas**: $L^2$-integrability, conditional unbiasedness,
   conditional second-moment bounds, and conditional mean-square noise Lipschitz bounds for
   evaluating a stochastic oracle at a filtration-measurable iterate on any real Hilbert space.

## Main declarations

- `Papers.arxiv_2609_35631.inclusionOp`, `Papers.arxiv_2609_35631.edistResidual`,
  `Papers.arxiv_2609_35631.residual`,
  `Papers.arxiv_2609_35631.residual_eq_norm_add_nearestPointProj`,
  `Papers.arxiv_2609_35631.edistResidual_eq_iSup_yosidaApprox`,
  `Papers.arxiv_2609_35631.measurable_edistResidual`,
  `Papers.arxiv_2609_35631.measurable_residual`,
  `Papers.arxiv_2609_35631.stronglyMeasurable_residual`
- `Papers.arxiv_2609_35631.IsMonotoneLipschitzInclusion`,
  `Papers.arxiv_2609_35631.oracleNoise`,
  `Papers.arxiv_2609_35631.IsSeparablyJointlyStronglyMeasurable`,
  `Papers.arxiv_2609_35631.stronglyMeasurable_uncurry_on_separable_of_secondCountable`,
  `Papers.arxiv_2609_35631.stronglyMeasurable_uncurry_on_separable_of_continuous_right`,
  `Papers.arxiv_2609_35631.IsUnbiasedBoundedOracle`,
  `Papers.arxiv_2609_35631.IsMeanSquareLipschitzNoise`,
  `Papers.arxiv_2609_35631.effectiveLip`,
  `Papers.arxiv_2609_35631.integral_norm_oracle_sub_sq_eq`,
  `Papers.arxiv_2609_35631.integral_norm_oracle_sub_sq_le`
- `Papers.arxiv_2609_35631.stronglyMeasurable_eval_oracle`,
  `Papers.arxiv_2609_35631.memLp_oracleNoise_comp`,
  `Papers.arxiv_2609_35631.condExp_oracleNoise_comp_ae_eq_zero`,
  `Papers.arxiv_2609_35631.integral_oracleNoise_comp_eq_zero`,
  `Papers.arxiv_2609_35631.condExp_norm_oracleNoise_comp_sq_ae_le`,
  `Papers.arxiv_2609_35631.integral_norm_oracleNoise_comp_sq_le`,
  `Papers.arxiv_2609_35631.condExp_norm_oracleNoise_sub_sq_ae_le`,
  `Papers.arxiv_2609_35631.integral_norm_oracleNoise_sub_sq_le`

## Source correspondence

Anchored to `main.tex` (Section 2, lines 215–335):
- `\label{eq:problem-inclusion}`: `inclusionOp`, `mem_inclusionOp_iff`,
  `mem_zeroSet_inclusionOp_iff`, `inclusionOp_ofFun_zero`,
  `mem_zeroSet_inclusionOp_ofFun_zero_iff`.
- `\label{ass:problem}`: `IsMonotoneLipschitzInclusion`, `IsMonotoneLipschitzInclusion.norm_sub_le`,
  `IsMonotoneLipschitzInclusion.continuous_F`,
  `IsMonotoneLipschitzInclusion.isMaximalMonotone_inclusionOp`.
- `\label{ass:stochastic-oracle}`: `oracleNoise`, `IsUnbiasedBoundedOracle`,
  `IsSeparablyJointlyStronglyMeasurable`.
- `\label{ass:same-sample}` & `\label{ass:noise-lipschitz}`: `IsMeanSquareLipschitzNoise`,
  `effectiveLip`, Footnote 1 (`integral_norm_oracle_sub_sq_eq`), and the mean-square Lipschitz
  bound (`integral_norm_oracle_sub_sq_le`).
- Residual definition & equation specialization (lines 317–333): `edistResidual`, `residual`,
  `residual_ofFun_zero`, `edistResidual_ofFun_zero`, `residual_eq_norm_add_nearestPointProj`,
  `edistResidual_eq_iSup_yosidaApprox`, `measurable_edistResidual`, `measurable_residual`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### Composite Operator, Solutions, and Inclusion Residuals -/

section InclusionAndResidual

section Algebra

variable {H : Type*} [AddZeroClass H]

/-- The composite monotone inclusion operator $F + A : H \to \mathcal{P}(H)$, defined pointwise
by $(F + A)(z) = \{F(z) + h \mid h \in A(z)\}$. -/
def inclusionOp (F : H → H) (A : H → Set H) : H → Set H :=
  MonotoneOperator.opAdd (MonotoneOperator.ofFun F) A

/-- Definitional unfolding of `inclusionOp`. -/
theorem inclusionOp_def (F : H → H) (A : H → Set H) :
    inclusionOp F A = MonotoneOperator.opAdd (MonotoneOperator.ofFun F) A := rfl

/-- Membership characterization for `inclusionOp`. -/
@[simp, grind =]
theorem mem_inclusionOp_iff {F : H → H} {A : H → Set H} {z w : H} :
    w ∈ inclusionOp F A z ↔ ∃ h ∈ A z, F z + h = w := by
  simp only [inclusionOp_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨_, hu, h, hh, hadd⟩ ↦ ⟨h, hh, hu ▸ hadd⟩,
    fun ⟨h, hh, hadd⟩ ↦ ⟨F z, rfl, h, hh, hadd⟩⟩

/-- Solution characterization: $z \in \mathrm{zer}(F + A) \iff \exists h \in A(z),\, F(z) + h = 0$.
-/
theorem mem_zeroSet_inclusionOp_iff {F : H → H} {A : H → Set H} {z : H} :
    z ∈ MonotoneOperator.zeroSet (inclusionOp F A) ↔ ∃ h ∈ A z, F z + h = 0 :=
  mem_inclusionOp_iff

/-- In the equation case $A = 0$, the composite operator reduces to `MonotoneOperator.ofFun F`. -/
theorem inclusionOp_ofFun_zero (F : H → H) :
    inclusionOp F (MonotoneOperator.ofFun (0 : H → H)) = MonotoneOperator.ofFun F := by
  funext z; ext w
  simp only [mem_inclusionOp_iff, MonotoneOperator.mem_ofFun_iff, Pi.zero_apply]
  exact ⟨fun ⟨h, hh, hadd⟩ ↦ by rw [← hadd, hh, add_zero],
    fun hw ↦ ⟨0, rfl, by rw [add_zero, hw]⟩⟩

/-- In the equation case $A = 0$, $z \in \mathrm{zer}(F + 0) \iff F(z) = 0$. -/
theorem mem_zeroSet_inclusionOp_ofFun_zero_iff {F : H → H} {z : H} :
    z ∈ MonotoneOperator.zeroSet (inclusionOp F (MonotoneOperator.ofFun (0 : H → H))) ↔
      F z = 0 := by
  rw [inclusionOp_ofFun_zero, MonotoneOperator.zeroSet_ofFun, mem_ofPred_eq]

end Algebra

section ResidualMetric

variable {H : Type*} [NormedAddCommGroup H]

/-- Extended-nonnegative inclusion residual $\mathrm{dist}_{\mathrm{e}}(0, F(z) + A(z)) \in
[0, \infty]$, taking value $\top$ when $A(z) = \varnothing$. -/
noncomputable def edistResidual (F : H → H) (A : H → Set H) (z : H) : ℝ≥0∞ :=
  Metric.infEDist (0 : H) (inclusionOp F A z)

/-- Definitional unfolding of `edistResidual`. -/
theorem edistResidual_def (F : H → H) (A : H → Set H) (z : H) :
    edistResidual F A z = Metric.infEDist (0 : H) (inclusionOp F A z) := rfl

/-- Real-valued inclusion residual $\mathcal{R}(z) = \mathrm{dist}(0, F(z) + A(z))$. -/
noncomputable def residual (F : H → H) (A : H → Set H) (z : H) : ℝ :=
  Metric.infDist (0 : H) (inclusionOp F A z)

/-- Definitional unfolding of `residual`. -/
theorem residual_def (F : H → H) (A : H → Set H) (z : H) :
    residual F A z = Metric.infDist (0 : H) (inclusionOp F A z) := rfl

/-- `residual F A z` equals `(edistResidual F A z).toReal`. -/
theorem residual_eq_toReal_edistResidual (F : H → H) (A : H → Set H) (z : H) :
    residual F A z = (edistResidual F A z).toReal := rfl

private lemma inclusionOp_eq_empty_of_empty {F : H → H} {A : H → Set H} {z : H}
    (h : A z = ∅) : inclusionOp F A z = ∅ := by
  ext w; simp [h]

private lemma inclusionOp_nonempty_of_nonempty {F : H → H} {A : H → Set H} {z : H}
    (h : (A z).Nonempty) : (inclusionOp F A z).Nonempty :=
  let ⟨v, hv⟩ := h
  ⟨F z + v, mem_inclusionOp_iff.mpr ⟨v, hv, rfl⟩⟩

/-- When $A(z) = \varnothing$, the extended residual is $\top$. -/
theorem edistResidual_eq_top_of_empty {F : H → H} {A : H → Set H} {z : H}
    (h : A z = ∅) : edistResidual F A z = ⊤ := by
  rw [edistResidual_def, inclusionOp_eq_empty_of_empty h, Metric.infEDist_empty]

/-- Totalized-value guard: when $A(z) = \varnothing$, the real residual defaults to `0`. -/
theorem residual_eq_zero_of_empty {F : H → H} {A : H → Set H} {z : H}
    (h : A z = ∅) : residual F A z = 0 := by
  rw [residual_def, inclusionOp_eq_empty_of_empty h, Metric.infDist_empty]

/-- When $A(z)$ is nonempty, `edistResidual F A z = ENNReal.ofReal (residual F A z)`. -/
theorem edistResidual_eq_ofReal_residual {F : H → H} {A : H → Set H} {z : H}
    (h : (A z).Nonempty) : edistResidual F A z = ENNReal.ofReal (residual F A z) := by
  rw [residual_eq_toReal_edistResidual, edistResidual_def,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top (inclusionOp_nonempty_of_nonempty h))]

/-- The inclusion residual is always nonnegative. -/
theorem residual_nonneg (F : H → H) (A : H → Set H) (z : H) : 0 ≤ residual F A z :=
  Metric.infDist_nonneg

/-- When $A(z)$ is nonempty, `edistResidual F A z ^ 2 = ENNReal.ofReal (residual F A z ^ 2)`. -/
theorem edistResidual_sq_eq_ofReal_residual_sq {F : H → H} {A : H → Set H} {z : H}
    (h : (A z).Nonempty) : edistResidual F A z ^ 2 = ENNReal.ofReal (residual F A z ^ 2) := by
  rw [edistResidual_eq_ofReal_residual h, ← ENNReal.ofReal_pow (residual_nonneg F A z)]

/-- For every $h \in A(z)$, `edistResidual F A z ≤ ENNReal.ofReal ‖F z + h‖`. -/
theorem edistResidual_le_of_mem {F : H → H} {A : H → Set H} {z h : H} (hh : h ∈ A z) :
    edistResidual F A z ≤ ENNReal.ofReal ‖F z + h‖ := by
  have hmem : F z + h ∈ inclusionOp F A z := mem_inclusionOp_iff.mpr ⟨h, hh, rfl⟩
  calc
    edistResidual F A z ≤ edist (0 : H) (F z + h) := Metric.infEDist_le_edist_of_mem hmem
    _ = ENNReal.ofReal ‖F z + h‖ := by rw [edist_dist, dist_zero_left]

/-- For every $h \in A(z)$, $\mathcal{R}(z) \le \|F(z) + h\|$. -/
theorem residual_le_norm_add_of_mem {F : H → H} {A : H → Set H} {z h : H} (hh : h ∈ A z) :
    residual F A z ≤ ‖F z + h‖ := by
  have hmem : F z + h ∈ inclusionOp F A z := mem_inclusionOp_iff.mpr ⟨h, hh, rfl⟩
  simpa only [residual_def, dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hmem

/-- For every $h \in A(z)$, $\mathcal{R}(z)^2 \le \|F(z) + h\|^2$. -/
theorem residual_sq_le_norm_add_sq_of_mem {F : H → H} {A : H → Set H} {z h : H} (hh : h ∈ A z) :
    residual F A z ^ 2 ≤ ‖F z + h‖ ^ 2 := by
  have hle := residual_le_norm_add_of_mem (F := F) hh
  have hnn := residual_nonneg F A z
  nlinarith

/-- Equation case ($A = 0$): $\mathcal{R}(z) = \|F(z)\|$. -/
@[simp, grind =]
theorem residual_ofFun_zero (F : H → H) (z : H) :
    residual F (MonotoneOperator.ofFun (0 : H → H)) z = ‖F z‖ := by
  rw [residual_def, inclusionOp_ofFun_zero, MonotoneOperator.ofFun_def, Metric.infDist_singleton,
    dist_zero_left]

/-- Equation case ($A = 0$): `edistResidual F (MonotoneOperator.ofFun 0) z = ENNReal.ofReal ‖F z‖`.
-/
@[simp, grind =]
theorem edistResidual_ofFun_zero (F : H → H) (z : H) :
    edistResidual F (MonotoneOperator.ofFun (0 : H → H)) z = ENNReal.ofReal ‖F z‖ := by
  rw [edistResidual_def, inclusionOp_ofFun_zero, MonotoneOperator.ofFun_def,
    Metric.infEDist_singleton, edist_dist, dist_zero_left]

end ResidualMetric

section ResidualHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Attainment of the residual via the nearest-point projection onto $A(z)$: when $A$ is maximally
monotone and $A(z)$ is nonempty, $\mathcal{R}(z) = \|F(z) + P_{A(z)}(-F(z))\|$. -/
theorem residual_eq_norm_add_nearestPointProj {F : H → H} {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {z : H} (hz : (A z).Nonempty) :
    residual F A z = ‖F z + Metric.nearestPointProj (A z) (-F z)‖ := by
  have hunp : -F z ∈ Metric.unpSet (A z) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hz (hA.isClosed_apply z) (hA.convex_apply z)]
    trivial
  have hdist : dist (-F z) (Metric.nearestPointProj (A z) (-F z)) =
      Metric.infDist (-F z) (A z) :=
    Metric.dist_nearestPointProj_of_mem_unpSet hunp
  have hiso : Isometry (fun h : H ↦ F z + h) := Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq_norm, add_sub_add_left_eq_sub]
  have himg : (fun h : H ↦ F z + h) '' A z = inclusionOp F A z := by
    ext w; simp only [Set.mem_image, mem_inclusionOp_iff]
  have hinf : Metric.infDist (0 : H) (inclusionOp F A z) = Metric.infDist (-F z) (A z) := by
    rw [← himg, ← Metric.infDist_image (x := (-F z)) hiso, add_neg_cancel]
  rw [residual_def, hinf, ← hdist, dist_eq_norm,
    show -F z - Metric.nearestPointProj (A z) (-F z) =
      -(F z + Metric.nearestPointProj (A z) (-F z)) by abel,
    norm_neg]

/-- Zero-residual characterization: for maximally monotone $A$, $\mathcal{R}(z) = 0$ and
$A(z) \neq \varnothing$ if and only if $z \in \mathrm{zer}(F + A)$. -/
theorem residual_eq_zero_and_nonempty_iff {F : H → H} {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {z : H} :
    residual F A z = 0 ∧ (A z).Nonempty ↔ z ∈ MonotoneOperator.zeroSet (inclusionOp F A) := by
  constructor
  · rintro ⟨hres, hz⟩
    rw [residual_eq_norm_add_nearestPointProj hA hz, norm_eq_zero] at hres
    exact mem_zeroSet_inclusionOp_iff.mpr ⟨Metric.nearestPointProj (A z) (-F z),
      hA.nearestPointProj_apply_mem hz (-F z), hres⟩
  · intro hz
    rw [mem_zeroSet_inclusionOp_iff] at hz
    obtain ⟨h, hh, hadd⟩ := hz
    refine ⟨?_, ⟨h, hh⟩⟩
    rw [residual_def]
    exact Metric.infDist_zero_of_mem (mem_inclusionOp_iff.mpr ⟨h, hh, hadd⟩)

private lemma surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x =
    (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]
  rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma norm_yosidaApprox_le_of_mem {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) {γ : ℝ} (hγ : 0 < γ) {z w : H} (hw : w ∈ B z) :
    ‖MonotoneOperator.yosidaApprox B γ z‖ ≤ ‖w‖ := by
  have hmono := hB.isSetMonotone (MonotoneOperator.yosidaApprox_mem_resolvent hB hγ z) hw
  have hpx : MonotoneOperator.resolvent B γ z - z =
      -(γ • MonotoneOperator.yosidaApprox B γ z) := by
    rw [MonotoneOperator.yosidaApprox_apply, smul_inv_smul₀ hγ.ne']; abel
  rw [hpx, inner_neg_left, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq, neg_nonneg] at hmono
  have hsq : ‖MonotoneOperator.yosidaApprox B γ z‖ ^ 2 ≤
      ⟪MonotoneOperator.yosidaApprox B γ z, w⟫_ℝ := by
    linarith [nonpos_of_mul_nonpos_right hmono hγ]
  have hcs := hsq.trans (real_inner_le_norm (MonotoneOperator.yosidaApprox B γ z) w)
  rcases eq_or_lt_of_le (norm_nonneg (MonotoneOperator.yosidaApprox B γ z)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg w
  · nlinarith

/-- Yosida supremum representation of `edistResidual`: for any map $F : H \to H$ and maximally
monotone $A$ on a real Hilbert space (without separability), `edistResidual F A z` is the
countable supremum of the norms of the shifted Yosida approximations at steps
$\gamma_n = (n + 1)^{-1}$. -/
theorem edistResidual_eq_iSup_yosidaApprox {F : H → H} {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (z : H) :
    edistResidual F A z = ⨆ n : ℕ, ENNReal.ofReal
      ‖(n + 1 : ℝ) • (z - MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹
        (z - (n + 1 : ℝ)⁻¹ • F z))‖ := by
  let B : H → Set H := MonotoneOperator.shiftValOp A (F z)
  have hB : MonotoneOperator.IsMaximalMonotone B := hA.shiftValOp (F z)
  have hBz : B z = inclusionOp F A z := by
    ext w
    simp only [B, MonotoneOperator.mem_shiftValOp_iff, mem_inclusionOp_iff]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, hv, (add_comm v (F z)).symm.trans h⟩,
      fun ⟨v, hv, h⟩ ↦ ⟨v, hv, (add_comm (F z) v).symm.trans h⟩⟩
  have hstep : ∀ n : ℕ,
      (n + 1 : ℝ) • (z - MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹ (z - (n + 1 : ℝ)⁻¹ • F z)) =
        MonotoneOperator.yosidaApprox B (n + 1 : ℝ)⁻¹ z := fun n ↦ by
    have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    rw [MonotoneOperator.yosidaApprox_apply, inv_inv,
      hA.resolvent_shiftValOp (F z) hpos z]
  simp_rw [hstep]
  rcases (A z).eq_empty_or_nonempty with hAz_empty | hAz_ne
  · rw [edistResidual_eq_top_of_empty hAz_empty]
    symm
    by_contra hne_top
    set S : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal ‖MonotoneOperator.yosidaApprox B (n + 1 : ℝ)⁻¹ z‖
    set M : ℝ := S.toReal
    have hbd : ∀ n : ℕ, ‖MonotoneOperator.yosidaApprox B (n + 1 : ℝ)⁻¹ z‖ ≤ M := fun n ↦ by
      have hle : ENNReal.ofReal ‖MonotoneOperator.yosidaApprox B (n + 1 : ℝ)⁻¹ z‖ ≤
          ENNReal.ofReal M := by
        rw [ENNReal.ofReal_toReal hne_top]
        exact le_iSup (fun m : ℕ ↦
          ENNReal.ofReal ‖MonotoneOperator.yosidaApprox B (m + 1 : ℝ)⁻¹ z‖) n
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
    let γ : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    let u : ℕ → H := fun n ↦ MonotoneOperator.yosidaApprox B (γ n) z
    let y : ℕ → H := fun n ↦ MonotoneOperator.resolvent B (γ n) z
    have hy_tendsto : Tendsto y atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound : ∀ n : ℕ, ‖y n - z‖ ≤ M / (n + 1 : ℝ) := fun n ↦ by
        have hy_sub : y n - z = -(γ n • u n) := by
          have hγ_ne : γ n ≠ 0 := (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)).ne'
          dsimp only [y, u]
          rw [MonotoneOperator.yosidaApprox_apply, smul_inv_smul₀ hγ_ne]; abel
        rw [hy_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hbd n) (inv_nonneg.mpr (by positivity))
      have hzero : Tendsto (fun n : ℕ ↦ M / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero
    have hu_mem : ∀ n : ℕ, u n - F z ∈ A (y n) := fun n ↦ by
      have hγ_pos : 0 < γ n := inv_pos.mpr (by positivity)
      exact (MonotoneOperator.mem_shiftValOp_iff_sub).mp
        (MonotoneOperator.yosidaApprox_mem_resolvent hB hγ_pos z)
    have hcomp : IsCompact
        (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) (M + ‖F z‖))) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_hilbert
        Metric.isBounded_closedBall
    have hball : ∀ n : ℕ, u n - F z ∈ Metric.closedBall (0 : H) (M + ‖F z‖) := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [norm_sub_le (u n) (F z), hbd n]
    obtain ⟨w₀, φ, hφ, hw₀_lim⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hball
    have hw₀_mem : w₀ ∈ A z := hA.mem_of_tendsto_of_tendsto_toWeakSpace
      (hy_tendsto.comp hφ.tendsto_atTop) hw₀_lim (fun k ↦ hu_mem (φ k))
    rw [hAz_empty] at hw₀_mem
    exact hw₀_mem
  · have hBz_ne : (B z).Nonempty := hBz ▸ inclusionOp_nonempty_of_nonempty hAz_ne
    let u₀ : H := Metric.nearestPointProj (B z) 0
    have hu₀_mem : u₀ ∈ B z := hB.nearestPointProj_apply_mem hBz_ne 0
    have hu₀_norm : ‖u₀‖ = residual F A z := by
      have hunp : (0 : H) ∈ Metric.unpSet (B z) := by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex hBz_ne (hB.isClosed_apply z)
          (hB.convex_apply z)]
        trivial
      have hdist := Metric.dist_nearestPointProj_of_mem_unpSet hunp
      rw [dist_zero_left] at hdist
      rw [hdist, residual_def, hBz]
    rw [edistResidual_eq_ofReal_residual hAz_ne, ← hu₀_norm]
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
    · have hγ_lim : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_inv_atTop_nhdsGT_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hyos_lim : Tendsto (fun n : ℕ ↦ MonotoneOperator.yosidaApprox B (n + 1 : ℝ)⁻¹ z)
          atTop (𝓝 u₀) :=
        (hB.tendsto_yosidaApprox_nhdsGT_zero hBz_ne).comp hγ_lim
      have hofReal_lim : Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal ‖MonotoneOperator.yosidaApprox B (n + 1 : ℝ)⁻¹ z‖)
          atTop (𝓝 (ENNReal.ofReal ‖u₀‖)) :=
        (ENNReal.continuous_ofReal.comp continuous_norm).tendsto u₀ |>.comp hyos_lim
      exact le_of_tendsto hofReal_lim (Eventually.of_forall fun n ↦
        le_iSup (fun m : ℕ ↦
          ENNReal.ofReal ‖MonotoneOperator.yosidaApprox B (m + 1 : ℝ)⁻¹ z‖) n)
    · exact norm_yosidaApprox_le_of_mem hB (inv_pos.mpr (by positivity)) hu₀_mem

/-- For continuous $F$ and maximally monotone $A$, `edistResidual F A` is Borel measurable on any
real Hilbert space (without assuming separability). -/
theorem measurable_edistResidual [MeasurableSpace H] [BorelSpace H] {F : H → H} {A : H → Set H}
    (hF : Continuous F) (hA : MonotoneOperator.IsMaximalMonotone A) :
    Measurable (edistResidual F A) := by
  have heq : edistResidual F A = fun z : H ↦ ⨆ n : ℕ, ENNReal.ofReal
      ‖(n + 1 : ℝ) • (z - MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹
        (z - (n + 1 : ℝ)⁻¹ • F z))‖ :=
    funext (edistResidual_eq_iSup_yosidaApprox hA)
  rw [heq]
  refine Measurable.iSup fun n ↦ ?_
  have hγ : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hres_cont : Continuous (MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.continuous
  have hterm_cont : Continuous (fun z : H ↦ ENNReal.ofReal
      ‖(n + 1 : ℝ) • (z - MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹
        (z - (n + 1 : ℝ)⁻¹ • F z))‖) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_const_smul (n + 1 : ℝ)).comp
        (continuous_id.sub (hres_cont.comp
          (continuous_id.sub ((continuous_const_smul _).comp hF))))).norm)
  exact hterm_cont.measurable

/-- For continuous $F$ and maximally monotone $A$, `residual F A` is Borel measurable on any real
Hilbert space (without assuming separability). -/
theorem measurable_residual [MeasurableSpace H] [BorelSpace H] {F : H → H} {A : H → Set H}
    (hF : Continuous F) (hA : MonotoneOperator.IsMaximalMonotone A) :
    Measurable (residual F A) :=
  (measurable_edistResidual hF hA).ennreal_toReal

/-- For continuous $F$ and maximally monotone $A$, `residual F A` is strongly measurable on any
real Hilbert space (without assuming separability). -/
theorem stronglyMeasurable_residual [MeasurableSpace H] [BorelSpace H] {F : H → H} {A : H → Set H}
    (hF : Continuous F) (hA : MonotoneOperator.IsMaximalMonotone A) :
    StronglyMeasurable (residual F A) :=
  (measurable_residual hF hA).stronglyMeasurable

end ResidualHilbert

end InclusionAndResidual

/-! ### Problem and Stochastic Oracle Assumptions -/

section Assumptions

section ProblemAssumption

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotone $L$-Lipschitz inclusion assumption: $0 < L$, $0 < D$, $F$ is monotone and
$L$-Lipschitz, $A$ is maximally monotone, $z_\star \in \mathrm{zer}(F + A)$, and
$\|z_0 - z_\star\| \le D$. -/
def IsMonotoneLipschitzInclusion (F : H → H) (A : H → Set H) (z₀ zStar : H) (L D : ℝ) : Prop :=
  0 < L ∧ 0 < D ∧ IsMonotoneOperator F ∧ LipschitzWith L.toNNReal F ∧
    MonotoneOperator.IsMaximalMonotone A ∧
    zStar ∈ MonotoneOperator.zeroSet (inclusionOp F A) ∧ ‖z₀ - zStar‖ ≤ D

/-- Definitional unfolding of `IsMonotoneLipschitzInclusion`. -/
theorem isMonotoneLipschitzInclusion_def (F : H → H) (A : H → Set H) (z₀ zStar : H) (L D : ℝ) :
    IsMonotoneLipschitzInclusion F A z₀ zStar L D ↔
      0 < L ∧ 0 < D ∧ IsMonotoneOperator F ∧ LipschitzWith L.toNNReal F ∧
        MonotoneOperator.IsMaximalMonotone A ∧
        zStar ∈ MonotoneOperator.zeroSet (inclusionOp F A) ∧ ‖z₀ - zStar‖ ≤ D :=
  Iff.rfl

/-- Unfolding characterization of `IsMonotoneLipschitzInclusion`. -/
@[grind =]
theorem isMonotoneLipschitzInclusion_iff {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ} :
    IsMonotoneLipschitzInclusion F A z₀ zStar L D ↔
      0 < L ∧ 0 < D ∧ IsMonotoneOperator F ∧ LipschitzWith L.toNNReal F ∧
        MonotoneOperator.IsMaximalMonotone A ∧
        zStar ∈ MonotoneOperator.zeroSet (inclusionOp F A) ∧ ‖z₀ - zStar‖ ≤ D :=
  Iff.rfl

/-- $L$-Lipschitz bound $\|F(x) - F(y)\| \le L \|x - y\|$ from `IsMonotoneLipschitzInclusion`. -/
theorem IsMonotoneLipschitzInclusion.norm_sub_le {F : H → H} {A : H → Set H} {z₀ zStar : H}
    {L D : ℝ} (h : IsMonotoneLipschitzInclusion F A z₀ zStar L D) (x y : H) :
    ‖F x - F y‖ ≤ L * ‖x - y‖ := by
  have hlip := h.2.2.2.1.dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L h.1.le] at hlip

/-- Continuity of $F$ from `IsMonotoneLipschitzInclusion`. -/
theorem IsMonotoneLipschitzInclusion.continuous_F {F : H → H} {A : H → Set H} {z₀ zStar : H}
    {L D : ℝ} (h : IsMonotoneLipschitzInclusion F A z₀ zStar L D) : Continuous F :=
  h.2.2.2.1.continuous

/-- Maximal monotonicity of the composite operator $F + A$ from `IsMonotoneLipschitzInclusion`. -/
theorem IsMonotoneLipschitzInclusion.isMaximalMonotone_inclusionOp [CompleteSpace H] {F : H → H}
    {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (h : IsMonotoneLipschitzInclusion F A z₀ zStar L D) :
    MonotoneOperator.IsMaximalMonotone (inclusionOp F A) := by
  rw [inclusionOp_def, MonotoneOperator.opAdd_comm]
  exact h.2.2.2.2.1.add_ofFun_of_lipschitzWith h.2.2.1 h.2.2.2.1

end ProblemAssumption

section OracleDefs

/-- Stochastic oracle noise $\delta_\xi(z) := F_\xi(z) - F(z)$. -/
def oracleNoise {Ξ H : Type*} [Sub H] (F : H → H) (Fξ : Ξ → H → H) (ξ : Ξ) (z : H) : H :=
  Fξ ξ z - F z

/-- Definitional unfolding of `oracleNoise`. -/
theorem oracleNoise_def {Ξ H : Type*} [Sub H] (F : H → H) (Fξ : Ξ → H → H) (ξ : Ξ) (z : H) :
    oracleNoise F Fξ ξ z = Fξ ξ z - F z := rfl

/-- Pointwise evaluation formula for `oracleNoise`. -/
@[simp, grind =]
theorem oracleNoise_apply {Ξ H : Type*} [Sub H] (F : H → H) (Fξ : Ξ → H → H) (ξ : Ξ) (z : H) :
    oracleNoise F Fξ ξ z = Fξ ξ z - F z := rfl

/-- Additive decomposition $F_\xi(z) = F(z) + \delta_\xi(z)$. -/
theorem oracle_eq_add_oracleNoise {Ξ H : Type*} [AddCommGroup H] (F : H → H) (Fξ : Ξ → H → H)
    (ξ : Ξ) (z : H) : Fξ ξ z = F z + oracleNoise F Fξ ξ z := by
  rw [oracleNoise_apply]; abel

/-- Separable-slice joint strong measurability: on every separable subset $S \subseteq H$ equipped
with its Borel $\sigma$-algebra, $( \xi, x ) \mapsto g(\xi, x)$ is jointly strongly measurable
with respect to the product $\sigma$-algebra on $\Xi \times S$. This requires neither
second-countability nor an ambient measurable space on $H$. -/
def IsSeparablyJointlyStronglyMeasurable {Ξ H E : Type*} [mΞ : MeasurableSpace Ξ]
    [TopologicalSpace H] [TopologicalSpace E] (g : Ξ → H → E) : Prop :=
  ∀ S : Set H, TopologicalSpace.IsSeparable S →
    @StronglyMeasurable (Ξ × S) E _ (mΞ.prod (borel S)) (fun p ↦ g p.1 p.2.1)

/-- Second-countable Borel constructor for `IsSeparablyJointlyStronglyMeasurable`. -/
theorem stronglyMeasurable_uncurry_on_separable_of_secondCountable {Ξ H : Type*}
    [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {Fξ : Ξ → H → H}
    (hmeas : Measurable (Function.uncurry Fξ)) :
    IsSeparablyJointlyStronglyMeasurable Fξ := by
  intro S _
  have hborel : borel (S : Set H) = Subtype.instMeasurableSpace :=
    (Subtype.borelSpace (· ∈ S)).measurable_eq.symm
  change @StronglyMeasurable (Ξ × S) H _ (mΞ.prod (borel S)) (fun p ↦ Fξ p.1 p.2.1)
  rw [hborel]
  exact (hmeas.comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).stronglyMeasurable

/-- Carathéodory constructor for `IsSeparablyJointlyStronglyMeasurable` on an arbitrary normed
space $H$ (requiring no ambient `[MeasurableSpace H]` or separability of $H$). -/
theorem stronglyMeasurable_uncurry_on_separable_of_continuous_right {Ξ H : Type*}
    [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H] {Fξ : Ξ → H → H}
    (hcont : ∀ ξ : Ξ, Continuous (Fξ ξ))
    (hmeas : ∀ z : H, StronglyMeasurable (fun ξ ↦ Fξ ξ z)) :
    IsSeparablyJointlyStronglyMeasurable Fξ := by
  intro S hS_sep
  let _ : MeasurableSpace S := borel S
  have hS_borel : BorelSpace S := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  change StronglyMeasurable (fun p : Ξ × S ↦ Fξ p.1 p.2.1)
  rcases isEmpty_or_nonempty S with hS_empty | hS_ne
  · exact StronglyMeasurable.of_subsingleton_dom
  · obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq S
    classical
    have hex : ∀ (n : ℕ) (x : S), ∃ k : ℕ, dist x (d k) < (n + 1 : ℝ)⁻¹ := fun n x ↦ by
      obtain ⟨b, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hd_dense.closure_eq ▸ mem_univ x)
        (n + 1 : ℝ)⁻¹ (inv_pos.mpr (by positivity))
      exact ⟨k, hk⟩
    let φ : ℕ → S → ℕ := fun n x ↦ Nat.find (hex n x)
    have hφ_meas : ∀ n : ℕ, Measurable (φ n) := fun n ↦ by
      refine measurable_to_countable' fun k ↦ ?_
      have heq : φ n ⁻¹' {k} = {x : S | dist x (d k) < (n + 1 : ℝ)⁻¹} \
          ⋃ j < k, {x : S | dist x (d j) < (n + 1 : ℝ)⁻¹} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq, mem_iUnion,
          exists_prop, φ, Nat.find_eq_iff, not_exists, not_and]
      rw [heq]
      refine (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.diff
        (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ ?_)
      exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
    let g_n : ℕ → Ξ × S → H := fun n p ↦ Fξ p.1 (d (φ n p.2)).1
    have hg_n_sm : ∀ n : ℕ, StronglyMeasurable (g_n n) := fun n ↦ by
      let g_nM : ℕ → Ξ × S → H := fun M p ↦
        ∑ k ∈ Finset.range (M + 1), if φ n p.2 = k then Fξ p.1 (d k).1 else 0
      have hg_nM_sm : ∀ M : ℕ, StronglyMeasurable (g_nM M) := fun M ↦ by
        refine Finset.stronglyMeasurable_fun_sum (Finset.range (M + 1)) fun k _ ↦ ?_
        have hset : MeasurableSet {p : Ξ × S | φ n p.2 = k} :=
          (hφ_meas n (measurableSet_singleton k)).preimage measurable_snd
        exact StronglyMeasurable.ite hset
          ((hmeas (d k).1).comp_measurable measurable_fst) stronglyMeasurable_const
      refine stronglyMeasurable_of_tendsto atTop hg_nM_sm (tendsto_pi_nhds.mpr fun p ↦ ?_)
      refine tendsto_atTop_of_eventually_const (i₀ := φ n p.2) fun M hM ↦ ?_
      dsimp only [g_nM, g_n]
      rw [Finset.sum_eq_single (φ n p.2)]
      · simp
      · intro b _ hne; simp [hne.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hM)))
    have hlim : Tendsto g_n atTop (𝓝 (fun p : Ξ × S ↦ Fξ p.1 p.2.1)) := by
      refine tendsto_pi_nhds.mpr fun p ↦ ?_
      have hd_lim : Tendsto (fun n : ℕ ↦ (d (φ n p.2)).1) atTop (𝓝 p.2.1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0))
        have hdist := Nat.find_spec (hex n p.2)
        rw [Subtype.dist_eq, dist_comm, dist_eq_norm] at hdist
        rw [one_div]
        exact hdist.le
      exact (hcont p.1).continuousAt.tendsto.comp hd_lim
    exact stronglyMeasurable_of_tendsto atTop hg_n_sm hlim

/-- Subtracting a continuous deterministic map $F$ preserves
`IsSeparablyJointlyStronglyMeasurable`. -/
theorem IsSeparablyJointlyStronglyMeasurable.sub_right_of_continuous {Ξ H : Type*}
    [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H] {F : H → H} {Fξ : Ξ → H → H}
    (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ) (hF : Continuous F) :
    IsSeparablyJointlyStronglyMeasurable (oracleNoise F Fξ) := by
  intro S hS_sep
  let _ : MeasurableSpace S := borel S
  have hS_borel : BorelSpace S := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  change StronglyMeasurable (fun p : Ξ × S ↦ oracleNoise F Fξ p.1 p.2.1)
  have hF_S : StronglyMeasurable (fun x : S ↦ F x.1) :=
    (hF.comp continuous_subtype_val).stronglyMeasurable
  have hF_prod : StronglyMeasurable (fun p : Ξ × S ↦ F p.2.1) :=
    hF_S.comp_measurable measurable_snd
  have hFξ_S : StronglyMeasurable (fun p : Ξ × S ↦ Fξ p.1 p.2.1) := hFξ S hS_sep
  exact hFξ_S.sub hF_prod

end OracleDefs

section StochasticOracleDefs

section Unbiased

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Unbiased and variance-bounded stochastic oracle assumption: $\sigma \ge 0$, separable-slice
joint strong measurability of $F_\xi$, and for every $z \in H$, $\delta_\xi(z) \in L^2(P_\xi)$,
$\mathbb{E}[\delta_\xi(z)] = 0$, and $\mathbb{E}\|\delta_\xi(z)\|^2 \le \sigma^2$. -/
def IsUnbiasedBoundedOracle (Pξ : Measure Ξ)
    (F : H → H) (Fξ : Ξ → H → H) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    IsSeparablyJointlyStronglyMeasurable Fξ ∧
    (∀ z : H, MemLp (fun ξ ↦ oracleNoise F Fξ ξ z) 2 Pξ) ∧
    (∀ z : H, ∫ ξ, oracleNoise F Fξ ξ z ∂Pξ = 0) ∧
    (∀ z : H, ∫ ξ, ‖oracleNoise F Fξ ξ z‖ ^ 2 ∂Pξ ≤ σ ^ 2)

/-- Definitional unfolding of `IsUnbiasedBoundedOracle`. -/
theorem isUnbiasedBoundedOracle_def (Pξ : Measure Ξ)
    (F : H → H) (Fξ : Ξ → H → H) (σ : ℝ) :
    IsUnbiasedBoundedOracle Pξ F Fξ σ ↔
      0 ≤ σ ∧ IsSeparablyJointlyStronglyMeasurable Fξ ∧
        (∀ z : H, MemLp (fun ξ ↦ oracleNoise F Fξ ξ z) 2 Pξ) ∧
        (∀ z : H, ∫ ξ, oracleNoise F Fξ ξ z ∂Pξ = 0) ∧
        (∀ z : H, ∫ ξ, ‖oracleNoise F Fξ ξ z‖ ^ 2 ∂Pξ ≤ σ ^ 2) :=
  Iff.rfl

/-- Unfolding characterization of `IsUnbiasedBoundedOracle`. -/
@[grind =]
theorem isUnbiasedBoundedOracle_iff {Pξ : Measure Ξ}
    {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ} :
    IsUnbiasedBoundedOracle Pξ F Fξ σ ↔
      0 ≤ σ ∧ IsSeparablyJointlyStronglyMeasurable Fξ ∧
        (∀ z : H, MemLp (fun ξ ↦ oracleNoise F Fξ ξ z) 2 Pξ) ∧
        (∀ z : H, ∫ ξ, oracleNoise F Fξ ξ z ∂Pξ = 0) ∧
        (∀ z : H, ∫ ξ, ‖oracleNoise F Fξ ξ z‖ ^ 2 ∂Pξ ≤ σ ^ 2) :=
  Iff.rfl

/-- Integrability of the stochastic noise $\delta_\xi(z)$ from `IsUnbiasedBoundedOracle`. -/
theorem IsUnbiasedBoundedOracle.integrable_oracleNoise {Pξ : Measure Ξ} [IsFiniteMeasure Pξ]
    {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ} (h : IsUnbiasedBoundedOracle Pξ F Fξ σ) (z : H) :
    Integrable (fun ξ ↦ oracleNoise F Fξ ξ z) Pξ :=
  (h.2.2.1 z).integrable one_le_two

end Unbiased

section NoiseLip

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H]

/-- Mean-square Lipschitz stochastic noise assumption: $L_\Delta \ge 0$ and
$\mathbb{E}\|\delta_\xi(x) - \delta_\xi(y)\|^2 \le L_\Delta^2 \|x - y\|^2$ for all $x, y \in H$.
-/
def IsMeanSquareLipschitzNoise (Pξ : Measure Ξ) (F : H → H) (Fξ : Ξ → H → H) (LΔ : ℝ) : Prop :=
  0 ≤ LΔ ∧ ∀ x y : H, ∫ ξ, ‖oracleNoise F Fξ ξ x - oracleNoise F Fξ ξ y‖ ^ 2 ∂Pξ ≤
    LΔ ^ 2 * ‖x - y‖ ^ 2

/-- Definitional unfolding of `IsMeanSquareLipschitzNoise`. -/
theorem isMeanSquareLipschitzNoise_def (Pξ : Measure Ξ) (F : H → H) (Fξ : Ξ → H → H) (LΔ : ℝ) :
    IsMeanSquareLipschitzNoise Pξ F Fξ LΔ ↔
      0 ≤ LΔ ∧ ∀ x y : H, ∫ ξ, ‖oracleNoise F Fξ ξ x - oracleNoise F Fξ ξ y‖ ^ 2 ∂Pξ ≤
        LΔ ^ 2 * ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Unfolding characterization of `IsMeanSquareLipschitzNoise`. -/
@[grind =]
theorem isMeanSquareLipschitzNoise_iff {Pξ : Measure Ξ} {F : H → H} {Fξ : Ξ → H → H} {LΔ : ℝ} :
    IsMeanSquareLipschitzNoise Pξ F Fξ LΔ ↔
      0 ≤ LΔ ∧ ∀ x y : H, ∫ ξ, ‖oracleNoise F Fξ ξ x - oracleNoise F Fξ ξ y‖ ^ 2 ∂Pξ ≤
        LΔ ^ 2 * ‖x - y‖ ^ 2 :=
  Iff.rfl

end NoiseLip

/-- Effective mean-square Lipschitz constant $\overline{L} := \sqrt{L^2 + L_\Delta^2}$. -/
noncomputable def effectiveLip (L LΔ : ℝ) : ℝ := Real.sqrt (L ^ 2 + LΔ ^ 2)

/-- Definitional unfolding of `effectiveLip`. -/
theorem effectiveLip_def (L LΔ : ℝ) : effectiveLip L LΔ = Real.sqrt (L ^ 2 + LΔ ^ 2) := rfl

/-- Nonnegativity of `effectiveLip`. -/
theorem effectiveLip_nonneg (L LΔ : ℝ) : 0 ≤ effectiveLip L LΔ := Real.sqrt_nonneg _

/-- Identity $\overline{L}^2 = L^2 + L_\Delta^2$. -/
theorem effectiveLip_sq (L LΔ : ℝ) : effectiveLip L LΔ ^ 2 = L ^ 2 + LΔ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Positivity of `effectiveLip L LΔ` when `0 < L`. -/
theorem effectiveLip_pos_of_pos_left {L : ℝ} (hL : 0 < L) (LΔ : ℝ) : 0 < effectiveLip L LΔ :=
  Real.sqrt_pos.mpr (by positivity)

section MeanSquareBounds

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Variance-bias identity for the stochastic oracle differences: under
`IsUnbiasedBoundedOracle`,
$\mathbb{E}\|F_\xi(x) - F_\xi(y)\|^2 = \|F(x) - F(y)\|^2 + \mathbb{E}\|\delta_\xi(x) -
\delta_\xi(y)\|^2$. -/
theorem integral_norm_oracle_sub_sq_eq {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ) (x y : H) :
    ∫ ξ, ‖Fξ ξ x - Fξ ξ y‖ ^ 2 ∂Pξ =
      ‖F x - F y‖ ^ 2 + ∫ ξ, ‖oracleNoise F Fξ ξ x - oracleNoise F Fξ ξ y‖ ^ 2 ∂Pξ := by
  let ΔF : H := F x - F y
  let Δδ : Ξ → H := fun ξ ↦ oracleNoise F Fξ ξ x - oracleNoise F Fξ ξ y
  have hΔδ_lp : MemLp Δδ 2 Pξ := (hor.2.2.1 x).sub (hor.2.2.1 y)
  have hΔδ_int : Integrable Δδ Pξ := hΔδ_lp.integrable one_le_two
  have hΔδ_sq : Integrable (fun ξ ↦ ‖Δδ ξ‖ ^ 2) Pξ :=
    (memLp_two_iff_integrable_sq_norm hΔδ_lp.aestronglyMeasurable).mp hΔδ_lp
  have hcross_int : Integrable (fun ξ ↦ 2 * ⟪ΔF, Δδ ξ⟫_ℝ) Pξ :=
    (hΔδ_int.const_inner ΔF).const_mul 2
  have hconst_int : Integrable (fun _ : Ξ ↦ ‖ΔF‖ ^ 2) Pξ := integrable_const _
  have hsum_int : Integrable (fun ξ ↦ ‖ΔF‖ ^ 2 + 2 * ⟪ΔF, Δδ ξ⟫_ℝ) Pξ :=
    hconst_int.add hcross_int
  have hexp : ∀ ξ : Ξ, ‖Fξ ξ x - Fξ ξ y‖ ^ 2 =
      (‖ΔF‖ ^ 2 + 2 * ⟪ΔF, Δδ ξ⟫_ℝ) + ‖Δδ ξ‖ ^ 2 := fun ξ ↦ by
    rw [show Fξ ξ x - Fξ ξ y = ΔF + Δδ ξ by simp only [ΔF, Δδ, oracleNoise_apply]; abel,
      norm_add_sq_real]
  simp_rw [hexp]
  rw [integral_add hsum_int hΔδ_sq, integral_add hconst_int hcross_int,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_inner hΔδ_int ΔF]
  have hΔδ_mean : ∫ ξ, Δδ ξ ∂Pξ = 0 := by
    change ∫ ξ, (oracleNoise F Fξ ξ x - oracleNoise F Fξ ξ y) ∂Pξ = 0
    rw [integral_sub (hor.integrable_oracleNoise x) (hor.integrable_oracleNoise y),
      hor.2.2.2.1 x, hor.2.2.2.1 y, sub_zero]
  rw [hΔδ_mean, inner_zero_right, mul_zero, add_zero]

/-- Mean-square Lipschitz bound for $F_\xi$: under `IsMonotoneLipschitzInclusion`,
`IsUnbiasedBoundedOracle`, and `IsMeanSquareLipschitzNoise`,
$\mathbb{E}\|F_\xi(x) - F_\xi(y)\|^2 \le \overline{L}^2 \|x - y\|^2$. -/
theorem integral_norm_oracle_sub_sq_le {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ LΔ : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ) (x y : H) :
    ∫ ξ, ‖Fξ ξ x - Fξ ξ y‖ ^ 2 ∂Pξ ≤ effectiveLip L LΔ ^ 2 * ‖x - y‖ ^ 2 := by
  rw [integral_norm_oracle_sub_sq_eq hor x y, effectiveLip_sq, add_mul]
  have hF : ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    have h1 := hprob.norm_sub_le x y
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y), hprob.1]
  exact add_le_add hF (hlip.2 x y)

end MeanSquareBounds

end StochasticOracleDefs

end Assumptions

/-! ### Independent-Seed Freezing and Conditional Expectation Lemmas -/

section Freezing

private lemma measurable_borel_of_stronglyMeasurable {Ω H : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace H] [TopologicalSpace.PseudoMetrizableSpace H] {Z : Ω → H}
    (hZ : StronglyMeasurable[m] Z) :
    @Measurable Ω H m (borel H) Z := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  exact hZ.measurable

private lemma measurable_rangeFactorization {Ω H : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace H] [TopologicalSpace.PseudoMetrizableSpace H] {Z : Ω → H}
    (hZ : StronglyMeasurable[m] Z) :
    @Measurable Ω (Set.range Z) m (borel (Set.range Z)) (Set.rangeFactorization Z) := by
  let _ : MeasurableSpace (Set.range Z) := borel (Set.range Z)
  rw [borel_comap]
  exact (measurable_borel_of_stronglyMeasurable hZ).subtype_mk

section ProductLaw

private lemma map_prod_restrict_eq_prod {Ω Ξ S : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {mΞ : MeasurableSpace Ξ} {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    (mS : MeasurableSpace S) {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Y : Ω → S} (hY : @Measurable Ω S m mS Y) {A : Set Ω} (hA : MeasurableSet[m] A) :
    @Measure.map Ω (Ξ × S) mΩ (mΞ.prod mS) (fun ω ↦ (ξ ω, Y ω)) (P.restrict A) =
      @Measure.prod Ξ S mΞ mS Pξ (@Measure.map Ω S mΩ mS Y (P.restrict A)) := by
  let _ : MeasurableSpace S := mS
  have hY_Ω : Measurable Y := hY.mono hm le_rfl
  have hpair_Ω : Measurable (fun ω ↦ (ξ ω, Y ω)) := hξ_meas.prodMk hY_Ω
  have hfin1 : IsFiniteMeasure (P.restrict A) := inferInstance
  have hfin2 : IsFiniteMeasure ((P.restrict A).map Y) :=
    Measure.isFiniteMeasure_map (P.restrict A) Y
  symm
  refine Measure.prod_eq fun B C hB hC ↦ ?_
  rw [Measure.map_apply hpair_Ω (hB.prod hC), Measure.restrict_apply (hpair_Ω (hB.prod hC)),
    Measure.map_apply hY_Ω hC, Measure.restrict_apply (hY_Ω hC), ← hξ_law,
    Measure.map_apply hξ_meas hB]
  have hind := ((ProbabilityTheory.Indep_iff _ _ P).mp hξ_indep) (A ∩ Y ⁻¹' C) (ξ ⁻¹' B)
    (hA.inter (hY hC)) ⟨B, hB, rfl⟩
  have heq_set : (fun ω ↦ (ξ ω, Y ω)) ⁻¹' (B ×ˢ C) ∩ A = (A ∩ Y ⁻¹' C) ∩ ξ ⁻¹' B := by
    ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
  have heq_right : Y ⁻¹' C ∩ A = A ∩ Y ⁻¹' C := Set.inter_comm _ _
  rw [heq_set, hind, heq_right, mul_comm]

private lemma map_prod_rangeFactorization_eq_prod {Ω Ξ H : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {mΞ : MeasurableSpace Ξ} {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [TopologicalSpace H] [TopologicalSpace.PseudoMetrizableSpace H]
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) {A : Set Ω} (hA : MeasurableSet[m] A) :
    @Measure.map Ω (Ξ × Set.range Z) mΩ (mΞ.prod (borel (Set.range Z)))
        (fun ω ↦ (ξ ω, Set.rangeFactorization Z ω)) (P.restrict A) =
      @Measure.prod Ξ (Set.range Z) mΞ (borel (Set.range Z)) Pξ
        (@Measure.map Ω (Set.range Z) mΩ (borel (Set.range Z))
          (Set.rangeFactorization Z) (P.restrict A)) :=
  map_prod_restrict_eq_prod hm (borel (Set.range Z)) hξ_meas hξ_law hξ_indep
    (measurable_rangeFactorization hZ) hA

end ProductLaw

section EvalMeasurable

variable {Ω Ξ H : Type*} [mΞ : MeasurableSpace Ξ] [TopologicalSpace H]
  [TopologicalSpace.PseudoMetrizableSpace H]

/-- Evaluating a separably jointly strongly measurable oracle $F_\xi$ at an $m'$-measurable seed
$\xi$ and an $m'$-strongly measurable point $Z$ produces an $m'$-strongly measurable random vector.
-/
theorem stronglyMeasurable_eval_oracle {m' : MeasurableSpace Ω} {Fξ : Ξ → H → H}
    (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ) {ξ : Ω → Ξ} (hξ : Measurable[m'] ξ)
    {Z : Ω → H} (hZ : StronglyMeasurable[m'] Z) :
    StronglyMeasurable[m'] (fun ω ↦ Fξ (ξ ω) (Z ω)) := by
  let _ : MeasurableSpace (Set.range Z) := borel (Set.range Z)
  have hpair_meas : @Measurable Ω (Ξ × Set.range Z) m' (mΞ.prod (borel (Set.range Z)))
      (fun ω ↦ (ξ ω, Set.rangeFactorization Z ω)) :=
    hξ.prodMk (measurable_rangeFactorization hZ)
  exact (hFξ (Set.range Z) hZ.isSeparable_range).comp_measurable hpair_meas

end EvalMeasurable

section NormedFreezing

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ξ H : Type*} [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- $L^2(P)$ integrability of $\delta_\xi(Z)$ when $\xi$ is independent of $m$ with law $P_\xi$
and $Z$ is $m$-strongly measurable. -/
theorem memLp_oracleNoise_comp (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) :
    MemLp (fun ω ↦ oracleNoise F Fξ (ξ ω) (Z ω)) 2 P := by
  have hFξ_sm : StronglyMeasurable (fun ω ↦ Fξ (ξ ω) (Z ω)) :=
    stronglyMeasurable_eval_oracle hor.2.1 hξ_meas (hZ.mono hm)
  have hδ_sm : StronglyMeasurable (fun ω ↦ oracleNoise F Fξ (ξ ω) (Z ω)) :=
    hFξ_sm.sub (hF.comp_stronglyMeasurable (hZ.mono hm))
  rw [memLp_two_iff_integrable_sq_norm hδ_sm.aestronglyMeasurable]
  refine ⟨(hδ_sm.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let S : Set H := Set.range Z
  let _ : MeasurableSpace S := borel S
  have hZS_meas := measurable_rangeFactorization hZ
  have hmap := map_prod_rangeFactorization_eq_prod hm hξ_meas hξ_law hξ_indep hZ MeasurableSet.univ
  rw [Measure.restrict_univ] at hmap
  have hg_sm : @StronglyMeasurable (Ξ × S) H _ (mΞ.prod (borel S))
      (fun p ↦ oracleNoise F Fξ p.1 p.2.1) :=
    hor.2.1.sub_right_of_continuous hF S hZ.isSeparable_range
  let h : Ξ × S → ℝ≥0∞ := fun p ↦ ‖‖oracleNoise F Fξ p.1 p.2.1‖ ^ 2‖ₑ
  have hh_meas : @Measurable (Ξ × S) ℝ≥0∞ (mΞ.prod (borel S)) _ h :=
    (hg_sm.norm.pow 2).eNorm
  have hpair_Ω : @Measurable Ω (Ξ × S) mΩ (mΞ.prod (borel S))
      (fun ω ↦ (ξ ω, Set.rangeFactorization Z ω)) :=
    hξ_meas.prodMk (hZS_meas.mono hm le_rfl)
  have hlin : ∫⁻ ω, ‖‖oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2‖ₑ ∂P =
      ∫⁻ p, h p ∂(Pξ.prod (Measure.map (Set.rangeFactorization Z) P)) := by
    rw [← hmap, lintegral_map hh_meas hpair_Ω]
    rfl
  rw [hlin, lintegral_prod_symm _ hh_meas.aemeasurable]
  have hinner : ∀ y : S, ∫⁻ x, h (x, y) ∂Pξ ≤ ENNReal.ofReal (σ ^ 2) := fun y ↦ by
    have hy_memLp := hor.2.2.1 y.1
    have hy_sq_int : Integrable (fun x ↦ ‖oracleNoise F Fξ x y.1‖ ^ 2) Pξ :=
      (memLp_two_iff_integrable_sq_norm hy_memLp.aestronglyMeasurable).mp hy_memLp
    have heq_h : ∀ x : Ξ, h (x, y) = ENNReal.ofReal (‖oracleNoise F Fξ x y.1‖ ^ 2) := fun x ↦ by
      simp only [h, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (sq_nonneg ‖oracleNoise F Fξ x y.1‖)]
    simp_rw [heq_h]
    rw [← ofReal_integral_eq_lintegral_ofReal hy_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hor.2.2.2.2 y.1)
  have houter : ∫⁻ y : S, ∫⁻ x, h (x, y) ∂Pξ ∂Measure.map (Set.rangeFactorization Z) P ≤
      ENNReal.ofReal (σ ^ 2) := by
    calc
      ∫⁻ y : S, ∫⁻ x, h (x, y) ∂Pξ ∂Measure.map (Set.rangeFactorization Z) P
          ≤ ∫⁻ _ : S, ENNReal.ofReal (σ ^ 2) ∂Measure.map (Set.rangeFactorization Z) P :=
            lintegral_mono hinner
      _ = ENNReal.ofReal (σ ^ 2) * Measure.map (Set.rangeFactorization Z) P Set.univ := by
            rw [lintegral_const]
      _ = ENNReal.ofReal (σ ^ 2) := by
            rw [Measure.map_apply (hZS_meas.mono hm le_rfl) MeasurableSet.univ, preimage_univ,
              measure_univ, mul_one]
  exact houter.trans_lt ENNReal.ofReal_lt_top

end NormedFreezing

section CondExpFreezing

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ξ H : Type*} [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]

/-- Conditional unbiasedness: if $\xi$ is independent of $m$ with law $P_\xi$ and $Z$ is
$m$-strongly measurable, then $P[\delta_\xi(Z) \mid m] = 0$ almost surely. -/
theorem condExp_oracleNoise_comp_ae_eq_zero (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) :
    P[fun ω ↦ oracleNoise F Fξ (ξ ω) (Z ω) | m] =ᵐ[P] 0 := by
  have hδ_int : Integrable (fun ω ↦ oracleNoise F Fξ (ξ ω) (Z ω)) P :=
    (memLp_oracleNoise_comp hm hF hor hξ_meas hξ_law hξ_indep hZ).integrable one_le_two
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hδ_int (fun _ _ _ ↦ integrableOn_zero) ?_
    stronglyMeasurable_zero.aestronglyMeasurable
  intro A hA _
  simp only [Pi.zero_apply, integral_zero]
  let S : Set H := Set.range Z
  let _ : MeasurableSpace S := borel S
  have hmap := map_prod_rangeFactorization_eq_prod hm hξ_meas hξ_law hξ_indep hZ hA
  have hg_sm : @StronglyMeasurable (Ξ × S) H _ (mΞ.prod (borel S))
      (fun p ↦ oracleNoise F Fξ p.1 p.2.1) :=
    hor.2.1.sub_right_of_continuous hF S hZ.isSeparable_range
  have hpair_Ω : @Measurable Ω (Ξ × S) mΩ (mΞ.prod (borel S))
      (fun ω ↦ (ξ ω, Set.rangeFactorization Z ω)) :=
    hξ_meas.prodMk ((measurable_rangeFactorization hZ).mono hm le_rfl)
  have hg_int_map : Integrable (fun p : Ξ × S ↦ oracleNoise F Fξ p.1 p.2.1)
      (Pξ.prod (Measure.map (Set.rangeFactorization Z) (P.restrict A))) := by
    rw [← hmap, integrable_map_measure hg_sm.aestronglyMeasurable hpair_Ω.aemeasurable]
    exact hδ_int.restrict
  have hset : ∫ ω in A, oracleNoise F Fξ (ξ ω) (Z ω) ∂P =
      ∫ p : Ξ × S, oracleNoise F Fξ p.1 p.2.1
        ∂(Pξ.prod (Measure.map (Set.rangeFactorization Z) (P.restrict A))) := by
    rw [← hmap, integral_map_of_stronglyMeasurable hpair_Ω hg_sm]
    rfl
  rw [hset, integral_prod_symm _ hg_int_map]
  simp_rw [hor.2.2.2.1, integral_zero]

/-- Unconditional zero expectation: $\mathbb{E}[\delta_\xi(Z)] = 0$. -/
theorem integral_oracleNoise_comp_eq_zero (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) :
    ∫ ω, oracleNoise F Fξ (ξ ω) (Z ω) ∂P = 0 := by
  rw [← integral_condExp hm]
  rw [integral_congr_ae (condExp_oracleNoise_comp_ae_eq_zero hm hF hor hξ_meas hξ_law hξ_indep hZ)]
  simp

end CondExpFreezing

section NormedCondExpFreezing

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ξ H : Type*} [mΞ : MeasurableSpace Ξ] [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [IsProbabilityMeasure P] in
private lemma ae_le_of_forall_setIntegral_le_sub (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f) (hg_sm : StronglyMeasurable[m] g)
    (hf_int : Integrable f P) (hg_int : Integrable g P)
    (hset : ∀ A : Set Ω, MeasurableSet[m] A → ∫ ω in A, f ω ∂P ≤ ∫ ω in A, g ω ∂P) :
    f ≤ᵐ[P] g := by
  have htrim : f ≤ᵐ[P.trim hm] g := by
    refine ae_le_of_forall_setIntegral_le (hf_int.trim hm hf_sm) (hg_int.trim hm hg_sm) ?_
    intro A hA _
    rw [← setIntegral_trim hm hf_sm hA, ← setIntegral_trim hm hg_sm hA]
    exact hset A hA
  exact ae_of_ae_trim hm htrim

/-- Conditional second-moment bound: if $\xi$ is independent of $m$ with law $P_\xi$ and $Z$ is
$m$-strongly measurable, then $P[\|\delta_\xi(Z)\|^2 \mid m] \le \sigma^2$ almost surely. -/
theorem condExp_norm_oracleNoise_comp_sq_ae_le (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) :
    P[fun ω ↦ ‖oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ σ ^ 2 := by
  have hδ_lp := memLp_oracleNoise_comp hm hF hor hξ_meas hξ_law hξ_indep hZ
  have hsq_int : Integrable (fun ω ↦ ‖oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hδ_lp.aestronglyMeasurable).mp hδ_lp
  refine ae_le_of_forall_setIntegral_le_sub hm stronglyMeasurable_condExp stronglyMeasurable_const
    integrable_condExp (integrable_const _) fun A hA ↦ ?_
  rw [setIntegral_condExp hm hsq_int hA]
  let S : Set H := Set.range Z
  let _ : MeasurableSpace S := borel S
  have hZS_meas := measurable_rangeFactorization hZ
  have hmap := map_prod_rangeFactorization_eq_prod hm hξ_meas hξ_law hξ_indep hZ hA
  have hg_sm : @StronglyMeasurable (Ξ × S) H _ (mΞ.prod (borel S))
      (fun p ↦ oracleNoise F Fξ p.1 p.2.1) :=
    hor.2.1.sub_right_of_continuous hF S hZ.isSeparable_range
  have hg_sq_sm : @StronglyMeasurable (Ξ × S) ℝ _ (mΞ.prod (borel S))
      (fun p ↦ ‖oracleNoise F Fξ p.1 p.2.1‖ ^ 2) :=
    hg_sm.norm.pow 2
  have hpair_Ω : @Measurable Ω (Ξ × S) mΩ (mΞ.prod (borel S))
      (fun ω ↦ (ξ ω, Set.rangeFactorization Z ω)) :=
    hξ_meas.prodMk (hZS_meas.mono hm le_rfl)
  have hg_sq_int_map : Integrable (fun p : Ξ × S ↦ ‖oracleNoise F Fξ p.1 p.2.1‖ ^ 2)
      (Pξ.prod (Measure.map (Set.rangeFactorization Z) (P.restrict A))) := by
    rw [← hmap, integrable_map_measure hg_sq_sm.aestronglyMeasurable hpair_Ω.aemeasurable]
    exact hsq_int.restrict
  have hset : ∫ ω in A, ‖oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 ∂P =
      ∫ p : Ξ × S, ‖oracleNoise F Fξ p.1 p.2.1‖ ^ 2
        ∂(Pξ.prod (Measure.map (Set.rangeFactorization Z) (P.restrict A))) := by
    rw [← hmap, integral_map_of_stronglyMeasurable hpair_Ω hg_sq_sm]
    rfl
  rw [hset, integral_prod_symm _ hg_sq_int_map]
  calc
    ∫ y : S, (∫ x : Ξ, ‖oracleNoise F Fξ x y.1‖ ^ 2 ∂Pξ)
        ∂Measure.map (Set.rangeFactorization Z) (P.restrict A)
        ≤ ∫ _ : S, σ ^ 2 ∂Measure.map (Set.rangeFactorization Z) (P.restrict A) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun y ↦ hor.2.2.2.2 y.1)
    _ = ∫ ω in A, σ ^ 2 ∂P :=
          integral_map_of_stronglyMeasurable (hZS_meas.mono hm le_rfl) stronglyMeasurable_const

/-- Unconditional second-moment bound: $\mathbb{E}\|\delta_\xi(Z)\|^2 \le \sigma^2$. -/
theorem integral_norm_oracleNoise_comp_sq_le (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) :
    ∫ ω, ‖oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
  rw [← integral_condExp hm]
  calc
    ∫ ω, P[fun ω ↦ ‖oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 | m] ω ∂P
        ≤ ∫ _ : Ω, σ ^ 2 ∂P :=
          integral_mono_ae integrable_condExp (integrable_const _)
            (condExp_norm_oracleNoise_comp_sq_ae_le hm hF hor hξ_meas hξ_law hξ_indep hZ)
    _ = σ ^ 2 := by simp

/-- Conditional mean-square Lipschitz bound for stochastic noise: if $\xi$ is independent of $m$
with law $P_\xi$ and $Z, Z'$ are $m$-strongly measurable with $Z' - Z \in L^2(P)$, then
$P[\|\delta_\xi(Z') - \delta_\xi(Z)\|^2 \mid m] \le L_\Delta^2 \|Z' - Z\|^2$ almost surely. -/
theorem condExp_norm_oracleNoise_sub_sq_ae_le (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ LΔ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z Z' : Ω → H} (hZ : StronglyMeasurable[m] Z) (hZ' : StronglyMeasurable[m] Z')
    (hZZ'_lp : MemLp (fun ω ↦ Z' ω - Z ω) 2 P) :
    P[fun ω ↦ ‖oracleNoise F Fξ (ξ ω) (Z' ω) - oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 | m]
      ≤ᵐ[P] fun ω ↦ LΔ ^ 2 * ‖Z' ω - Z ω‖ ^ 2 := by
  have hlp' := memLp_oracleNoise_comp hm hF hor hξ_meas hξ_law hξ_indep hZ'
  have hlp := memLp_oracleNoise_comp hm hF hor hξ_meas hξ_law hξ_indep hZ
  have hdiff_lp := hlp'.sub hlp
  have hsq_int : Integrable
      (fun ω ↦ ‖oracleNoise F Fξ (ξ ω) (Z' ω) - oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).mp hdiff_lp
  have hrhs_sm : StronglyMeasurable[m] (fun ω ↦ LΔ ^ 2 * ‖Z' ω - Z ω‖ ^ 2) :=
    stronglyMeasurable_const.mul ((hZ'.sub hZ).norm.pow 2)
  have hrhs_int : Integrable (fun ω ↦ LΔ ^ 2 * ‖Z' ω - Z ω‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hZZ'_lp.aestronglyMeasurable).mp hZZ'_lp).const_mul (LΔ ^ 2)
  refine ae_le_of_forall_setIntegral_le_sub hm stronglyMeasurable_condExp hrhs_sm
    integrable_condExp hrhs_int fun A hA ↦ ?_
  rw [setIntegral_condExp hm hsq_int hA]
  let S : Set H := Set.range Z ∪ Set.range Z'
  have hS_sep : TopologicalSpace.IsSeparable S := hZ.isSeparable_range.union hZ'.isSeparable_range
  let _ : MeasurableSpace S := borel S
  have hZ_meas_m : @Measurable Ω H m (borel H) Z := measurable_borel_of_stronglyMeasurable hZ
  have hZ'_meas_m : @Measurable Ω H m (borel H) Z' := measurable_borel_of_stronglyMeasurable hZ'
  let Y1 : Ω → S := fun ω ↦ ⟨Z ω, Or.inl (mem_range_self ω)⟩
  let Y2 : Ω → S := fun ω ↦ ⟨Z' ω, Or.inr (mem_range_self ω)⟩
  let Y : Ω → S × S := fun ω ↦ (Y1 ω, Y2 ω)
  have hY1_meas : @Measurable Ω S m (borel S) Y1 := by
    rw [borel_comap]; exact hZ_meas_m.subtype_mk
  have hY2_meas : @Measurable Ω S m (borel S) Y2 := by
    rw [borel_comap]; exact hZ'_meas_m.subtype_mk
  have hY_meas : @Measurable Ω (S × S) m ((borel S).prod (borel S)) Y := hY1_meas.prodMk hY2_meas
  have hmap := map_prod_restrict_eq_prod hm ((borel S).prod (borel S)) hξ_meas hξ_law hξ_indep
    hY_meas hA
  have hg_sm : @StronglyMeasurable (Ξ × S) H _ (mΞ.prod (borel S))
      (fun p ↦ oracleNoise F Fξ p.1 p.2.1) :=
    hor.2.1.sub_right_of_continuous hF S hS_sep
  let mSS := (borel S).prod (borel S)
  let mXSS := mΞ.prod mSS
  have hg1_sm : @StronglyMeasurable (Ξ × (S × S)) H _ mXSS
      (fun p ↦ oracleNoise F Fξ p.1 p.2.1.1) :=
    hg_sm.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg2_sm : @StronglyMeasurable (Ξ × (S × S)) H _ mXSS
      (fun p ↦ oracleNoise F Fξ p.1 p.2.2.1) :=
    hg_sm.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hdiff_sm : @StronglyMeasurable (Ξ × (S × S)) ℝ _ mXSS
      (fun p ↦ ‖oracleNoise F Fξ p.1 p.2.2.1 - oracleNoise F Fξ p.1 p.2.1.1‖ ^ 2) :=
    (hg2_sm.sub hg1_sm).norm.pow 2
  have hpair_Ω : @Measurable Ω (Ξ × (S × S)) mΩ mXSS (fun ω ↦ (ξ ω, Y ω)) :=
    hξ_meas.prodMk (hY_meas.mono hm le_rfl)
  have hdiff_int_map : Integrable
      (fun p : Ξ × (S × S) ↦ ‖oracleNoise F Fξ p.1 p.2.2.1 - oracleNoise F Fξ p.1 p.2.1.1‖ ^ 2)
      (Pξ.prod (Measure.map Y (P.restrict A))) := by
    rw [← hmap, integrable_map_measure hdiff_sm.aestronglyMeasurable hpair_Ω.aemeasurable]
    exact hsq_int.restrict
  have hset_lhs : ∫ ω in A, ‖oracleNoise F Fξ (ξ ω) (Z' ω) - oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 ∂P =
      ∫ p : Ξ × (S × S), ‖oracleNoise F Fξ p.1 p.2.2.1 - oracleNoise F Fξ p.1 p.2.1.1‖ ^ 2
        ∂(Pξ.prod (Measure.map Y (P.restrict A))) := by
    rw [← hmap, integral_map_of_stronglyMeasurable hpair_Ω hdiff_sm]
  let rhs_S : S × S → ℝ := fun q ↦ LΔ ^ 2 * ‖q.2.1 - q.1.1‖ ^ 2
  have hrhs_S_sm : StronglyMeasurable rhs_S := by
    have hS_borel : BorelSpace S := ⟨rfl⟩
    have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
    have hcont : Continuous rhs_S :=
      continuous_const.mul
        (((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)).norm.pow 2)
    exact hcont.stronglyMeasurable
  have hrhs_int_map : Integrable rhs_S (Measure.map Y (P.restrict A)) := by
    rw [integrable_map_measure hrhs_S_sm.aestronglyMeasurable
      (hY_meas.mono hm le_rfl).aemeasurable]
    exact hrhs_int.restrict
  have hset_rhs : ∫ ω in A, LΔ ^ 2 * ‖Z' ω - Z ω‖ ^ 2 ∂P =
      ∫ q : S × S, rhs_S q ∂(Measure.map Y (P.restrict A)) := by
    rw [integral_map_of_stronglyMeasurable (hY_meas.mono hm le_rfl) hrhs_S_sm]
  rw [hset_lhs, integral_prod_symm _ hdiff_int_map, hset_rhs]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hrhs_int_map (ae_of_all _ fun q ↦ hlip.2 q.2.1 q.1.1)

/-- Unconditional mean-square Lipschitz bound for stochastic noise:
$\mathbb{E}\|\delta_\xi(Z') - \delta_\xi(Z)\|^2 \le L_\Delta^2 \mathbb{E}\|Z' - Z\|^2$. -/
theorem integral_norm_oracleNoise_sub_sq_le (hm : m ≤ mΩ)
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] {F : H → H} {Fξ : Ξ → H → H} {σ LΔ : ℝ}
    (hF : Continuous F) (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ : Ω → Ξ} (hξ_meas : Measurable ξ) (hξ_law : P.map ξ = Pξ)
    (hξ_indep : ProbabilityTheory.Indep m (MeasurableSpace.comap ξ mΞ) P)
    {Z Z' : Ω → H} (hZ : StronglyMeasurable[m] Z) (hZ' : StronglyMeasurable[m] Z')
    (hZZ'_lp : MemLp (fun ω ↦ Z' ω - Z ω) 2 P) :
    ∫ ω, ‖oracleNoise F Fξ (ξ ω) (Z' ω) - oracleNoise F Fξ (ξ ω) (Z ω)‖ ^ 2 ∂P ≤
      LΔ ^ 2 * ∫ ω, ‖Z' ω - Z ω‖ ^ 2 ∂P := by
  have hrhs_int : Integrable (fun ω ↦ ‖Z' ω - Z ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hZZ'_lp.aestronglyMeasurable).mp hZZ'_lp
  rw [← integral_condExp hm, ← integral_const_mul]
  exact integral_mono_ae integrable_condExp (hrhs_int.const_mul (LΔ ^ 2))
    (condExp_norm_oracleNoise_sub_sq_ae_le hm hF hor hlip hξ_meas hξ_law hξ_indep hZ hZ' hZZ'_lp)

end NormedCondExpFreezing

end Freezing

end Papers.arxiv_2609_35631
