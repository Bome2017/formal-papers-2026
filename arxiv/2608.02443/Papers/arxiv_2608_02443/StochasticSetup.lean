module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello, Luca
   Schenato, Giuseppe Notarstefano, Ruggero Carli, "Timescale Separation Through the Lens of
   Operator Theory", arXiv:2608.02443, https://arxiv.org/abs/2608.02443. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Papers.arxiv_2608_02443.DeterministicContractive

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stochastic Interconnected Slow-Fast Setup, Assumptions, and One-Step Contraction

This module formalizes the stochastic and deterministic time-varying slow-fast dynamical setup,
standing stochastic assumptions, expected reduced-system linear convergence under stochastic
averagedness and metric subregularity, and one-step conditional expectation bounds of Carnevale,
Bastianello, Schenato, Notarstefano, and Carli (`arXiv:2608.02443`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2608_02443.borelWithInnerForm`,
  `Papers.arxiv_2608_02443.borelSpace_borelWithInnerForm`: Borel measurable-space structure and
  `BorelSpace` compatibility for `WithInnerForm E B hB`.
- `Papers.arxiv_2608_02443.stochInterconnectedStep`,
  `Papers.arxiv_2608_02443.stochInterconnectedTrajectory`,
  `Papers.arxiv_2608_02443.timeVaryingTrajectory`,
  `Papers.arxiv_2608_02443.stochReducedFixedSet`: coupled stochastic and deterministic
  time-varying slow-fast updates and common reduced fixed-point set $X_{\mathrm{fix}}$.
- `Papers.arxiv_2608_02443.StochForwardInvariant`,
  `Papers.arxiv_2608_02443.StochFastFixedPointManifold`,
  `Papers.arxiv_2608_02443.StochFastParacontractive`,
  `Papers.arxiv_2608_02443.IsStochReducedOperator`,
  `Papers.arxiv_2608_02443.StochInterconnectionLipschitz`,
  `Papers.arxiv_2608_02443.StochReducedAveragedSubregular`,
  `Papers.arxiv_2608_02443.StochReducedContractive`: standing stochastic assumptions and the
  contractive reduced-operator variant, together with automatic Borel measurability of the joint
  point-to-manifold distance $(x, z) \mapsto d_F(z, Z_{\mathrm{FIX}}(x))$ on $X \times Z$.
- `Papers.arxiv_2608_02443.stochAveragedContractionMargin`,
  `Papers.arxiv_2608_02443.integral_dist_add_stochReduced_sq_le`,
  `Papers.arxiv_2608_02443.integral_dist_add_stochReduced_le_of_averaged_subregular`,
  `Papers.arxiv_2608_02443.integral_infDist_add_stochReduced_le`: contraction margin
  $c_S = 1 - \sqrt{1 - \frac{1 - \alpha}{\alpha \mu^2}}$, mean-square decrease, and expected
  linear contraction of stochastically $\alpha$-averaged and $\mu$-metrically subregular reduced
  operators.
- `Papers.arxiv_2608_02443.stochInterconnectedTrajectory_measurable_and_indepFun`,
  `Papers.arxiv_2608_02443.ae_mem_of_isIIDSample_forall_mem`,
  `Papers.arxiv_2608_02443.integral_infDist_slow_step_stoch_le`,
  `Papers.arxiv_2608_02443.integral_infDist_slow_step_contractive_le`,
  `Papers.arxiv_2608_02443.integral_infDist_fast_step_stoch_le`,
  `Papers.arxiv_2608_02443.integrable_and_step_of_indepFun_prod`: prefix measurability and
  independence from the current i.i.d. innovation $r_t$, Fubini/Tonelli conditional expectation
  bridge, and one-step slow and fast expected error bounds.

## Source correspondence

In `1st_sbm_arxiv_sp_operator.tex`:
- , ,
  , :
  `stochInterconnectedStep`, `stochInterconnectedTrajectory`, `stochReducedFixedSet`,
  `timeVaryingTrajectory`, `timeVaryingTrajectory_eq_stochInterconnectedTrajectory`,
  `timeVaryingTrajectory_const_eq_interconnectedTrajectory`.
- : `StochForwardInvariant`, `stochForwardInvariant_iff`,
  `stochForwardInvariant_univ`, `StochForwardInvariant.stochInterconnectedTrajectory_mem`,
  `StochForwardInvariant.timeVaryingTrajectory_mem`.
- , :
  `StochFastFixedPointManifold`, `stochFastFixedPointManifold_iff`,
  `StochFastFixedPointManifold.exists_dist_eq_infDist`,
  `StochFastFixedPointManifold.abs_infDist_sub_le`,
  `StochFastFixedPointManifold.continuousOn_infDist_pair`,
  `StochFastFixedPointManifold.measurable_indicator_infDist_pair`,
  `StochFastFixedPointManifold.measurable_infDist_pair_comp`.
- , ,
  , : `StochFastParacontractive`,
  `stochFastParacontractive_iff`, `stochFastParacontractive_singleton_iff`,
  `IsStochReducedOperator`, `isStochReducedOperator_def`, `isStochReducedOperator_iff`,
  `StochForwardInvariant.add_stochReduced_mem`, `StochInterconnectionLipschitz`,
  `stochInterconnectionLipschitz_iff`, `isClosed_stochReducedFixedSet_of_lipschitz`.
- , ,
  , ,
  : `StochReducedAveragedSubregular`,
  `stochReducedAveragedSubregular_iff`, `StochReducedAveragedSubregular.exists_dist_eq_infDist`,
  `StochReducedContractive`, `stochReducedContractive_iff`,
  `not_stochReducedContractive_of_nontrivial_stochReducedFixedSet`.
- ,
  ,
  , , :
  `stochAveragedContractionMargin`, `stochAveragedContractionMargin_def`,
  `stochAveragedContractionMargin_mem_Ioc`, `timescaleBound_stochAveraged_pos`,
  `exists_strict_stochContractionMargin_of_lt_timescaleBound`,
  `integral_dist_add_stochReduced_sq_le`,
  `integral_dist_add_stochReduced_le_of_averaged_subregular`,
  `integral_infDist_add_stochReduced_le`.
- ,
  , :
  `stochInterconnectedTrajectory_measurable_and_indepFun`, `ae_mem_of_isIIDSample_forall_mem`,
  `integral_infDist_slow_step_stoch_le`, `integral_infDist_slow_step_contractive_le`,
  `integral_infDist_fast_step_stoch_le`, `integrable_and_step_of_indepFun_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_02443

/-! ### Borel Compatibility for Custom Inner-Product Spaces -/

section InnerFormBorel

/-- Measurable-space structure on `WithInnerForm E B hB` induced by the Borel $\sigma$-algebra of
its custom inner-product norm topology. -/
@[implicit_reducible]
noncomputable def borelWithInnerForm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : IsInnerProductForm B) :
    MeasurableSpace (WithInnerForm E B hB) :=
  @borel (WithInnerForm E B hB)
    (let _ := instNormedAddCommGroupWithInnerForm B hB; inferInstance)

/-- Definitional unfolding of `borelWithInnerForm`. -/
theorem borelWithInnerForm_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : IsInnerProductForm B) :
    borelWithInnerForm B hB =
      @borel (WithInnerForm E B hB)
        (let _ := instNormedAddCommGroupWithInnerForm B hB; inferInstance) := by
  rfl

/-- `BorelSpace` witness for `WithInnerForm E B hB` equipped with `borelWithInnerForm B hB`. -/
theorem borelSpace_borelWithInnerForm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : IsInnerProductForm B) :
    @BorelSpace (WithInnerForm E B hB)
      (let _ := instNormedAddCommGroupWithInnerForm B hB; inferInstance)
      (borelWithInnerForm B hB) := by
  let _ := borelWithInnerForm B hB
  exact ⟨rfl⟩

end InnerFormBorel

/-! ### Stochastic and Deterministic Time-Varying Dynamics -/

section Dynamics

variable {ES EF ER : Type*}

/-- One-step coupled slow-fast update
$(x, z) \mapsto (x + \delta \mathcal{S}(x, z, \xi), \mathcal{F}(x, z, \xi))$ driven by an
exogenous realization $\xi \in E_R$. -/
def stochInterconnectedStep [Add ES] [SMul ℝ ES] (δ : ℝ) (S : ES → EF → ER → ES)
    (F : ES → EF → ER → EF) (ξ : ER) (p : ES × EF) : ES × EF :=
  (p.1 + δ • S p.1 p.2 ξ, F p.1 p.2 ξ)

/-- Definitional unfolding of `stochInterconnectedStep`. -/
theorem stochInterconnectedStep_def [Add ES] [SMul ℝ ES] (δ : ℝ) (S : ES → EF → ER → ES)
    (F : ES → EF → ER → EF) (ξ : ER) (p : ES × EF) :
    stochInterconnectedStep δ S F ξ p = (p.1 + δ • S p.1 p.2 ξ, F p.1 p.2 ξ) := by rfl

/-- Pair evaluation of `stochInterconnectedStep`. -/
@[simp, grind =] theorem stochInterconnectedStep_apply [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (ξ : ER) (x : ES) (z : EF) :
    stochInterconnectedStep δ S F ξ (x, z) = (x + δ • S x z ξ, F x z ξ) := by rfl

/-- Slow coordinate of `stochInterconnectedStep`. -/
@[simp, grind =] theorem stochInterconnectedStep_fst [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (ξ : ER) (p : ES × EF) :
    (stochInterconnectedStep δ S F ξ p).1 = p.1 + δ • S p.1 p.2 ξ := by rfl

/-- Fast coordinate of `stochInterconnectedStep`. -/
@[simp, grind =] theorem stochInterconnectedStep_snd [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (ξ : ER) (p : ES × EF) :
    (stochInterconnectedStep δ S F ξ p).2 = F p.1 p.2 ξ := by rfl

/-- Trajectory $t \mapsto (x_t(\omega), z_t(\omega))$ of the stochastic interconnected slow-fast
system driven by a random sequence $r : \mathbb{N} \to \Omega \to E_R$ from initial state
$(x_0, z_0)$. -/
def stochInterconnectedTrajectory {Ω : Type*} [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (r : ℕ → Ω → ER) (x₀ : ES) (z₀ : EF) :
    ℕ → Ω → ES × EF
  | 0, _ => (x₀, z₀)
  | t + 1, ω =>
      stochInterconnectedStep δ S F (r t ω) (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω)

/-- Initial state of `stochInterconnectedTrajectory` at $t = 0$. -/
@[simp, grind =] theorem stochInterconnectedTrajectory_zero {Ω : Type*} [Add ES] [SMul ℝ ES]
    (δ : ℝ) (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (r : ℕ → Ω → ER) (x₀ : ES) (z₀ : EF)
    (ω : Ω) :
    stochInterconnectedTrajectory δ S F r x₀ z₀ 0 ω = (x₀, z₀) := by rfl

/-- One-step recursion of `stochInterconnectedTrajectory` at $t + 1$. -/
@[simp, grind =] theorem stochInterconnectedTrajectory_succ {Ω : Type*} [Add ES] [SMul ℝ ES]
    (δ : ℝ) (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (r : ℕ → Ω → ER) (x₀ : ES) (z₀ : EF)
    (t : ℕ) (ω : Ω) :
    stochInterconnectedTrajectory δ S F r x₀ z₀ (t + 1) ω =
      ((stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).1 +
        δ • S (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).1
              (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).2 (r t ω),
       F (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).1
         (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).2 (r t ω)) := by rfl

/-- At zero timescale parameter $\delta = 0$, the slow state of `stochInterconnectedTrajectory`
remains frozen at $x_0$ for all $t \in \mathbb{N}$ and $\omega \in \Omega$. -/
theorem stochInterconnectedTrajectory_zero_delta_fst {Ω : Type*} [AddCommMonoid ES] [Module ℝ ES]
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (r : ℕ → Ω → ER) (x₀ : ES) (z₀ : EF)
    (t : ℕ) (ω : Ω) :
    (stochInterconnectedTrajectory 0 S F r x₀ z₀ t ω).1 = x₀ := by
  induction t with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Deterministic time-varying trajectory $t \mapsto (x_t, z_t)$ driven by a prescribed sequence
$r_{\mathrm{seq}} : \mathbb{N} \to E_R$ from initial state $(x_0, z_0)$. -/
def timeVaryingTrajectory [Add ES] [SMul ℝ ES] (δ : ℝ) (S : ES → EF → ER → ES)
    (F : ES → EF → ER → EF) (rSeq : ℕ → ER) (x₀ : ES) (z₀ : EF) : ℕ → ES × EF
  | 0 => (x₀, z₀)
  | t + 1 => stochInterconnectedStep δ S F (rSeq t) (timeVaryingTrajectory δ S F rSeq x₀ z₀ t)

/-- Initial state of `timeVaryingTrajectory` at $t = 0$. -/
@[simp, grind =] theorem timeVaryingTrajectory_zero [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (rSeq : ℕ → ER) (x₀ : ES) (z₀ : EF) :
    timeVaryingTrajectory δ S F rSeq x₀ z₀ 0 = (x₀, z₀) := by rfl

/-- One-step recursion of `timeVaryingTrajectory` at $t + 1$. -/
@[simp, grind =] theorem timeVaryingTrajectory_succ [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (rSeq : ℕ → ER) (x₀ : ES) (z₀ : EF) (t : ℕ) :
    timeVaryingTrajectory δ S F rSeq x₀ z₀ (t + 1) =
      ((timeVaryingTrajectory δ S F rSeq x₀ z₀ t).1 +
        δ • S (timeVaryingTrajectory δ S F rSeq x₀ z₀ t).1
              (timeVaryingTrajectory δ S F rSeq x₀ z₀ t).2 (rSeq t),
       F (timeVaryingTrajectory δ S F rSeq x₀ z₀ t).1
         (timeVaryingTrajectory δ S F rSeq x₀ z₀ t).2 (rSeq t)) := by rfl

/-- Realization of `timeVaryingTrajectory` as `stochInterconnectedTrajectory` over `PUnit`. -/
theorem timeVaryingTrajectory_eq_stochInterconnectedTrajectory [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (rSeq : ℕ → ER) (x₀ : ES) (z₀ : EF) (t : ℕ) :
    timeVaryingTrajectory δ S F rSeq x₀ z₀ t =
      stochInterconnectedTrajectory δ S F (fun k (_ : PUnit.{1}) ↦ rSeq k) x₀ z₀ t PUnit.unit := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [timeVaryingTrajectory_succ, stochInterconnectedTrajectory_succ, ih]

/-- For a constant input sequence $t \mapsto \xi_0$, `timeVaryingTrajectory` coincides with the
autonomous `interconnectedTrajectory` of the frozen operators $\mathcal{S}(\cdot, \cdot, \xi_0)$
and $\mathcal{F}(\cdot, \cdot, \xi_0)$. -/
theorem timeVaryingTrajectory_const_eq_interconnectedTrajectory [Add ES] [SMul ℝ ES] (δ : ℝ)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (ξ₀ : ER) (x₀ : ES) (z₀ : EF) (t : ℕ) :
    timeVaryingTrajectory δ S F (fun _ ↦ ξ₀) x₀ z₀ t =
      interconnectedTrajectory δ (fun x z ↦ S x z ξ₀) (fun x z ↦ F x z ξ₀) x₀ z₀ t := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [timeVaryingTrajectory_succ, interconnectedTrajectory_succ, ih]

/-- Common fixed-point set $X_{\mathrm{fix}} = \{x \in X \mid \forall \xi \in D,\;
\mathcal{R}(x, \xi) = 0\}$ of the stochastic reduced operator $x \mapsto x + \mathcal{R}(x, \xi)$
over $D$. -/
def stochReducedFixedSet [Zero ES] (X : Set ES) (D : Set ER) (R : ES → ER → ES) : Set ES :=
  {x ∈ X | ∀ ξ ∈ D, R x ξ = 0}

/-- Definitional unfolding of `stochReducedFixedSet`. -/
theorem stochReducedFixedSet_def [Zero ES] (X : Set ES) (D : Set ER) (R : ES → ER → ES) :
    stochReducedFixedSet X D R = {x ∈ X | ∀ ξ ∈ D, R x ξ = 0} := by rfl

/-- Membership characterization for `stochReducedFixedSet`. -/
@[simp, grind =] theorem mem_stochReducedFixedSet_iff [Zero ES] {X : Set ES} {D : Set ER}
    {R : ES → ER → ES} {x : ES} :
    x ∈ stochReducedFixedSet X D R ↔ x ∈ X ∧ ∀ ξ ∈ D, R x ξ = 0 := by rfl

/-- Inclusion $X_{\mathrm{fix}} \subseteq X$ for `stochReducedFixedSet`. -/
theorem stochReducedFixedSet_subset [Zero ES] (X : Set ES) (D : Set ER) (R : ES → ER → ES) :
    stochReducedFixedSet X D R ⊆ X := fun _ hx ↦ hx.1

end Dynamics

/-! ### Standing Stochastic Assumptions -/

section StochasticAssumptions

variable {ES EF ER : Type*}

section ForwardInvariantSection

variable [TopologicalSpace ES] [Add ES] [SMul ℝ ES] [TopologicalSpace EF]

/-- Stochastic forward invariance of closed state sets $X \subseteq E_S$ and $Z \subseteq E_F$
under $(x, z) \mapsto (x + \delta \mathcal{S}(x, z, \xi), \mathcal{F}(x, z, \xi))$ for all
$(x, z, \xi) \in X \times Z \times D$ and $\delta \in [0, 1]$. -/
structure StochForwardInvariant (X : Set ES) (Z : Set EF) (D : Set ER)
    (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) : Prop where
  /-- Closedness of the slow state domain $X$. -/
  isClosed_slow : IsClosed X
  /-- Closedness of the fast state domain $Z$. -/
  isClosed_fast : IsClosed Z
  /-- Forward invariance of $X$ for all $\xi \in D$ and $\delta \in [0, 1]$. -/
  slow_mem : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃ξ : ER⦄, ξ ∈ D →
    ∀ ⦃δ : ℝ⦄, δ ∈ Icc (0 : ℝ) 1 → x + δ • S x z ξ ∈ X
  /-- Forward invariance of $Z$ for all $\xi \in D$. -/
  fast_mem : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃ξ : ER⦄, ξ ∈ D →
    F x z ξ ∈ Z

/-- Logical equivalence unfolding `StochForwardInvariant`. -/
theorem stochForwardInvariant_iff {X : Set ES} {Z : Set EF} {D : Set ER}
    {S : ES → EF → ER → ES} {F : ES → EF → ER → EF} :
    StochForwardInvariant X Z D S F ↔
      IsClosed X ∧ IsClosed Z ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃ξ : ER⦄, ξ ∈ D →
          ∀ ⦃δ : ℝ⦄, δ ∈ Icc (0 : ℝ) 1 → x + δ • S x z ξ ∈ X) ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃ξ : ER⦄, ξ ∈ D → F x z ξ ∈ Z) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Whole-space instance of `StochForwardInvariant` on `Set.univ × Set.univ`. -/
theorem stochForwardInvariant_univ (D : Set ER) (S : ES → EF → ER → ES)
    (F : ES → EF → ER → EF) :
    StochForwardInvariant (univ : Set ES) (univ : Set EF) D S F :=
  ⟨isClosed_univ, isClosed_univ, fun _ _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩

/-- Under `StochForwardInvariant`, every stochastic trajectory driven by a $D$-valued sequence
remains in $X \times Z$ for all $t \in \mathbb{N}$ and $\omega \in \Omega$. -/
theorem StochForwardInvariant.stochInterconnectedTrajectory_mem {Ω : Type*}
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    (hInv : StochForwardInvariant X Z D S F) {r : ℕ → Ω → ER} (hrD : ∀ t ω, r t ω ∈ D)
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) (ω : Ω) :
    (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).1 ∈ X ∧
      (stochInterconnectedTrajectory δ S F r x₀ z₀ t ω).2 ∈ Z := by
  induction t with
  | zero => exact ⟨hx₀, hz₀⟩
  | succ t ih => exact ⟨hInv.slow_mem ih.1 ih.2 (hrD t ω) hδ, hInv.fast_mem ih.1 ih.2 (hrD t ω)⟩

/-- Under `StochForwardInvariant`, every deterministic time-varying trajectory driven by a
$D$-valued sequence remains in $X \times Z$ for all $t \in \mathbb{N}$. -/
theorem StochForwardInvariant.timeVaryingTrajectory_mem
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    (hInv : StochForwardInvariant X Z D S F) {rSeq : ℕ → ER} (hrD : ∀ t, rSeq t ∈ D)
    {x₀ : ES} (hx₀ : x₀ ∈ X) {z₀ : EF} (hz₀ : z₀ ∈ Z) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (t : ℕ) :
    (timeVaryingTrajectory δ S F rSeq x₀ z₀ t).1 ∈ X ∧
      (timeVaryingTrajectory δ S F rSeq x₀ z₀ t).2 ∈ Z := by
  rw [timeVaryingTrajectory_eq_stochInterconnectedTrajectory]
  exact hInv.stochInterconnectedTrajectory_mem (fun k _ ↦ hrD k) hx₀ hz₀ hδ t PUnit.unit

end ForwardInvariantSection

/-- Nonempty closed fixed-point manifold $Z_{\mathrm{FIX}}(x) \subseteq Z$ for the stochastic fast
operator $\mathcal{F}(x, \cdot, \xi)$ across all $\xi \in D$, varying $L_{\mathrm{FIX}}$-Lipschitz
continuously with respect to $x \in X$. -/
structure StochFastFixedPointManifold [PseudoMetricSpace ES] [PseudoMetricSpace EF]
    (X : Set ES) (Z : Set EF) (D : Set ER) (F : ES → EF → ER → EF) (Zeq : ES → Set EF)
    (Lfix : ℝ) : Prop where
  /-- Inclusion $Z_{\mathrm{FIX}}(x) \subseteq Z$ for every $x \in X$. -/
  subset_fast : ∀ ⦃x : ES⦄, x ∈ X → Zeq x ⊆ Z
  /-- Nonemptiness of $Z_{\mathrm{FIX}}(x)$ for every $x \in X$. -/
  nonempty : ∀ ⦃x : ES⦄, x ∈ X → (Zeq x).Nonempty
  /-- Closedness of $Z_{\mathrm{FIX}}(x)$ for every $x \in X$. -/
  isClosed : ∀ ⦃x : ES⦄, x ∈ X → IsClosed (Zeq x)
  /-- Fixed-point invariance $\mathcal{F}(x, \bar{z}, \xi) = \bar{z}$ for all $x \in X$,
  $\bar{z} \in Z_{\mathrm{FIX}}(x)$, and $\xi \in D$. -/
  fixed_pt : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x → ∀ ⦃ξ : ER⦄, ξ ∈ D → F x z ξ = z
  /-- Strict positivity of the manifold Lipschitz modulus $L_{\mathrm{FIX}} > 0$. -/
  Lfix_pos : 0 < Lfix
  /-- Lipschitz manifold sensitivity $d_F(z, Z_{\mathrm{FIX}}(x')) \le L_{\mathrm{FIX}} d_S(x, x')$
  for all $x, x' \in X$ and $z \in Z_{\mathrm{FIX}}(x)$. -/
  infDist_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x →
    Metric.infDist z (Zeq x') ≤ Lfix * dist x x'

/-- Logical equivalence unfolding `StochFastFixedPointManifold`. -/
theorem stochFastFixedPointManifold_iff [PseudoMetricSpace ES] [PseudoMetricSpace EF]
    {X : Set ES} {Z : Set EF} {D : Set ER} {F : ES → EF → ER → EF} {Zeq : ES → Set EF}
    {Lfix : ℝ} :
    StochFastFixedPointManifold X Z D F Zeq Lfix ↔
      (∀ ⦃x : ES⦄, x ∈ X → Zeq x ⊆ Z) ∧ (∀ ⦃x : ES⦄, x ∈ X → (Zeq x).Nonempty) ∧
      (∀ ⦃x : ES⦄, x ∈ X → IsClosed (Zeq x)) ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x → ∀ ⦃ξ : ER⦄, ξ ∈ D → F x z ξ = z) ∧
      0 < Lfix ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃z : EF⦄, z ∈ Zeq x →
        Metric.infDist z (Zeq x') ≤ Lfix * dist x x') := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- Attainment of `Metric.infDist z (Zeq x)` in a proper metric space under
`StochFastFixedPointManifold`. -/
theorem StochFastFixedPointManifold.exists_dist_eq_infDist [PseudoMetricSpace ES] [MetricSpace EF]
    [ProperSpace EF] {X : Set ES} {Z : Set EF} {D : Set ER} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {Lfix : ℝ} (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    {x : ES} (hx : x ∈ X) (z : EF) :
    ∃ zBar ∈ Zeq x, dist z zBar = Metric.infDist z (Zeq x) := by
  obtain ⟨zBar, hzBar, hdist⟩ := (hFix.isClosed hx).exists_infDist_eq_dist (hFix.nonempty hx) z
  exact ⟨zBar, hzBar, hdist.symm⟩

/-- Joint Lipschitz continuity of $(x, z) \mapsto d_F(z, Z_{\mathrm{FIX}}(x))$ for $x, x' \in X$
and $z, z' \in E_F$ under `StochFastFixedPointManifold`. -/
theorem StochFastFixedPointManifold.abs_infDist_sub_le [PseudoMetricSpace ES] [MetricSpace EF]
    [ProperSpace EF] {X : Set ES} {Z : Set EF} {D : Set ER} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {Lfix : ℝ} (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    {x x' : ES} (hx : x ∈ X) (hx' : x' ∈ X) (z z' : EF) :
    |Metric.infDist z (Zeq x) - Metric.infDist z' (Zeq x')| ≤
      dist z z' + Lfix * dist x x' := by
  have hstep : ∀ {a a' : ES}, a ∈ X → a' ∈ X → ∀ (w w' : EF),
      Metric.infDist w' (Zeq a') - Metric.infDist w (Zeq a) ≤ dist w w' + Lfix * dist a a' := by
    intro a a' ha ha' w w'
    obtain ⟨wBar, hwBar, hw_dist⟩ := hFix.exists_dist_eq_infDist ha w
    have htri : Metric.infDist w' (Zeq a') ≤ dist w' wBar + Metric.infDist wBar (Zeq a') := by
      rw [add_comm]; exact Metric.infDist_le_infDist_add_dist
    have h1 : dist w' wBar ≤ dist w' w + dist w wBar := dist_triangle w' w wBar
    have h2 : Metric.infDist wBar (Zeq a') ≤ Lfix * dist a a' := hFix.infDist_le ha ha' hwBar
    rw [hw_dist, dist_comm w' w] at h1
    linarith
  rw [abs_sub_le_iff]
  refine ⟨?_, hstep hx hx' z z'⟩
  have h := hstep hx' hx z' z
  rw [dist_comm z' z, dist_comm x' x] at h
  exact h

/-- Continuity of `(x, z) ↦ Metric.infDist z (Zeq x)` on `X ×ˢ Z` under
`StochFastFixedPointManifold`. -/
theorem StochFastFixedPointManifold.continuousOn_infDist_pair [PseudoMetricSpace ES]
    [MetricSpace EF] [ProperSpace EF] {X : Set ES} {Z : Set EF} {D : Set ER}
    {F : ES → EF → ER → EF} {Zeq : ES → Set EF} {Lfix : ℝ}
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix) :
    ContinuousOn (fun q : ES × EF ↦ Metric.infDist q.2 (Zeq q.1)) (X ×ˢ Z) := by
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  have h1L_pos : 0 < 1 + Lfix := by linarith [hFix.Lfix_pos]
  refine ⟨ε / (1 + Lfix), div_pos hε h1L_pos, fun q' hq' hdist ↦ ?_⟩
  have h1 : dist q'.1 q.1 ≤ dist q' q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h2 : dist q'.2 q.2 ≤ dist q' q := by rw [Prod.dist_eq]; exact le_max_right _ _
  change |Metric.infDist q'.2 (Zeq q'.1) - Metric.infDist q.2 (Zeq q.1)| < ε
  have hbound := hFix.abs_infDist_sub_le hq'.1 hq.1 q'.2 q.2
  have hle : dist q'.2 q.2 + Lfix * dist q'.1 q.1 ≤ (1 + Lfix) * dist q' q := by
    nlinarith [hFix.Lfix_pos.le]
  have hmul : (1 + Lfix) * dist q' q < (1 + Lfix) * (ε / (1 + Lfix)) :=
    mul_lt_mul_of_pos_left hdist h1L_pos
  rw [mul_div_cancel₀ _ h1L_pos.ne'] at hmul
  exact hbound.trans_lt (hle.trans_lt hmul)

/-- Measurability of `(X ×ˢ Z).indicator (fun q ↦ Metric.infDist q.2 (Zeq q.1))` whenever
`X ×ˢ Z` is measurable, derived automatically from `StochFastFixedPointManifold`. -/
theorem StochFastFixedPointManifold.measurable_indicator_infDist_pair
    [PseudoMetricSpace ES] [MeasurableSpace ES] [OpensMeasurableSpace ES]
    [MetricSpace EF] [ProperSpace EF] [MeasurableSpace EF] [OpensMeasurableSpace EF]
    {X : Set ES} {Z : Set EF} {D : Set ER} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {Lfix : ℝ} (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hXZ_meas : MeasurableSet (X ×ˢ Z)) :
    Measurable ((X ×ˢ Z).indicator (fun q : ES × EF ↦ Metric.infDist q.2 (Zeq q.1))) := by
  classical
  have _ : OpensMeasurableSpace (ES × EF) := Prod.opensMeasurableSpace (α := ES) (β := EF)
  have heq : (X ×ˢ Z).indicator (fun q : ES × EF ↦ Metric.infDist q.2 (Zeq q.1)) =
      (X ×ˢ Z).piecewise (fun q : ES × EF ↦ Metric.infDist q.2 (Zeq q.1)) 0 := by
    ext q; by_cases hq : q ∈ X ×ˢ Z <;> simp [hq]
  rw [heq]
  exact hFix.continuousOn_infDist_pair.measurable_piecewise continuousOn_const hXZ_meas

/-- Measurability of `fun a ↦ Metric.infDist (g a).2 (Zeq (g a).1)` for any measurable map
`g : α → ES × EF` taking values in a measurable product `X ×ˢ Z`, derived automatically from
`StochFastFixedPointManifold` without extra measurability hypotheses on `Zeq`. -/
theorem StochFastFixedPointManifold.measurable_infDist_pair_comp {α : Type*} [MeasurableSpace α]
    [PseudoMetricSpace ES] [MeasurableSpace ES] [OpensMeasurableSpace ES]
    [MetricSpace EF] [ProperSpace EF] [MeasurableSpace EF] [OpensMeasurableSpace EF]
    {X : Set ES} {Z : Set EF} {D : Set ER} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {Lfix : ℝ} (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hXZ_meas : MeasurableSet (X ×ˢ Z))
    {g : α → ES × EF} (hg_meas : Measurable g) (hg_mem : ∀ a, g a ∈ X ×ˢ Z) :
    Measurable (fun a ↦ Metric.infDist (g a).2 (Zeq (g a).1)) := by
  let f₀ : ES × EF → ℝ := fun q ↦ Metric.infDist q.2 (Zeq q.1)
  have h_eq : (fun a ↦ Metric.infDist (g a).2 (Zeq (g a).1)) = ((X ×ˢ Z).indicator f₀) ∘ g := by
    ext a; exact (Set.indicator_of_mem (hg_mem a) f₀).symm
  rw [h_eq]
  exact (hFix.measurable_indicator_infDist_pair hXZ_meas).comp hg_meas

/-- Expected paracontractivity of the stochastic fast update $\mathcal{F}(x, z, \cdot)$ toward
$Z_{\mathrm{FIX}}(x)$ with respect to marginal law $\nu$ and rate $c_F \in (0, 1)$, explicitly
requiring $\nu$-integrability to guard against totalization of the Bochner integral. -/
structure StochFastParacontractive [PseudoMetricSpace EF] [MeasurableSpace ER]
    (X : Set ES) (Z : Set EF) (F : ES → EF → ER → EF) (Zeq : ES → Set EF)
    (ν : Measure ER) (cF : ℝ) : Prop where
  /-- Membership of the fast contraction factor $c_F \in (0, 1)$. -/
  cF_mem : cF ∈ Ioo (0 : ℝ) 1
  /-- Integrability of $\xi \mapsto d_F(\mathcal{F}(x, z, \xi), Z_{\mathrm{FIX}}(x))$ under $\nu$
  for all $(x, z) \in X \times Z$. -/
  integrable_infDist : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
    Integrable (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq x)) ν
  /-- Expected paracontraction bound $\mathbb{E}_\nu[d_F(\mathcal{F}(x, z, \xi),
  Z_{\mathrm{FIX}}(x))] \le c_F d_F(z, Z_{\mathrm{FIX}}(x))$ on $X \times Z$. -/
  integral_infDist_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
    (∫ ξ, Metric.infDist (F x z ξ) (Zeq x) ∂ν) ≤ cF * Metric.infDist z (Zeq x)

/-- Logical equivalence unfolding `StochFastParacontractive`. -/
theorem stochFastParacontractive_iff [PseudoMetricSpace EF] [MeasurableSpace ER]
    {X : Set ES} {Z : Set EF} {F : ES → EF → ER → EF} {Zeq : ES → Set EF}
    {ν : Measure ER} {cF : ℝ} :
    StochFastParacontractive X Z F Zeq ν cF ↔
      cF ∈ Ioo (0 : ℝ) 1 ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
          Integrable (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq x)) ν) ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
          (∫ ξ, Metric.infDist (F x z ξ) (Zeq x) ∂ν) ≤ cF * Metric.infDist z (Zeq x)) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Singleton-manifold characterization of `StochFastParacontractive` when
$Z_{\mathrm{FIX}}(x) = \{z_{\mathrm{eq}}(x)\}$. -/
theorem stochFastParacontractive_singleton_iff [PseudoMetricSpace EF] [MeasurableSpace ER]
    {X : Set ES} {Z : Set EF} {F : ES → EF → ER → EF} {zeq : ES → EF}
    {ν : Measure ER} {cF : ℝ} :
    StochFastParacontractive X Z F (fun x ↦ {zeq x}) ν cF ↔
      cF ∈ Ioo (0 : ℝ) 1 ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
          Integrable (fun ξ ↦ dist (F x z ξ) (zeq x)) ν) ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z →
          (∫ ξ, dist (F x z ξ) (zeq x) ∂ν) ≤ cF * dist z (zeq x)) := by
  simp [stochFastParacontractive_iff]

/-- Agreement of the stochastic reduced operator $\mathcal{R}(x, \xi)$ with the slow vector field
$\mathcal{S}(x, z, \xi)$ whenever $x \in X$, $z \in Z$, $z \in Z_{\mathrm{FIX}}(x)$, and
$\xi \in D$. -/
def IsStochReducedOperator (X : Set ES) (Z : Set EF) (D : Set ER)
    (S : ES → EF → ER → ES) (Zeq : ES → Set EF) (R : ES → ER → ES) : Prop :=
  ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → z ∈ Zeq x → ∀ ⦃ξ : ER⦄, ξ ∈ D → R x ξ = S x z ξ

/-- Definitional unfolding of `IsStochReducedOperator`. -/
theorem isStochReducedOperator_def (X : Set ES) (Z : Set EF) (D : Set ER)
    (S : ES → EF → ER → ES) (Zeq : ES → Set EF) (R : ES → ER → ES) :
    IsStochReducedOperator X Z D S Zeq R =
      ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → z ∈ Zeq x → ∀ ⦃ξ : ER⦄, ξ ∈ D →
        R x ξ = S x z ξ := by rfl

/-- Logical equivalence unfolding `IsStochReducedOperator`. -/
@[simp, grind =] theorem isStochReducedOperator_iff {X : Set ES} {Z : Set EF} {D : Set ER}
    {S : ES → EF → ER → ES} {Zeq : ES → Set EF} {R : ES → ER → ES} :
    IsStochReducedOperator X Z D S Zeq R ↔
      ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → z ∈ Zeq x → ∀ ⦃ξ : ER⦄, ξ ∈ D →
        R x ξ = S x z ξ := by rfl

/-- Forward invariance of $X$ under the stochastic reduced step $x \mapsto x + \mathcal{R}(x, \xi)$
for every $x \in X$ and $\xi \in D$. -/
theorem StochForwardInvariant.add_stochReduced_mem [PseudoMetricSpace ES] [AddCommMonoid ES]
    [Module ℝ ES] [PseudoMetricSpace EF] {X : Set ES} {Z : Set EF} {D : Set ER}
    {S : ES → EF → ER → ES} {F : ES → EF → ER → EF} {Zeq : ES → Set EF} {R : ES → ER → ES}
    {Lfix : ℝ} (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hRed : IsStochReducedOperator X Z D S Zeq R) {x : ES} (hx : x ∈ X) {ξ : ER} (hξ : ξ ∈ D) :
    x + R x ξ ∈ X := by
  obtain ⟨zBar, hzBar⟩ := hFix.nonempty hx
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  simpa [one_smul, ← hRed hx hzBarZ hzBar hξ] using
    hInv.slow_mem hx hzBarZ hξ ⟨zero_le_one, le_rfl⟩

/-- Uniform-in-$\xi \in D$ Lipschitz continuity of $\mathcal{S}(x, \cdot, \xi)$ on $Z$ with
constant $L_{\mathcal{S}} > 0$ and of $\mathcal{R}(\cdot, \xi)$ on $X$ with constant
$L_{\mathcal{R}} > 0$. -/
structure StochInterconnectionLipschitz [SeminormedAddCommGroup ES] [SeminormedAddCommGroup EF]
    (X : Set ES) (Z : Set EF) (D : Set ER) (S : ES → EF → ER → ES) (R : ES → ER → ES)
    (LS LR : ℝ) : Prop where
  /-- Strict positivity of the slow-fast coupling Lipschitz modulus $L_{\mathcal{S}} > 0$. -/
  LS_pos : 0 < LS
  /-- Strict positivity of the reduced-operator Lipschitz modulus $L_{\mathcal{R}} > 0$. -/
  LR_pos : 0 < LR
  /-- Fast-state Lipschitz bound $\|\mathcal{S}(x, z, \xi) - \mathcal{S}(x, z', \xi)\|_S \le
  L_{\mathcal{S}} \|z - z'\|_F$ for all $x \in X$, $z, z' \in Z$, and $\xi \in D$. -/
  norm_slow_sub_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃z' : EF⦄, z' ∈ Z →
    ∀ ⦃ξ : ER⦄, ξ ∈ D → ‖S x z ξ - S x z' ξ‖ ≤ LS * ‖z - z'‖
  /-- Slow-state Lipschitz bound $\|\mathcal{R}(x, \xi) - \mathcal{R}(x', \xi)\|_S \le
  L_{\mathcal{R}} \|x - x'\|_S$ for all $x, x' \in X$ and $\xi \in D$. -/
  norm_reduced_sub_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
    ∀ ⦃ξ : ER⦄, ξ ∈ D → ‖R x ξ - R x' ξ‖ ≤ LR * ‖x - x'‖

/-- Logical equivalence unfolding `StochInterconnectionLipschitz`. -/
theorem stochInterconnectionLipschitz_iff [SeminormedAddCommGroup ES] [SeminormedAddCommGroup EF]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {R : ES → ER → ES} {LS LR : ℝ} :
    StochInterconnectionLipschitz X Z D S R LS LR ↔
      0 < LS ∧ 0 < LR ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → ∀ ⦃z' : EF⦄, z' ∈ Z →
          ∀ ⦃ξ : ER⦄, ξ ∈ D → ‖S x z ξ - S x z' ξ‖ ≤ LS * ‖z - z'‖) ∧
        (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X →
          ∀ ⦃ξ : ER⦄, ξ ∈ D → ‖R x ξ - R x' ξ‖ ≤ LR * ‖x - x'‖) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Automatic closedness of `stochReducedFixedSet X D R` whenever $X$ is closed and
$\mathcal{R}(\cdot, \xi)$ is Lipschitz on $X$ for every $\xi \in D$. -/
theorem isClosed_stochReducedFixedSet_of_lipschitz [NormedAddCommGroup ES]
    {X : Set ES} {D : Set ER} {R : ES → ER → ES} {LR : ℝ} (hX : IsClosed X)
    (hLip : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃ξ : ER⦄, ξ ∈ D →
      ‖R x ξ - R x' ξ‖ ≤ LR * ‖x - x'‖) :
    IsClosed (stochReducedFixedSet X D R) := by
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  have hxX : x ∈ X := hX.closure_eq ▸ closure_mono (stochReducedFixedSet_subset X D R) hx
  refine ⟨hxX, fun ξ hξ ↦ ?_⟩
  by_contra hne
  have hpos : 0 < ‖R x ξ‖ := norm_pos_iff.mpr hne
  have hden : 0 < |LR| + 1 := by positivity
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx (‖R x ξ‖ / (|LR| + 1)) (div_pos hpos hden)
  have hle1 : ‖R x ξ‖ ≤ LR * dist x y := by
    calc ‖R x ξ‖ = ‖R x ξ - R y ξ‖ := by rw [hy.2 ξ hξ, sub_zero]
      _ ≤ LR * ‖x - y‖ := hLip hxX hy.1 hξ
      _ = LR * dist x y := by rw [dist_eq_norm]
  have hle2 : LR * dist x y ≤ (|LR| + 1) * dist x y :=
    mul_le_mul_of_nonneg_right ((le_abs_self LR).trans (by linarith)) dist_nonneg
  have hlt : (|LR| + 1) * dist x y < ‖R x ξ‖ := by
    have hm := mul_lt_mul_of_pos_left hdist hden
    rwa [mul_div_cancel₀ _ hden.ne'] at hm
  linarith

/-- Stochastic $\alpha$-averagedness and $\mu$-metric subregularity of the reduced operator
$x \mapsto x + \mathcal{R}(x, \xi)$ within $X$ under marginal law $\nu$, including Borel
measurability of $\xi \mapsto \mathcal{R}(x, \xi)$ for $x \in X$. -/
structure StochReducedAveragedSubregular [NormedAddCommGroup ES] [InnerProductSpace ℝ ES]
    [MeasurableSpace ER] (X : Set ES) (D : Set ER) (R : ES → ER → ES)
    (ν : Measure ER) (α μ : ℝ) : Prop where
  /-- Nonemptiness of $X_{\mathrm{fix}} = \{x \in X \mid \forall \xi \in D,\;
  \mathcal{R}(x, \xi) = 0\}$. -/
  nonempty_fixed : (stochReducedFixedSet X D R).Nonempty
  /-- Closedness of $X_{\mathrm{fix}}$. -/
  isClosed_fixed : IsClosed (stochReducedFixedSet X D R)
  /-- Averagedness parameter $\alpha \in (0, 1)$. -/
  α_mem : α ∈ Ioo (0 : ℝ) 1
  /-- Metric subregularity modulus $\mu \ge 1$. -/
  one_le_μ : 1 ≤ μ
  /-- Measurability of $\xi \mapsto \mathcal{R}(x, \xi)$ for $x \in X$ relative to the Borel
  $\sigma$-algebra on $E_S$. -/
  measurable_reduced : ∀ ⦃x : ES⦄, x ∈ X → @Measurable ER ES _ (borel ES) (R x)
  /-- Nonexpansiveness of $\mathcal{G}(x, \xi) = x + \frac{1}{\alpha}\mathcal{R}(x, \xi)$ for all
  $x, x' \in X$ and $\xi \in D$. -/
  dist_averaged_le : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃ξ : ER⦄, ξ ∈ D →
    dist (x + (1 / α) • R x ξ) (x' + (1 / α) • R x' ξ) ≤ ‖x - x'‖
  /-- Stochastic $\mu$-metric subregularity $d_S(x, X_{\mathrm{fix}}) \le
  \mu \mathbb{E}_\nu[\|\mathcal{R}(x, \xi)\|_S]$ for all $x \in X$. -/
  infDist_le_mul_integral : ∀ ⦃x : ES⦄, x ∈ X →
    Metric.infDist x (stochReducedFixedSet X D R) ≤ μ * ∫ ξ, ‖R x ξ‖ ∂ν

/-- Logical equivalence unfolding `StochReducedAveragedSubregular`. -/
theorem stochReducedAveragedSubregular_iff [NormedAddCommGroup ES] [InnerProductSpace ℝ ES]
    [MeasurableSpace ER] {X : Set ES} {D : Set ER} {R : ES → ER → ES} {ν : Measure ER} {α μ : ℝ} :
    StochReducedAveragedSubregular X D R ν α μ ↔
      (stochReducedFixedSet X D R).Nonempty ∧ IsClosed (stochReducedFixedSet X D R) ∧
      α ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ μ ∧
      (∀ ⦃x : ES⦄, x ∈ X → @Measurable ER ES _ (borel ES) (R x)) ∧
      (∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃x' : ES⦄, x' ∈ X → ∀ ⦃ξ : ER⦄, ξ ∈ D →
        dist (x + (1 / α) • R x ξ) (x' + (1 / α) • R x' ξ) ≤ ‖x - x'‖) ∧
      (∀ ⦃x : ES⦄, x ∈ X →
        Metric.infDist x (stochReducedFixedSet X D R) ≤ μ * ∫ ξ, ‖R x ξ‖ ∂ν) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

/-- Attainment of `Metric.infDist x (stochReducedFixedSet X D R)` in finite dimension under
`StochReducedAveragedSubregular`. -/
theorem StochReducedAveragedSubregular.exists_dist_eq_infDist [NormedAddCommGroup ES]
    [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES] [MeasurableSpace ER]
    {X : Set ES} {D : Set ER} {R : ES → ER → ES} {ν : Measure ER} {α μ : ℝ}
    (hSub : StochReducedAveragedSubregular X D R ν α μ) (x : ES) :
    ∃ xBar ∈ stochReducedFixedSet X D R,
      dist x xBar = Metric.infDist x (stochReducedFixedSet X D R) := by
  obtain ⟨xBar, hxBar, hdist⟩ :=
    hSub.isClosed_fixed.exists_infDist_eq_dist hSub.nonempty_fixed x
  exact ⟨xBar, hxBar, hdist.symm⟩

/-- Stochastic contractive reduced-operator assumption: unique reduced equilibrium $x_\star \in X$
with $X_{\mathrm{fix}} = \{x_\star\}$ and expected contraction
$\mathbb{E}_\nu[d_S(x + \mathcal{R}(x, \xi), x_\star)] \le (1 - c_S) d_S(x, x_\star)$ on $X$. -/
structure StochReducedContractive [PseudoMetricSpace ES] [Add ES] [Zero ES] [MeasurableSpace ER]
    (X : Set ES) (D : Set ER) (R : ES → ER → ES) (ν : Measure ER) (xStar : ES) (cS : ℝ) : Prop
    where
  /-- Membership of the unique equilibrium $x_\star \in X$. -/
  xStar_mem : xStar ∈ X
  /-- Singleton characterization $X_{\mathrm{fix}} = \{x_\star\}$. -/
  fixedSet_eq_singleton : stochReducedFixedSet X D R = {xStar}
  /-- Contraction margin $c_S \in (0, 1)$. -/
  cS_mem : cS ∈ Ioo (0 : ℝ) 1
  /-- Integrability of $\xi \mapsto d_S(x + \mathcal{R}(x, \xi), x_\star)$ under $\nu$ on $X$. -/
  integrable_dist : ∀ ⦃x : ES⦄, x ∈ X → Integrable (fun ξ ↦ dist (x + R x ξ) xStar) ν
  /-- Expected contraction bound toward $x_\star$ on $X$. -/
  integral_dist_le : ∀ ⦃x : ES⦄, x ∈ X →
    (∫ ξ, dist (x + R x ξ) xStar ∂ν) ≤ (1 - cS) * dist x xStar

/-- Logical equivalence unfolding `StochReducedContractive`. -/
theorem stochReducedContractive_iff [PseudoMetricSpace ES] [Add ES] [Zero ES] [MeasurableSpace ER]
    {X : Set ES} {D : Set ER} {R : ES → ER → ES} {ν : Measure ER} {xStar : ES} {cS : ℝ} :
    StochReducedContractive X D R ν xStar cS ↔
      xStar ∈ X ∧ stochReducedFixedSet X D R = {xStar} ∧ cS ∈ Ioo (0 : ℝ) 1 ∧
      (∀ ⦃x : ES⦄, x ∈ X → Integrable (fun ξ ↦ dist (x + R x ξ) xStar) ν) ∧
      (∀ ⦃x : ES⦄, x ∈ X → (∫ ξ, dist (x + R x ξ) xStar ∂ν) ≤ (1 - cS) * dist x xStar) := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Under `StochReducedContractive`, the unique equilibrium $x_\star$ belongs to
`stochReducedFixedSet X D R`. -/
theorem StochReducedContractive.mem_stochReducedFixedSet [PseudoMetricSpace ES] [Add ES] [Zero ES]
    [MeasurableSpace ER] {X : Set ES} {D : Set ER} {R : ES → ER → ES} {ν : Measure ER}
    {xStar : ES} {cS : ℝ} (hContr : StochReducedContractive X D R ν xStar cS) :
    xStar ∈ stochReducedFixedSet X D R :=
  hContr.fixedSet_eq_singleton ▸ mem_singleton xStar

/-- Whenever `stochReducedFixedSet X D R` contains two distinct equilibria,
`StochReducedContractive` cannot hold for any target point $x_\star$ and rate $c_S$. -/
theorem not_stochReducedContractive_of_nontrivial_stochReducedFixedSet
    [PseudoMetricSpace ES] [Add ES] [Zero ES] [MeasurableSpace ER]
    {X : Set ES} {D : Set ER} {R : ES → ER → ES} (ν : Measure ER)
    {x₁ x₂ : ES} (hx₁ : x₁ ∈ stochReducedFixedSet X D R)
    (hx₂ : x₂ ∈ stochReducedFixedSet X D R) (hne : x₁ ≠ x₂) (xStar : ES) (cS : ℝ) :
    ¬ StochReducedContractive X D R ν xStar cS := by
  intro hContr
  have h1 : x₁ = xStar := by rwa [hContr.fixedSet_eq_singleton, mem_singleton_iff] at hx₁
  have h2 : x₂ = xStar := by rwa [hContr.fixedSet_eq_singleton, mem_singleton_iff] at hx₂
  exact hne (h1.trans h2.symm)

end StochasticAssumptions

/-! ### Stochastic Averaged and Metrically Subregular Contraction -/

section StochReducedAveragedConvergence

/-- Contraction margin $c_S = 1 - \sqrt{1 - \frac{1 - \alpha}{\alpha \mu^2}}$ for stochastically
$\alpha$-averaged and $\mu$-metrically subregular reduced operators. -/
noncomputable def stochAveragedContractionMargin (α μ : ℝ) : ℝ :=
  1 - Real.sqrt (1 - (1 - α) / (α * μ ^ 2))

/-- Definitional unfolding of `stochAveragedContractionMargin`. -/
theorem stochAveragedContractionMargin_def (α μ : ℝ) :
    stochAveragedContractionMargin α μ = 1 - Real.sqrt (1 - (1 - α) / (α * μ ^ 2)) := by
  rfl

private lemma stoch_radicand_bounds {α μ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ) :
    0 < (1 - α) / (α * μ ^ 2) ∧ 1 - (1 - α) / (α * μ ^ 2) < 1 := by
  have hα0 : 0 < α := hα.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hμ0 : 0 < μ := by linarith
  have hpos : 0 < (1 - α) / (α * μ ^ 2) := by positivity
  exact ⟨hpos, by linarith⟩

/-- For $\alpha \in (0, 1)$ and $\mu \ge 1$, `stochAveragedContractionMargin α μ ∈ (0, 1]`. -/
theorem stochAveragedContractionMargin_mem_Ioc {α μ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ) :
    stochAveragedContractionMargin α μ ∈ Ioc 0 1 := by
  rw [stochAveragedContractionMargin_def, mem_Ioc]
  obtain ⟨_, hlt⟩ := stoch_radicand_bounds hα hμ
  have hsqrt_lt : Real.sqrt (1 - (1 - α) / (α * μ ^ 2)) < 1 := by
    by_cases hnn : 0 ≤ 1 - (1 - α) / (α * μ ^ 2)
    · simpa using Real.sqrt_lt_sqrt hnn hlt
    · rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hnn).le]
      exact zero_lt_one
  exact ⟨sub_pos.mpr hsqrt_lt, sub_le_self 1 (Real.sqrt_nonneg _)⟩

/-- Strict positivity of the admissible timescale bound
$\bar{\delta} = \mathrm{timescaleBound}(\mathrm{stochAveragedContractionMargin}(\alpha, \mu),
c_F, L_{\mathrm{FIX}}, L_{\mathcal{S}}, L_{\mathcal{R}})$ whenever $\alpha \in (0, 1)$,
$\mu \ge 1$, $c_F \in (0, 1)$, and $L_{\mathrm{FIX}}, L_{\mathcal{S}}, L_{\mathcal{R}} > 0$. -/
theorem timescaleBound_stochAveraged_pos {α μ cF Lfix LS LR : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hμ : 1 ≤ μ) (hcF : cF ∈ Ioo (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) :
    0 < timescaleBound (stochAveragedContractionMargin α μ) cF Lfix LS LR := by
  have hcS : 0 < stochAveragedContractionMargin α μ :=
    (stochAveragedContractionMargin_mem_Ioc hα hμ).1
  have h1cF : 0 < 1 - cF := sub_pos.mpr hcF.2
  rw [timescaleBound_def]
  positivity

/-- Boundary-margin perturbation lemma: if $c_S \in (0, 1]$ (including the boundary value
$c_S = 1$) and $0 < \delta < \mathrm{timescaleBound}(c_S, c_F, L_{\mathrm{FIX}}, L_{\mathcal{S}},
L_{\mathcal{R}})$, there exists $c_S' \in (0, 1)$ with $c_S' \le c_S$ preserving
$\delta < \mathrm{timescaleBound}(c_S', c_F, L_{\mathrm{FIX}}, L_{\mathcal{S}},
L_{\mathcal{R}})$. -/
theorem exists_strict_stochContractionMargin_of_lt_timescaleBound
    {cS cF Lfix LS LR δ : ℝ} (hcS : cS ∈ Ioc (0 : ℝ) 1)
    (hLfix : 0 < Lfix) (hLS : 0 < LS) (hLR : 0 < LR) (hδ0 : 0 < δ)
    (hδ : δ < timescaleBound cS cF Lfix LS LR) :
    ∃ cS' ∈ Ioo (0 : ℝ) 1, cS' ≤ cS ∧ δ < timescaleBound cS' cF Lfix LS LR := by
  rcases hcS.2.lt_or_eq with hlt | rfl
  · exact ⟨cS, ⟨hcS.1, hlt⟩, le_rfl, hδ⟩
  · have hden1 : 0 < Lfix * LS * (1 + LR) := by positivity
    rw [timescaleBound_def] at hδ
    have hmul : δ * (Lfix * LS * (1 + LR)) < 1 * (1 - cF) := (lt_div_iff₀ hden1).mp hδ
    have hgap : δ * (Lfix * LS) * LR < 1 - cF - δ * (Lfix * LS) := by linarith
    have hpos_num : 0 < δ * (Lfix * LS) * LR := by positivity
    have hpos_den : 0 < 1 - cF - δ * (Lfix * LS) := hpos_num.trans hgap
    let r : ℝ := (δ * (Lfix * LS) * LR) / (1 - cF - δ * (Lfix * LS))
    have hr1 : r < 1 := (div_lt_one hpos_den).mpr hgap
    let cS' : ℝ := (r + 1) / 2
    have hr0 : 0 < r := div_pos hpos_num hpos_den
    have hcS'_pos : 0 < cS' := by dsimp [cS']; linarith
    have hcS'_lt : cS' < 1 := by dsimp [cS']; linarith
    have hr_lt : r < cS' := by dsimp [cS']; linarith
    refine ⟨cS', ⟨hcS'_pos, hcS'_lt⟩, hcS'_lt.le, ?_⟩
    have hden' : 0 < Lfix * LS * (cS' + LR) := by positivity
    rw [timescaleBound_def, lt_div_iff₀ hden']
    have hmul_r : δ * (Lfix * LS) * LR < cS' * (1 - cF - δ * (Lfix * LS)) :=
      (div_lt_iff₀ hpos_den).mp hr_lt
    linarith

private lemma one_sub_sq_eq_radicand_of_nonneg {α μ : ℝ}
    (hrad : 0 ≤ 1 - (1 - α) / (α * μ ^ 2)) :
    (1 - stochAveragedContractionMargin α μ) ^ 2 = 1 - (1 - α) / (α * μ ^ 2) := by
  rw [stochAveragedContractionMargin_def, sub_sub_cancel, Real.sq_sqrt hrad]

private lemma norm_affine_comb_sq {ES : Type*} [SeminormedAddCommGroup ES]
    [InnerProductSpace ℝ ES] (α : ℝ) (u v : ES) :
    ‖(1 - α) • u + α • v‖ ^ 2 =
      (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 - α * (1 - α) * ‖u - v‖ ^ 2 := by
  have hadd : ‖(1 - α) • u + α • v‖ ^ 2 =
      (1 - α) ^ 2 * ‖u‖ ^ 2 + (1 - α) * α * (2 * ⟪u, v⟫) + α ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  have h2uv : 2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by linarith [norm_sub_sq_real u v]
  rw [hadd, h2uv]
  ring

private lemma norm_stochReduced_le_of_dist_averaged_le {ES ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] {α : ℝ} {R : ES → ER → ES} {D : Set ER}
    (hα : α ∈ Ioo (0 : ℝ) 1) {x xBar : ES}
    (havg : ∀ ⦃ξ : ER⦄, ξ ∈ D →
      dist (x + (1 / α) • R x ξ) (xBar + (1 / α) • R xBar ξ) ≤ ‖x - xBar‖)
    (hxBar : ∀ ⦃ξ : ER⦄, ξ ∈ D → R xBar ξ = 0) {ξ : ER} (hξ : ξ ∈ D) :
    ‖R x ξ‖ ≤ 2 * α * ‖x - xBar‖ := by
  have hne := havg hξ
  rw [hxBar hξ, smul_zero, add_zero, dist_eq_norm] at hne
  have htri : (1 / α) * ‖R x ξ‖ - ‖x - xBar‖ ≤ ‖(x + (1 / α) • R x ξ) - xBar‖ := by
    have hsplit : (1 / α) • R x ξ = (x + (1 / α) • R x ξ - xBar) - (x - xBar) := by abel
    have hn : ‖(1 / α) • R x ξ‖ ≤ ‖x + (1 / α) • R x ξ - xBar‖ + ‖x - xBar‖ :=
      (congr_arg norm hsplit).trans_le (norm_sub_le _ _)
    have h1α_nn : 0 ≤ 1 / α := div_nonneg zero_le_one hα.1.le
    rw [norm_smul, Real.norm_of_nonneg h1α_nn] at hn
    linarith
  have hmul : (1 / α) * ‖R x ξ‖ ≤ 2 * ‖x - xBar‖ := by linarith
  have hα0 : 0 < α := hα.1
  calc ‖R x ξ‖ = α * ((1 / α) * ‖R x ξ‖) := by field_simp
    _ ≤ α * (2 * ‖x - xBar‖) := mul_le_mul_of_nonneg_left hmul hα0.le
    _ = 2 * α * ‖x - xBar‖ := by ring

private lemma dist_add_stochReduced_sq_pointwise {ES ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] {α : ℝ} {R : ES → ER → ES} {D : Set ER}
    (hα : α ∈ Ioo (0 : ℝ) 1) {x xBar : ES}
    (havg : ∀ ⦃ξ : ER⦄, ξ ∈ D →
      dist (x + (1 / α) • R x ξ) (xBar + (1 / α) • R xBar ξ) ≤ ‖x - xBar‖)
    (hxBar : ∀ ⦃ξ : ER⦄, ξ ∈ D → R xBar ξ = 0) {ξ : ER} (hξ : ξ ∈ D) :
    dist (x + R x ξ) xBar ^ 2 ≤ ‖x - xBar‖ ^ 2 - ((1 - α) / α) * ‖R x ξ‖ ^ 2 := by
  have hα_ne : α ≠ 0 := hα.1.ne'
  let Gx : ES := x + (1 / α) • R x ξ
  have hstep : (x + R x ξ) - xBar = (1 - α) • (x - xBar) + α • (Gx - xBar) := by
    have hsm : α • ((1 / α) • R x ξ) = R x ξ := by
      rw [smul_smul, mul_one_div_cancel hα_ne, one_smul]
    calc x + R x ξ - xBar
        = ((1 - α) + α) • (x - xBar) + α • ((1 / α) • R x ξ) := by
            rw [sub_add_cancel, one_smul, hsm]; abel
      _ = (1 - α) • (x - xBar) + α • ((x - xBar) + (1 / α) • R x ξ) := by
            rw [add_smul, smul_add]; abel
      _ = (1 - α) • (x - xBar) + α • (Gx - xBar) := by
            dsimp [Gx]; rw [sub_add_eq_add_sub]
  have hdiff : (x - xBar) - (Gx - xBar) = -((1 / α) • R x ξ) := by dsimp [Gx]; abel
  let u : ES := x - xBar
  let v : ES := Gx - xBar
  have hid := norm_affine_comb_sq α u v
  have hG_le : ‖v‖ ≤ ‖u‖ := by
    simpa [u, v, Gx, hxBar hξ, smul_zero, add_zero, dist_eq_norm] using havg hξ
  have hG_sq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hG_le
  have h1α_nn : 0 ≤ 1 / α := div_nonneg zero_le_one hα.1.le
  have hneg : ‖u - v‖ ^ 2 = (1 / α) ^ 2 * ‖R x ξ‖ ^ 2 := by
    change ‖(x - xBar) - (Gx - xBar)‖ ^ 2 = (1 / α) ^ 2 * ‖R x ξ‖ ^ 2
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg h1α_nn, mul_pow]
  have hcomb :
      dist (x + R x ξ) xBar ^ 2 =
        (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 - α * (1 - α) * ((1 / α) ^ 2 * ‖R x ξ‖ ^ 2) := by
    rw [dist_eq_norm]; change ‖x + R x ξ - xBar‖ ^ 2 = _
    rw [hstep]; change ‖(1 - α) • u + α • v‖ ^ 2 = _; rw [hid, hneg]
  have hcoef : α * (1 - α) * ((1 / α) ^ 2 * ‖R x ξ‖ ^ 2) = ((1 - α) / α) * ‖R x ξ‖ ^ 2 := by
    field_simp
  rw [hcomb, hcoef]
  change (1 - α) * ‖u‖ ^ 2 + α * ‖v‖ ^ 2 - (1 - α) / α * ‖R x ξ‖ ^ 2 ≤
    ‖u‖ ^ 2 - (1 - α) / α * ‖R x ξ‖ ^ 2
  nlinarith [hα.1]

/-- One-step mean-square contraction bound for stochastically $\alpha$-averaged and
$\mu$-metrically subregular reduced dynamics: under `StochReducedAveragedSubregular` and
`∀ᵐ ξ ∂ν, ξ ∈ D` on a probability space `ν`, for every $x \in X$ and $\bar{x} \in X_{\mathrm{fix}}$
attaining $d_S(x, \bar{x}) = d_S(x, X_{\mathrm{fix}})$, both the squared distance and residual norm
are $\nu$-integrable and satisfy
$$\mathbb{E}_\nu[d_S(x + \mathcal{R}(x, \xi), \bar{x})^2] \le
\left(1 - \frac{1 - \alpha}{\alpha \mu^2}\right) d_S(x, \bar{x})^2.$$ -/
theorem integral_dist_add_stochReduced_sq_le {ES ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ER] {X : Set ES} {D : Set ER} {R : ES → ER → ES}
    {ν : Measure ER} [IsProbabilityMeasure ν] {α μ : ℝ}
    (hSub : StochReducedAveragedSubregular X D R ν α μ) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    {x : ES} (hx : x ∈ X) {xBar : ES} (hxBar : xBar ∈ stochReducedFixedSet X D R)
    (hdist : dist x xBar = Metric.infDist x (stochReducedFixedSet X D R)) :
    Integrable (fun ξ ↦ dist (x + R x ξ) xBar ^ 2) ν ∧
      Integrable (fun ξ ↦ ‖R x ξ‖) ν ∧
      Integrable (fun ξ ↦ ‖R x ξ‖ ^ 2) ν ∧
      (∫ ξ, dist (x + R x ξ) xBar ^ 2 ∂ν) ≤
        (1 - (1 - α) / (α * μ ^ 2)) * dist x xBar ^ 2 := by
  let _ : MeasurableSpace ES := borel ES
  have _ : BorelSpace ES := ⟨rfl⟩
  have hxBarX : xBar ∈ X := hxBar.1
  have hR_meas : Measurable (R x) := hSub.measurable_reduced hx
  have hR_bound : ∀ᵐ ξ ∂ν, ‖R x ξ‖ ≤ 2 * α * ‖x - xBar‖ :=
    hνD.mono fun ξ hξ ↦ norm_stochReduced_le_of_dist_averaged_le hSub.α_mem
      (fun η hη ↦ hSub.dist_averaged_le hx hxBarX hη) hxBar.2 hξ
  have hint_norm : Integrable (fun ξ ↦ ‖R x ξ‖) ν :=
    Integrable.of_bound hR_meas.norm.aestronglyMeasurable
      (2 * α * ‖x - xBar‖) (hR_bound.mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hξ)
  have hint_sq : Integrable (fun ξ ↦ ‖R x ξ‖ ^ 2) ν :=
    Integrable.of_bound (hR_meas.norm.pow_const 2).aestronglyMeasurable
      ((2 * α * ‖x - xBar‖) ^ 2) (hR_bound.mono fun ξ hξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hξ 2)
  have hdist_meas : Measurable (fun ξ ↦ dist (x + R x ξ) xBar ^ 2) := by
    have : (fun ξ ↦ dist (x + R x ξ) xBar ^ 2) = fun ξ ↦ ‖(x + R x ξ) - xBar‖ ^ 2 := by
      ext ξ; rw [dist_eq_norm]
    rw [this]
    exact (((measurable_const.add hR_meas).sub measurable_const).norm).pow_const 2
  have hdist_bound : ∀ᵐ ξ ∂ν, dist (x + R x ξ) xBar ^ 2 ≤ ‖x - xBar‖ ^ 2 :=
    hνD.mono fun ξ hξ ↦ by
      have hpt := dist_add_stochReduced_sq_pointwise hSub.α_mem
        (fun η hη ↦ hSub.dist_averaged_le hx hxBarX hη) hxBar.2 hξ
      have hcoef : 0 ≤ (1 - α) / α :=
        div_nonneg (sub_nonneg.mpr hSub.α_mem.2.le) hSub.α_mem.1.le
      have : 0 ≤ ((1 - α) / α) * ‖R x ξ‖ ^ 2 := mul_nonneg hcoef (sq_nonneg _)
      linarith
  have hint_dist_sq : Integrable (fun ξ ↦ dist (x + R x ξ) xBar ^ 2) ν :=
    Integrable.of_bound hdist_meas.aestronglyMeasurable (‖x - xBar‖ ^ 2)
      (hdist_bound.mono fun ξ hξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ)
  refine ⟨hint_dist_sq, hint_norm, hint_sq, ?_⟩
  have hpt_ae :
      (fun ξ ↦ dist (x + R x ξ) xBar ^ 2) ≤ᵐ[ν]
        (fun ξ ↦ ‖x - xBar‖ ^ 2 - ((1 - α) / α) * ‖R x ξ‖ ^ 2) :=
    hνD.mono fun ξ hξ ↦ dist_add_stochReduced_sq_pointwise hSub.α_mem
      (fun η hη ↦ hSub.dist_averaged_le hx hxBarX hη) hxBar.2 hξ
  have hint_c : Integrable (fun _ : ER ↦ ‖x - xBar‖ ^ 2) ν := integrable_const _
  have hint_r : Integrable (fun ξ : ER ↦ ((1 - α) / α) * ‖R x ξ‖ ^ 2) ν := hint_sq.const_mul _
  have hstep1 :
      (∫ ξ, dist (x + R x ξ) xBar ^ 2 ∂ν) ≤
        ‖x - xBar‖ ^ 2 - ((1 - α) / α) * ∫ ξ, ‖R x ξ‖ ^ 2 ∂ν := by
    have hmono := integral_mono_ae hint_dist_sq (hint_c.sub hint_r) hpt_ae
    have hrhs :
        (∫ ξ, (‖x - xBar‖ ^ 2 - ((1 - α) / α) * ‖R x ξ‖ ^ 2) ∂ν) =
          ‖x - xBar‖ ^ 2 - ((1 - α) / α) * ∫ ξ, ‖R x ξ‖ ^ 2 ∂ν := by
      calc (∫ ξ, (‖x - xBar‖ ^ 2 - ((1 - α) / α) * ‖R x ξ‖ ^ 2) ∂ν)
          = (∫ _, ‖x - xBar‖ ^ 2 ∂ν) - ∫ ξ, ((1 - α) / α) * ‖R x ξ‖ ^ 2 ∂ν :=
            integral_sub hint_c hint_r
        _ = ‖x - xBar‖ ^ 2 - ((1 - α) / α) * ∫ ξ, ‖R x ξ‖ ^ 2 ∂ν := by
            rw [integral_const, probReal_univ, one_smul, integral_const_mul]
    exact hmono.trans_eq hrhs
  have hjensen : (∫ ξ, ‖R x ξ‖ ∂ν) ^ 2 ≤ ∫ ξ, ‖R x ξ‖ ^ 2 ∂ν := by
    have hconv : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide)
    simpa [Function.comp_def] using hconv.map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hint_norm hint_sq
  have hμ0 : 0 < μ := by linarith [hSub.one_le_μ]
  have hsubreg : dist x xBar / μ ≤ ∫ ξ, ‖R x ξ‖ ∂ν := by
    rw [div_le_iff₀ hμ0, mul_comm, hdist]
    exact hSub.infDist_le_mul_integral hx
  have hjensen_sq : (dist x xBar / μ) ^ 2 ≤ (∫ ξ, ‖R x ξ‖ ∂ν) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg dist_nonneg hμ0.le) hsubreg 2
  have hcoef : 0 ≤ (1 - α) / α :=
    div_nonneg (sub_nonneg.mpr hSub.α_mem.2.le) hSub.α_mem.1.le
  have hmul : ((1 - α) / α) * (dist x xBar / μ) ^ 2 ≤ ((1 - α) / α) * ∫ ξ, ‖R x ξ‖ ^ 2 ∂ν :=
    mul_le_mul_of_nonneg_left (hjensen_sq.trans hjensen) hcoef
  rw [← dist_eq_norm] at hstep1
  have halg : dist x xBar ^ 2 - ((1 - α) / α) * (dist x xBar / μ) ^ 2 =
      (1 - (1 - α) / (α * μ ^ 2)) * dist x xBar ^ 2 := by
    have hμ_ne : μ ≠ 0 := hμ0.ne'
    have hα_ne : α ≠ 0 := hSub.α_mem.1.ne'
    field_simp
  linarith

/-- Expected linear contraction of stochastically $\alpha$-averaged and $\mu$-metrically
subregular reduced dynamics toward closest points in $X_{\mathrm{fix}}$: under
`StochReducedAveragedSubregular` and `∀ᵐ ξ ∂ν, ξ ∈ D` on a probability space `ν`, for every
$x \in X$ and $\bar{x} \in X_{\mathrm{fix}}$ attaining $d_S(x, \bar{x}) =
d_S(x, X_{\mathrm{fix}})$, $\xi \mapsto d_S(x + \mathcal{R}(x, \xi), \bar{x})$ is $\nu$-integrable
and satisfies
$$\mathbb{E}_\nu[d_S(x + \mathcal{R}(x, \xi), \bar{x})] \le (1 - c_S) d_S(x, \bar{x}),$$
where $c_S = \mathrm{stochAveragedContractionMargin}(\alpha, \mu)$. -/
theorem integral_dist_add_stochReduced_le_of_averaged_subregular {ES ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ER] {X : Set ES} {D : Set ER} {R : ES → ER → ES}
    {ν : Measure ER} [IsProbabilityMeasure ν] {α μ : ℝ}
    (hSub : StochReducedAveragedSubregular X D R ν α μ) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    {x : ES} (hx : x ∈ X) {xBar : ES} (hxBar : xBar ∈ stochReducedFixedSet X D R)
    (hdist : dist x xBar = Metric.infDist x (stochReducedFixedSet X D R)) :
    Integrable (fun ξ ↦ dist (x + R x ξ) xBar) ν ∧
      (∫ ξ, dist (x + R x ξ) xBar ∂ν) ≤
        (1 - stochAveragedContractionMargin α μ) * dist x xBar := by
  let _ : MeasurableSpace ES := borel ES
  have _ : BorelSpace ES := ⟨rfl⟩
  obtain ⟨hint_sq, hint_norm, _, hsq_le⟩ :=
    integral_dist_add_stochReduced_sq_le hSub hνD hx hxBar hdist
  have hR_meas : Measurable (R x) := hSub.measurable_reduced hx
  have hd_meas : Measurable (fun ξ ↦ dist (x + R x ξ) xBar) := by
    have : (fun ξ ↦ dist (x + R x ξ) xBar) = fun ξ ↦ ‖(x + R x ξ) - xBar‖ := by
      ext ξ; rw [dist_eq_norm]
    rw [this]
    exact ((measurable_const.add hR_meas).sub measurable_const).norm
  have htri : ∀ ξ, dist (x + R x ξ) xBar ≤ dist x xBar + ‖R x ξ‖ := fun ξ ↦ by
    calc dist (x + R x ξ) xBar ≤ dist (x + R x ξ) x + dist x xBar := dist_triangle _ x xBar
      _ = ‖R x ξ‖ + dist x xBar := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = dist x xBar + ‖R x ξ‖ := add_comm _ _
  have hint_d : Integrable (fun ξ ↦ dist (x + R x ξ) xBar) ν :=
    ((integrable_const (dist x xBar)).add hint_norm).mono' hd_meas.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg dist_nonneg]; exact htri ξ)
  refine ⟨hint_d, ?_⟩
  have hjensen : (∫ ξ, dist (x + R x ξ) xBar ∂ν) ^ 2 ≤ ∫ ξ, dist (x + R x ξ) xBar ^ 2 ∂ν := by
    have hconv : ConvexOn ℝ (univ : Set ℝ) (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide)
    simpa [Function.comp_def] using hconv.map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hint_d hint_sq
  have hint_nonneg : 0 ≤ ∫ ξ, dist (x + R x ξ) xBar ∂ν := integral_nonneg fun _ ↦ dist_nonneg
  have hsq_nonneg : 0 ≤ ∫ ξ, dist (x + R x ξ) xBar ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hdx : dist x xBar = 0
  · have hsq0 : ∫ ξ, dist (x + R x ξ) xBar ^ 2 ∂ν = 0 :=
      le_antisymm (by simpa [hdx] using hsq_le) hsq_nonneg
    have hint0 : ∫ ξ, dist (x + R x ξ) xBar ∂ν = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (hsq0 ▸ hjensen) (sq_nonneg _))
    simp [hint0, hdx]
  · have hpos : 0 < dist x xBar ^ 2 := sq_pos_of_ne_zero hdx
    have hrad_nonneg : 0 ≤ 1 - (1 - α) / (α * μ ^ 2) :=
      nonneg_of_mul_nonneg_left (hsq_nonneg.trans hsq_le) hpos
    have hprod_sq :
        (∫ ξ, dist (x + R x ξ) xBar ∂ν) ^ 2 ≤
          ((1 - stochAveragedContractionMargin α μ) * dist x xBar) ^ 2 := by
      rw [mul_pow, one_sub_sq_eq_radicand_of_nonneg hrad_nonneg]
      exact hjensen.trans hsq_le
    have hrhs_nonneg : 0 ≤ (1 - stochAveragedContractionMargin α μ) * dist x xBar :=
      mul_nonneg
        (sub_nonneg.mpr (stochAveragedContractionMargin_mem_Ioc hSub.α_mem hSub.one_le_μ).2)
        dist_nonneg
    exact (sq_le_sq₀ hint_nonneg hrhs_nonneg).mp hprod_sq

/-- Point-to-set consequence of `integral_dist_add_stochReduced_le_of_averaged_subregular`:
$$\mathbb{E}_\nu[d_S(x + \mathcal{R}(x, \xi), X_{\mathrm{fix}})] \le
(1 - \mathrm{stochAveragedContractionMargin}(\alpha, \mu)) d_S(x, X_{\mathrm{fix}}).$$ -/
theorem integral_infDist_add_stochReduced_le {ES ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [MeasurableSpace ER] {X : Set ES} {D : Set ER} {R : ES → ER → ES}
    {ν : Measure ER} [IsProbabilityMeasure ν] {α μ : ℝ}
    (hSub : StochReducedAveragedSubregular X D R ν α μ) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    {x : ES} (hx : x ∈ X) :
    Integrable (fun ξ ↦ Metric.infDist (x + R x ξ) (stochReducedFixedSet X D R)) ν ∧
      (∫ ξ, Metric.infDist (x + R x ξ) (stochReducedFixedSet X D R) ∂ν) ≤
        (1 - stochAveragedContractionMargin α μ) *
          Metric.infDist x (stochReducedFixedSet X D R) := by
  let _ : MeasurableSpace ES := borel ES
  have _ : BorelSpace ES := ⟨rfl⟩
  let Xeq := stochReducedFixedSet X D R
  obtain ⟨xBar, hxBar, hdist⟩ := hSub.exists_dist_eq_infDist x
  obtain ⟨hint_d, hd_le⟩ :=
    integral_dist_add_stochReduced_le_of_averaged_subregular hSub hνD hx hxBar hdist
  have hmeas : Measurable (fun ξ ↦ Metric.infDist (x + R x ξ) Xeq) :=
    (Metric.continuous_infDist_pt Xeq).measurable.comp
      (measurable_const.add (hSub.measurable_reduced hx))
  have hle_pt : ∀ ξ, Metric.infDist (x + R x ξ) Xeq ≤ dist (x + R x ξ) xBar :=
    fun _ ↦ Metric.infDist_le_dist_of_mem hxBar
  have hint_inf : Integrable (fun ξ ↦ Metric.infDist (x + R x ξ) Xeq) ν :=
    hint_d.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg Metric.infDist_nonneg]; exact hle_pt ξ)
  refine ⟨hint_inf, ?_⟩
  rw [← hdist]
  exact (integral_mono hint_inf hint_d hle_pt).trans hd_le

end StochReducedAveragedConvergence

/-! ### Prefix Independence, One-Step Conditional Bounds, and Expectation Recursion -/

section ConditionalExpectations

private def deterministicStochTrajectory {ES EF ER : Type*} [Add ES] [SMul ℝ ES]
    (δ : ℝ) (S : ES → EF → ER → ES) (F : ES → EF → ER → EF) (x₀ : ES) (z₀ : EF) :
    ∀ t : ℕ, (Fin t → ER) → ES × EF
  | 0, _ => (x₀, z₀)
  | t + 1, w =>
      stochInterconnectedStep δ S F (w (Fin.last t))
        (deterministicStochTrajectory δ S F x₀ z₀ t (fun i ↦ w (Fin.castSucc i)))

private lemma stochInterconnectedTrajectory_eq_deterministic {Ω ES EF ER : Type*}
    [Add ES] [SMul ℝ ES] (δ : ℝ) (S : ES → EF → ER → ES) (F : ES → EF → ER → EF)
    (r : ℕ → Ω → ER) (x₀ : ES) (z₀ : EF) (t : ℕ) (ω : Ω) :
    stochInterconnectedTrajectory δ S F r x₀ z₀ t ω =
      deterministicStochTrajectory δ S F x₀ z₀ t (fun i : Fin t ↦ r i ω) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stochInterconnectedTrajectory, deterministicStochTrajectory, Fin.val_castSucc,
      Fin.val_last]
    rw [ih]

private lemma measurable_deterministicStochTrajectory {ES EF ER : Type*}
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [MeasurableSpace ES] [BorelSpace ES]
    [SecondCountableTopology ES] [MeasurableSpace EF] [MeasurableSpace ER]
    (δ : ℝ) {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    (x₀ : ES) (z₀ : EF) (t : ℕ) :
    Measurable (deterministicStochTrajectory δ S F x₀ z₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hprev : Measurable (fun w : Fin (t + 1) → ER ↦
        deterministicStochTrajectory δ S F x₀ z₀ t (fun i ↦ w (Fin.castSucc i))) :=
      ih.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i))
    have hlast : Measurable (fun w : Fin (t + 1) → ER ↦ w (Fin.last t)) :=
      measurable_pi_apply (Fin.last t)
    have hS_step : Measurable (fun w : Fin (t + 1) → ER ↦
        S (deterministicStochTrajectory δ S F x₀ z₀ t (fun i ↦ w (Fin.castSucc i))).1
          (deterministicStochTrajectory δ S F x₀ z₀ t (fun i ↦ w (Fin.castSucc i))).2
          (w (Fin.last t))) :=
      hS_meas.comp ((hprev.fst).prodMk ((hprev.snd).prodMk hlast))
    have hF_step : Measurable (fun w : Fin (t + 1) → ER ↦
        F (deterministicStochTrajectory δ S F x₀ z₀ t (fun i ↦ w (Fin.castSucc i))).1
          (deterministicStochTrajectory δ S F x₀ z₀ t (fun i ↦ w (Fin.castSucc i))).2
          (w (Fin.last t))) :=
      hF_meas.comp ((hprev.fst).prodMk ((hprev.snd).prodMk hlast))
    exact (hprev.fst.add (hS_step.const_smul δ)).prodMk hF_step

/-- Measurability of `stochInterconnectedTrajectory δ S F r x₀ z₀ t` and its stochastic
independence from the current i.i.d. innovation `r t` under `P`. -/
theorem stochInterconnectedTrajectory_measurable_and_indepFun {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup ES] [NormedSpace ℝ ES] [MeasurableSpace ES]
    [BorelSpace ES] [SecondCountableTopology ES]
    [MeasurableSpace EF] [MeasurableSpace ER] {P : Measure Ω} {r : ℕ → Ω → ER} {ν : Measure ER}
    (hr : IsIIDSample r ν P)
    (δ : ℝ) {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    (hS_meas : Measurable (fun p : ES × EF × ER ↦ S p.1 p.2.1 p.2.2))
    (hF_meas : Measurable (fun p : ES × EF × ER ↦ F p.1 p.2.1 p.2.2))
    (x₀ : ES) (z₀ : EF) (t : ℕ) :
    Measurable (stochInterconnectedTrajectory δ S F r x₀ z₀ t) ∧
      IndepFun (stochInterconnectedTrajectory δ S F r x₀ z₀ t) (r t) P := by
  have hΦ := measurable_deterministicStochTrajectory δ hS_meas hF_meas x₀ z₀ t
  have heq : stochInterconnectedTrajectory δ S F r x₀ z₀ t =
      deterministicStochTrajectory δ S F x₀ z₀ t ∘ (fun ω (i : Fin t) ↦ r i ω) :=
    funext fun ω ↦ stochInterconnectedTrajectory_eq_deterministic δ S F r x₀ z₀ t ω
  have hprefix := hr.iIndepFun.indepFun_prefix hr.measurable t
  rw [heq]
  exact ⟨hΦ.comp (Measurable.of_eval fun i ↦ hr.measurable i),
    hprefix.comp hΦ measurable_id⟩

/-- If `D` is measurable and `∀ t ω, r t ω ∈ D` for an i.i.d. sequence `IsIIDSample r ν P`, then
`∀ᵐ ξ ∂ν, ξ ∈ D`. -/
theorem ae_mem_of_isIIDSample_forall_mem {Ω ER : Type*} [MeasurableSpace Ω] [MeasurableSpace ER]
    {r : ℕ → Ω → ER} {ν : Measure ER} {P : Measure Ω} (hr : IsIIDSample r ν P) {D : Set ER}
    (hD : MeasurableSet D) (hrD : ∀ t ω, r t ω ∈ D) :
    ∀ᵐ ξ ∂ν, ξ ∈ D := by
  rw [← hr.map_eq 0, MeasureTheory.ae_iff]
  change (Measure.map (r 0) P) Dᶜ = 0
  rw [Measure.map_apply (hr.measurable 0) hD.compl]
  have hsub : r 0 ⁻¹' Dᶜ = ∅ := by ext ω; simp [hrD 0 ω]
  rw [hsub, measure_empty]

/-- Slice measurability of `ξ ↦ G x z ξ` from joint measurability on `ES × EF × ER`. -/
theorem measurable_uncurry_third {ES EF ER EOut : Type*} [MeasurableSpace ES] [MeasurableSpace EF]
    [MeasurableSpace ER] [MeasurableSpace EOut] {G : ES → EF → ER → EOut}
    (hG : Measurable (fun p : ES × EF × ER ↦ G p.1 p.2.1 p.2.2)) (x : ES) (z : EF) :
    Measurable (G x z) :=
  hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma integral_dist_slow_step_target_le {ES EF ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF] [MeasurableSpace ER]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES} {ν : Measure ER} [IsProbabilityMeasure ν]
    {Lfix LS LR cS δ : ℝ} {x xBar : ES} {z : EF}
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    (hS_meas : @Measurable ER ES _ (borel ES) (S x z))
    (hint_red : Integrable (fun ξ ↦ dist (x + R x ξ) xBar) ν)
    (hred_le : (∫ ξ, dist (x + R x ξ) xBar ∂ν) ≤ (1 - cS) * dist x xBar)
    (hx : x ∈ X) (hz : z ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ξ ↦ dist (x + δ • S x z ξ) xBar) ν ∧
      (∫ ξ, dist (x + δ • S x z ξ) xBar ∂ν) ≤
        (1 - δ * cS) * dist x xBar + δ * LS * Metric.infDist z (Zeq x) := by
  let _ : MeasurableSpace ES := borel ES
  have _ : BorelSpace ES := ⟨rfl⟩
  obtain ⟨zBar, hzBar, hdist_z⟩ := hFix.exists_dist_eq_infDist hx z
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  have hpt_ae : ∀ᵐ ξ ∂ν,
      dist (x + δ • S x z ξ) xBar ≤
        (1 - δ) * dist x xBar + δ * dist (x + R x ξ) xBar + δ * (LS * dist z zBar) := by
    refine hνD.mono fun ξ hξ ↦ ?_
    have hReq : R x ξ = S x zBar ξ := hRed hx hzBarZ hzBar hξ
    have hdecomp : x + δ • S x z ξ - xBar =
        (1 - δ) • (x - xBar) + δ • ((x + R x ξ) - xBar) + δ • (S x z ξ - S x zBar ξ) := by
      rw [hReq]; module
    have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
    calc dist (x + δ • S x z ξ) xBar
        = ‖(1 - δ) • (x - xBar) + δ • ((x + R x ξ) - xBar) +
            δ • (S x z ξ - S x zBar ξ)‖ := by rw [dist_eq_norm, hdecomp]
      _ ≤ ‖(1 - δ) • (x - xBar)‖ + ‖δ • ((x + R x ξ) - xBar)‖ +
            ‖δ • (S x z ξ - S x zBar ξ)‖ := norm_add₃_le
      _ = (1 - δ) * dist x xBar + δ * dist (x + R x ξ) xBar +
            δ * ‖S x z ξ - S x zBar ξ‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1mδ,
            Real.norm_of_nonneg hδ.1, dist_eq_norm, dist_eq_norm]
      _ ≤ (1 - δ) * dist x xBar + δ * dist (x + R x ξ) xBar +
            δ * (LS * dist z zBar) := by
          have := mul_le_mul_of_nonneg_left (hLip.norm_slow_sub_le hx hz hzBarZ hξ) hδ.1
          rw [← dist_eq_norm z zBar] at this; linarith
  have hmeas_lhs : Measurable (fun ξ ↦ dist (x + δ • S x z ξ) xBar) := by
    have hm1 : Measurable (fun ξ ↦ x + δ • S x z ξ) :=
      measurable_const.add (hS_meas.const_smul δ)
    have : (fun ξ ↦ dist (x + δ • S x z ξ) xBar) = fun ξ ↦ ‖(x + δ • S x z ξ) - xBar‖ := by
      ext ξ; rw [dist_eq_norm]
    rw [this]; exact (hm1.sub measurable_const).norm
  have hint1 : Integrable (fun _ : ER ↦ (1 - δ) * dist x xBar) ν := integrable_const _
  have hint2 : Integrable (fun ξ : ER ↦ δ * dist (x + R x ξ) xBar) ν := hint_red.const_mul δ
  have hint12 : Integrable (fun ξ : ER ↦ (1 - δ) * dist x xBar + δ * dist (x + R x ξ) xBar) ν :=
    hint1.add hint2
  have hint3 : Integrable (fun _ : ER ↦ δ * (LS * dist z zBar)) ν := integrable_const _
  have hint_rhs : Integrable (fun ξ ↦
      (1 - δ) * dist x xBar + δ * dist (x + R x ξ) xBar + δ * (LS * dist z zBar)) ν :=
    hint12.add hint3
  have hint_lhs : Integrable (fun ξ ↦ dist (x + δ • S x z ξ) xBar) ν :=
    hint_rhs.mono' hmeas_lhs.aestronglyMeasurable
      (hpt_ae.mono fun ξ hξ ↦ by rw [Real.norm_of_nonneg dist_nonneg]; exact hξ)
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt_ae
  have hrhs_eq :
      (∫ ξ, ((1 - δ) * dist x xBar + δ * dist (x + R x ξ) xBar + δ * (LS * dist z zBar)) ∂ν) =
        (1 - δ) * dist x xBar + δ * (∫ ξ, dist (x + R x ξ) xBar ∂ν) + δ * (LS * dist z zBar) := by
    rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const, integral_const,
      integral_const_mul, probReal_univ, one_smul, one_smul]
  rw [hrhs_eq] at hmono
  have hlin : (1 - δ) * dist x xBar + δ * (∫ ξ, dist (x + R x ξ) xBar ∂ν) +
      δ * (LS * dist z zBar) ≤
      (1 - δ) * dist x xBar + δ * ((1 - cS) * dist x xBar) + δ * (LS * dist z zBar) := by
    linarith [mul_le_mul_of_nonneg_left hred_le hδ.1]
  have halg : (1 - δ) * dist x xBar + δ * ((1 - cS) * dist x xBar) + δ * (LS * dist z zBar) =
      (1 - δ * cS) * dist x xBar + δ * LS * Metric.infDist z (Zeq x) := by
    rw [← hdist_z]; ring
  exact hmono.trans (hlin.trans_eq halg)

/-- One-step slow conditional expectation bound in the stochastically averaged and metrically
subregular regime: for fixed $(x, z) \in X \times Z$ and $\delta \in [0, 1]$,
$$\mathbb{E}_\nu[d_S(x + \delta \mathcal{S}(x, z, \xi), X_{\mathrm{fix}})] \le
  (1 - \delta c_S) d_S(x, X_{\mathrm{fix}}) + \delta L_{\mathcal{S}} d_F(z, Z_{\mathrm{FIX}}(x)),$$
where $c_S = \mathrm{stochAveragedContractionMargin}(\alpha, \mu)$. -/
theorem integral_infDist_slow_step_stoch_le {ES EF ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF] [MeasurableSpace ER]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES} {ν : Measure ER} [IsProbabilityMeasure ν]
    {Lfix LS LR α μ δ : ℝ}
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hSub : StochReducedAveragedSubregular X D R ν α μ) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    (hS_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → @Measurable ER ES _ (borel ES) (S x z))
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ξ ↦ Metric.infDist (x + δ • S x z ξ) (stochReducedFixedSet X D R)) ν ∧
      (∫ ξ, Metric.infDist (x + δ • S x z ξ) (stochReducedFixedSet X D R) ∂ν) ≤
        (1 - δ * stochAveragedContractionMargin α μ) *
          Metric.infDist x (stochReducedFixedSet X D R) +
          δ * LS * Metric.infDist z (Zeq x) := by
  let _ : MeasurableSpace ES := borel ES
  have _ : BorelSpace ES := ⟨rfl⟩
  let Xeq := stochReducedFixedSet X D R
  obtain ⟨xBar, hxBar, hdist_x⟩ := hSub.exists_dist_eq_infDist x
  obtain ⟨hint_red, hred_le⟩ :=
    integral_dist_add_stochReduced_le_of_averaged_subregular hSub hνD hx hxBar hdist_x
  obtain ⟨hint_d, hd_le⟩ := integral_dist_slow_step_target_le hFix hRed hLip hνD
    (hS_meas hx hz) hint_red hred_le hx hz hδ
  have hmeas_lhs : Measurable (fun ξ ↦ Metric.infDist (x + δ • S x z ξ) Xeq) :=
    (Metric.continuous_infDist_pt Xeq).measurable.comp
      (measurable_const.add ((hS_meas hx hz).const_smul δ))
  have hle_pt : ∀ ξ, Metric.infDist (x + δ • S x z ξ) Xeq ≤ dist (x + δ • S x z ξ) xBar :=
    fun _ ↦ Metric.infDist_le_dist_of_mem hxBar
  have hint_inf : Integrable (fun ξ ↦ Metric.infDist (x + δ • S x z ξ) Xeq) ν :=
    hint_d.mono' hmeas_lhs.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg Metric.infDist_nonneg]; exact hle_pt ξ)
  refine ⟨hint_inf, ?_⟩
  rw [← hdist_x]
  exact (integral_mono hint_inf hint_d hle_pt).trans hd_le

/-- One-step slow conditional expectation bound under `StochReducedContractive`: for fixed
$(x, z) \in X \times Z$ and $\delta \in [0, 1]$,
$$\mathbb{E}_\nu[d_S(x + \delta \mathcal{S}(x, z, \xi), x_\star)] \le
  (1 - \delta c_S) d_S(x, x_\star) + \delta L_{\mathcal{S}} d_F(z, Z_{\mathrm{FIX}}(x)).$$ -/
theorem integral_infDist_slow_step_contractive_le {ES EF ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF] [MeasurableSpace ER]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES} {ν : Measure ER} [IsProbabilityMeasure ν]
    {Lfix LS LR cS δ : ℝ} {xStar : ES}
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR)
    (hContr : StochReducedContractive X D R ν xStar cS) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    (hS_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → @Measurable ER ES _ (borel ES) (S x z))
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ξ ↦ dist (x + δ • S x z ξ) xStar) ν ∧
      (∫ ξ, dist (x + δ • S x z ξ) xStar ∂ν) ≤
        (1 - δ * cS) * dist x xStar + δ * LS * Metric.infDist z (Zeq x) :=
  integral_dist_slow_step_target_le hFix hRed hLip hνD (hS_meas hx hz)
    (hContr.integrable_dist hx) (hContr.integral_dist_le hx) hx hz hδ

/-- One-step fast conditional expectation bound: for fixed $(x, z) \in X \times Z$,
$\bar{x} \in X_{\mathrm{fix}}$, and $\delta \in [0, 1]$,
$$\mathbb{E}_\nu[d_F(\mathcal{F}(x, z, \xi), Z_{\mathrm{FIX}}(x + \delta \mathcal{S}(x, z, \xi)))]
  \le \delta L_{\mathrm{FIX}} L_{\mathcal{R}} d_S(x, \bar{x}) +
    (c_F + \delta L_{\mathrm{FIX}} L_{\mathcal{S}}) d_F(z, Z_{\mathrm{FIX}}(x)).$$ -/
theorem integral_infDist_fast_step_stoch_le {ES EF ER : Type*}
    [NormedAddCommGroup ES] [InnerProductSpace ℝ ES] [FiniteDimensional ℝ ES]
    [NormedAddCommGroup EF] [InnerProductSpace ℝ EF] [FiniteDimensional ℝ EF] [MeasurableSpace ER]
    {X : Set ES} {Z : Set EF} {D : Set ER} {S : ES → EF → ER → ES} {F : ES → EF → ER → EF}
    {Zeq : ES → Set EF} {R : ES → ER → ES} {ν : Measure ER} [IsProbabilityMeasure ν]
    {Lfix cF LS LR δ : ℝ} (hInv : StochForwardInvariant X Z D S F)
    (hFix : StochFastFixedPointManifold X Z D F Zeq Lfix)
    (hPara : StochFastParacontractive X Z F Zeq ν cF)
    (hRed : IsStochReducedOperator X Z D S Zeq R)
    (hLip : StochInterconnectionLipschitz X Z D S R LS LR) (hνD : ∀ᵐ ξ ∂ν, ξ ∈ D)
    (hS_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → @Measurable ER ES _ (borel ES) (S x z))
    (hF_meas : ∀ ⦃x : ES⦄, x ∈ X → ∀ ⦃z : EF⦄, z ∈ Z → @Measurable ER EF _ (borel EF) (F x z))
    {x : ES} (hx : x ∈ X) {z : EF} (hz : z ∈ Z)
    {xBar : ES} (hxBar : xBar ∈ stochReducedFixedSet X D R) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ))) ν ∧
      (∫ ξ, Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ)) ∂ν) ≤
        δ * Lfix * LR * dist x xBar + (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x) := by
  let _ : MeasurableSpace ES := borel ES
  have _ : BorelSpace ES := ⟨rfl⟩
  let _ : MeasurableSpace EF := borel EF
  have _ : BorelSpace EF := ⟨rfl⟩
  obtain ⟨zBar, hzBar, hzBar_dist⟩ := hFix.exists_dist_eq_infDist hx z
  have hzBarZ : zBar ∈ Z := hFix.subset_fast hx hzBar
  have hS_norm_pt : ∀ {ξ : ER}, ξ ∈ D →
      ‖S x z ξ‖ ≤ LS * Metric.infDist z (Zeq x) + LR * dist x xBar := fun {ξ} hξ ↦ by
    have hReq : R x ξ = S x zBar ξ := hRed hx hzBarZ hzBar hξ
    have hRxBar : R xBar ξ = 0 := hxBar.2 ξ hξ
    have hdecomp : S x z ξ = (S x z ξ - S x zBar ξ) + (R x ξ - R xBar ξ) := by
      rw [hReq, hRxBar, sub_zero, sub_add_cancel]
    calc ‖S x z ξ‖ = ‖(S x z ξ - S x zBar ξ) + (R x ξ - R xBar ξ)‖ := congr_arg norm hdecomp
      _ ≤ ‖S x z ξ - S x zBar ξ‖ + ‖R x ξ - R xBar ξ‖ := norm_add_le _ _
      _ ≤ LS * ‖z - zBar‖ + LR * ‖x - xBar‖ :=
          add_le_add (hLip.norm_slow_sub_le hx hz hzBarZ hξ)
            (hLip.norm_reduced_sub_le hx hxBar.1 hξ)
      _ = LS * Metric.infDist z (Zeq x) + LR * dist x xBar := by
          rw [← dist_eq_norm z zBar, hzBar_dist, ← dist_eq_norm x xBar]
  have hpt_ae : ∀ᵐ ξ ∂ν,
      Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ)) ≤
        Metric.infDist (F x z ξ) (Zeq x) +
          δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar) := by
    refine hνD.mono fun ξ hξ ↦ ?_
    let x' := x + δ • S x z ξ
    have hx' : x' ∈ X := hInv.slow_mem hx hz hξ hδ
    obtain ⟨zFx, hzFx, hzFx_dist⟩ := hFix.exists_dist_eq_infDist hx (F x z ξ)
    have hdist_xx' : dist x x' = δ * ‖S x z ξ‖ := by
      change dist x (x + δ • S x z ξ) = δ * ‖S x z ξ‖
      rw [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.1]
    calc Metric.infDist (F x z ξ) (Zeq x')
        ≤ Metric.infDist zFx (Zeq x') + dist (F x z ξ) zFx := Metric.infDist_le_infDist_add_dist
      _ ≤ Lfix * dist x x' + Metric.infDist (F x z ξ) (Zeq x) := by
          rw [hzFx_dist]; exact add_le_add (hFix.infDist_le hx hx' hzFx) le_rfl
      _ = Metric.infDist (F x z ξ) (Zeq x) + δ * Lfix * ‖S x z ξ‖ := by rw [hdist_xx']; ring
      _ ≤ Metric.infDist (F x z ξ) (Zeq x) +
            δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar) := by
          linarith [mul_le_mul_of_nonneg_left (hS_norm_pt hξ) (mul_nonneg hδ.1 hFix.Lfix_pos.le)]
  let f₀ : ES × EF → ℝ := fun q ↦ Metric.infDist q.2 (Zeq q.1)
  let g_ext : ES × EF → ℝ := (X ×ˢ Z).indicator f₀
  have hpair_meas : Measurable (fun ξ ↦ (x + δ • S x z ξ, F x z ξ)) :=
    (measurable_const.add ((hS_meas hx hz).const_smul δ)).prodMk (hF_meas hx hz)
  have h_ae_eq :
      (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ))) =ᵐ[ν]
        (fun ξ ↦ g_ext (x + δ • S x z ξ, F x z ξ)) :=
    hνD.mono fun ξ hξ ↦ by
      have hp : (x + δ • S x z ξ, F x z ξ) ∈ X ×ˢ Z :=
        Set.mem_prod.mpr ⟨hInv.slow_mem hx hz hξ hδ, hInv.fast_mem hx hz hξ⟩
      exact (Set.indicator_of_mem hp f₀).symm
  have hg_ext_meas : Measurable g_ext :=
    hFix.measurable_indicator_infDist_pair
      (hInv.isClosed_slow.prod hInv.isClosed_fast).measurableSet
  have h_aem : AEStronglyMeasurable
      (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ))) ν :=
    ((hg_ext_meas.comp hpair_meas).aemeasurable.congr h_ae_eq.symm).aestronglyMeasurable
  have hint_para := hPara.integrable_infDist hx hz
  have hint_const :
      Integrable (fun _ : ER ↦ δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar)) ν :=
    integrable_const _
  have hint_rhs : Integrable (fun ξ ↦
      Metric.infDist (F x z ξ) (Zeq x) +
        δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar)) ν :=
    hint_para.add hint_const
  have hint_lhs : Integrable (fun ξ ↦ Metric.infDist (F x z ξ) (Zeq (x + δ • S x z ξ))) ν :=
    hint_rhs.mono' h_aem
      (hpt_ae.mono fun ξ hξ ↦ by rw [Real.norm_of_nonneg Metric.infDist_nonneg]; exact hξ)
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono_ae hint_lhs hint_rhs hpt_ae
  have hrhs_eq :
      (∫ ξ, (Metric.infDist (F x z ξ) (Zeq x) +
          δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar)) ∂ν) =
        (∫ ξ, Metric.infDist (F x z ξ) (Zeq x) ∂ν) +
          δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar) := by
    rw [integral_add hint_para hint_const, integral_const, probReal_univ, one_smul]
  rw [hrhs_eq] at hmono
  have hlin : (∫ ξ, Metric.infDist (F x z ξ) (Zeq x) ∂ν) +
      δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar) ≤
      cF * Metric.infDist z (Zeq x) +
        δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar) := by
    linarith [hPara.integral_infDist_le hx hz]
  have halg : cF * Metric.infDist z (Zeq x) +
        δ * Lfix * (LS * Metric.infDist z (Zeq x) + LR * dist x xBar) =
      δ * Lfix * LR * dist x xBar + (cF + δ * Lfix * LS) * Metric.infDist z (Zeq x) := by ring
  exact hmono.trans (hlin.trans_eq halg)

/-- Fubini/Tonelli conditional expectation bridge for an independent state-innovation pair
`(state, noise)`: if `state` is independent of `noise`, `noise` has marginal law `ν`, `state` takes
values in a measurable set `Mset`, and the slice integral `∫ ξ, φ (p, ξ) ∂ν` is integrable and
bounded by `ψ p` for every `p ∈ Mset` with `P`-integrable `ω ↦ ψ (state ω)`, then
`ω ↦ φ (state ω, noise ω)` is `P`-integrable and its expectation is bounded by
`∫ ω, ψ (state ω) ∂P`. -/
theorem integrable_and_step_of_indepFun_prod {Ω ES EF ER : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ES] [MeasurableSpace EF] [MeasurableSpace ER]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ER} [IsProbabilityMeasure ν]
    {state : Ω → ES × EF} {noise : Ω → ER}
    (hstate_meas : Measurable state) (hnoise_meas : Measurable noise)
    (hnoise_map : Measure.map noise P = ν) (hind : IndepFun state noise P)
    {φ : (ES × EF) × ER → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ q, 0 ≤ φ q)
    {ψ : ES × EF → ℝ} (hψ_meas : Measurable ψ) (hψ_int : Integrable (fun ω ↦ ψ (state ω)) P)
    {Mset : Set (ES × EF)} (hM_meas : MeasurableSet Mset) (hstate_mem : ∀ ω, state ω ∈ Mset)
    (h_inner_le : ∀ p ∈ Mset, (∫ ξ, φ (p, ξ) ∂ν) ≤ ψ p)
    (h_inner_int : ∀ p ∈ Mset, Integrable (fun ξ ↦ φ (p, ξ)) ν) :
    Integrable (fun ω ↦ φ (state ω, noise ω)) P ∧
      (∫ ω, φ (state ω, noise ω) ∂P) ≤ ∫ ω, ψ (state ω) ∂P := by
  let μs : Measure (ES × EF) := Measure.map state P
  have hmap_prod : Measure.map (fun ω ↦ (state ω, noise ω)) P = μs.prod ν := by
    rw [hind.map_prod_eq_prod_map_map hstate_meas.aemeasurable hnoise_meas.aemeasurable, hnoise_map]
  have hψ_map_int : Integrable ψ μs :=
    (integrable_map_measure hψ_meas.aestronglyMeasurable hstate_meas.aemeasurable).mpr hψ_int
  have hμs_mem : ∀ᵐ p ∂μs, p ∈ Mset := by
    rw [MeasureTheory.ae_iff]
    change (Measure.map state P) Msetᶜ = 0
    rw [Measure.map_apply hstate_meas hM_meas.compl]
    have hemp : state ⁻¹' Msetᶜ = ∅ := by ext ω; simp [hstate_mem ω]
    rw [hemp, measure_empty]
  have hlintegral_prod :
      ∫⁻ q, ENNReal.ofReal (φ q) ∂(μs.prod ν) ≤ ∫⁻ p, ENNReal.ofReal (ψ p) ∂μs := by
    rw [lintegral_prod _ hφ_meas.ennreal_ofReal.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hμs_mem] with p hp
    have hφ_p_nn : (0 : ER → ℝ) ≤ᵐ[ν] (fun ξ ↦ φ (p, ξ)) := ae_of_all _ fun ξ ↦ hφ_nn (p, ξ)
    rw [← ofReal_integral_eq_lintegral_ofReal (h_inner_int p hp) hφ_p_nn]
    exact ENNReal.ofReal_le_ofReal (h_inner_le p hp)
  have hfin_prod : HasFiniteIntegral φ (μs.prod ν) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hφ_nn)]
    have hψ_top : ∫⁻ p, ENNReal.ofReal (ψ p) ∂μs < ⊤ := by
      have hψ_ae_nn : ∀ᵐ p ∂μs, 0 ≤ ψ p :=
        hμs_mem.mono fun p hp ↦ (integral_nonneg fun ξ ↦ hφ_nn (p, ξ)).trans (h_inner_le p hp)
      exact (hasFiniteIntegral_iff_ofReal hψ_ae_nn).mp hψ_map_int.hasFiniteIntegral
    exact hlintegral_prod.trans_lt hψ_top
  have hint_prod : Integrable φ (μs.prod ν) := ⟨hφ_meas.aestronglyMeasurable, hfin_prod⟩
  have hint_pull : Integrable (fun ω ↦ φ (state ω, noise ω)) P := by
    have hcomp := (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hstate_meas.prodMk hnoise_meas).aemeasurable).mp (hmap_prod ▸ hint_prod)
    simpa [Function.comp_def] using hcomp
  refine ⟨hint_pull, ?_⟩
  have heq_lhs : (∫ ω, φ (state ω, noise ω) ∂P) = ∫ q, φ q ∂(μs.prod ν) := by
    rw [← hmap_prod, integral_map (hstate_meas.prodMk hnoise_meas).aemeasurable
      hφ_meas.aestronglyMeasurable]
  have heq_rhs : (∫ ω, ψ (state ω) ∂P) = ∫ p, ψ p ∂μs :=
    (integral_map hstate_meas.aemeasurable hψ_meas.aestronglyMeasurable).symm
  have hint_slice : Integrable (fun p ↦ ∫ ξ, φ (p, ξ) ∂ν) μs := by
    have hnorm := ((integrable_prod_iff hφ_meas.aestronglyMeasurable).mp hint_prod).2
    refine hnorm.congr (ae_of_all _ fun p ↦ ?_)
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ Real.norm_of_nonneg (hφ_nn (p, ξ)))
  rw [heq_lhs, heq_rhs, integral_prod _ hint_prod]
  exact integral_mono_ae hint_slice hψ_map_int (hμs_mem.mono fun p hp ↦ h_inner_le p hp)

end ConditionalExpectations

end Papers.arxiv_2608_02443
