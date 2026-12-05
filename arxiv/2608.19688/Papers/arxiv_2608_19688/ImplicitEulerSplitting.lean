module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.DiscreteIntegrators
public import Papers.arxiv_2608_19688.OneStepConvergence

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Implicit General Lagrange-d'Alembert-Euler Scheme

Formalization of the implicit general Lagrange-d'Alembert-Euler integrator `generalLdeStep`
(Eq. 2.12) on `PhaseSpace n`, including its separable autonomous specialization at `Δt = 1`
(`ldeMap`), local contraction uniqueness (`ContractingWith (1 / 2)`), implicit function theorem
$C^{r+1}$ regularity on open neighborhoods of compact sets, and uniform local $C^{r+1}$ step
bounds (`exists_generalLdeStep_local_bounds`, `exists_isOpen_contDiffOn_generalLdeStep`) needed
for $O(\Delta t^2)$ consistency and $1 + L_S \Delta t$ Jacobian stability.

## Main declarations

- **General Lagrange-d'Alembert-Euler scheme (Eq. 2.12)**: `IsGeneralLdeEulerStep`,
  `isGeneralLdeEulerStep_iff`, `isGeneralLdeEulerStep_separable_one_iff`, `generalLdeStep`,
  `generalLdeStep_snd`, `generalLdeStep_spec_of_contraction`, `generalLdeStep_self`.
- **Local IFT regularity and quantitative bounds**: `exists_generalLdeStep_local_bounds`,
  `exists_isOpen_contDiffOn_generalLdeStep`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{eq: General Lagrange-d'Alembert Euler scheme}` (Eq. 2.12): `IsGeneralLdeEulerStep`,
  `isGeneralLdeEulerStep_separable_one_iff`, `generalLdeStep`, `generalLdeStep_snd`,
  `generalLdeStep_spec_of_contraction`, `generalLdeStep_self`.
- Section 2.4 Remark (`main.tex` line 568, IFT local regularity & bounds for Eq. 2.12):
  `exists_generalLdeStep_local_bounds`, `exists_isOpen_contDiffOn_generalLdeStep`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. General Lagrange-d'Alembert-Euler Scheme and Contraction Selection (Eq. 2.12) -/

section GeneralLdeScheme

/-- Implicit Lagrange-d'Alembert-Euler step relation (Eq. 2.12):
`z₁.1 = z₀.1 + Δt • ∇_p H((z₁.1, z₀.2), t₀)` and
`z₁.2 = z₀.2 + Δt • (-∇_q H((z₁.1, z₀.2), t₀) + f((z₁.1, z₀.2), t₀))`. -/
def IsGeneralLdeEulerStep {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₀ Δt : ℝ) (z₀ z₁ : PhaseSpace n) : Prop :=
  z₁.1 = z₀.1 + Δt • gradVec (fun p ↦ H ((z₁.1, p), t₀)) z₀.2 ∧
    z₁.2 = z₀.2 + Δt • (-gradVec (fun q ↦ H ((q, z₀.2), t₀)) z₁.1 + f ((z₁.1, z₀.2), t₀))

@[simp, grind =] theorem isGeneralLdeEulerStep_iff {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₀ Δt : ℝ) (z₀ z₁ : PhaseSpace n) :
    IsGeneralLdeEulerStep H f t₀ Δt z₀ z₁ ↔
      z₁.1 = z₀.1 + Δt • gradVec (fun p ↦ H ((z₁.1, p), t₀)) z₀.2 ∧
        z₁.2 = z₀.2 + Δt • (-gradVec (fun q ↦ H ((q, z₀.2), t₀)) z₁.1 + f ((z₁.1, z₀.2), t₀)) :=
  Iff.rfl

/-- Separable autonomous specialization at unit step `Δt = 1`: Eq. (2.12) reduces exactly to
`z₁ = ldeMap T U f₀ z₀` (Eq. 3.2). -/
theorem isGeneralLdeEulerStep_separable_one_iff {n : ℕ} {T U : ConfigSpace n → ℝ}
    {f₀ : PhaseSpace n → ConfigSpace n} (t₀ : ℝ) {z₀ z₁ : PhaseSpace n}
    (hT : DifferentiableAt ℝ T z₀.2) (hU : DifferentiableAt ℝ U z₁.1) :
    IsGeneralLdeEulerStep (fun x ↦ T x.1.2 + U x.1.1) (fun x ↦ f₀ x.1) t₀ 1 z₀ z₁ ↔
      z₁ = ldeMap T U f₀ z₀ := by
  have hp : gradVec (fun p ↦ T p + U z₁.1) z₀.2 = gradVec T z₀.2 := by
    rw [gradVec_add hT (differentiableAt_const _), gradVec_const, add_zero]
  have hq : gradVec (fun q ↦ T z₀.2 + U q) z₁.1 = gradVec U z₁.1 := by
    rw [gradVec_add (differentiableAt_const _) hU, gradVec_const, zero_add]
  rw [isGeneralLdeEulerStep_iff, Prod.ext_iff, ldeMap_fst, ldeMap_snd]
  dsimp only
  rw [hp, hq, one_smul, one_smul]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  · rw [← h1, h2]; abel
  · rw [h1, h2]; abel

private noncomputable def ldeQOp {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ Δt : ℝ) (z₀ : PhaseSpace n) (q₁ : ConfigSpace n) : ConfigSpace n :=
  z₀.1 + Δt • gradVec (fun p ↦ H ((q₁, p), t₀)) z₀.2

private lemma ldeQOp_zero_dt {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ : ℝ) (z₀ : PhaseSpace n) (q₁ : ConfigSpace n) :
    ldeQOp H t₀ 0 z₀ q₁ = z₀.1 := by
  simp [ldeQOp]

private def IsLdeQContractionBall {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ Δt : ℝ) (z₀ : PhaseSpace n) (ρ : ℝ) : Prop :=
  0 < ρ ∧
    Set.MapsTo (ldeQOp H t₀ Δt z₀) (Metric.closedBall z₀.1 ρ) (Metric.closedBall z₀.1 ρ) ∧
    ∀ q₁ ∈ Metric.closedBall z₀.1 ρ, ∀ q₂ ∈ Metric.closedBall z₀.1 ρ,
      dist (ldeQOp H t₀ Δt z₀ q₁) (ldeQOp H t₀ Δt z₀ q₂) ≤ (1 / 2 : ℝ) * dist q₁ q₂

private theorem ldeQBallContracting {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ Δt : ℝ) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsLdeQContractionBall H t₀ Δt z₀ ρ) :
    ContractingWith (1 / 2 : NNReal)
      (hball.2.1.restrict (ldeQOp H t₀ Δt z₀)
        (Metric.closedBall z₀.1 ρ) (Metric.closedBall z₀.1 ρ)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  change dist (ldeQOp H t₀ Δt z₀ a.1) (ldeQOp H t₀ Δt z₀ b.1) ≤
    ((1 / 2 : NNReal) : ℝ) * dist a.1 b.1
  norm_num
  exact hball.2.2 a.1 a.2 b.1 b.2

private noncomputable def ldeQBallFixedPoint {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ Δt : ℝ) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsLdeQContractionBall H t₀ Δt z₀ ρ) : ConfigSpace n := by
  have : Nonempty (Metric.closedBall z₀.1 ρ) := ⟨⟨z₀.1, Metric.mem_closedBall_self hball.1.le⟩⟩
  have : CompleteSpace (Metric.closedBall z₀.1 ρ) := Metric.isClosed_closedBall.completeSpace_coe
  exact (ContractingWith.fixedPoint _ (ldeQBallContracting H t₀ Δt z₀ hball)).1

private lemma ldeQBallFixedPoint_spec {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₀ Δt : ℝ) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsLdeQContractionBall H t₀ Δt z₀ ρ) :
    ldeQBallFixedPoint H t₀ Δt z₀ hball ∈ Metric.closedBall z₀.1 ρ ∧
      ldeQOp H t₀ Δt z₀ (ldeQBallFixedPoint H t₀ Δt z₀ hball) =
        ldeQBallFixedPoint H t₀ Δt z₀ hball ∧
      ∀ q₁ ∈ Metric.closedBall z₀.1 ρ, ldeQOp H t₀ Δt z₀ q₁ = q₁ →
        q₁ = ldeQBallFixedPoint H t₀ Δt z₀ hball := by
  have : Nonempty (Metric.closedBall z₀.1 ρ) := ⟨⟨z₀.1, Metric.mem_closedBall_self hball.1.le⟩⟩
  have : CompleteSpace (Metric.closedBall z₀.1 ρ) := Metric.isClosed_closedBall.completeSpace_coe
  let hcw := ldeQBallContracting H t₀ Δt z₀ hball
  refine ⟨(ContractingWith.fixedPoint _ hcw).2, congrArg Subtype.val hcw.fixedPoint_isFixedPt,
    fun q₁ hq₁ hfix ↦ ?_⟩
  have hfix' : Function.IsFixedPt
      (hball.2.1.restrict (ldeQOp H t₀ Δt z₀)
        (Metric.closedBall z₀.1 ρ) (Metric.closedBall z₀.1 ρ)) ⟨q₁, hq₁⟩ :=
    Subtype.ext hfix
  exact congrArg Subtype.val (hcw.fixedPoint_unique hfix')

private noncomputable def generalLdeQ {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) : ConfigSpace n :=
  @dite _ (∃ ρ : ℝ, IsLdeQContractionBall H t₀ (t₁ - t₀) z₀ ρ)
    (Classical.propDecidable _)
    (fun h ↦ ldeQBallFixedPoint H t₀ (t₁ - t₀) z₀ (Classical.choose_spec h))
    (fun _ ↦ z₀.1)

private lemma generalLdeQ_spec_of_ball {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hball : IsLdeQContractionBall H t₀ (t₁ - t₀) z₀ ρ) :
    generalLdeQ H t₁ t₀ z₀ ∈ Metric.closedBall z₀.1 ρ ∧
      ldeQOp H t₀ (t₁ - t₀) z₀ (generalLdeQ H t₁ t₀ z₀) = generalLdeQ H t₁ t₀ z₀ ∧
      ∀ q₁ ∈ Metric.closedBall z₀.1 ρ, ldeQOp H t₀ (t₁ - t₀) z₀ q₁ = q₁ →
        q₁ = generalLdeQ H t₁ t₀ z₀ := by
  classical
  have hex : ∃ r : ℝ, IsLdeQContractionBall H t₀ (t₁ - t₀) z₀ r := ⟨ρ, hball⟩
  have hq : generalLdeQ H t₁ t₀ z₀ =
      ldeQBallFixedPoint H t₀ (t₁ - t₀) z₀ (Classical.choose_spec hex) := by
    simp only [generalLdeQ, hex, ↓reduceDIte]
  set r₀ := Classical.choose hex
  have hr₀ := Classical.choose_spec hex
  obtain ⟨hmem₀, hfix₀, hunique₀⟩ := ldeQBallFixedPoint_spec H t₀ (t₁ - t₀) z₀ hr₀
  obtain ⟨hmem, hfix, hunique⟩ := ldeQBallFixedPoint_spec H t₀ (t₁ - t₀) z₀ hball
  have heq_ball : ldeQBallFixedPoint H t₀ (t₁ - t₀) z₀ hr₀ =
      ldeQBallFixedPoint H t₀ (t₁ - t₀) z₀ hball := by
    rcases le_total r₀ ρ with hle | hle
    · exact hunique _ (Metric.closedBall_subset_closedBall hle hmem₀) hfix₀
    · exact (hunique₀ _ (Metric.closedBall_subset_closedBall hle hmem) hfix).symm
  rw [hq, heq_ball]
  exact ⟨hmem, hfix, hunique⟩

/-- Canonical contraction-selected general Lagrange-d'Alembert-Euler step `Φ^{H, f}_{t₁, t₀}`
(Eq. 2.12): selects `q₁` via `ContractingWith (1 / 2)` on a contraction ball around `z₀.1`
(defaulting to `z₀.1` if none exists) and updates `p₁` explicitly using `(q₁, z₀.2, t₀)`. -/
noncomputable def generalLdeStep {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) : PhaseSpace n :=
  let q₁ := generalLdeQ H t₁ t₀ z₀
  (q₁, z₀.2 + (t₁ - t₀) • (-gradVec (fun q ↦ H ((q, z₀.2), t₀)) q₁ + f ((q₁, z₀.2), t₀)))

private lemma generalLdeStep_fst_eq_generalLdeQ {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    (generalLdeStep H f t₁ t₀ z₀).1 = generalLdeQ H t₁ t₀ z₀ := rfl

private lemma generalLdeStep_snd_eq {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    (generalLdeStep H f t₁ t₀ z₀).2 =
      z₀.2 + (t₁ - t₀) • (-gradVec (fun q ↦ H ((q, z₀.2), t₀)) (generalLdeQ H t₁ t₀ z₀) +
        f ((generalLdeQ H t₁ t₀ z₀, z₀.2), t₀)) := rfl

@[simp, grind =] theorem generalLdeStep_snd {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) :
    (generalLdeStep H f t₁ t₀ z₀).2 =
      z₀.2 + (t₁ - t₀) •
        (-gradVec (fun q ↦ H ((q, z₀.2), t₀)) (generalLdeStep H f t₁ t₀ z₀).1 +
          f (((generalLdeStep H f t₁ t₀ z₀).1, z₀.2), t₀)) := by
  rw [generalLdeStep_snd_eq, generalLdeStep_fst_eq_generalLdeQ]

/-- Whenever the implicit `q₁`-fixed-point operator is a `1/2`-contraction mapping
`Metric.closedBall z₀.1 ρ` into itself, `generalLdeStep H f t₁ t₀ z₀` lies in that ball,
solves `IsGeneralLdeEulerStep H f t₀ (t₁ - t₀) z₀`, and is the unique fixed point in that ball. -/
theorem generalLdeStep_spec_of_contraction {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₁ t₀ : ℝ) (z₀ : PhaseSpace n) {ρ : ℝ}
    (hρ : 0 < ρ)
    (hmaps : ∀ q₁ ∈ Metric.closedBall z₀.1 ρ,
      dist (z₀.1 + (t₁ - t₀) • gradVec (fun p ↦ H ((q₁, p), t₀)) z₀.2) z₀.1 ≤ ρ)
    (hlip : ∀ q₁ ∈ Metric.closedBall z₀.1 ρ, ∀ q₂ ∈ Metric.closedBall z₀.1 ρ,
      dist (z₀.1 + (t₁ - t₀) • gradVec (fun p ↦ H ((q₁, p), t₀)) z₀.2)
        (z₀.1 + (t₁ - t₀) • gradVec (fun p ↦ H ((q₂, p), t₀)) z₀.2) ≤
        (1 / 2 : ℝ) * dist q₁ q₂) :
    (generalLdeStep H f t₁ t₀ z₀).1 ∈ Metric.closedBall z₀.1 ρ ∧
      IsGeneralLdeEulerStep H f t₀ (t₁ - t₀) z₀ (generalLdeStep H f t₁ t₀ z₀) ∧
      ∀ q₁ ∈ Metric.closedBall z₀.1 ρ,
        q₁ = z₀.1 + (t₁ - t₀) • gradVec (fun p ↦ H ((q₁, p), t₀)) z₀.2 →
          q₁ = (generalLdeStep H f t₁ t₀ z₀).1 := by
  have hball : IsLdeQContractionBall H t₀ (t₁ - t₀) z₀ ρ :=
    ⟨hρ, fun q₁ hq₁ ↦ by simpa [Metric.mem_closedBall, ldeQOp] using hmaps q₁ hq₁, hlip⟩
  obtain ⟨hmem, hfix, hunique⟩ := generalLdeQ_spec_of_ball H t₁ t₀ z₀ hball
  rw [← generalLdeStep_fst_eq_generalLdeQ (f := f)] at hmem hfix hunique
  refine ⟨hmem, ⟨?_, generalLdeStep_snd H f t₁ t₀ z₀⟩, fun q₁ hq₁ hq_eq ↦ hunique q₁ hq₁ ?_⟩
  · simpa [ldeQOp] using hfix.symm
  · simpa [ldeQOp] using hq_eq.symm

/-- Zero-step identity: `generalLdeStep H f t₀ t₀ z = z`. -/
@[simp, grind =] theorem generalLdeStep_self {n : ℕ} (H : PhaseSpace n × ℝ → ℝ)
    (f : PhaseSpace n × ℝ → ConfigSpace n) (t₀ : ℝ) (z : PhaseSpace n) :
    generalLdeStep H f t₀ t₀ z = z := by
  have hspec := generalLdeStep_spec_of_contraction H f t₀ t₀ z zero_lt_one
    (fun q₁ _ ↦ by simp [sub_self]) (fun q₁ _ q₂ _ ↦ by simp [sub_self, dist_nonneg])
  have hq : (generalLdeStep H f t₀ t₀ z).1 = z.1 :=
    (hspec.2.2 z.1 (Metric.mem_closedBall_self zero_le_one) (by simp [sub_self])).symm
  exact Prod.ext hq (by simp [generalLdeStep_snd, sub_self])

section LocalEngineHelpers

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_id_of_two_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) (x : E) :
    iteratedFDeriv ℝ m (id : E → E) x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    show (fun y : E ↦ fderiv ℝ (id : E → E) y) = fun _ ↦ ContinuousLinearMap.id ℝ E from
      funext fun _ ↦ fderiv_fun_id,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero]

private lemma crNormOn_const_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (c : ℝ) {h : E → F} (hh : ContDiffOn ℝ (r : ℕ∞) h U) :
    crNormOn r K (fun x ↦ c • h x) ≤ |c| * crNormOn r K h := by
  rw [crNormOn_le_iff hK (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hU hKU (hh.const_smul c) hm)
    (mul_nonneg (abs_nonneg c) (crNormOn_nonneg r K h))]
  intro m hm x hx
  have hat : ContDiffAt ℝ (m : ℕ∞) h x :=
    (hh.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hm)
  change ‖iteratedFDeriv ℝ m (c • h) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hat, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_crNormOn hK hU hKU hh hm hx)
    (abs_nonneg c)

private lemma crNormOn_clm_comp_left_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℕ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) {h : E → F} (hh : ContDiffOn ℝ (r : ℕ∞) h U) :
    crNormOn r K (⇑L ∘ h) ≤ crNormOn r K h := by
  rw [crNormOn_le_iff hK (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hU hKU
    (L.contDiff.comp_contDiffOn hh) hm) (crNormOn_nonneg r K h)]
  intro m hm x hx
  rw [L.iteratedFDeriv_comp_left (hh.contDiffAt (hU.mem_nhds (hKU hx))) (by exact_mod_cast hm)]
  exact ((L.norm_compContinuousMultilinearMap_le _).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))).trans
    (norm_iteratedFDeriv_le_crNormOn hK hU hKU hh hm hx)

private lemma crNormOn_prodMk_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {r : ℕ} {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {h₁ : E → F} {h₂ : E → G} (hh₁ : ContDiffOn ℝ (r : ℕ∞) h₁ U)
    (hh₂ : ContDiffOn ℝ (r : ℕ∞) h₂ U) :
    crNormOn r K (fun x ↦ (h₁ x, h₂ x)) ≤ crNormOn r K h₁ + crNormOn r K h₂ := by
  let ι₁ := ContinuousLinearMap.inl ℝ F G
  let ι₂ := ContinuousLinearMap.inr ℝ F G
  have hι₁ : ‖ι₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [ι₁]
  have hι₂ : ‖ι₂‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [ι₂]
  have heq : (fun x ↦ (h₁ x, h₂ x)) = fun x ↦ (⇑ι₁ ∘ h₁) x + (⇑ι₂ ∘ h₂) x := by
    ext x <;> simp [ι₁, ι₂]
  rw [heq]
  exact (crNormOn_add_le hK hU hKU (ι₁.contDiff.comp_contDiffOn hh₁)
    (ι₂.contDiff.comp_contDiffOn hh₂)).trans
    (add_le_add (crNormOn_clm_comp_left_le hK hU hKU ι₁ hι₁ hh₁)
      (crNormOn_clm_comp_left_le hK hU hKU ι₂ hι₂ hh₂))

private lemma slice_iteratedFDeriv_eq_pull_left {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {V : Set X} (hV : IsOpen V) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (V ×ˢ Set.Icc 0 T)) {j : ℕ} (hj : j ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) {x : X} (hx : x ∈ V) :
    let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
    iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x =
      pull (iteratedFDerivWithin ℝ j Ψ (V ×ˢ Set.Icc 0 T) (x, t)) := by
  intro ι₁ pull
  let S_box : Set (X × ℝ) := V ×ˢ Set.Icc 0 T
  let a : X × ℝ := (0, t)
  have hpre_V : (⇑ι₁) ⁻¹' ((-a) +ᵥ S_box) = V := by
    ext y; simp [ι₁, a, S_box, Set.mem_vadd_set_iff_neg_vadd_mem, ht]
  have hvadd_eq : (-a) +ᵥ S_box = V ×ˢ Set.Icc (-t) (T - t) := by
    ext q; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, S_box, a,
      Prod.fst_add, Prod.snd_add, zero_add, Set.mem_prod, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have hap : a + ι₁ x = (x, t) := by ext <;> simp [a, ι₁]
  have hshift_cont : ContDiffOn ℝ (k : ℕ∞) (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) :=
    hΨ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hq; exact hq
  have hclm := ContinuousLinearMap.iteratedFDerivWithin_comp_right ι₁ hshift_cont
    (hvadd_eq ▸ _root_.UniqueDiffOn.prod hV.uniqueDiffOn
      (uniqueDiffOn_Icc (by linarith : -t < T - t)))
    (by rw [hpre_V]; exact hV.uniqueDiffOn)
    (x := x)
    (by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hap]; exact ⟨hx, ht⟩)
    (i := j) (by exact_mod_cast hj)
  have hcomp_eq : ((fun q : X × ℝ ↦ Ψ (a + q)) ∘ ⇑ι₁) = fun y : X ↦ Ψ (y, t) := by
    ext y; simp [ι₁, a]
  have hshift_eq : iteratedFDerivWithin ℝ j (fun q : X × ℝ ↦ Ψ (a + q)) ((-a) +ᵥ S_box) (ι₁ x) =
      iteratedFDerivWithin ℝ j Ψ S_box (x, t) := by
    rw [iteratedFDerivWithin_comp_add_left j a (ι₁ x), vadd_neg_vadd, hap]
  ext v
  conv_lhs => rw [← iteratedFDerivWithin_of_isOpen j hV hx, ← hpre_V, ← hcomp_eq, hclm, hshift_eq]
  simp [S_box, pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

private lemma exists_uniform_iteratedFDeriv_slice_bound {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {T : ℝ} (hT : 0 < T)
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {Ψ : X × ℝ → F}
    (hΨ : ContDiffOn ℝ (k : ℕ∞) Ψ (V ×ˢ Set.Icc 0 T)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j ≤ k, ∀ t ∈ Set.Icc 0 T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y : X ↦ Ψ (y, t)) x‖ ≤ B := by
  let S_box : Set (X × ℝ) := V ×ˢ Set.Icc 0 T
  have hS_ud : UniqueDiffOn ℝ S_box := hV.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hKS : K ×ˢ Set.Icc 0 T ⊆ S_box := Set.prod_mono_left hKV
  have hKS_comp : IsCompact (K ×ˢ Set.Icc 0 T) := hK.prod isCompact_Icc
  have hj_bdd : ∀ j ≤ k, ∃ B_j : ℝ, 0 ≤ B_j ∧
      ∀ p ∈ K ×ˢ Set.Icc 0 T, ‖iteratedFDerivWithin ℝ j Ψ S_box p‖ ≤ B_j := by
    intro j hj
    have hcont : ContinuousOn (fun p ↦ ‖iteratedFDerivWithin ℝ j Ψ S_box p‖) (K ×ˢ Set.Icc 0 T) :=
      (continuous_norm.comp_continuousOn
        (hΨ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hS_ud)).mono hKS
    obtain ⟨B_j, hBj⟩ := hKS_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B_j 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have h := hBj p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  choose B_seq hB_seq using hj_bdd
  let B_fun : ℕ → ℝ := fun j ↦ if hj : j ≤ k then B_seq j hj else 0
  let B : ℝ := (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩ B_fun + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ B_fun 0 := by simpa [B_fun] using (hB_seq 0 (Nat.zero_le k)).1
    have hle := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.succ_pos k))
    dsimp only [B]; linarith
  refine ⟨B, hB_pos, fun j hj t ht x hx ↦ ?_⟩
  let ι₁ : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ X ℝ
  let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X × ℝ) F →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) F :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₁
  have hpull_norm : ‖pull‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, one_mul]
    have hnorm_eq : (∏ i, ‖ι₁ (v i)‖) = ∏ i, ‖v i‖ :=
      Finset.prod_congr rfl fun i _ ↦ by simp [ι₁, Prod.norm_def]
    simpa only [hnorm_eq] using M.le_opNorm fun i ↦ ι₁ (v i)
  rw [slice_iteratedFDeriv_eq_pull_left hT hV hΨ hj ht (hKV hx)]
  have hBj_le : ‖iteratedFDerivWithin ℝ j Ψ S_box (x, t)‖ ≤ B := by
    refine ((hB_seq j hj).2 (x, t) ⟨hx, ht⟩).trans ?_
    have h1 : B_seq j hj ≤ B_fun j := by simp [B_fun, hj]
    have h2 := Finset.le_sup' B_fun (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    dsimp only [B]; linarith
  exact (pull.le_opNorm _).trans
    ((mul_le_mul hpull_norm hBj_le (norm_nonneg _) zero_le_one).trans_eq (one_mul B))

private lemma ldeQ_contDiffOn_of_bounds {n r : ℕ} {U_S K_dom V_dom : Set (PhaseSpace n)}
    (hU_open : IsOpen U_S) (hV_open : IsOpen V_dom) (hKV : K_dom ⊆ V_dom)
    {ρ B_G Δt t₀ : ℝ} (hρ_pos : 0 < ρ) (hBG_pos : 0 < B_G)
    (hΔt_rho : |Δt| * B_G ≤ ρ / 2) (hΔt_half : |Δt| * B_G ≤ 1 / 2)
    (hball_mem_K : ∀ z ∈ U_S, ∀ y : PhaseSpace n, dist y z ≤ ρ → y ∈ K_dom)
    {H : PhaseSpace n × ℝ → ℝ} (f : PhaseSpace n × ℝ → ConfigSpace n)
    {G_t : PhaseSpace n → ConfigSpace n}
    (hGt_eq : ∀ z : PhaseSpace n, G_t z = gradVec (fun p ↦ H ((z.1, p), t₀)) z.2)
    (hGt_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) G_t V_dom)
    (hBG : ∀ j ≤ r + 1, ∀ y ∈ K_dom, ‖iteratedFDeriv ℝ j G_t y‖ ≤ B_G) :
    let Φ : PhaseSpace n → PhaseSpace n := generalLdeStep H f (t₀ + Δt) t₀
    (∀ z ∈ U_S, (Φ z).1 ∈ Metric.closedBall z.1 ρ ∧
      IsGeneralLdeEulerStep H f t₀ Δt z (Φ z) ∧
      dist (Φ z).1 z.1 ≤ ρ / 2) ∧
    ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fun z ↦ (Φ z).1) U_S := by
  let in_q : ConfigSpace n →L[ℝ] PhaseSpace n := ContinuousLinearMap.inl ℝ _ _
  have hinq_norm : ‖in_q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [in_q]
  have hGt_c1 : ContDiffOn ℝ 1 G_t V_dom := hGt_cd.of_le (by norm_cast; omega)
  have hGt_lip : ∀ z ∈ U_S, ∀ q₁ ∈ Metric.closedBall z.1 ρ, ∀ q₂ ∈ Metric.closedBall z.1 ρ,
      ‖G_t (q₁, z.2) - G_t (q₂, z.2)‖ ≤ B_G * ‖q₁ - q₂‖ := by
    intro z hz q₁ hq₁ q₂ hq₂
    have hmem : ∀ q ∈ Metric.closedBall z.1 ρ, (q, z.2) ∈ K_dom := fun q hq ↦
      hball_mem_K z hz (q, z.2) (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact Metric.mem_closedBall.mp hq)
    have hdiff : ∀ q ∈ Metric.closedBall z.1 ρ, DifferentiableAt ℝ (fun q' ↦ G_t (q', z.2)) q :=
      fun q hq ↦ ((hGt_c1.contDiffAt (hV_open.mem_nhds (hKV (hmem q hq)))).differentiableAt
        one_ne_zero).comp q (by fun_prop)
    have hder_le : ∀ q ∈ Metric.closedBall z.1 ρ,
        ‖fderiv ℝ (fun q' ↦ G_t (q', z.2)) q‖ ≤ B_G := fun q hq ↦ by
      have hg_at : DifferentiableAt ℝ G_t (q, z.2) :=
        (hGt_c1.contDiffAt (hV_open.mem_nhds (hKV (hmem q hq)))).differentiableAt one_ne_zero
      have hlin : HasFDerivAt (fun q' : ConfigSpace n ↦ (q', z.2)) in_q q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const z.2 q)
      rw [show (fun q' : ConfigSpace n ↦ G_t (q', z.2)) = G_t ∘ fun q' ↦ (q', z.2) from rfl,
        (hg_at.hasFDerivAt.comp q hlin).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact (mul_le_mul (hBG 1 (by omega) (q, z.2) (hmem q hq)) hinq_norm
        (norm_nonneg _) hBG_pos.le).trans_eq (mul_one _)
    exact (convex_closedBall z.1 ρ).norm_image_sub_le_of_norm_fderiv_le hdiff hder_le hq₂ hq₁
  let Φ : PhaseSpace n → PhaseSpace n := generalLdeStep H f (t₀ + Δt) t₀
  let q₁ : PhaseSpace n → ConfigSpace n := fun z ↦ (Φ z).1
  have hΦ_spec : ∀ z ∈ U_S, q₁ z ∈ Metric.closedBall z.1 ρ ∧
      IsGeneralLdeEulerStep H f t₀ Δt z (Φ z) ∧
      ∀ q' ∈ Metric.closedBall z.1 ρ,
        q' = z.1 + Δt • G_t (q', z.2) → q' = q₁ z := by
    intro z hz
    have hsp := generalLdeStep_spec_of_contraction H f (t₀ + Δt) t₀ z hρ_pos
      (fun q' hq' ↦ by
        have hmemK : (q', z.2) ∈ K_dom := hball_mem_K z hz (q', z.2) (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact Metric.mem_closedBall.mp hq')
        rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          ← hGt_eq (q', z.2)]
        have h0 := hBG 0 (Nat.zero_le _) (q', z.2) hmemK
        rw [norm_iteratedFDeriv_zero] at h0
        exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg Δt)).trans (hΔt_rho.trans (by linarith)))
      (fun q₁' hq₁' q₂' hq₂' ↦ by
        simp only [add_sub_cancel_left, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
          norm_smul, Real.norm_eq_abs]
        rw [← hGt_eq (q₁', z.2), ← hGt_eq (q₂', z.2)]
        exact ((mul_le_mul_of_nonneg_left (hGt_lip z hz q₁' hq₁' q₂' hq₂') (abs_nonneg Δt)).trans_eq
          (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hΔt_half (norm_nonneg _)))
    refine ⟨hsp.1, ?_, fun q' hq' hfix ↦ hsp.2.2 q' hq' ?_⟩
    · simpa only [Φ, add_sub_cancel_left] using hsp.2.1
    · rw [add_sub_cancel_left, ← hGt_eq (q', z.2)]; exact hfix
  have hq₁_half : ∀ z ∈ U_S, dist (q₁ z) z.1 ≤ ρ / 2 := fun z hz ↦ by
    have heq : q₁ z = z.1 + Δt • G_t (q₁ z, z.2) := by
      simpa only [q₁, Φ, hGt_eq (q₁ z, z.2)] using (hΦ_spec z hz).2.1.1
    have hmemK : (q₁ z, z.2) ∈ K_dom := hball_mem_K z hz (q₁ z, z.2) (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact Metric.mem_closedBall.mp (hΦ_spec z hz).1)
    rw [dist_eq_norm, heq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h0 := hBG 0 (Nat.zero_le _) (q₁ z, z.2) hmemK
    rw [norm_iteratedFDeriv_zero] at h0
    exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg Δt)).trans hΔt_rho
  refine ⟨fun z hz ↦ ⟨(hΦ_spec z hz).1, (hΦ_spec z hz).2.1, hq₁_half z hz⟩, ?_⟩
  let V_R : Set (PhaseSpace n × ConfigSpace n) := { y | y.1 ∈ U_S ∧ dist y.2 y.1.1 < ρ }
  have hVR_open : IsOpen V_R :=
    (hU_open.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist (continuous_fst.comp continuous_fst)) continuous_const)
  let mix : PhaseSpace n × ConfigSpace n → PhaseSpace n := fun y ↦ (y.2, y.1.2)
  have hmix_cd : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) mix := by dsimp only [mix]; fun_prop
  have hmix_maps : Set.MapsTo mix V_R V_dom := fun y hy ↦ hKV (hball_mem_K y.1 hy.1 (mix y) (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hy.2.le))
  let R : PhaseSpace n × ConfigSpace n → ConfigSpace n := fun y ↦ y.2 - y.1.1 - Δt • G_t (mix y)
  have hR_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) R V_R :=
    (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)).contDiffOn.sub
      ((hGt_cd.comp hmix_cd.contDiffOn hmix_maps).const_smul Δt)
  intro z₀ hz₀
  let q₁₀ : ConfigSpace n := q₁ z₀
  have hy₀ : (z₀, q₁₀) ∈ V_R := ⟨hz₀, by linarith [hq₁_half z₀ hz₀]⟩
  have hR₀ : R (z₀, q₁₀) = 0 := by
    dsimp only [R, q₁₀, mix]
    rw [sub_eq_zero, sub_eq_iff_eq_add', hGt_eq]
    exact (hΦ_spec z₀ hz₀).2.1.1
  let A : ConfigSpace n →L[ℝ] ConfigSpace n := Δt • ((fderiv ℝ G_t (mix (z₀, q₁₀))).comp in_q)
  have hder_inr : fderiv ℝ R (z₀, q₁₀) ∘L ContinuousLinearMap.inr ℝ (PhaseSpace n)
      (ConfigSpace n) = ContinuousLinearMap.id ℝ (ConfigSpace n) - A := by
    have hmix_in : HasFDerivAt (fun q : ConfigSpace n ↦ mix (z₀, q)) in_q q₁₀ :=
      (hasFDerivAt_id q₁₀).prodMk (hasFDerivAt_const z₀.2 q₁₀)
    have hG_at : DifferentiableAt ℝ G_t (mix (z₀, q₁₀)) :=
      (hGt_c1.contDiffAt (hV_open.mem_nhds (hmix_maps hy₀))).differentiableAt one_ne_zero
    have hR_part : HasFDerivAt (fun q : ConfigSpace n ↦ R (z₀, q))
        (ContinuousLinearMap.id ℝ (ConfigSpace n) - A) q₁₀ :=
      ((hasFDerivAt_id q₁₀).sub_const z₀.1).sub
        ((hG_at.hasFDerivAt.comp q₁₀ hmix_in).const_smul Δt)
    have hR_comp : HasFDerivAt (fun q : ConfigSpace n ↦ R (z₀, q))
        ((fderiv ℝ R (z₀, q₁₀)).comp
          (ContinuousLinearMap.inr ℝ (PhaseSpace n) (ConfigSpace n))) q₁₀ :=
      ((hR_cd.contDiffAt (hVR_open.mem_nhds hy₀)).differentiableAt (by norm_cast)).hasFDerivAt.comp
        q₁₀ ((hasFDerivAt_const z₀ q₁₀).prodMk (hasFDerivAt_id q₁₀))
    exact hR_comp.unique hR_part
  have hA_half : ‖A‖ ≤ 1 / 2 := by
    have hmemK : mix (z₀, q₁₀) ∈ K_dom := hball_mem_K z₀ hz₀ (mix (z₀, q₁₀)) (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hy₀.2.le)
    have h1 : ‖fderiv ℝ G_t (mix (z₀, q₁₀))‖ ≤ B_G := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hBG 1 (by omega) _ hmemK
    dsimp only [A]; rw [norm_smul, Real.norm_eq_abs]
    calc |Δt| * ‖(fderiv ℝ G_t (mix (z₀, q₁₀))).comp in_q‖
      _ ≤ |Δt| * (‖fderiv ℝ G_t (mix (z₀, q₁₀))‖ * ‖in_q‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg Δt)
      _ ≤ |Δt| * (B_G * 1) := by gcongr
      _ ≤ 1 / 2 := by simpa only [mul_one] using hΔt_half
  have hi : (fderiv ℝ R (z₀, q₁₀) ∘L
      ContinuousLinearMap.inr ℝ (PhaseSpace n) (ConfigSpace n)).IsInvertible := by
    rw [hder_inr]
    rcases subsingleton_or_nontrivial (ConfigSpace n) with _ | _
    · exact ⟨ContinuousLinearEquiv.refl ℝ (ConfigSpace n),
        ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    · refine ContinuousLinearMap.isInvertible_of_norm_sub_le_half
        (ContinuousLinearEquiv.refl ℝ (ConfigSpace n)) ?_
      have hsub_id : (ContinuousLinearMap.id ℝ (ConfigSpace n) - A) -
          (ContinuousLinearEquiv.refl ℝ (ConfigSpace n) :
            ConfigSpace n →L[ℝ] ConfigSpace n) = -A :=
        ContinuousLinearMap.ext fun _ ↦ by simp
      rw [hsub_id, nnNorm_neg]
      have hrefl_pos : 0 < ‖((ContinuousLinearEquiv.refl ℝ (ConfigSpace n)).symm :
          ConfigSpace n →L[ℝ] ConfigSpace n)‖₊ := by
        rw [nnNorm_pos]; intro h0; obtain ⟨v, hv⟩ := exists_ne (0 : ConfigSpace n)
        exact hv (by simpa using DFunLike.congr_fun h0 v)
      have hrefl_le : ‖((ContinuousLinearEquiv.refl ℝ (ConfigSpace n)).symm :
          ConfigSpace n →L[ℝ] ConfigSpace n)‖₊ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hhalf : ‖A‖₊ ≤ 1 / 2 := by rw [← NNReal.coe_le_coe]; push_cast; exact hA_half
      exact hhalf.trans
        (div_le_div_of_nonneg_right ((one_le_inv₀ hrefl_pos).mpr hrefl_le) (by norm_num))
  have hn : (((r + 1 : ℕ) : ℕ∞) : ℕ∞ω) ≠ 0 := by norm_cast
  obtain ⟨W₀, hW₀_open, hz₀_W₀, hψ_cd⟩ :=
    hR_cd.exists_isOpen_contDiffOn_implicitFunction hVR_open hy₀ hn hi
  set ψ := (hR_cd.contDiffAt (hVR_open.mem_nhds hy₀)).implicitFunction hn hi
  have hψ_at : ψ z₀ = q₁₀ :=
    (hR_cd.contDiffAt (hVR_open.mem_nhds hy₀)).implicitFunction_apply_self hn hi
  have hψ_eq_R : ∀ᶠ z in 𝓝 z₀, R (z, ψ z) = 0 := by
    filter_upwards [(hR_cd.contDiffAt (hVR_open.mem_nhds hy₀)).eventually_apply_implicitFunction
      hn hi] with z hz
    rwa [hR₀] at hz
  have hψ_ball : ∀ᶠ z in 𝓝 z₀, ψ z ∈ Metric.closedBall z.1 ρ := by
    have hcont_dist : ContinuousAt (fun z : PhaseSpace n ↦ dist (ψ z) z.1) z₀ :=
      ((hψ_cd.continuousOn.continuousAt (hW₀_open.mem_nhds hz₀_W₀)).dist
        continuous_fst.continuousAt)
    have hlt₀ : dist (ψ z₀) z₀.1 < ρ := by rw [hψ_at]; linarith [hq₁_half z₀ hz₀]
    filter_upwards [hcont_dist.eventually (gt_mem_nhds hlt₀)] with z hz
    exact Metric.mem_closedBall.mpr hz.le
  have hev_eq : ψ =ᶠ[𝓝 z₀] q₁ := by
    filter_upwards [hψ_eq_R, hψ_ball, hU_open.mem_nhds hz₀] with z hRz hbz hzU
    have hfix : ψ z = z.1 + Δt • G_t (ψ z, z.2) := by
      dsimp only [R, mix] at hRz; rw [← sub_eq_zero]; simpa [sub_sub] using hRz
    exact (hΦ_spec z hzU).2.2 (ψ z) hbz hfix
  exact ((hψ_cd.contDiffAt (hW₀_open.mem_nhds hz₀_W₀)).congr_of_eventuallyEq
    hev_eq.symm).contDiffWithinAt

private lemma ldeQ_iteratedFDeriv_sub_fst_le {n r : ℕ} {U_S K_dom V_dom : Set (PhaseSpace n)}
    (hU_open : IsOpen U_S) (hV_open : IsOpen V_dom) (hKV : K_dom ⊆ V_dom)
    {δ_S B_G Δt : ℝ} (hδS_pos : 0 < δ_S) (hBG_pos : 0 < B_G)
    (hΔt_abs : |Δt| < δ_S) (hΔt_half : |Δt| * B_G ≤ 1 / 2)
    {q₁ : PhaseSpace n → ConfigSpace n} (hq₁_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) q₁ U_S)
    {G_t : PhaseSpace n → ConfigSpace n} (hGt_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) G_t V_dom)
    (hBG : ∀ j ≤ r + 1, ∀ y ∈ K_dom, ‖iteratedFDeriv ℝ j G_t y‖ ≤ B_G)
    (hPsi_maps_K : Set.MapsTo (fun z : PhaseSpace n ↦ (q₁ z, z.2)) U_S K_dom)
    (hδq_eq : ∀ z ∈ U_S, q₁ z - z.1 = Δt • G_t (q₁ z, z.2)) :
    let C_q : ℝ := Nat.rec B_G (fun k C_k ↦
      let D_k := 1 + C_k * δ_S
      let R_k := ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
        ((k.factorial : ℝ) * B_G * D_k ^ k) * D_k
      max C_k (2 * (B_G + R_k))) (r + 1)
    0 ≤ C_q ∧ ∀ j ≤ r + 1, ∀ z ∈ U_S, ‖iteratedFDeriv ℝ j (fun y ↦ q₁ y - y.1) z‖ ≤ C_q * |Δt| := by
  let C_q_rec : ℕ → ℝ := Nat.rec B_G fun k C_k ↦
    let D_k := 1 + C_k * δ_S
    let R_k := ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
      ((k.factorial : ℝ) * B_G * D_k ^ k) * D_k
    max C_k (2 * (B_G + R_k))
  have hCq_nn : ∀ m : ℕ, 0 ≤ C_q_rec m := fun m ↦ by
    induction m with
    | zero => exact hBG_pos.le
    | succ k ih => exact ih.trans (le_max_left _ _)
  let in_q : ConfigSpace n →L[ℝ] PhaseSpace n := ContinuousLinearMap.inl ℝ _ _
  have hinq_norm : ‖in_q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [in_q]
  let compBil := ContinuousLinearMap.compL ℝ (PhaseSpace n) (PhaseSpace n) (ConfigSpace n)
  have hcompBil : ‖compBil‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L₂ ↦ by
      simpa [compBil] using L₁.opNorm_comp_le L₂
  let Ψ : PhaseSpace n → PhaseSpace n := fun z ↦ (q₁ z, z.2)
  let δq : PhaseSpace n → ConfigSpace n := fun z ↦ q₁ z - z.1
  have hPsi_maps_V : Set.MapsTo Ψ U_S V_dom := hPsi_maps_K.mono_right hKV
  have hPsi_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Ψ U_S := hq₁_cd.prodMk contDiffOn_snd
  have hδq_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) δq U_S := hq₁_cd.sub contDiffOn_fst
  have hPsi_split : Ψ = id + ⇑in_q ∘ δq := funext fun z ↦ by ext <;> simp [Ψ, δq, in_q]
  have hGt_c1 : ContDiffOn ℝ 1 G_t V_dom := hGt_cd.of_le (by norm_cast; omega)
  have hbound : ∀ m ≤ r + 1, ∀ j ≤ m, ∀ z ∈ U_S,
      ‖iteratedFDeriv ℝ j δq z‖ ≤ C_q_rec m * |Δt| := by
    intro m
    induction m with
    | zero =>
      intro _ j hj z hz
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      rw [norm_iteratedFDeriv_zero]
      dsimp only [δq]
      rw [hδq_eq z hz, norm_smul, Real.norm_eq_abs]
      have h0 := hBG 0 (Nat.zero_le _) (Ψ z) (hPsi_maps_K hz)
      rw [norm_iteratedFDeriv_zero] at h0
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h0 (abs_nonneg Δt)
    | succ k ih =>
      intro hk1 j hj z hz
      have ihk := ih (Nat.le_of_succ_le hk1)
      by_cases hjk : j ≤ k
      · exact (ihk j hjk z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg Δt))
      · obtain rfl : j = k + 1 := by omega
        have hk_le_r : k ≤ r := Nat.succ_le_succ_iff.mp hk1
        let D_k : ℝ := 1 + C_q_rec k * δ_S
        have hDk1 : 1 ≤ D_k := by
          have := mul_nonneg (hCq_nn k) hδS_pos.le; dsimp only [D_k]; linarith
        have hPsi_low : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ y ∈ U_S, ‖iteratedFDeriv ℝ i Ψ y‖ ≤ D_k := by
          intro i hi1 hik y hy
          have hcomp_in : ‖iteratedFDeriv ℝ i (⇑in_q ∘ δq) y‖ ≤ C_q_rec k * |Δt| := by
            rw [in_q.iteratedFDeriv_comp_left
              ((hδq_cd.contDiffAt (hU_open.mem_nhds hy)).of_le
                (by exact_mod_cast hik.trans (Nat.le_succ_of_le hk_le_r)))
              le_rfl]
            exact (in_q.norm_compContinuousMultilinearMap_le _).trans
              ((mul_le_mul hinq_norm (ihk i hik y hy) (norm_nonneg _) zero_le_one).trans_eq
                (one_mul _))
          rw [hPsi_split, iteratedFDeriv_add_apply contDiff_id.contDiffAt
            (((in_q.contDiff.comp_contDiffOn hδq_cd).contDiffAt (hU_open.mem_nhds hy)).of_le
              (by exact_mod_cast hik.trans (Nat.le_succ_of_le hk_le_r)))]
          have hle_abs : C_q_rec k * |Δt| ≤ C_q_rec k * δ_S :=
            mul_le_mul_of_nonneg_left hΔt_abs.le (hCq_nn k)
          rcases Nat.eq_or_lt_of_le hi1 with rfl | hi2
          · have hid1 : ‖iteratedFDeriv ℝ 1 (id : PhaseSpace n → PhaseSpace n) y‖ ≤ 1 := by
              rw [norm_iteratedFDeriv_one, fderiv_id]
              exact ContinuousLinearMap.norm_id_le
            exact (norm_add_le _ _).trans (add_le_add hid1 (hcomp_in.trans hle_abs))
          · rw [iteratedFDeriv_id_of_two_le hi2 y, zero_add]
            exact hcomp_in.trans (hle_abs.trans (by dsimp only [D_k]; linarith))
        let A : PhaseSpace n → (PhaseSpace n →L[ℝ] ConfigSpace n) := fun y ↦ fderiv ℝ G_t (Ψ y)
        let B : PhaseSpace n → (PhaseSpace n →L[ℝ] PhaseSpace n) := fun y ↦ fderiv ℝ Ψ y
        have hfG_cd : ContDiffOn ℝ (r : ℕ∞) (fderiv ℝ G_t) V_dom :=
          (((by simpa [Nat.cast_add] using hGt_cd :
            ContDiffOn ℝ ((r : ℕ∞) + 1) G_t V_dom).fderivWithin
            hV_open.uniqueDiffOn le_rfl).congr fun _ hy ↦
              (fderivWithin_of_isOpen hV_open hy).symm)
        have hA_cd : ContDiffOn ℝ (k : ℕ∞) A U_S :=
          (hfG_cd.of_le (by exact_mod_cast hk_le_r)).comp
            (hPsi_cd.of_le (by exact_mod_cast hk_le_r.trans (Nat.le_succ r))) hPsi_maps_V
        have hB_cd : ContDiffOn ℝ (k : ℕ∞) B U_S :=
          (((by simpa [Nat.cast_add] using hPsi_cd :
            ContDiffOn ℝ ((r : ℕ∞) + 1) Ψ U_S).fderivWithin
            hU_open.uniqueDiffOn le_rfl).congr fun _ hy ↦
            (fderivWithin_of_isOpen hU_open hy).symm).of_le (by exact_mod_cast hk_le_r)
        have hf_eq_U : Set.EqOn (fderiv ℝ δq) (fun y ↦ Δt • compBil (A y) (B y)) U_S := by
          intro y hy
          have hev_y : δq =ᶠ[𝓝 y] fun w ↦ Δt • G_t (Ψ w) :=
            Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) hδq_eq
          have hdG : DifferentiableAt ℝ G_t (Ψ y) :=
            (hGt_c1.contDiffAt (hV_open.mem_nhds (hPsi_maps_V hy))).differentiableAt one_ne_zero
          have hdPsi : DifferentiableAt ℝ Ψ y :=
            ((hPsi_cd.of_le (by norm_cast; omega)).contDiffAt
              (hU_open.mem_nhds hy)).differentiableAt one_ne_zero
          rw [hev_y.fderiv_eq,
            show (fun w ↦ Δt • G_t (Ψ w)) = Δt • (G_t ∘ Ψ) from rfl,
            ((hdG.hasFDerivAt.comp y hdPsi.hasFDerivAt).const_smul Δt).fderiv]
          rfl
        have hev_z : fderiv ℝ δq =ᶠ[𝓝 z] fun y ↦ Δt • compBil (A y) (B y) :=
          Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) hf_eq_U
        have hcomp_cd_z : ContDiffAt ℝ (k : ℕ∞) (fun y ↦ compBil (A y) (B y)) z :=
          (compBil.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hA_cd hB_cd).contDiffAt
            (hU_open.mem_nhds hz)
        have hnorm_eq : ‖iteratedFDeriv ℝ (k + 1) δq z‖ =
            |Δt| * ‖iteratedFDerivWithin ℝ k (fun y ↦ compBil (A y) (B y)) U_S z‖ := by
          rw [← norm_iteratedFDeriv_fderiv, (hev_z.iteratedFDeriv ℝ k).eq_of_nhds,
            show (fun y ↦ Δt • compBil (A y) (B y)) = Δt • fun y ↦ compBil (A y) (B y) from rfl,
            iteratedFDeriv_const_smul_apply hcomp_cd_z, norm_smul, Real.norm_eq_abs,
            iteratedFDerivWithin_of_isOpen k hU_open hz]
        have hleib := compBil.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          hA_cd hB_cd hU_open.uniqueDiffOn hz le_rfl hcompBil
        rw [Finset.sum_range_succ'] at hleib
        have hzero_term : (k.choose 0 : ℝ) * ‖iteratedFDerivWithin ℝ 0 A U_S z‖ *
            ‖iteratedFDerivWithin ℝ (k - 0) B U_S z‖ ≤
            B_G * (1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖) := by
          rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
            iteratedFDerivWithin_of_isOpen 0 hU_open hz,
            iteratedFDerivWithin_of_isOpen k hU_open hz, norm_iteratedFDeriv_zero]
          have hA0 : ‖A z‖ ≤ B_G := by
            dsimp only [A]; rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
            exact hBG 1 (by omega) (Ψ z) (hPsi_maps_K hz)
          have hBk : ‖iteratedFDeriv ℝ k B z‖ ≤ 1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖ := by
            dsimp only [B]; rw [norm_iteratedFDeriv_fderiv]
            have hcomp_in : ‖iteratedFDeriv ℝ (k + 1) (⇑in_q ∘ δq) z‖ ≤
                ‖iteratedFDeriv ℝ (k + 1) δq z‖ := by
              rw [in_q.iteratedFDeriv_comp_left
                ((hδq_cd.contDiffAt (hU_open.mem_nhds hz)).of_le (by exact_mod_cast hk1)) le_rfl]
              exact (in_q.norm_compContinuousMultilinearMap_le _).trans
                ((mul_le_mul_of_nonneg_right hinq_norm (norm_nonneg _)).trans_eq (one_mul _))
            rw [hPsi_split, iteratedFDeriv_add_apply contDiff_id.contDiffAt
              (((in_q.contDiff.comp_contDiffOn hδq_cd).contDiffAt (hU_open.mem_nhds hz)).of_le
                (by exact_mod_cast hk1))]
            rcases k with _ | k'
            · have hid1 : ‖iteratedFDeriv ℝ (0 + 1) (id : PhaseSpace n → PhaseSpace n) z‖ ≤ 1 := by
                rw [zero_add, norm_iteratedFDeriv_one, fderiv_id]
                exact ContinuousLinearMap.norm_id_le
              exact (norm_add_le _ _).trans (add_le_add hid1 hcomp_in)
            · rw [iteratedFDeriv_id_of_two_le (by omega) z, zero_add]
              exact hcomp_in.trans (le_add_of_nonneg_left zero_le_one)
          exact mul_le_mul hA0 hBk (norm_nonneg _) hBG_pos.le
        have hrem_terms : (∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
              ‖iteratedFDerivWithin ℝ (a + 1) A U_S z‖ *
              ‖iteratedFDerivWithin ℝ (k - (a + 1)) B U_S z‖) ≤
            ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
              ((k.factorial : ℝ) * B_G * D_k ^ k) * D_k := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have hak : a + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp ha)
          have hA_a : ‖iteratedFDerivWithin ℝ (a + 1) A U_S z‖ ≤
              (k.factorial : ℝ) * B_G * D_k ^ k := by
            have hfb := norm_iteratedFDerivWithin_comp_le
              (hfG_cd.of_le (Nat.cast_le.mpr hk_le_r))
              (hPsi_cd.of_le (Nat.cast_le.mpr (hk_le_r.trans (Nat.le_succ r))))
              (Nat.cast_le.mpr hak) hV_open.uniqueDiffOn hU_open.uniqueDiffOn
              hPsi_maps_V hz
              (fun i hi ↦ by
                rw [iteratedFDerivWithin_of_isOpen i hV_open (hPsi_maps_V hz),
                  norm_iteratedFDeriv_fderiv]
                exact hBG (i + 1) (by omega) (Ψ z) (hPsi_maps_K hz))
              (fun i hi1 hil ↦ by
                rw [iteratedFDerivWithin_of_isOpen i hU_open hz]
                exact (hPsi_low i hi1 (hil.trans hak) z hz).trans
                  (le_self_pow₀ hDk1 (Nat.one_le_iff_ne_zero.mp hi1)))
            have hfac : (((a + 1).factorial : ℝ)) ≤ (k.factorial : ℝ) :=
              Nat.cast_le.mpr (Nat.factorial_le hak)
            have hpow : D_k ^ (a + 1) ≤ D_k ^ k := pow_le_pow_right₀ hDk1 hak
            exact hfb.trans (by gcongr)
          have hB_a : ‖iteratedFDerivWithin ℝ (k - (a + 1)) B U_S z‖ ≤ D_k := by
            rw [iteratedFDerivWithin_of_isOpen (k - (a + 1)) hU_open hz]
            dsimp only [B]; rw [norm_iteratedFDeriv_fderiv]
            exact hPsi_low (k - (a + 1) + 1) (by omega) (by omega) z hz
          exact mul_le_mul (mul_le_mul_of_nonneg_left hA_a (Nat.cast_nonneg _)) hB_a
            (norm_nonneg _) (by positivity)
        let R_k : ℝ := ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
          ((k.factorial : ℝ) * B_G * D_k ^ k) * D_k
        have hcomp_sum : ‖iteratedFDerivWithin ℝ k (fun y ↦ compBil (A y) (B y)) U_S z‖ ≤
            B_G * (1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖) + R_k := by
          dsimp only [R_k]; linarith [hleib, hrem_terms, hzero_term]
        have hstep_le : ‖iteratedFDeriv ℝ (k + 1) δq z‖ ≤
            (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) δq z‖ + (B_G + R_k) * |Δt| := by
          have h1 : |Δt| * (B_G * (1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖)) ≤
              B_G * |Δt| + (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) δq z‖ := by
            calc |Δt| * (B_G * (1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖))
              _ = B_G * |Δt| + (|Δt| * B_G) * ‖iteratedFDeriv ℝ (k + 1) δq z‖ := by ring
              _ ≤ B_G * |Δt| + (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) δq z‖ := by
                  gcongr
          calc ‖iteratedFDeriv ℝ (k + 1) δq z‖
            _ ≤ |Δt| * (B_G * (1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖) + R_k) := by
                conv_lhs => rw [hnorm_eq]
                exact mul_le_mul_of_nonneg_left hcomp_sum (abs_nonneg Δt)
            _ = |Δt| * (B_G * (1 + ‖iteratedFDeriv ℝ (k + 1) δq z‖)) + R_k * |Δt| := by ring
            _ ≤ (B_G * |Δt| + (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) δq z‖) + R_k * |Δt| := by
                gcongr
            _ = (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ (k + 1) δq z‖ + (B_G + R_k) * |Δt| := by ring
        have htwice : ‖iteratedFDeriv ℝ (k + 1) δq z‖ ≤ (2 * (B_G + R_k)) * |Δt| := by linarith
        exact htwice.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg Δt))
  exact ⟨hCq_nn (r + 1), hbound (r + 1) le_rfl⟩

/-- Local contraction, smoothness, step displacement, $C^r(S)$ Euler consistency, and Jacobian
stability bounds for `generalLdeStep H f (t₀ + Δt) t₀` on a thickening `U_S` of compact `S`. -/
theorem exists_generalLdeStep_local_bounds {n r : ℕ} {T : ℝ} (hT : 0 < T)
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ Set.Icc 0 T))
    {S : Set (PhaseSpace n)} (hS : IsCompact S) :
    ∃ (U_S : Set (PhaseSpace n)) (δ_S M_S L_S C_step : ℝ),
      IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧ 0 < M_S ∧ 0 < L_S ∧ 0 < C_step ∧
      ∀ Δt ∈ Set.Ioo (-δ_S) δ_S, ∀ t₀ ∈ Set.Icc 0 T,
        (∀ z ∈ U_S, IsGeneralLdeEulerStep H f t₀ Δt z (generalLdeStep H f (t₀ + Δt) t₀ z)) ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (generalLdeStep H f (t₀ + Δt) t₀) U_S ∧
        (∀ z ∈ U_S, ‖generalLdeStep H f (t₀ + Δt) t₀ z - z‖ ≤ C_step * |Δt|) ∧
        crNormOn (r + 1) S (fun z ↦ generalLdeStep H f (t₀ + Δt) t₀ z - z) ≤ C_step * |Δt| ∧
        crNormOn r S (fun z ↦ generalLdeStep H f (t₀ + Δt) t₀ z -
          (z + Δt • forcedHamiltonianVecField H f z t₀)) ≤ M_S * Δt ^ 2 ∧
        (∀ z ∈ S, ‖fderiv ℝ (generalLdeStep H f (t₀ + Δt) t₀) z‖ ≤ 1 + L_S * |Δt|) := by
  let U_S : Set (PhaseSpace n) := Metric.thickening (1 / 4 : ℝ) S
  let K_dom : Set (PhaseSpace n) := Metric.cthickening (1 / 2 : ℝ) S
  let V_dom : Set (PhaseSpace n) := Metric.thickening (1 : ℝ) S
  have hU_open : IsOpen U_S := Metric.isOpen_thickening
  have hSU : S ⊆ U_S := Metric.self_subset_thickening (by positivity) S
  have hV_open : IsOpen V_dom := Metric.isOpen_thickening
  have hK_comp : IsCompact K_dom := hS.cthickening
  have hKV : K_dom ⊆ V_dom :=
    Metric.cthickening_subset_thickening (δ₁ := (⟨1 / 2, by positivity⟩ : NNReal))
      (by change (1 / 2 : ℝ) < 1; norm_num) S
  let ρ : ℝ := 1 / 4
  have hρ_pos : 0 < ρ := by positivity
  have hball_mem_K : ∀ z ∈ U_S, ∀ y : PhaseSpace n, dist y z ≤ ρ → y ∈ K_dom := by
    intro z hz y hy
    obtain ⟨s, hsS, hzs⟩ := Metric.mem_thickening_iff.mp hz
    have hds : dist y s ≤ 1 / 2 := (dist_triangle y z s).trans (by dsimp only [ρ] at hy; linarith)
    refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hsS).trans ?_)
    simpa [edist_dist] using ENNReal.ofReal_le_ofReal hds
  let Gp : PhaseSpace n × ℝ → ConfigSpace n := fun p ↦ gradVec (fun p' ↦ H ((p.1.1, p'), p.2)) p.1.2
  let Kp : PhaseSpace n × ℝ → ConfigSpace n := fun p ↦
    -gradVec (fun q' ↦ H ((q', p.1.2), p.2)) p.1.1 + f p
  have hVF : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (fun p ↦ (Gp p, Kp p)) (V_dom ×ˢ Set.Icc 0 T) :=
    (contDiffOn_forcedHamiltonianVecField hT hH hf).mono (Set.prod_mono_left (Set.subset_univ _))
  have hGp_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Gp (V_dom ×ˢ Set.Icc 0 T) :=
    contDiff_fst.comp_contDiffOn hVF
  have hKp_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Kp (V_dom ×ˢ Set.Icc 0 T) :=
    contDiff_snd.comp_contDiffOn hVF
  obtain ⟨B_G, hBG_pos, hBG⟩ :=
    exists_uniform_iteratedFDeriv_slice_bound hT hK_comp hV_open hKV hGp_cd
  obtain ⟨B_K, hBK_pos, hBK⟩ :=
    exists_uniform_iteratedFDeriv_slice_bound hT hK_comp hV_open hKV hKp_cd
  let δ_S : ℝ := min (ρ / (2 * B_G)) (1 / (2 * B_G))
  have hδS_pos : 0 < δ_S := lt_min (by positivity) (by positivity)
  let C_q : ℝ := Nat.rec B_G (fun k C_k ↦
    let D_k := 1 + C_k * δ_S
    let R_k := ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
      ((k.factorial : ℝ) * B_G * D_k ^ k) * D_k
    max C_k (2 * (B_G + R_k))) (r + 1)
  have hCq_nn : 0 ≤ C_q := by
    dsimp only [C_q]
    suffices ∀ m : ℕ, 0 ≤ Nat.rec (motive := fun _ ↦ ℝ) B_G (fun k C_k ↦
        let D_k := 1 + C_k * δ_S
        let R_k := ∑ a ∈ Finset.range k, (k.choose (a + 1) : ℝ) *
          ((k.factorial : ℝ) * B_G * D_k ^ k) * D_k
        max C_k (2 * (B_G + R_k))) m from this (r + 1)
    intro m; induction m with
    | zero => exact hBG_pos.le
    | succ k ih => exact ih.trans (le_max_left _ _)
  let B_id : ℝ := crNormOn (r + 1) S (id : PhaseSpace n → PhaseSpace n)
  let B_Psi : ℝ := B_id + C_q * δ_S
  have hBPsi_nn : 0 ≤ B_Psi := add_nonneg (crNormOn_nonneg _ _ _) (mul_nonneg hCq_nn hδS_pos.le)
  let C_p_norm : ℝ := crCompConst (r + 1) B_Psi * B_K
  let C_step : ℝ := max (C_q + C_p_norm) (max B_G B_K) + 1
  have hCstep_pos : 0 < C_step := by
    have : 0 ≤ C_q + C_p_norm := add_nonneg hCq_nn (mul_nonneg (crCompConst_pos _ _).le hBK_pos.le)
    have : 0 ≤ max (C_q + C_p_norm) (max B_G B_K) := le_trans this (le_max_left _ _)
    dsimp only [C_step]; linarith
  let B_id_r : ℝ := crNormOn r S (id : PhaseSpace n → PhaseSpace n)
  let B_Psi_r : ℝ := B_id_r + C_q * δ_S
  have hBid_r_nn : 0 ≤ B_id_r := crNormOn_nonneg _ _ _
  have hBPsi_r_nn : 0 ≤ B_Psi_r := add_nonneg hBid_r_nn (mul_nonneg hCq_nn hδS_pos.le)
  let M_S : ℝ := crCompDiffConst r B_G B_Psi_r B_id_r * C_q +
    crCompDiffConst r B_K B_Psi_r B_id_r * C_q + 1
  have hMS_pos : 0 < M_S := by
    have h1 := crCompDiffConst_nonneg r hBG_pos.le hBPsi_r_nn hBid_r_nn
    have h2 := crCompDiffConst_nonneg r hBK_pos.le hBPsi_r_nn hBid_r_nn
    dsimp only [M_S]; positivity
  refine ⟨U_S, δ_S, M_S, C_step, C_step, hU_open, hSU, hδS_pos, hMS_pos, hCstep_pos, hCstep_pos,
    fun Δt hΔt t₀ ht₀ ↦ ?_⟩
  have hΔt_abs : |Δt| < δ_S := abs_lt.mpr hΔt
  have hΔt_rho : |Δt| * B_G ≤ ρ / 2 := by
    have hle : |Δt| ≤ ρ / (2 * B_G) := hΔt_abs.le.trans (min_le_left _ _)
    have hne : B_G ≠ 0 := hBG_pos.ne'
    exact (mul_le_mul_of_nonneg_right hle hBG_pos.le).trans_eq (by field_simp [hne])
  have hΔt_half : |Δt| * B_G ≤ 1 / 2 := by
    have hle : |Δt| ≤ 1 / (2 * B_G) := hΔt_abs.le.trans (min_le_right _ _)
    have hne : B_G ≠ 0 := hBG_pos.ne'
    exact (mul_le_mul_of_nonneg_right hle hBG_pos.le).trans_eq (by field_simp [hne])
  let G_t : PhaseSpace n → ConfigSpace n := fun y ↦ Gp (y, t₀)
  let K_t : PhaseSpace n → ConfigSpace n := fun y ↦ Kp (y, t₀)
  have hGt_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) G_t V_dom :=
    hGp_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ ⟨hy, ht₀⟩
  have hKt_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) K_t V_dom :=
    hKp_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ ⟨hy, ht₀⟩
  obtain ⟨hΦ_pt, hq₁_cd⟩ := ldeQ_contDiffOn_of_bounds hU_open hV_open hKV hρ_pos hBG_pos
    hΔt_rho hΔt_half hball_mem_K f (fun _ ↦ rfl) hGt_cd (fun j hj y hy ↦ hBG j hj t₀ ht₀ y hy)
  let Φ : PhaseSpace n → PhaseSpace n := generalLdeStep H f (t₀ + Δt) t₀
  let q₁ : PhaseSpace n → ConfigSpace n := fun z ↦ (Φ z).1
  let Ψ : PhaseSpace n → PhaseSpace n := fun z ↦ (q₁ z, z.2)
  have hPsi_maps_K : Set.MapsTo Ψ U_S K_dom := fun z hz ↦ hball_mem_K z hz (Ψ z) (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact Metric.mem_closedBall.mp (hΦ_pt z hz).1)
  have hPsi_maps_V : Set.MapsTo Ψ U_S V_dom := hPsi_maps_K.mono_right hKV
  have hPsi_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Ψ U_S := hq₁_cd.prodMk contDiffOn_snd
  have hPhi_eq : Φ = fun z ↦ (q₁ z, z.2 + Δt • K_t (Ψ z)) := funext fun z ↦ by
    refine Prod.ext rfl ?_
    dsimp only [Φ]
    rw [generalLdeStep_snd]
    simp [K_t, Kp, q₁, Φ, Ψ, add_sub_cancel_left]
  have hPhi_cd : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) Φ U_S := by
    rw [hPhi_eq]
    exact hq₁_cd.prodMk (contDiffOn_snd.add ((hKt_cd.comp hPsi_cd hPsi_maps_V).const_smul Δt))
  have hδq_eq : ∀ z ∈ U_S, q₁ z - z.1 = Δt • G_t (Ψ z) := fun z hz ↦ by
    dsimp only [q₁, Φ]
    rw [(hΦ_pt z hz).2.1.1, add_sub_cancel_left]
  obtain ⟨_, hδq_der⟩ := ldeQ_iteratedFDeriv_sub_fst_le hU_open hV_open hKV hδS_pos hBG_pos
    hΔt_abs hΔt_half hq₁_cd hGt_cd (fun j hj y hy ↦ hBG j hj t₀ ht₀ y hy) hPsi_maps_K hδq_eq
  have hδq_cr : crNormOn (r + 1) S (fun z ↦ q₁ z - z.1) ≤ C_q * |Δt| := by
    rw [crNormOn_le_iff hS (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hU_open hSU
      (hq₁_cd.sub contDiffOn_fst) hm) (mul_nonneg hCq_nn (abs_nonneg Δt))]
    intro m hm z hz; exact hδq_der m hm z (hSU hz)
  have hPsi_r1 : crNormOn (r + 1) S Ψ ≤ B_Psi := by
    have heq : Ψ = fun z ↦ z + (q₁ z - z.1, 0) := funext fun z ↦ by ext <;> simp [Ψ]
    rw [heq]
    have hrem : crNormOn (r + 1) S (fun z ↦ (q₁ z - z.1, (0 : ConfigSpace n))) ≤ C_q * |Δt| := by
      refine (crNormOn_prodMk_le hS hU_open hSU
        (hq₁_cd.sub contDiffOn_fst) contDiffOn_const).trans ?_
      change crNormOn (r + 1) S (fun z ↦ q₁ z - z.1) +
        crNormOn (r + 1) S (0 : PhaseSpace n → ConfigSpace n) ≤ _
      rw [crNormOn_zero, add_zero]; exact hδq_cr
    exact (crNormOn_add_le hS hU_open hSU contDiffOn_id
      ((hq₁_cd.sub contDiffOn_fst).prodMk contDiffOn_const)).trans
      (add_le_add le_rfl (hrem.trans (mul_le_mul_of_nonneg_left hΔt_abs.le hCq_nn)))
  have hKdom_cr : crNormOn (r + 1) K_dom K_t ≤ B_K := by
    rw [crNormOn_le_iff hK_comp (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hV_open hKV hKt_cd hm)
      hBK_pos.le]
    intro m hm y hy; exact hBK m hm t₀ ht₀ y hy
  have hGdom_cr : crNormOn (r + 1) K_dom G_t ≤ B_G := by
    rw [crNormOn_le_iff hK_comp (fun _ hm ↦ contOn_norm_iteratedFDeriv_open hV_open hKV hGt_cd hm)
      hBG_pos.le]
    intro m hm y hy; exact hBG m hm t₀ ht₀ y hy
  have hδp_cr : crNormOn (r + 1) S (fun z ↦ (Φ z).2 - z.2) ≤ C_p_norm * |Δt| := by
    have heq : (fun z ↦ (Φ z).2 - z.2) = fun z ↦ Δt • K_t (Ψ z) := funext fun z ↦ by
      rw [hPhi_eq]; dsimp only; abel
    rw [heq]
    have hcomp := crNormOn_comp_le hS hU_open hSU hK_comp hV_open hKV hPsi_cd hKt_cd
      (hPsi_maps_K.mono_left hSU) hBPsi_nn hPsi_r1
    refine (crNormOn_const_smul_le hS hU_open hSU Δt
      (hKt_cd.comp hPsi_cd hPsi_maps_V)).trans ?_
    calc |Δt| * crNormOn (r + 1) S (K_t ∘ Ψ)
      _ ≤ |Δt| * (crCompConst (r + 1) B_Psi * crNormOn (r + 1) K_dom K_t) :=
          mul_le_mul_of_nonneg_left hcomp (abs_nonneg Δt)
      _ ≤ |Δt| * (crCompConst (r + 1) B_Psi * B_K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKdom_cr
            (crCompConst_pos _ _).le) (abs_nonneg Δt)
      _ = C_p_norm * |Δt| := by ring
  have hPhi_sub_cr : crNormOn (r + 1) S (fun z ↦ Φ z - z) ≤ C_step * |Δt| := by
    have heq : (fun z ↦ Φ z - z) = fun z ↦ (q₁ z - z.1, (Φ z).2 - z.2) := funext fun z ↦ by
      ext <;> simp [q₁]
    rw [heq]
    refine (crNormOn_prodMk_le hS hU_open hSU (hq₁_cd.sub contDiffOn_fst)
      ((contDiff_snd.comp_contDiffOn hPhi_cd).sub contDiffOn_snd)).trans ?_
    calc crNormOn (r + 1) S (fun z ↦ q₁ z - z.1) + crNormOn (r + 1) S (fun z ↦ (Φ z).2 - z.2)
      _ ≤ C_q * |Δt| + C_p_norm * |Δt| := add_le_add hδq_cr hδp_cr
      _ = (C_q + C_p_norm) * |Δt| := by ring
      _ ≤ C_step * |Δt| := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (by dsimp only [C_step]; linarith)) (abs_nonneg Δt)
  have hPhi_pt_le : ∀ z ∈ U_S, ‖Φ z - z‖ ≤ C_step * |Δt| := fun z hz ↦ by
    have h1 : ‖q₁ z - z.1‖ ≤ B_G * |Δt| := by
      rw [hδq_eq z hz, norm_smul, Real.norm_eq_abs, mul_comm]
      have h0 := hBG 0 (Nat.zero_le _) t₀ ht₀ (Ψ z) (hPsi_maps_K hz)
      rw [norm_iteratedFDeriv_zero] at h0
      exact mul_le_mul_of_nonneg_right h0 (abs_nonneg Δt)
    have h2 : ‖(Φ z).2 - z.2‖ ≤ B_K * |Δt| := by
      rw [hPhi_eq]; dsimp only; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm]
      have h0 := hBK 0 (Nat.zero_le _) t₀ ht₀ (Ψ z) (hPsi_maps_K hz)
      rw [norm_iteratedFDeriv_zero] at h0
      exact mul_le_mul_of_nonneg_right h0 (abs_nonneg Δt)
    have heq_sub : Φ z - z = (q₁ z - z.1, (Φ z).2 - z.2) := by ext <;> simp [q₁]
    rw [heq_sub, Prod.norm_def]
    exact max_le (h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans ((le_max_right _ _).trans (by dsimp only [C_step]; linarith)))
      (abs_nonneg Δt)))
      (h2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_right _ _).trans (by dsimp only [C_step]; linarith)))
        (abs_nonneg Δt)))
  have hseg_K : ∀ z ∈ S, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (1 - θ) • z + θ • Ψ z ∈ K_dom := fun z hz θ hθ ↦ by
    have hd : dist ((1 - θ) • z + θ • Ψ z) z ≤ ρ := by
      rw [dist_eq_norm, show (1 - θ) • z + θ • Ψ z - z = θ • (Ψ z - z) by module,
        norm_smul, Real.norm_of_nonneg hθ.1]
      have hΨ_sub : ‖Ψ z - z‖ = dist (q₁ z) z.1 := by
        rw [dist_eq_norm, Prod.norm_def, show Ψ z - z = (q₁ z - z.1, 0) by ext <;> simp [Ψ]]
        simp
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans
        (hΨ_sub ▸ (hΦ_pt z (hSU hz)).2.2.trans (by dsimp only [ρ]; linarith))
    exact hball_mem_K z (hSU hz) _ hd
  have hPsi_r_le : crNormOn r S Ψ ≤ B_Psi_r := by
    have heq : Ψ = fun z ↦ z + (q₁ z - z.1, 0) := funext fun z ↦ by ext <;> simp [Ψ]
    rw [heq]
    have hrem : crNormOn r S (fun z ↦ (q₁ z - z.1, (0 : ConfigSpace n))) ≤ C_q * |Δt| :=
      (crNormOn_mono_order (Nat.le_succ r) S _).trans <| by
        refine (crNormOn_prodMk_le hS hU_open hSU (hq₁_cd.sub contDiffOn_fst)
          contDiffOn_const).trans ?_
        change crNormOn (r + 1) S (fun z ↦ q₁ z - z.1) +
          crNormOn (r + 1) S (0 : PhaseSpace n → ConfigSpace n) ≤ _
        rw [crNormOn_zero, add_zero]; exact hδq_cr
    exact (crNormOn_add_le hS hU_open hSU contDiffOn_id
      (((hq₁_cd.sub contDiffOn_fst).prodMk contDiffOn_const).of_le
        (Nat.cast_le.mpr (Nat.le_succ r)))).trans
      (add_le_add le_rfl (hrem.trans (mul_le_mul_of_nonneg_left hΔt_abs.le hCq_nn)))
  have hPsi_sub_r : crNormOn r S (fun z ↦ Ψ z - id z) ≤ C_q * |Δt| := by
    have heq : (fun z ↦ Ψ z - id z) = fun z ↦ (q₁ z - z.1, (0 : ConfigSpace n)) :=
      funext fun z ↦ by ext <;> simp [Ψ]
    rw [heq]
    exact (crNormOn_mono_order (Nat.le_succ r) S _).trans <| by
      refine (crNormOn_prodMk_le hS hU_open hSU (hq₁_cd.sub contDiffOn_fst)
        contDiffOn_const).trans ?_
      change crNormOn (r + 1) S (fun z ↦ q₁ z - z.1) +
        crNormOn (r + 1) S (0 : PhaseSpace n → ConfigSpace n) ≤ _
      rw [crNormOn_zero, add_zero]; exact hδq_cr
  have hΨ_r_cd : ContDiffOn ℝ (r : ℕ∞) Ψ U_S := hPsi_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))
  have hid_r_cd : ContDiffOn ℝ (r : ℕ∞) (id : PhaseSpace n → PhaseSpace n) U_S := contDiffOn_id
  have hcons_q : crNormOn r S (fun z ↦ q₁ z - (z.1 + Δt • G_t z)) ≤
      (crCompDiffConst r B_G B_Psi_r B_id_r * C_q) * Δt ^ 2 := by
    have heq_U : Set.EqOn (fun z ↦ q₁ z - (z.1 + Δt • G_t z))
        (fun z ↦ Δt • (G_t (Ψ z) - G_t (id z))) U_S := fun z hz ↦ by
      dsimp only
      rw [show q₁ z - (z.1 + Δt • G_t z) = (q₁ z - z.1) - Δt • G_t z by abel, hδq_eq z hz,
        smul_sub]
      rfl
    have hcomp_diff := crNormOn_comp_sub_le hS hU_open hSU hK_comp hV_open hKV hseg_K
      hΨ_r_cd hid_r_cd hGt_cd hBG_pos.le hGdom_cr hBPsi_r_nn hPsi_r_le hBid_r_nn le_rfl
    have hsm_diff : ContDiffOn ℝ (r : ℕ∞) (fun z ↦ G_t (Ψ z) - G_t (id z)) U_S :=
      (hGt_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)) |>.comp hΨ_r_cd hPsi_maps_V).sub
        (hGt_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)) |>.comp hid_r_cd
          (fun z hz ↦ hKV (hball_mem_K z hz z (by simp [hρ_pos.le]))))
    have hcr_eq : crNormOn r S (fun z ↦ q₁ z - (z.1 + Δt • G_t z)) =
        crNormOn r S (fun z ↦ Δt • (G_t (Ψ z) - G_t (id z))) := by
      rw [crNormOn_def, crNormOn_def]
      refine Finset.sup'_congr _ rfl fun l _ ↦ ?_
      simp only [derivSupOn_def]; congr 1; refine Set.image_congr fun z hz ↦ ?_
      have hev : (fun y ↦ q₁ y - (y.1 + Δt • G_t y)) =ᶠ[𝓝 z]
          fun y ↦ Δt • (G_t (Ψ y) - G_t (id y)) :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds (hSU hz)) heq_U
      rw [← iteratedFDerivWithin_univ,
        (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
        iteratedFDerivWithin_univ]
    rw [hcr_eq]
    calc crNormOn r S (fun z ↦ Δt • (G_t (Ψ z) - G_t (id z)))
      _ ≤ |Δt| * crNormOn r S (fun z ↦ G_t (Ψ z) - G_t (id z)) :=
          crNormOn_const_smul_le hS hU_open hSU Δt hsm_diff
      _ ≤ |Δt| * (crCompDiffConst r B_G B_Psi_r B_id_r * crNormOn r S (fun z ↦ Ψ z - id z)) :=
          mul_le_mul_of_nonneg_left hcomp_diff (abs_nonneg Δt)
      _ ≤ |Δt| * (crCompDiffConst r B_G B_Psi_r B_id_r * (C_q * |Δt|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPsi_sub_r
            (crCompDiffConst_nonneg r hBG_pos.le hBPsi_r_nn hBid_r_nn)) (abs_nonneg Δt)
      _ = (crCompDiffConst r B_G B_Psi_r B_id_r * C_q) * |Δt| ^ 2 := by ring
      _ = (crCompDiffConst r B_G B_Psi_r B_id_r * C_q) * Δt ^ 2 := by rw [sq_abs]
  have hcons_p : crNormOn r S (fun z ↦ (Φ z).2 - (z.2 + Δt • K_t z)) ≤
      (crCompDiffConst r B_K B_Psi_r B_id_r * C_q) * Δt ^ 2 := by
    have heq : (fun z ↦ (Φ z).2 - (z.2 + Δt • K_t z)) = fun z ↦ Δt • (K_t (Ψ z) - K_t (id z)) :=
      funext fun z ↦ by rw [hPhi_eq]; dsimp only [id_eq]; rw [add_sub_add_left_eq_sub, smul_sub]
    have hcomp_diff := crNormOn_comp_sub_le hS hU_open hSU hK_comp hV_open hKV hseg_K
      hΨ_r_cd hid_r_cd hKt_cd hBK_pos.le hKdom_cr hBPsi_r_nn hPsi_r_le hBid_r_nn le_rfl
    have hsm_diff : ContDiffOn ℝ (r : ℕ∞) (fun z ↦ K_t (Ψ z) - K_t (id z)) U_S :=
      (hKt_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)) |>.comp hΨ_r_cd hPsi_maps_V).sub
        (hKt_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)) |>.comp hid_r_cd
          (fun z hz ↦ hKV (hball_mem_K z hz z (by simp [hρ_pos.le]))))
    rw [heq]
    calc crNormOn r S (fun z ↦ Δt • (K_t (Ψ z) - K_t (id z)))
      _ ≤ |Δt| * crNormOn r S (fun z ↦ K_t (Ψ z) - K_t (id z)) :=
          crNormOn_const_smul_le hS hU_open hSU Δt hsm_diff
      _ ≤ |Δt| * (crCompDiffConst r B_K B_Psi_r B_id_r * crNormOn r S (fun z ↦ Ψ z - id z)) :=
          mul_le_mul_of_nonneg_left hcomp_diff (abs_nonneg Δt)
      _ ≤ |Δt| * (crCompDiffConst r B_K B_Psi_r B_id_r * (C_q * |Δt|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPsi_sub_r
            (crCompDiffConst_nonneg r hBK_pos.le hBPsi_r_nn hBid_r_nn)) (abs_nonneg Δt)
      _ = (crCompDiffConst r B_K B_Psi_r B_id_r * C_q) * |Δt| ^ 2 := by ring
      _ = (crCompDiffConst r B_K B_Psi_r B_id_r * C_q) * Δt ^ 2 := by rw [sq_abs]
  refine ⟨fun z hz ↦ (hΦ_pt z hz).2.1, hPhi_cd, hPhi_pt_le, hPhi_sub_cr, ?_, fun z hz ↦ ?_⟩
  · have heq : (fun z ↦ Φ z - (z + Δt • forcedHamiltonianVecField H f z t₀)) =
        fun z ↦ (q₁ z - (z.1 + Δt • G_t z), (Φ z).2 - (z.2 + Δt • K_t z)) :=
      funext fun z ↦ Prod.ext rfl rfl
    rw [heq]
    have hq_cd : ContDiffOn ℝ (r : ℕ∞) (fun z ↦ q₁ z - (z.1 + Δt • G_t z)) U_S :=
      (hq₁_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub
        (contDiffOn_fst.add ((hGt_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)) |>.comp
          contDiffOn_id (fun z hz ↦ hKV (hball_mem_K z hz z (by simp [hρ_pos.le])))).const_smul
          Δt))
    have hp_cd : ContDiffOn ℝ (r : ℕ∞) (fun z ↦ (Φ z).2 - (z.2 + Δt • K_t z)) U_S :=
      ((contDiff_snd.comp_contDiffOn hPhi_cd).of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub
        (contDiffOn_snd.add ((hKt_cd.of_le (Nat.cast_le.mpr (Nat.le_succ r)) |>.comp
          contDiffOn_id (fun z hz ↦ hKV (hball_mem_K z hz z (by simp [hρ_pos.le])))).const_smul
          Δt))
    refine (crNormOn_prodMk_le hS hU_open hSU hq_cd hp_cd).trans ?_
    calc crNormOn r S (fun z ↦ q₁ z - (z.1 + Δt • G_t z)) +
          crNormOn r S (fun z ↦ (Φ z).2 - (z.2 + Δt • K_t z))
      _ ≤ (crCompDiffConst r B_G B_Psi_r B_id_r * C_q) * Δt ^ 2 +
          (crCompDiffConst r B_K B_Psi_r B_id_r * C_q) * Δt ^ 2 := add_le_add hcons_q hcons_p
      _ ≤ M_S * Δt ^ 2 := by
          dsimp only [M_S]
          linarith [sq_nonneg Δt]
  · have hfd_sub : ‖fderiv ℝ (fun y ↦ Φ y - y) z‖ ≤ C_step * |Δt| := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact (norm_iteratedFDeriv_le_crNormOn hS hU_open hSU
        (hPhi_cd.sub contDiffOn_id) (by omega) hz).trans hPhi_sub_cr
    have hdPhi : DifferentiableAt ℝ Φ z :=
      ((hPhi_cd.of_le (by norm_cast; omega)).contDiffAt
        (hU_open.mem_nhds (hSU hz))).differentiableAt one_ne_zero
    have hsub_diff : DifferentiableAt ℝ (fun y ↦ Φ y - y) z :=
      hdPhi.fun_sub differentiableAt_id
    have heq_sum : Φ = fun y ↦ id y + (Φ y - y) := funext fun y ↦ by simp
    change ‖fderiv ℝ Φ z‖ ≤ 1 + C_step * |Δt|
    rw [heq_sum, fderiv_fun_add differentiableAt_id hsub_diff, fderiv_id]
    exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hfd_sub)

/-- Local IFT existence, uniqueness (solving `IsGeneralLdeEulerStep`), and $C^{r+1}$ regularity of
`generalLdeStep H f (t₀ + Δt) t₀` on an open neighborhood `U_S` of any compact set `S` for small
step sizes `|Δt| < δ_S` and `t₀ ∈ [0, T]`. -/
theorem exists_isOpen_contDiffOn_generalLdeStep {n r : ℕ} {T : ℝ} (hT : 0 < T)
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n}
    (hH : ContDiffOn ℝ ((r + 2 : ℕ) : ℕ∞) H (Set.univ ×ˢ Set.Icc 0 T))
    (hf : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) f (Set.univ ×ˢ Set.Icc 0 T))
    {S : Set (PhaseSpace n)} (hS : IsCompact S) :
    ∃ (U_S : Set (PhaseSpace n)) (δ_S : ℝ), IsOpen U_S ∧ S ⊆ U_S ∧ 0 < δ_S ∧
      ∀ Δt ∈ Set.Ioo (-δ_S) δ_S, ∀ t₀ ∈ Set.Icc 0 T,
        (∀ z ∈ U_S, IsGeneralLdeEulerStep H f t₀ Δt z (generalLdeStep H f (t₀ + Δt) t₀ z)) ∧
        ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (generalLdeStep H f (t₀ + Δt) t₀) U_S := by
  obtain ⟨U_S, δ_S, _, _, _, hU_open, hSU, hδS, _, _, _, hmain⟩ :=
    exists_generalLdeStep_local_bounds hT hH hf hS
  exact ⟨U_S, δ_S, hU_open, hSU, hδS,
    fun Δt hΔt t₀ ht₀ ↦ ⟨(hmain Δt hΔt t₀ ht₀).1, (hmain Δt hΔt t₀ ht₀).2.1⟩⟩

end LocalEngineHelpers

end GeneralLdeScheme

end Papers.arxiv_2608_19688
end
end
