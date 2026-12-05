module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht, Mathieu Laurière,
   "Population-Aware Imitation Learning in Mean-field Games with Common Noise", arXiv:2605.03357
   (v2), https://arxiv.org/abs/2605.03357v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.MeasureTheory.MeasurableSpace.StdSimplex

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Ring

/-!
# Mean Field Dynamics and Nash Equilibria with Common Noise

Formalizes the stochastic mean-field dynamics, value function, best-response correspondence, and
Nash equilibrium definitions of Grégoire Lambrecht and Mathieu Laurière,
*Population-Aware Imitation Learning in Mean-field Games with Common Noise*
(`arXiv:2605.03357v2`), verified under standard Lean axioms:

- **Simplex $\ell_1$ geometry and measurability**: `mkStdSimplex`, `simplexL1Dist`, triangle
  inequality, diameter bound `≤ 2`, and measurability along random simplex trajectories.
- **Common-noise Mean Field Games**: `CommonNoiseMFG`, `Strategy`, `Policy`, the strategy-level
  mean-field transition operator `meanFieldOp` ($\Phi$) and time-step wrapper `meanFieldStep`,
  i.i.d. common-noise trajectory law `noiseMeasure` ($(\nu^0)^{\otimes(H-1)}$), population
  mean-field sequence `popMeanField` ($\rho^\pi$), single-agent state distribution sequence
  `agentMeanField` ($\rho^{\pi,\pi'}$), and induced state-action laws `stateActionLaw`
  ($\mu^{\pi,\pi'}$) and `popStateActionLaw` ($\mu^\pi$).
- **Expected cumulative reward and Nash equilibria**: `value` ($V(\pi',\pi)$), `bestResponses`
  ($\mathrm{BR}(\pi)$), and `IsNashEquilibrium`.

## Main declarations

- `mkStdSimplex`, `simplexL1Dist`, `simplexL1Dist_triangle`, `simplexL1Dist_le_two`.
- `CommonNoiseMFG`, `Strategy`, `Policy`, `NoiseTrajectory`, `noiseMeasure`.
- `meanFieldOp`, `meanFieldStep`, `popMeanField`, `agentMeanField`, `stateActionLaw`,
  `popStateActionLaw`.
- `value`, `bestResponses`, `IsNashEquilibrium`, `integrable_of_bounded_noiseMeasure`.

## Source correspondence

Corresponds to `Arxiv_v2.tex` (`arXiv:2605.03357v2`), Subsection *Mean Field Dynamics and Nash
Equilibria* (lines 218–266):
- Lines 222–256: `CommonNoiseMFG`, `Strategy`, `Policy`, `meanFieldOp`, `meanFieldStep`,
  `popMeanField`, `agentMeanField`, `stateActionLaw`, `popStateActionLaw`, `value`.
- Lines 258–265: `bestResponses`, `IsNashEquilibrium`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03357

open Convexity MeasureTheory

/-! ### Finite Probability Simplex Construction and $\ell_1$ Distance -/

private lemma measurable_stdSimplex_iff {S Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → StdSimplex ℝ S} :
    Measurable f ↔ ∀ s : S, Measurable fun ω ↦ (f ω).weights s := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights, measurable_pi_iff]

private lemma measurable_weights_apply {S : Type*} (s : S) :
    Measurable fun p : StdSimplex ℝ S ↦ p.weights s :=
  (measurable_pi_apply s).comp StdSimplex.measurable_toFun_comp_weights

section SimplexL1

variable {S : Type*} [Fintype S]

/-- Construct a point of the standard probability simplex `StdSimplex ℝ S` on a finite type `S`
from a nonnegative weight function summing to `1`. -/
noncomputable def mkStdSimplex (w : S → ℝ) (h_nonneg : ∀ s, 0 ≤ w s)
    (h_sum : ∑ s, w s = 1) : StdSimplex ℝ S where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg s := by simpa using h_nonneg s
  total := by simpa [Finsupp.sum_fintype] using h_sum

lemma mkStdSimplex_def (w : S → ℝ) (h_nonneg : ∀ s, 0 ≤ w s) (h_sum : ∑ s, w s = 1) :
    mkStdSimplex w h_nonneg h_sum =
      ⟨Finsupp.equivFunOnFinite.symm w, fun s ↦ by simpa using h_nonneg s,
        by simpa [Finsupp.sum_fintype] using h_sum⟩ := by rfl

@[simp, grind =]
theorem weights_mkStdSimplex (w : S → ℝ) (h_nonneg : ∀ s, 0 ≤ w s)
    (h_sum : ∑ s, w s = 1) (s : S) :
    (mkStdSimplex w h_nonneg h_sum).weights s = w s := by rfl

/-- The $\ell_1$ distance $\|p - q\|_1 = \sum_{s \in S} |p(s) - q(s)|$ on `StdSimplex ℝ S`. -/
def simplexL1Dist (p q : StdSimplex ℝ S) : ℝ :=
  ∑ s : S, |p.weights s - q.weights s|

lemma simplexL1Dist_def (p q : StdSimplex ℝ S) :
    simplexL1Dist p q = ∑ s : S, |p.weights s - q.weights s| := by rfl

@[simp, grind =]
theorem simplexL1Dist_self (p : StdSimplex ℝ S) : simplexL1Dist p p = 0 := by
  simp [simplexL1Dist_def]

/-- Symmetry of `simplexL1Dist`. -/
theorem simplexL1Dist_comm (p q : StdSimplex ℝ S) :
    simplexL1Dist p q = simplexL1Dist q p := by
  simp only [simplexL1Dist_def, abs_sub_comm]

/-- Nonnegativity of `simplexL1Dist`. -/
theorem simplexL1Dist_nonneg (p q : StdSimplex ℝ S) : 0 ≤ simplexL1Dist p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Triangle inequality for `simplexL1Dist`. -/
theorem simplexL1Dist_triangle (p q r : StdSimplex ℝ S) :
    simplexL1Dist p r ≤ simplexL1Dist p q + simplexL1Dist q r := by
  rw [simplexL1Dist_def, simplexL1Dist_def, simplexL1Dist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ ↦ abs_sub_le (p.weights s) (q.weights s) (r.weights s)

/-- Diameter bound $\|p - q\|_1 \le 2$ on `StdSimplex ℝ S`. -/
theorem simplexL1Dist_le_two (p q : StdSimplex ℝ S) : simplexL1Dist p q ≤ 2 := by
  rw [simplexL1Dist_def]
  calc ∑ s : S, |p.weights s - q.weights s|
      ≤ ∑ s : S, (p.weights s + q.weights s) := Finset.sum_le_sum fun s _ ↦ by
        have hp := p.weights_nonneg s
        have hq := q.weights_nonneg s
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hp, abs_of_nonneg hq])
    _ = 2 := by rw [Finset.sum_add_distrib, p.total_of_fintype, q.total_of_fintype]; norm_num

@[simp, grind =]
theorem simplexL1Dist_eq_zero_iff {p q : StdSimplex ℝ S} :
    simplexL1Dist p q = 0 ↔ p = q := by
  rw [simplexL1Dist_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ StdSimplex.ext (Finsupp.ext fun s ↦ ?_), fun h ↦ by subst h; simp⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp (h s (Finset.mem_univ s)))

/-- Measurability of `simplexL1Dist` composed with two measurable simplex-valued maps. -/
theorem measurable_simplexL1Dist {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → StdSimplex ℝ S} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ simplexL1Dist (f ω) (g ω) := by
  simp only [simplexL1Dist_def]
  refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  exact continuous_abs.measurable.comp
    (((measurable_weights_apply s).comp hf).sub ((measurable_weights_apply s).comp hg))

end SimplexL1

/-! ### Common-Noise Mean Field Game Structure, Strategies, and Policies -/

/-- A finite-horizon Mean Field Game with common noise
$\mathcal{M} = (\mathcal{X}, \mathcal{A}, \mathcal{E}^0, \nu^0, P, r, H, \rho_0)$ over finite
state space `X`, finite action space `A`, and Polish common-noise space `E0`. -/
structure CommonNoiseMFG (X A E0 : Type*) [Fintype X] [Fintype A]
    [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0] where
  /-- Common-noise probability measure $\nu^0$ on `E0`. -/
  ν0 : Measure E0
  /-- Witness that $\nu^0$ is a probability measure. -/
  isProb_ν0 : IsProbabilityMeasure ν0
  /-- Stochastic transition kernel $P : \mathcal{X} \times \mathcal{A} \times \Delta_{\mathcal{X}}
  \times \mathcal{E}^0 \to \Delta_{\mathcal{X}}$. -/
  P : X → A → StdSimplex ℝ X → E0 → StdSimplex ℝ X
  /-- Joint measurability of the transition kernel in the mean-field and common-noise inputs. -/
  measurable_P : ∀ (x : X) (a : A), Measurable fun p : StdSimplex ℝ X × E0 ↦ P x a p.1 p.2
  /-- Instantaneous reward function $r : \mathcal{X} \times \mathcal{A} \times \Delta_{\mathcal{X}}
  \to \mathbb{R}$. -/
  r : X → A → StdSimplex ℝ X → ℝ
  /-- Measurability of the reward function in the mean-field argument. -/
  measurable_r : ∀ (x : X) (a : A), Measurable (r x a)
  /-- Positive integer time horizon $H \in \mathbb{N}^*$. -/
  H : ℕ
  /-- Positivity of the time horizon $0 < H$. -/
  hH : 0 < H
  /-- Initial population distribution $\rho_0 \in \Delta_{\mathcal{X}}$. -/
  ρ0 : StdSimplex ℝ X

/-- A population-aware strategy mapping each individual state $x \in \mathcal{X}$ and population
distribution $\rho \in \Delta_{\mathcal{X}}$ measurably to an action distribution in
$\Delta_{\mathcal{A}}$. -/
@[ext]
structure Strategy (X A : Type*) [Fintype X] [Fintype A] where
  /-- Underlying state- and mean-field-dependent action distribution map. -/
  toFun : X → StdSimplex ℝ X → StdSimplex ℝ A
  /-- Measurability of `toFun x` in the population distribution for every state `x`. -/
  measurable_toFun : ∀ x : X, Measurable (toFun x)

namespace Strategy

variable {X A : Type*} [Fintype X] [Fintype A]

/-- Coercion of a `Strategy` to a function `X → StdSimplex ℝ X → StdSimplex ℝ A`. -/
instance instCoeFun : CoeFun (Strategy X A) (fun _ ↦ X → StdSimplex ℝ X → StdSimplex ℝ A) where
  coe := Strategy.toFun

@[simp]
theorem coe_mk (f : X → StdSimplex ℝ X → StdSimplex ℝ A) (hf : ∀ x, Measurable (f x)) :
    ⇑(Strategy.mk f hf) = f := by rfl

/-- Measurability of a strategy applied at a fixed state `x` along a measurable mean-field map. -/
theorem measurable_comp {Ω : Type*} [MeasurableSpace Ω] (σ : Strategy X A) (x : X)
    {g : Ω → StdSimplex ℝ X} (hg : Measurable g) :
    Measurable fun ω ↦ σ x (g ω) :=
  (σ.measurable_toFun x).comp hg

end Strategy

/-- A finite-horizon population-aware policy $\pi = (\pi_0, \dots, \pi_{H-1})$ consisting of `H`
measurable strategies. -/
abbrev Policy (X A : Type*) [Fintype X] [Fintype A] (H : ℕ) : Type _ :=
  Fin H → Strategy X A

/-! ### Mean-Field Transition Operator, Stochastic Flows, Value, and Nash Equilibrium -/

section Dynamics

variable {X A E0 : Type*} [Fintype X] [Fintype A]
  [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]

/-- Common-noise measure `M.ν0` is a probability measure. -/
instance instIsProbabilityMeasureNu0 (M : CommonNoiseMFG X A E0) :
    IsProbabilityMeasure M.ν0 := M.isProb_ν0

/-- Space of common-noise trajectories $\varepsilon^0_{1:H-1} = (\varepsilon^0_1, \dots,
\varepsilon^0_{H-1}) \in (\mathcal{E}^0)^{H-1}$. -/
abbrev NoiseTrajectory (M : CommonNoiseMFG X A E0) : Type _ :=
  Fin (M.H - 1) → E0

/-- Product probability measure $(\nu^0)^{\otimes(H-1)}$ governing i.i.d. common-noise
trajectories. -/
noncomputable def noiseMeasure (M : CommonNoiseMFG X A E0) : Measure (NoiseTrajectory M) :=
  Measure.pi fun _ : Fin (M.H - 1) ↦ M.ν0

lemma noiseMeasure_def (M : CommonNoiseMFG X A E0) :
    noiseMeasure M = Measure.pi fun _ : Fin (M.H - 1) ↦ M.ν0 := by rfl

/-- `noiseMeasure M` is a probability measure on `NoiseTrajectory M`. -/
instance instIsProbabilityMeasureNoiseMeasure (M : CommonNoiseMFG X A E0) :
    IsProbabilityMeasure (noiseMeasure M) := by
  rw [noiseMeasure_def]
  infer_instance

/-- Every bounded measurable real function on `NoiseTrajectory M` is Bochner integrable. -/
theorem integrable_of_bounded_noiseMeasure (M : CommonNoiseMFG X A E0)
    {f : NoiseTrajectory M → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f (noiseMeasure M) :=
  Integrable.of_mem_Icc (-C) C hf.aemeasurable
    (Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hC ω))

/-- Nonemptiness of `Fin M.H` from `0 < M.H`. -/
lemma finH_nonempty (M : CommonNoiseMFG X A E0) : (Finset.univ : Finset (Fin M.H)).Nonempty :=
  Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp M.hH)

private lemma meanFieldOp_weights_nonneg (M : CommonNoiseMFG X A E0)
    (ρ' : StdSimplex ℝ X) (σ : Strategy X A) (ρ : StdSimplex ℝ X) (e0 : E0) (x' : X) :
    0 ≤ ∑ x : X, ∑ a : A,
      ρ'.weights x * (σ x ρ).weights a * (M.P x a ρ e0).weights x' :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (mul_nonneg (ρ'.weights_nonneg x) ((σ x ρ).weights_nonneg a))
      ((M.P x a ρ e0).weights_nonneg x')

private lemma meanFieldOp_weights_sum (M : CommonNoiseMFG X A E0)
    (ρ' : StdSimplex ℝ X) (σ : Strategy X A) (ρ : StdSimplex ℝ X) (e0 : E0) :
    (∑ x' : X, ∑ x : X, ∑ a : A,
      ρ'.weights x * (σ x ρ).weights a * (M.P x a ρ e0).weights x') = 1 := by
  rw [Finset.sum_comm]
  calc ∑ x : X, ∑ x' : X, ∑ a : A,
        ρ'.weights x * (σ x ρ).weights a * (M.P x a ρ e0).weights x'
      = ∑ x : X, ∑ a : A, ∑ x' : X,
          ρ'.weights x * (σ x ρ).weights a * (M.P x a ρ e0).weights x' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : X, ∑ a : A, ρ'.weights x * (σ x ρ).weights a := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, (M.P x a ρ e0).total_of_fintype, mul_one]
    _ = ∑ x : X, ρ'.weights x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, (σ x ρ).total_of_fintype, mul_one]
    _ = 1 := ρ'.total_of_fintype

/-- Strategy-level one-step mean-field transition operator
$\Phi(\rho', \pi_0; \rho, e^0)(x') = \sum_{x, a} \rho'(x)\,\pi_0(a \mid x, \rho)\,P(x' \mid x, a,
\rho, e^0)$. -/
noncomputable def meanFieldOp (M : CommonNoiseMFG X A E0)
    (ρ' : StdSimplex ℝ X) (σ : Strategy X A) (ρ : StdSimplex ℝ X) (e0 : E0) :
    StdSimplex ℝ X :=
  mkStdSimplex
    (fun x' ↦ ∑ x : X, ∑ a : A,
      ρ'.weights x * (σ x ρ).weights a * (M.P x a ρ e0).weights x')
    (meanFieldOp_weights_nonneg M ρ' σ ρ e0)
    (meanFieldOp_weights_sum M ρ' σ ρ e0)

@[simp, grind =]
theorem weights_meanFieldOp (M : CommonNoiseMFG X A E0)
    (ρ' : StdSimplex ℝ X) (σ : Strategy X A) (ρ : StdSimplex ℝ X) (e0 : E0) (x' : X) :
    (meanFieldOp M ρ' σ ρ e0).weights x' =
      ∑ x : X, ∑ a : A, ρ'.weights x * (σ x ρ).weights a * (M.P x a ρ e0).weights x' := by rfl

/-- Measurability of `meanFieldOp` along measurable distribution and noise maps. -/
theorem measurable_meanFieldOp {Ω : Type*} [MeasurableSpace Ω]
    (M : CommonNoiseMFG X A E0) (σ : Strategy X A)
    {f g : Ω → StdSimplex ℝ X} {e : Ω → E0}
    (hf : Measurable f) (hg : Measurable g) (he : Measurable e) :
    Measurable fun ω ↦ meanFieldOp M (f ω) σ (g ω) (e ω) := by
  rw [measurable_stdSimplex_iff]
  intro x'
  simp only [weights_meanFieldOp]
  refine Finset.measurable_sum Finset.univ fun x _ ↦
    Finset.measurable_sum Finset.univ fun a _ ↦ ?_
  have h1 : Measurable fun ω ↦ (f ω).weights x := (measurable_weights_apply x).comp hf
  have h2 : Measurable fun ω ↦ (σ x (g ω)).weights a :=
    (measurable_weights_apply a).comp (σ.measurable_comp x hg)
  have h3 : Measurable fun ω ↦ (M.P x a (g ω) (e ω)).weights x' :=
    (measurable_weights_apply x').comp ((M.measurable_P x a).comp (hg.prodMk he))
  exact (h1.mul h2).mul h3

/-- Time-step wrapper around `meanFieldOp` applying the `n`-th strategy `π n` of policy `π`. -/
noncomputable def meanFieldStep (M : CommonNoiseMFG X A E0) (n : Fin M.H)
    (ρ' : StdSimplex ℝ X) (π : Policy X A M.H) (ρ : StdSimplex ℝ X) (e0 : E0) :
    StdSimplex ℝ X :=
  meanFieldOp M ρ' (π n) ρ e0

lemma meanFieldStep_def (M : CommonNoiseMFG X A E0) (n : Fin M.H)
    (ρ' : StdSimplex ℝ X) (π : Policy X A M.H) (ρ : StdSimplex ℝ X) (e0 : E0) :
    meanFieldStep M n ρ' π ρ e0 = meanFieldOp M ρ' (π n) ρ e0 := by rfl

@[simp, grind =]
theorem weights_meanFieldStep (M : CommonNoiseMFG X A E0) (n : Fin M.H)
    (ρ' : StdSimplex ℝ X) (π : Policy X A M.H) (ρ : StdSimplex ℝ X) (e0 : E0) (x' : X) :
    (meanFieldStep M n ρ' π ρ e0).weights x' =
      ∑ x : X, ∑ a : A, ρ'.weights x * (π n x ρ).weights a * (M.P x a ρ e0).weights x' := by rfl

/-- Measurability of `meanFieldStep` along measurable distribution and noise maps. -/
theorem measurable_meanFieldStep {Ω : Type*} [MeasurableSpace Ω]
    (M : CommonNoiseMFG X A E0) (n : Fin M.H) (π : Policy X A M.H)
    {f g : Ω → StdSimplex ℝ X} {e : Ω → E0}
    (hf : Measurable f) (hg : Measurable g) (he : Measurable e) :
    Measurable fun ω ↦ meanFieldStep M n (f ω) π (g ω) (e ω) :=
  measurable_meanFieldOp M (π n) hf hg he

private noncomputable def popMeanFieldAux (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (ω : NoiseTrajectory M) : (n : ℕ) → n < M.H → StdSimplex ℝ X
  | 0, _ => M.ρ0
  | n + 1, hn =>
    let prev := popMeanFieldAux M π ω n (Nat.lt_of_succ_lt hn)
    meanFieldStep M ⟨n, Nat.lt_of_succ_lt hn⟩ prev π prev (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩)

/-- Population mean-field distribution $\rho^\pi_n(\varepsilon^0_{1:n}) \in \Delta_{\mathcal{X}}$
at time step `n` when the entire population follows policy `π`. -/
noncomputable def popMeanField (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) : StdSimplex ℝ X :=
  popMeanFieldAux M π ω n.1 n.2

@[simp, grind =]
theorem popMeanField_zero (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (ω : NoiseTrajectory M) :
    popMeanField M π ⟨0, M.hH⟩ ω = M.ρ0 := by rfl

@[simp, grind =]
theorem popMeanField_succ (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : ℕ) (hn : n + 1 < M.H) (ω : NoiseTrajectory M) :
    popMeanField M π ⟨n + 1, hn⟩ ω =
      meanFieldStep M ⟨n, Nat.lt_of_succ_lt hn⟩
        (popMeanField M π ⟨n, Nat.lt_of_succ_lt hn⟩ ω) π
        (popMeanField M π ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
        (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩) := by rfl

/-- `popMeanField` at step `n` depends only on the noise prefix $(\varepsilon^0_1, \dots,
\varepsilon^0_n)$ (adaptedness to the common-noise filtration). -/
theorem popMeanField_congr_prefix (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) {ω₁ ω₂ : NoiseTrajectory M}
    (h : ∀ (k : ℕ) (hk : k < n.1),
      ω₁ ⟨k, Nat.lt_sub_of_add_lt (Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_le hk
        (Nat.le_sub_one_of_lt n.2)))⟩ =
      ω₂ ⟨k, Nat.lt_sub_of_add_lt (Nat.add_lt_of_lt_sub (Nat.lt_of_lt_of_le hk
        (Nat.le_sub_one_of_lt n.2)))⟩) :
    popMeanField M π n ω₁ = popMeanField M π n ω₂ := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [popMeanField_succ]
    have hm := ih (Nat.lt_of_succ_lt hk) fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hlast := h m (Nat.lt_succ_self m)
    rw [hm, hlast]

/-- Measurability of `popMeanField M π n` with respect to the common-noise trajectory. -/
theorem measurable_popMeanField (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) : Measurable (popMeanField M π n) := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
    have hm := ih (Nat.lt_of_succ_lt hk)
    exact measurable_meanFieldStep M ⟨m, Nat.lt_of_succ_lt hk⟩ π hm hm
      (measurable_pi_apply (⟨m, Nat.lt_sub_of_add_lt hk⟩ : Fin (M.H - 1)))

private noncomputable def agentMeanFieldAux (M : CommonNoiseMFG X A E0)
    (π π' : Policy X A M.H) (ω : NoiseTrajectory M) : (n : ℕ) → n < M.H → StdSimplex ℝ X
  | 0, _ => M.ρ0
  | n + 1, hn =>
    meanFieldStep M ⟨n, Nat.lt_of_succ_lt hn⟩
      (agentMeanFieldAux M π π' ω n (Nat.lt_of_succ_lt hn)) π'
      (popMeanField M π ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
      (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩)

/-- Single-agent state distribution $\rho^{\pi,\pi'}_n(\varepsilon^0_{1:n}) \in
\Delta_{\mathcal{X}}$ at time step `n` when a representative agent follows `π'` against a
population following `π`. -/
noncomputable def agentMeanField (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) : StdSimplex ℝ X :=
  agentMeanFieldAux M π π' ω n.1 n.2

@[simp, grind =]
theorem agentMeanField_zero (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (ω : NoiseTrajectory M) :
    agentMeanField M π π' ⟨0, M.hH⟩ ω = M.ρ0 := by rfl

@[simp, grind =]
theorem agentMeanField_succ (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (n : ℕ) (hn : n + 1 < M.H) (ω : NoiseTrajectory M) :
    agentMeanField M π π' ⟨n + 1, hn⟩ ω =
      meanFieldStep M ⟨n, Nat.lt_of_succ_lt hn⟩
        (agentMeanField M π π' ⟨n, Nat.lt_of_succ_lt hn⟩ ω) π'
        (popMeanField M π ⟨n, Nat.lt_of_succ_lt hn⟩ ω)
        (ω ⟨n, Nat.lt_sub_of_add_lt hn⟩) := by rfl

@[simp, grind =]
theorem agentMeanField_self (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) :
    agentMeanField M π π n ω = popMeanField M π n ω := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [agentMeanField_succ, popMeanField_succ, ih (Nat.lt_of_succ_lt hk)]

/-- Measurability of `agentMeanField M π π' n` with respect to the common-noise trajectory. -/
theorem measurable_agentMeanField (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (n : Fin M.H) : Measurable (agentMeanField M π π' n) := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => exact measurable_const
  | succ m ih =>
    exact measurable_meanFieldStep M ⟨m, Nat.lt_of_succ_lt hk⟩ π'
      (ih (Nat.lt_of_succ_lt hk))
      (measurable_popMeanField M π ⟨m, Nat.lt_of_succ_lt hk⟩)
      (measurable_pi_apply (⟨m, Nat.lt_sub_of_add_lt hk⟩ : Fin (M.H - 1)))

private lemma stateActionLaw_weights_nonneg (M : CommonNoiseMFG X A E0)
    (π π' : Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) (p : X × A) :
    0 ≤ (agentMeanField M π π' n ω).weights p.1 *
      (π' n p.1 (popMeanField M π n ω)).weights p.2 :=
  mul_nonneg ((agentMeanField M π π' n ω).weights_nonneg p.1)
    ((π' n p.1 (popMeanField M π n ω)).weights_nonneg p.2)

private lemma stateActionLaw_weights_sum (M : CommonNoiseMFG X A E0)
    (π π' : Policy X A M.H) (n : Fin M.H) (ω : NoiseTrajectory M) :
    (∑ p : X × A, (agentMeanField M π π' n ω).weights p.1 *
      (π' n p.1 (popMeanField M π n ω)).weights p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  calc ∑ x : X, ∑ a : A, (agentMeanField M π π' n ω).weights x *
        (π' n x (popMeanField M π n ω)).weights a
      = ∑ x : X, (agentMeanField M π π' n ω).weights x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum, (π' n x (popMeanField M π n ω)).total_of_fintype, mul_one]
    _ = 1 := (agentMeanField M π π' n ω).total_of_fintype

/-- Conditional joint state-action distribution $\mu^{\pi,\pi'}_n(\varepsilon^0_{1:n}) \in
\Delta_{\mathcal{X} \times \mathcal{A}}$ at time step `n`, assigning mass
$\rho^{\pi,\pi'}_n(x)\,\pi'_n(a \mid x, \rho^\pi_n)$ to `(x, a)`. -/
noncomputable def stateActionLaw (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) : StdSimplex ℝ (X × A) :=
  mkStdSimplex
    (fun p : X × A ↦ (agentMeanField M π π' n ω).weights p.1 *
      (π' n p.1 (popMeanField M π n ω)).weights p.2)
    (stateActionLaw_weights_nonneg M π π' n ω)
    (stateActionLaw_weights_sum M π π' n ω)

@[simp, grind =]
theorem weights_stateActionLaw (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) (p : X × A) :
    (stateActionLaw M π π' n ω).weights p =
      (agentMeanField M π π' n ω).weights p.1 *
        (π' n p.1 (popMeanField M π n ω)).weights p.2 := by rfl

/-- Measurability of `stateActionLaw M π π' n` in the common-noise trajectory. -/
theorem measurable_stateActionLaw (M : CommonNoiseMFG X A E0) (π π' : Policy X A M.H)
    (n : Fin M.H) : Measurable (stateActionLaw M π π' n) := by
  rw [measurable_stdSimplex_iff]
  rintro ⟨x, a⟩
  simp only [weights_stateActionLaw]
  exact ((measurable_weights_apply x).comp (measurable_agentMeanField M π π' n)).mul
    ((measurable_weights_apply a).comp ((π' n).measurable_comp x (measurable_popMeanField M π n)))

/-- Population state-action distribution $\mu^\pi_n(\varepsilon^0_{1:n}) = \mu^{\pi,\pi}_n(
\varepsilon^0_{1:n}) \in \Delta_{\mathcal{X} \times \mathcal{A}}$ when all agents follow `π`. -/
noncomputable def popStateActionLaw (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) : StdSimplex ℝ (X × A) :=
  stateActionLaw M π π n ω

lemma popStateActionLaw_def (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) :
    popStateActionLaw M π n ω = stateActionLaw M π π n ω := by rfl

@[simp, grind =]
theorem weights_popStateActionLaw (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) (ω : NoiseTrajectory M) (p : X × A) :
    (popStateActionLaw M π n ω).weights p =
      (popMeanField M π n ω).weights p.1 *
        (π n p.1 (popMeanField M π n ω)).weights p.2 := by
  simp [popStateActionLaw_def]

/-- Measurability of `popStateActionLaw M π n` in the common-noise trajectory. -/
theorem measurable_popStateActionLaw (M : CommonNoiseMFG X A E0) (π : Policy X A M.H)
    (n : Fin M.H) : Measurable (popStateActionLaw M π n) :=
  measurable_stateActionLaw M π π n

/-- Expected cumulative reward $V(\pi', \pi) = \mathbb{E}\bigl[\sum_{n=0}^{H-1} \sum_{x,a}
\mu^{\pi,\pi'}_n(x,a)\,r(x,a,\rho^\pi_n)\bigr]$ of a single agent playing `π'` against a
population playing `π`. -/
noncomputable def value (M : CommonNoiseMFG X A E0) (π' π : Policy X A M.H) : ℝ :=
  ∫ ω, (∑ n : Fin M.H, ∑ x : X, ∑ a : A,
    (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))
    ∂noiseMeasure M

lemma value_def (M : CommonNoiseMFG X A E0) (π' π : Policy X A M.H) :
    value M π' π =
      ∫ ω, (∑ n : Fin M.H, ∑ x : X, ∑ a : A,
        (stateActionLaw M π π' n ω).weights (x, a) * M.r x a (popMeanField M π n ω))
        ∂noiseMeasure M := by rfl

/-- Set of best-response policies $\mathrm{BR}(\pi) = \arg\max_{\pi' \in P_{\mathrm{set}}}
V(\pi', \pi)$ within policy class `pols`. -/
def bestResponses (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π : Policy X A M.H) : Set (Policy X A M.H) :=
  {π' ∈ pols | ∀ π'' ∈ pols, value M π'' π ≤ value M π' π}

lemma bestResponses_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π : Policy X A M.H) :
    bestResponses M pols π = {π' ∈ pols | ∀ π'' ∈ pols, value M π'' π ≤ value M π' π} := by rfl

@[simp, grind =]
theorem mem_bestResponses_iff (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {π π' : Policy X A M.H} :
    π' ∈ bestResponses M pols π ↔ π' ∈ pols ∧ ∀ π'' ∈ pols, value M π'' π ≤ value M π' π := by
  rfl

/-- A policy `π` is a mean-field Nash equilibrium in `pols` if $\pi \in \mathrm{BR}(\pi)$. -/
def IsNashEquilibrium (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π : Policy X A M.H) : Prop :=
  π ∈ bestResponses M pols π

lemma isNashEquilibrium_def (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    (π : Policy X A M.H) :
    IsNashEquilibrium M pols π = (π ∈ bestResponses M pols π) := by rfl

@[simp, grind =]
theorem isNashEquilibrium_iff (M : CommonNoiseMFG X A E0) (pols : Set (Policy X A M.H))
    {π : Policy X A M.H} :
    IsNashEquilibrium M pols π ↔ π ∈ pols ∧ ∀ π' ∈ pols, value M π' π ≤ value M π π := by rfl

end Dynamics

end Papers.arxiv_2605_03357
