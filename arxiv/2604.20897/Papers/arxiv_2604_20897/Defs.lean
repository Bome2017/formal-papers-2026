module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-per-Intelligence Part
   II: Algorithmic Catalysis", arXiv:2604.20897 (v2), https://arxiv.org/abs/2604.20897v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions for Algorithmic Catalysis (`arXiv:2604.20897v2`)

This module defines the watts-per-intelligence carriers, algorithmic speed-up and barrier
(Definition 1), algorithmic catalysts (Definition 2),
substrate refinement, universal-search cost models (Definition 3), thermodynamic coupling
quantities, and reversible adaptation
simulators of Elija Perrier,
*"Watts-per-Intelligence Part II: Algorithmic Catalysis"* (`arXiv:2604.20897v2`).

## Main declarations

- `Papers.arxiv_2604_20897.landauerCost`, `Papers.arxiv_2604_20897.Substrate`,
  `Papers.arxiv_2604_20897.AlgorithmSpec`, `Papers.arxiv_2604_20897.CompSystem`,
  `Papers.arxiv_2604_20897.TaskClass`, `Papers.arxiv_2604_20897.energyFloor`,
  `Papers.arxiv_2604_20897.weightedIntelligence`, `Papers.arxiv_2604_20897.wpiRatio`,
  `Papers.arxiv_2604_20897.wpiLandauerFloor`: Section 2 watts-per-intelligence framework.
- `Papers.arxiv_2604_20897.speedupFactor`, `Papers.arxiv_2604_20897.operationBarrier`:
  Definition 1.
- `Papers.arxiv_2604_20897.IsClassTask`, `Papers.arxiv_2604_20897.unboundedTasksFilter`,
  `Papers.arxiv_2604_20897.HasPathwayOpening`,
  `Papers.arxiv_2604_20897.HasBoundedReconfiguration`,
  `Papers.arxiv_2604_20897.HasStructuralSelectivity`,
  `Papers.arxiv_2604_20897.IsAlgorithmicCatalyst`: Definition 2.
- `Papers.arxiv_2604_20897.RefinesSubstrate`: substrate refinement.
- `Papers.arxiv_2604_20897.programSearchCost`, `Papers.arxiv_2604_20897.IsAdmissibleProgram`,
  `Papers.arxiv_2604_20897.UniversalSearchCostModel`,
  `Papers.arxiv_2604_20897.univSearchCostModel`: Definition 3.
- `Papers.arxiv_2604_20897.posPart`, `Papers.arxiv_2604_20897.amortisedPerQueryEnergy`,
  `Papers.arxiv_2604_20897.netPerQuerySavings`: Section 5 coupling quantities.
- `Papers.arxiv_2604_20897.ReversibleAdaptationSim`,
  `Papers.arxiv_2604_20897.ReversibleAdaptationSim.exists_simConst`,
  `Papers.arxiv_2604_20897.ReversibleAdaptationSim.simConst`,
  `Papers.arxiv_2604_20897.ReversibleAdaptationSim.prefixComplexityCond_simFn_le`,
  `Papers.arxiv_2604_20897.ReversibleAdaptationSim.univConst`,
  `Papers.arxiv_2604_20897.ReversibleAdaptationSim.univConst_def`,
  `Papers.arxiv_2604_20897.ReversibleAdaptationSim.prefixComplexityCond_le_add_adv`,
  `Papers.arxiv_2604_20897.prefixLogConst`,
  `Papers.arxiv_2604_20897.prefixComplexity_le_length_add_two_log_const`: reversible adaptation
  simulators (`\label{lem:zurek-bennett}`, Equation (11) `\label{eq:data-processing}`) and the
  logarithmic prefix-complexity constant.
-/

public section

namespace Papers.arxiv_2604_20897

open Computability Filter
open scoped KolmogorovComplexity

/-! ### Section 1: Watts-per-Intelligence Thermodynamic Carriers -/

section WattsPerIntelligenceDefs

/-- Landauer bit-erasure energy cost $\Erasure := k_B T \ln 2$, where $k_B$ is Boltzmann's constant
and $T$ is the ambient temperature. -/
noncomputable def landauerCost (kB T : ℝ) : ℝ :=
  kB * T * Real.log 2

/-- Definitional expansion of `landauerCost`. -/
lemma landauerCost_def (kB T : ℝ) : landauerCost kB T = kB * T * Real.log 2 := by
  rfl

/-- When $k_B > 0$ and $T > 0$, the Landauer bit-erasure cost $\Erasure = k_B T \ln 2$ is strictly
positive. -/
theorem landauerCost_pos {kB T : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    0 < landauerCost kB T := by
  rw [landauerCost_def]
  exact mul_pos (mul_pos hkB hT) (Real.log_pos (by norm_num))

/-- When $k_B \ge 0$ and $T \ge 0$, the Landauer bit-erasure cost $\Erasure = k_B T \ln 2$ is
non-negative. -/
theorem landauerCost_nonneg {kB T : ℝ} (hkB : 0 ≤ kB) (hT : 0 ≤ T) :
    0 ≤ landauerCost kB T := by
  rw [landauerCost_def]
  exact mul_nonneg (mul_nonneg hkB hT) (Real.log_nonneg (by norm_num))

/-- Physical or computational substrate $\Hw$, characterized by its fixed self-delimiting
canonical description $\descop(\Hw) \in \{0,1\}^*$ (`List Bool`) on the universal prefix machine
$U$ and its thermodynamic overhead factor $\Fover(\Hw) \ge 1$ relative to the Landauer benchmark.
-/
@[ext]
structure Substrate where
  /-- Fixed self-delimiting description $\descop(\Hw)$ on the universal prefix machine $U$. -/
  desc : List Bool
  /-- Substrate overhead factor $\Fover(\Hw)$ relative to the Landauer erasure benchmark. -/
  overhead : ℝ
  /-- Overhead factor satisfies $\Fover(\Hw) \ge 1$. -/
  one_le_overhead : 1 ≤ overhead

/-- Every substrate overhead factor $\Fover(\Hw)$ is strictly positive. -/
theorem Substrate.overhead_pos (H : Substrate) : 0 < H.overhead :=
  lt_of_lt_of_le zero_lt_one H.one_le_overhead

/-- Every substrate overhead factor $\Fover(\Hw)$ is non-negative. -/
theorem Substrate.overhead_nonneg (H : Substrate) : 0 ≤ H.overhead :=
  le_of_lt H.overhead_pos

/-- An algorithm specification $\Alg$ equipped with its fixed reference (idle) state description
$\idle(\Alg) \in \{0,1\}^*$ to which the system is required to return after each benchmark cycle. -/
@[ext]
structure AlgorithmSpec where
  /-- Canonical program/algorithm encoding on $U$. -/
  code : List Bool
  /-- Fixed reference idle state description $\idle(\Alg)$. -/
  idle : List Bool

/-- A computational system triple $\Sys = (\Alg, \Hw_{\mathrm{exec}}, \Hw_{\mathrm{adapt}})$ in the
watts-per-intelligence framework. -/
@[ext]
structure CompSystem where
  /-- The executed algorithm $\Alg$. -/
  alg : AlgorithmSpec
  /-- The execution substrate $\Hw_{\mathrm{exec}}$ on which deployment occurs. -/
  execSubstrate : Substrate
  /-- The adaptation substrate $\Hw_{\mathrm{adapt}}$ on which training, compilation, or
  restoration occurs. -/
  adaptSubstrate : Substrate

/-- A task class $\Class$ over an instance domain $\alpha$, equipped with the set of class
instances and a canonical class descriptor $\sigma(\Class) \in \{0,1\}^*$ encoding the structural
or generative regularities of $\Class$. -/
@[ext]
structure TaskClass (α : Type*) where
  /-- The set of problem instances belonging to the task class $\Class$. -/
  instances : Set α
  /-- Canonical binary descriptor $\sigma(\Class)$ of the structural regularities of $\Class$. -/
  descriptor : List Bool

/-- Substrate energy floor $\Fover(\Hw) \cdot N \cdot \Erasure$ from Equation (1), giving the
minimum physical energy dissipated by $N$ irreversible
bit-operations on substrate $\Hw$ at Landauer cost $\Erasure$. -/
def energyFloor (H : Substrate) (N c : ℝ) : ℝ :=
  H.overhead * N * c

/-- Definitional expansion of `energyFloor`. -/
lemma energyFloor_def (H : Substrate) (N c : ℝ) :
    energyFloor H N c = H.overhead * N * c := by
  rfl

/-- Non-negativity of `energyFloor` for $N \ge 0$ and $\Erasure \ge 0$. -/
theorem energyFloor_nonneg (H : Substrate) {N c : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) :
    0 ≤ energyFloor H N c := by
  rw [energyFloor_def]
  exact mul_nonneg (mul_nonneg H.overhead_nonneg hN) hc

/-- Strict positivity of `energyFloor` for $N > 0$ and $\Erasure > 0$. -/
theorem energyFloor_pos (H : Substrate) {N c : ℝ} (hN : 0 < N) (hc : 0 < c) :
    0 < energyFloor H N c := by
  rw [energyFloor_def]
  exact mul_pos (mul_pos H.overhead_pos hN) hc

/-- Monotonicity of `energyFloor` in the irreversible operation count $N$ for $\Erasure \ge 0$. -/
theorem energyFloor_le_energyFloor_of_le (H : Substrate) {N₁ N₂ c : ℝ}
    (hN : N₁ ≤ N₂) (hc : 0 ≤ c) :
    energyFloor H N₁ c ≤ energyFloor H N₂ c := by
  rw [energyFloor_def, energyFloor_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN H.overhead_nonneg) hc

/-- Task-weighted Legg–Hutter intelligence score $\IntOp(\Sys, \Task) = \sum_{i \in s} w_i p_i$
over a finite subtask index set `s : Finset ι`. -/
def weightedIntelligence {ι : Type*} (s : Finset ι) (w p : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * p i

/-- Definitional expansion of `weightedIntelligence`. -/
lemma weightedIntelligence_def {ι : Type*} (s : Finset ι) (w p : ι → ℝ) :
    weightedIntelligence s w p = ∑ i ∈ s, w i * p i := by
  rfl

/-- Watts-per-intelligence ratio
$\WPI(\Sys, \Task) = \frac{E(\Sys, \Task) / \tau}{\IntOp(\Sys, \Task)}$
from Equation (2). -/
noncomputable def wpiRatio (E τ I : ℝ) : ℝ :=
  (E / τ) / I

/-- Definitional expansion of `wpiRatio`. -/
lemma wpiRatio_def (E τ I : ℝ) : wpiRatio E τ I = (E / τ) / I := by
  rfl

/-- Equivalent single-fraction form of `wpiRatio`: $\WPI = \frac{E}{\tau \cdot I}$. -/
lemma wpiRatio_eq_div_mul (E τ I : ℝ) : wpiRatio E τ I = E / (τ * I) := by
  rw [wpiRatio_def, div_div]

/-- Landauer floor on the watts-per-intelligence ratio
$\WPI^{\downarrow}(\Sys, \Task) =
\frac{\Fover(\Hw_{\mathrm{exec}}) \Nop(\Sys, \Task) \Erasure}{\tau \IntOp(\Sys, \Task)}$
from Equation (2). -/
noncomputable def wpiLandauerFloor (H : Substrate) (N c τ I : ℝ) : ℝ :=
  (energyFloor H N c) / (τ * I)

/-- Definitional expansion of `wpiLandauerFloor`. -/
lemma wpiLandauerFloor_def (H : Substrate) (N c τ I : ℝ) :
    wpiLandauerFloor H N c τ I = (H.overhead * N * c) / (τ * I) := by
  rfl

end WattsPerIntelligenceDefs

/-! ### Section 2: Speed-Up, Barrier, and Algorithmic Catalysts -/

section CatalystDefs

/-- Class-specific speed-up factor
$\Gamma(\Task) := \frac{\Nop(\Sys_0, \Task)}{\Nop(\Sys_1, \Task)}$
from Definition 1. -/
noncomputable def speedupFactor (N₀ N₁ : ℝ) : ℝ :=
  N₀ / N₁

/-- Definitional expansion of `speedupFactor`. -/
lemma speedupFactor_def (N₀ N₁ : ℝ) : speedupFactor N₀ N₁ = N₀ / N₁ := by
  rfl

/-- When $0 < N_1 < N_0$, the speed-up factor satisfies $\Gamma > 1$. -/
theorem one_lt_speedupFactor {N₀ N₁ : ℝ} (hN₁ : 0 < N₁) (hlt : N₁ < N₀) :
    1 < speedupFactor N₀ N₁ := by
  rw [speedupFactor_def, one_lt_div hN₁]
  exact hlt

/-- When $0 < N_0$ and $0 < N_1$, the speed-up factor is strictly positive. -/
theorem speedupFactor_pos {N₀ N₁ : ℝ} (hN₀ : 0 < N₀) (hN₁ : 0 < N₁) :
    0 < speedupFactor N₀ N₁ := by
  rw [speedupFactor_def]
  exact div_pos hN₀ hN₁

/-- Logarithmic operation barrier $\Barrier(\Sys, \Task) := \log_2 \Nop(\Sys, \Task)$ from
Definition 1. -/
noncomputable def operationBarrier (N : ℝ) : ℝ :=
  Real.logb 2 N

/-- Definitional expansion of `operationBarrier`. -/
lemma operationBarrier_def (N : ℝ) : operationBarrier N = Real.logb 2 N := by
  rfl

/-- A finite benchmark task $\Task \subseteq \Class$ is a nonempty finite subset of the task class
instances `C.instances`. -/
def IsClassTask {α : Type*} (C : TaskClass α) (T : Finset α) : Prop :=
  T.Nonempty ∧ (T : Set α) ⊆ C.instances

/-- Definitional expansion of `IsClassTask`. -/
lemma isClassTask_def {α : Type*} (C : TaskClass α) (T : Finset α) :
    IsClassTask C T = (T.Nonempty ∧ (T : Set α) ⊆ C.instances) := by
  rfl

/-- Logical characterization of `IsClassTask`. -/
@[simp, grind =]
lemma isClassTask_iff {α : Type*} {C : TaskClass α} {T : Finset α} :
    IsClassTask C T ↔ T.Nonempty ∧ (T : Set α) ⊆ C.instances := by
  rfl

/-- Filter of unbounded finite benchmark tasks $\Task' \subseteq \Class$ as $|\Task'| \to \infty$,
used to formalize $\liminf_{|\Task'| \to \infty, \Task' \subseteq \Class} \Gamma(\Task')$ in
Equation (6) and Corollary 1. -/
def unboundedTasksFilter {α : Type*} (C : TaskClass α) : Filter (Finset α) :=
  (Filter.atTop.comap Finset.card) ⊓ Filter.principal {T : Finset α | (T : Set α) ⊆ C.instances}

/-- Definitional expansion of `unboundedTasksFilter`. -/
lemma unboundedTasksFilter_def {α : Type*} (C : TaskClass α) :
    unboundedTasksFilter C =
      (Filter.atTop.comap Finset.card) ⊓
        Filter.principal {T : Finset α | (T : Set α) ⊆ C.instances} := by
  rfl

/-- When `C.instances` is infinite, `unboundedTasksFilter C` is nontrivial (`NeBot`), ensuring
that $\liminf_{|\Task'| \to \infty, \Task' \subseteq \Class}$ is never vacuous. -/
theorem unboundedTasksFilter_neBot {α : Type*} {C : TaskClass α}
    (hInf : C.instances.Infinite) : (unboundedTasksFilter C).NeBot := by
  rw [unboundedTasksFilter_def, Filter.inf_principal_neBot_iff]
  intro s hs
  rw [Filter.mem_comap] at hs
  rcases hs with ⟨t, ht, hsub⟩
  rw [Filter.mem_atTop_sets] at ht
  rcases ht with ⟨K, hK⟩
  obtain ⟨T, hTsub, hTcard⟩ := hInf.exists_subset_card_eq K
  exact ⟨T, hsub (hK T.card (le_of_eq hTcard.symm)), hTsub⟩

/-- Any property holding for all finite subsets $\Task' \subseteq \Class$ of cardinality at least
$K$ holds eventually along `unboundedTasksFilter C`. -/
theorem eventually_unboundedTasksFilter_of_card_ge {α : Type*} {C : TaskClass α}
    {P : Finset α → Prop} (K : ℕ)
    (hP : ∀ T : Finset α, (T : Set α) ⊆ C.instances → K ≤ T.card → P T) :
    ∀ᶠ T in unboundedTasksFilter C, P T := by
  rw [unboundedTasksFilter_def, Filter.eventually_inf_principal]
  refine Filter.eventually_comap.mpr ?_
  filter_upwards [Filter.eventually_ge_atTop K] with m hm T hTcard hTsub
  exact hP T hTsub (hTcard ▸ hm)

/-- Every finite task eventually along `unboundedTasksFilter C` is a nonempty class task. -/
theorem eventually_isClassTask_unboundedTasksFilter {α : Type*} (C : TaskClass α) :
    ∀ᶠ T in unboundedTasksFilter C, IsClassTask C T :=
  eventually_unboundedTasksFilter_of_card_ge 1 fun _ hSub hCard ↦
    ⟨Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hCard), hSub⟩

/-- Condition 1 of Definition 2: **Pathway opening** for system
$\Sys_{\mathrm{cat}}$ relative to reference system $\Sys_0$ on task class $\Class$. On every
nonempty finite task $\Task \subseteq \Class$, at matched intelligence
$\IntOp(\Sys_{\mathrm{cat}}, \Task) = \IntOp(\Sys_0, \Task)$, deployment irreversibility is
strictly reduced: $0 < \Nop(\Sys_{\mathrm{cat}}, \Task) < \Nop(\Sys_0, \Task)$. -/
structure HasPathwayOpening {α : Type*} (C : TaskClass α)
    (Sys₀ SysCat : CompSystem) (I N : CompSystem → Finset α → ℝ) : Prop where
  /-- Matched intelligence score $\IntOp(\Sys_{\mathrm{cat}}, \Task) = \IntOp(\Sys_0, \Task)$. -/
  matched_intelligence : ∀ T, IsClassTask C T → I SysCat T = I Sys₀ T
  /-- Positivity of catalytic irreversible operations $\Nop(\Sys_{\mathrm{cat}}, \Task) > 0$. -/
  nop_cat_pos : ∀ T, IsClassTask C T → 0 < N SysCat T
  /-- Strict reduction in deployment irreversible operations
  $\Nop(\Sys_{\mathrm{cat}}, \Task) < \Nop(\Sys_0, \Task)$. -/
  nop_cat_lt_nop_zero : ∀ T, IsClassTask C T → N SysCat T < N Sys₀ T

/-- Under pathway opening, the baseline operation count $\Nop(\Sys_0, \Task)$ is strictly positive
on every class task $\Task \subseteq \Class$. -/
theorem HasPathwayOpening.nop_zero_pos {α : Type*} {C : TaskClass α}
    {Sys₀ SysCat : CompSystem} {I N : CompSystem → Finset α → ℝ}
    (hPath : HasPathwayOpening C Sys₀ SysCat I N) {T : Finset α} (hT : IsClassTask C T) :
    0 < N Sys₀ T :=
  lt_trans (hPath.nop_cat_pos T hT) (hPath.nop_cat_lt_nop_zero T hT)

/-- Condition 2 of Definition 2: **Bounded reconfiguration**. After each
benchmark cycle, the post-cycle execution-substrate description $S_{\mathrm{post}}$ lies within
$\Delta_K^{\mathrm{cycle}} \in \mathbb{N}$ bits of the fixed reference idle state
$\idle(\Alg_{\mathrm{cat}})$ in prefix algorithmic information distance `prefixInfoDist`
(so $\Delta_K^{\mathrm{cycle}} = 0$ enforces exact restoration $S_{\mathrm{post}} =
\idle(\Alg_{\mathrm{cat}})$), and the per-cycle restoration energy $\Erestore$ accounted on
$\Hw_{\mathrm{adapt,cat}}$ satisfies Equation (5):
$\Erestore \ge \Fover(\Hw_{\mathrm{adapt,cat}}) \, \Delta_K^{\mathrm{cycle}} \, \Erasure$. -/
structure HasBoundedReconfiguration (SysCat : CompSystem) (Spost : List Bool)
    (deltaKCycle : ℕ) (Erestore c : ℝ) : Prop where
  /-- Prefix algorithmic information distance between $S_{\mathrm{post}}$ and
  $\idle(\Alg_{\mathrm{cat}})$ is at most $\Delta_K^{\mathrm{cycle}}$ bits. -/
  info_dist_le : prefixInfoDist Spost SysCat.alg.idle ≤ deltaKCycle
  /-- Per-cycle restoration energy lower bound. -/
  restore_energy_ge :
    SysCat.adaptSubstrate.overhead * (deltaKCycle : ℝ) * c ≤ Erestore

/-- Condition 3 of Definition 2: **Structural selectivity**. The task
class $\Class$ is infinite, there exist $\delta > 0$ and $\eta > 0$ such that the speed-up
transfers across unbounded class augmentations (Equation (6)):
$$\liminf_{|\Task'| \to \infty,\, \Task' \subseteq \Class} \Gamma(\Task') \ge 1 + \delta,$$
and the execution substrate description conditionally compresses the class descriptor
$\sigma(\Class)$ by at least $\eta$ bits (Equation (7)):
$$K_U(\sigma(\Class) \mid \descop(\Hw_{\mathrm{exec,cat}})) \le K_U(\sigma(\Class)) - \eta.$$ -/
structure HasStructuralSelectivity {α : Type*} (C : TaskClass α)
    (Sys₀ SysCat : CompSystem) (N : CompSystem → Finset α → ℝ) (δ η : ℝ) : Prop where
  /-- The task class $\Class$ contains infinitely many instances so unbounded augmentations
  $|\Task'| \to \infty$ are non-vacuous. -/
  infinite_class : C.instances.Infinite
  /-- Positivity of the asymptotic speed-up margin $\delta > 0$. -/
  delta_pos : 0 < δ
  /-- Positivity of the structural information parameter $\eta > 0$. -/
  eta_pos : 0 < η
  /-- Transfer across unbounded class augmentations:
  $\liminf_{|\Task'| \to \infty, \Task' \subseteq \Class} \Gamma(\Task') \ge 1 + \delta$. -/
  transfer_liminf :
    ((1 + δ : ℝ) : EReal) ≤
      Filter.liminf
        (fun T' : Finset α ↦ (speedupFactor (N Sys₀ T') (N SysCat T') : EReal))
        (unboundedTasksFilter C)
  /-- Conditional compression of the class descriptor:
  $K_U(\sigma(\Class) \mid \descop(\Hw_{\mathrm{exec,cat}})) \le K_U(\sigma(\Class)) - \eta$. -/
  conditional_compression :
    (prefixComplexityCond C.descriptor SysCat.execSubstrate.desc : ℝ) ≤
      (prefixComplexity C.descriptor : ℝ) - η

/-- Definition 2: **Algorithmic catalyst**. A system
$\Sys_{\mathrm{cat}} = (\Alg_{\mathrm{cat}}, \Hw_{\mathrm{exec,cat}}, \Hw_{\mathrm{adapt,cat}})$ is
an algorithmic catalyst for reference system $\Sys_0$ on task class $\Class$ if it satisfies
pathway opening, bounded reconfiguration, and structural selectivity. -/
structure IsAlgorithmicCatalyst {α : Type*} (C : TaskClass α)
    (Sys₀ SysCat : CompSystem) (I N : CompSystem → Finset α → ℝ)
    (Spost : List Bool) (deltaKCycle : ℕ) (Erestore c δ η : ℝ) : Prop where
  /-- Condition 1: Pathway opening at matched intelligence on every finite task in $\Class$. -/
  pathwayOpening : HasPathwayOpening C Sys₀ SysCat I N
  /-- Condition 2: Bounded reconfiguration within $\Delta_K^{\mathrm{cycle}}$ bits and restoration
  energy lower bound. -/
  boundedReconfiguration : HasBoundedReconfiguration SysCat Spost deltaKCycle Erestore c
  /-- Condition 3: Structural selectivity with transfer margin $\delta > 0$ and structural
  information $\eta > 0$. -/
  structuralSelectivity : HasStructuralSelectivity C Sys₀ SysCat N δ η

/-- A substrate $\Hw'$ refines $\Hw$ with description-length overhead $c_{\mathrm{ref}} \in
\mathbb{N}$ if $\descop(\Hw)$ can be reconstructed from $\descop(\Hw')$ on the universal prefix
machine $U$ using at most $c_{\mathrm{ref}}$ bits:
$K_U(\descop(\Hw) \mid \descop(\Hw')) \le c_{\mathrm{ref}}$ (`samplepaper.tex` lines 284–290). -/
def RefinesSubstrate (H' H : Substrate) (cRef : ℕ) : Prop :=
  prefixComplexityCond H.desc H'.desc ≤ cRef

/-- Definitional expansion of `RefinesSubstrate`. -/
lemma refinesSubstrate_def (H' H : Substrate) (cRef : ℕ) :
    RefinesSubstrate H' H cRef = (prefixComplexityCond H.desc H'.desc ≤ cRef) := by
  rfl

/-- Logical characterization of `RefinesSubstrate`. -/
@[simp, grind =]
lemma refinesSubstrate_iff {H' H : Substrate} {cRef : ℕ} :
    RefinesSubstrate H' H cRef ↔ prefixComplexityCond H.desc H'.desc ≤ cRef := by
  rfl

end CatalystDefs

/-! ### Section 3: Universal-Search Cost Model -/

section SearchModelDefs

/-- Nominal solver cost factor $2^{|p|} \cdot \poly(\Task)$ assigned to a prefix program
$p \in \{0,1\}^*$ on a task with polynomial baseline cost factor `polyTask`
(Definition 3). -/
def programSearchCost (p : List Bool) (polyTask : ℝ) : ℝ :=
  (2 : ℝ) ^ p.length * polyTask

/-- Definitional expansion of `programSearchCost`. -/
lemma programSearchCost_def (p : List Bool) (polyTask : ℝ) :
    programSearchCost p polyTask = (2 : ℝ) ^ p.length * polyTask := by
  rfl

/-- Positivity of `programSearchCost` whenever `0 < polyTask`. -/
theorem programSearchCost_pos (p : List Bool) {polyTask : ℝ} (hPoly : 0 < polyTask) :
    0 < programSearchCost p polyTask := by
  rw [programSearchCost_def]
  exact mul_pos (by positivity) hPoly

/-- A prefix program $p \in \{0,1\}^*$ is admissible for task class $\Class$ given conditional
substrate description $S \in \{0,1\}^*$ on a prefix-free solver machine $M$ when $M\ p\ S$ halts and
reconstructs the canonical class descriptor $\sigma(\Class)$
(Definition 3). -/
def IsAdmissibleProgram (M : List Bool → List Bool →. List Bool) {α : Type*}
    (C : TaskClass α) (S p : List Bool) : Prop :=
  C.descriptor ∈ M p S

/-- Definitional expansion of `IsAdmissibleProgram`. -/
lemma isAdmissibleProgram_def (M : List Bool → List Bool →. List Bool) {α : Type*}
    (C : TaskClass α) (S p : List Bool) :
    IsAdmissibleProgram M C S p = (C.descriptor ∈ M p S) := by
  rfl

/-- Logical characterization of `IsAdmissibleProgram`. -/
@[simp, grind =]
lemma isAdmissibleProgram_iff {M : List Bool → List Bool →. List Bool} {α : Type*}
    {C : TaskClass α} {S p : List Bool} :
    IsAdmissibleProgram M C S p ↔ C.descriptor ∈ M p S := by
  rfl

/-- Definition 3: **Universal-search cost model** over task instance
type `α`. Equipped with a universal prefix-free solver machine $M$ (prefix-free and simulating
`univPrefixMachine` up to a fixed prefix), a polynomial task cost factor $\poly(\Task) > 0$, and
a cost function `cost p T` proportional to $2^{|p|} \cdot \poly(\Task)$ between positive constants
$0 < c_{\mathrm{low}} \le c_{\mathrm{high}}$. -/
structure UniversalSearchCostModel (α : Type*) where
  /-- Universal prefix-free solver machine $M$ reconstructing $\sigma(\Class)$ from conditional
  substrate input $S$. -/
  solverMachine : List Bool → List Bool →. List Bool
  /-- The solver machine is prefix-free (`Computability.IsPrefixFreeMachine`). -/
  isPrefixFree : IsPrefixFreeMachine solverMachine
  /-- Universality: `solverMachine` simulates `univPrefixMachine` with a fixed prefix $\pi$. -/
  simulatesUniv : ∃ π : List Bool, ∀ p y : List Bool,
    solverMachine (π ++ p) y = univPrefixMachine p y
  /-- Polynomial baseline cost factor $\poly(\Task)$ on finite task $\Task$. -/
  polyCost : Finset α → ℝ
  /-- Positivity of the polynomial baseline cost factor $\poly(\Task) > 0$. -/
  polyCost_pos : ∀ T : Finset α, 0 < polyCost T
  /-- Lower proportionality constant $c_{\mathrm{low}} > 0$. -/
  cLow : ℝ
  /-- Upper proportionality constant $c_{\mathrm{high}} \ge c_{\mathrm{low}}$. -/
  cHigh : ℝ
  /-- Positivity of `cLow`. -/
  cLow_pos : 0 < cLow
  /-- Ordering `cLow ≤ cHigh`. -/
  cLow_le_cHigh : cLow ≤ cHigh
  /-- Solver cost function assigned to prefix program `p` on finite task `T`. -/
  cost : List Bool → Finset α → ℝ
  /-- Proportionality bounds: `cost p T` lies within `[cLow, cHigh]` times `2^|p| * poly(T)`. -/
  cost_bounds : ∀ p T,
    cLow * programSearchCost p (polyCost T) ≤ cost p T ∧
    cost p T ≤ cHigh * programSearchCost p (polyCost T)

/-- Fixed prefix length $|\pi|$ by which `model.solverMachine` simulates `univPrefixMachine`. -/
noncomputable def UniversalSearchCostModel.baseOverhead {α : Type*}
    (model : UniversalSearchCostModel α) : ℕ :=
  (Classical.choose model.simulatesUniv).length

/-- Machine-invariance constant $c_M \in \mathbb{N}$ associated to `model.solverMachine` via
`Computability.prefixComplexityCond_le_of_isPrefixFreeMachine`. -/
noncomputable def UniversalSearchCostModel.machineConst {α : Type*}
    (model : UniversalSearchCostModel α) : ℕ :=
  Classical.choose (prefixComplexityCond_le_of_isPrefixFreeMachine model.isPrefixFree)

/-- Total universal machine constant
$c_U := \log_2(c_{\mathrm{high}} / c_{\mathrm{low}}) + |\pi| + c_M \ge 0$ of a
`UniversalSearchCostModel` in Theorem 1. -/
noncomputable def UniversalSearchCostModel.univConst {α : Type*}
    (model : UniversalSearchCostModel α) : ℝ :=
  Real.logb 2 (model.cHigh / model.cLow) + (model.baseOverhead : ℝ) + (model.machineConst : ℝ)

/-- Definitional expansion of `UniversalSearchCostModel.univConst`. -/
lemma UniversalSearchCostModel.univConst_def {α : Type*} (model : UniversalSearchCostModel α) :
    model.univConst =
      Real.logb 2 (model.cHigh / model.cLow) +
        (model.baseOverhead : ℝ) + (model.machineConst : ℝ) := by
  rfl

/-- `model.univConst` is non-negative. -/
theorem UniversalSearchCostModel.univConst_nonneg {α : Type*}
    (model : UniversalSearchCostModel α) : 0 ≤ model.univConst := by
  rw [univConst_def]
  have hratio : 1 ≤ model.cHigh / model.cLow := (one_le_div model.cLow_pos).mpr model.cLow_le_cHigh
  have hlog : 0 ≤ Real.logb 2 (model.cHigh / model.cLow) :=
    Real.logb_nonneg (by norm_num) hratio
  positivity

/-- Any admissible program $p_S$ on `model.solverMachine` given conditional substrate description
$S$ satisfies $K_U(\sigma(\Class) \mid S) \le |p_S| + c_M$. -/
theorem UniversalSearchCostModel.prefixComplexityCond_le_length {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) {S pS : List Bool}
    (hAdm : IsAdmissibleProgram model.solverMachine C S pS) :
    prefixComplexityCond C.descriptor S ≤ pS.length + model.machineConst :=
  Classical.choose_spec (prefixComplexityCond_le_of_isPrefixFreeMachine model.isPrefixFree)
    pS C.descriptor S hAdm

/-- Every task class $\Class$ and side information $S$ admits an admissible program on
`model.solverMachine` of length at most $K_U(\sigma(\Class) \mid S) + \mathrm{baseOverhead}$. -/
theorem UniversalSearchCostModel.exists_admissible_le {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) :
    ∃ p : List Bool, IsAdmissibleProgram model.solverMachine C S p ∧
      p.length ≤ prefixComplexityCond C.descriptor S + model.baseOverhead := by
  let π := Classical.choose model.simulatesUniv
  have hπ := Classical.choose_spec model.simulatesUniv
  let q := minPrefixProg C.descriptor S
  refine ⟨π ++ q, ?_, ?_⟩
  · rw [isAdmissibleProgram_iff, hπ]
    exact mem_univPrefixMachine_minPrefixProg C.descriptor S
  · rw [List.length_append, length_minPrefixProg]
    change π.length + prefixComplexityCond C.descriptor S ≤
      prefixComplexityCond C.descriptor S + π.length
    omega

/-- Optimal universal-search solver cost
$\inf \{ \mathrm{cost}(p, \Task) \mid p \text{ admissible for } \Class \text{ given } S \}$
defined directly from a `UniversalSearchCostModel`. -/
noncomputable def UniversalSearchCostModel.minSearchCost {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α) : ℝ :=
  sInf ((fun p ↦ model.cost p T) '' {p : List Bool | IsAdmissibleProgram model.solverMachine C S p})

/-- Definitional expansion of `UniversalSearchCostModel.minSearchCost`. -/
lemma UniversalSearchCostModel.minSearchCost_def {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α) :
    model.minSearchCost C S T =
      sInf ((fun p ↦ model.cost p T) ''
        {p : List Bool | IsAdmissibleProgram model.solverMachine C S p}) := by
  rfl

/-- Lower bound on `model.minSearchCost C S T` from prefix-free machine invariance:
$c_{\mathrm{low}} \cdot 2^{K_U(\sigma(\Class) \mid S) - c_M} \cdot \poly(\Task) \le
\mathrm{minSearchCost}(C, S, T)$. -/
theorem UniversalSearchCostModel.cLow_mul_rpow_le_minSearchCost {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α) :
    model.cLow *
      (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) *
      model.polyCost T ≤ model.minSearchCost C S T := by
  rw [minSearchCost_def]
  obtain ⟨p₀, hp₀, _⟩ := model.exists_admissible_le C S
  refine le_csInf ⟨model.cost p₀ T, p₀, hp₀, rfl⟩ ?_
  rintro y ⟨p, hp, rfl⟩
  have hInv : (prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ) ≤
      (p.length : ℝ) := by
    have h1 : (prefixComplexityCond C.descriptor S : ℝ) ≤
        (p.length : ℝ) + (model.machineConst : ℝ) := by
      exact_mod_cast model.prefixComplexityCond_le_length C hp
    linarith
  have hPow : (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) ≤
      (2 : ℝ) ^ p.length := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hInv
  have hCostLow := (model.cost_bounds p T).1
  rw [programSearchCost_def] at hCostLow
  have hPoly := le_of_lt (model.polyCost_pos T)
  have hLow := le_of_lt model.cLow_pos
  calc model.cLow *
        (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) *
        model.polyCost T
      ≤ model.cLow * ((2 : ℝ) ^ p.length * model.polyCost T) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hPoly) hLow
    _ ≤ model.cost p T := hCostLow

/-- Strict positivity of `model.minSearchCost C S T`. -/
theorem UniversalSearchCostModel.minSearchCost_pos {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α) :
    0 < model.minSearchCost C S T := by
  have hle := model.cLow_mul_rpow_le_minSearchCost C S T
  have hpos : 0 < model.cLow *
      (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) - (model.machineConst : ℝ)) *
      model.polyCost T :=
    mul_pos (mul_pos model.cLow_pos (Real.rpow_pos_of_pos (by norm_num) _)) (model.polyCost_pos T)
  exact lt_of_lt_of_le hpos hle

/-- Every admissible program $p$ has cost at least `model.minSearchCost C S T`. -/
theorem UniversalSearchCostModel.minSearchCost_le_cost_of_admissible {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α)
    {p : List Bool} (hp : IsAdmissibleProgram model.solverMachine C S p) :
    model.minSearchCost C S T ≤ model.cost p T := by
  rw [minSearchCost_def]
  refine csInf_le ?_ ⟨p, hp, rfl⟩
  refine ⟨0, ?_⟩
  rintro y ⟨q, _, rfl⟩
  exact le_trans (le_of_lt (mul_pos model.cLow_pos
    (programSearchCost_pos q (model.polyCost_pos T)))) (model.cost_bounds q T).1

/-- Upper bound on `model.minSearchCost C S T` from simulation of `univPrefixMachine`:
$\mathrm{minSearchCost}(C, S, T) \le
c_{\mathrm{high}} \cdot 2^{K_U(\sigma(\Class) \mid S) + |\pi|} \cdot \poly(\Task)$. -/
theorem UniversalSearchCostModel.minSearchCost_le_cHigh_mul_rpow {α : Type*}
    (model : UniversalSearchCostModel α) (C : TaskClass α) (S : List Bool) (T : Finset α) :
    model.minSearchCost C S T ≤
      model.cHigh *
        (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) + (model.baseOverhead : ℝ)) *
        model.polyCost T := by
  obtain ⟨p, hp, hlen⟩ := model.exists_admissible_le C S
  have hle := model.minSearchCost_le_cost_of_admissible C S T hp
  have hCostHigh := (model.cost_bounds p T).2
  rw [programSearchCost_def] at hCostHigh
  have hExp : (p.length : ℝ) ≤
      (prefixComplexityCond C.descriptor S : ℝ) + (model.baseOverhead : ℝ) := by
    exact_mod_cast hlen
  have hPow : (2 : ℝ) ^ p.length ≤
      (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) + (model.baseOverhead : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
  have hHigh : 0 ≤ model.cHigh := le_of_lt (lt_of_lt_of_le model.cLow_pos model.cLow_le_cHigh)
  have hPoly := le_of_lt (model.polyCost_pos T)
  calc model.minSearchCost C S T
      ≤ model.cost p T := hle
    _ ≤ model.cHigh * ((2 : ℝ) ^ p.length * model.polyCost T) := hCostHigh
    _ ≤ model.cHigh *
          (2 : ℝ) ^ ((prefixComplexityCond C.descriptor S : ℝ) + (model.baseOverhead : ℝ)) *
          model.polyCost T := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow hPoly) hHigh

/-- Canonical `UniversalSearchCostModel` on `Computability.univPrefixMachine` with unit
proportionality constants ($c_{\mathrm{low}} = c_{\mathrm{high}} = 1$). -/
def univSearchCostModel {α : Type*} (polyCost : Finset α → ℝ)
    (hPoly : ∀ T : Finset α, 0 < polyCost T) : UniversalSearchCostModel α where
  solverMachine := univPrefixMachine
  isPrefixFree := isPrefixFreeMachine_univPrefixMachine
  simulatesUniv := ⟨[], fun p y ↦ rfl⟩
  polyCost := polyCost
  polyCost_pos := hPoly
  cLow := 1
  cHigh := 1
  cLow_pos := zero_lt_one
  cLow_le_cHigh := le_rfl
  cost := fun p T ↦ programSearchCost p (polyCost T)
  cost_bounds := fun p T ↦ by simp

/-- On `univSearchCostModel`, `minSearchCost` equals
$2^{K_U(\sigma(\Class) \mid S)} \cdot \poly(\Task)$ exactly. -/
theorem univSearchCostModel_minSearchCost_eq {α : Type*} (polyCost : Finset α → ℝ)
    (hPoly : ∀ T : Finset α, 0 < polyCost T) (C : TaskClass α) (S : List Bool) (T : Finset α) :
    (univSearchCostModel polyCost hPoly).minSearchCost C S T =
      (2 : ℝ) ^ (prefixComplexityCond C.descriptor S) * polyCost T := by
  apply le_antisymm
  · have hAdm : IsAdmissibleProgram (univSearchCostModel polyCost hPoly).solverMachine C S
        (minPrefixProg C.descriptor S) := mem_univPrefixMachine_minPrefixProg C.descriptor S
    have hle := (univSearchCostModel polyCost hPoly).minSearchCost_le_cost_of_admissible C S T hAdm
    have hcost : (univSearchCostModel polyCost hPoly).cost (minPrefixProg C.descriptor S) T =
        (2 : ℝ) ^ (prefixComplexityCond C.descriptor S) * polyCost T := by
      change programSearchCost (minPrefixProg C.descriptor S) (polyCost T) = _
      rw [programSearchCost_def, length_minPrefixProg]
    exact hle.trans (le_of_eq hcost)
  · rw [UniversalSearchCostModel.minSearchCost_def]
    refine le_csInf ⟨programSearchCost (minPrefixProg C.descriptor S) (polyCost T),
      minPrefixProg C.descriptor S, mem_univPrefixMachine_minPrefixProg C.descriptor S, rfl⟩ ?_
    rintro y ⟨p, hp, rfl⟩
    change (2 : ℝ) ^ (prefixComplexityCond C.descriptor S) * polyCost T ≤
      programSearchCost p (polyCost T)
    rw [programSearchCost_def]
    have hlen : prefixComplexityCond C.descriptor S ≤ p.length := prefixComplexityCond_le hp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlen) (le_of_lt (hPoly T))

end SearchModelDefs

/-! ### Section 4: Positive Part and Amortised Energy Helpers -/

section CouplingDefs

/-- Positive-part bracket $[x]_+ := \max(x, 0)$ from Theorem 2. -/
def posPart (x : ℝ) : ℝ :=
  max x 0

/-- Definitional expansion of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max x 0 := by
  rfl

/-- Non-negativity of `posPart`: $0 \le [x]_+$. -/
@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x := by
  rw [posPart_def]
  exact le_max_right x 0

/-- Lower bound $x \le [x]_+$. -/
theorem le_posPart (x : ℝ) : x ≤ posPart x := by
  rw [posPart_def]
  exact le_max_left x 0

/-- Monotonicity of `posPart`: $x \le y \implies [x]_+ \le [y]_+$. -/
theorem posPart_mono {x y : ℝ} (h : x ≤ y) : posPart x ≤ posPart y := by
  rw [posPart_def, posPart_def]
  exact max_le_max_right 0 h

/-- When $x \le 0$, $[x]_+ = 0$. -/
@[simp, grind =]
theorem posPart_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : posPart x = 0 := by
  rw [posPart_def]
  exact max_eq_right h

/-- When $0 \le x$, $[x]_+ = x$. -/
theorem posPart_eq_self_of_nonneg {x : ℝ} (h : 0 ≤ x) : posPart x = x := by
  rw [posPart_def]
  exact max_eq_left h

/-- Amortised catalytic per-query energy over $N_{\mathrm{inf}}$ deployment queries:
$\frac{E_{0\to 1}}{\Gamma} + \Erestore + \frac{\Eadapt}{N_{\mathrm{inf}}}$
(proof of Theorem 3, `samplepaper.tex` lines 624–627). -/
noncomputable def amortisedPerQueryEnergy (E01 Γ Erestore Eadapt Ninf : ℝ) : ℝ :=
  E01 / Γ + Erestore + Eadapt / Ninf

/-- Definitional expansion of `amortisedPerQueryEnergy`. -/
lemma amortisedPerQueryEnergy_def (E01 Γ Erestore Eadapt Ninf : ℝ) :
    amortisedPerQueryEnergy E01 Γ Erestore Eadapt Ninf =
      E01 / Γ + Erestore + Eadapt / Ninf := by
  rfl

/-- Net per-query deployment energy savings $E_{0\to 1}(1 - 1/\Gamma) - \Erestore$ of the catalyst
relative to baseline deployment energy $E_{0\to 1}$ (denominator of Equation (16)). -/
noncomputable def netPerQuerySavings (E01 Γ Erestore : ℝ) : ℝ :=
  E01 * (1 - 1 / Γ) - Erestore

/-- Definitional expansion of `netPerQuerySavings`. -/
lemma netPerQuerySavings_def (E01 Γ Erestore : ℝ) :
    netPerQuerySavings E01 Γ Erestore = E01 * (1 - 1 / Γ) - Erestore := by
  rfl

end CouplingDefs

/-! ### Section 5: Reversible Adaptation Simulators -/

section ReversibleSimDefs

/-- A computable reversible simulation $\tilde{\mathcal{A}}$ of an adaptation process
(`samplepaper.tex` lines 494–539), mapping the initial execution-substrate state $S_0$, adaptation
input $\mathcal{D}$, and erasure-history advice string $\mathrm{adv}$ to the post-adaptation
execution-substrate state $S = \mathrm{simFn}(S_0, \mathcal{D}, \mathrm{adv})$. -/
structure ReversibleAdaptationSim where
  /-- Post-adaptation execution-substrate state component of the reversible simulator
  $\tilde{\mathcal{A}}(S_0, \mathcal{D}, \mathrm{adv})$. -/
  simFn : List Bool → List Bool → List Bool → List Bool
  /-- Computability (primitive recursiveness) of the reversible simulator $\tilde{\mathcal{A}}$. -/
  primrec_simFn : Primrec fun p : (List Bool × List Bool) × List Bool ↦
    simFn p.1.1 p.1.2 p.2

/-- Every `ReversibleAdaptationSim` has a uniform simulation constant `cSim` (depending solely on
`sim`, independent of `S₀, D, adv`) such that
$K_U(\mathrm{simFn}(S_0, \mathcal{D}, \mathrm{adv}) \mid \langle S_0, \mathcal{D} \rangle) \le
K_U(\mathrm{adv} \mid \langle S_0, \mathcal{D} \rangle) + c_{\mathrm{sim}}$. -/
theorem ReversibleAdaptationSim.exists_simConst (sim : ReversibleAdaptationSim) :
    ∃ c : ℕ, ∀ S₀ D adv : List Bool,
      prefixComplexityCond (sim.simFn S₀ D adv) (pairStrings S₀ D) ≤
        prefixComplexityCond adv (pairStrings S₀ D) + c := by
  let g : List Bool × List Bool → List Bool := fun p ↦
    Option.casesOn (unpairStrings p.1) [] fun q ↦ sim.simFn q.1 q.2 p.2
  have hg : Primrec g := by
    have h1 : Primrec fun p : List Bool × List Bool ↦ unpairStrings p.1 :=
      primrec_unpairStrings.comp Primrec.fst
    have h2 : Primrec₂ fun (p : List Bool × List Bool) (q : List Bool × List Bool) ↦
        sim.simFn q.1 q.2 p.2 :=
      sim.primrec_simFn.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
    exact Primrec.option_casesOn h1 (Primrec.const []) h2
  obtain ⟨c, hc⟩ := prefixComplexityCond_map₂_le hg
  refine ⟨prefixSelfConst + c, fun S₀ D adv ↦ ?_⟩
  have hApp := hc (pairStrings S₀ D) adv (pairStrings S₀ D)
  have hgVal : g (pairStrings S₀ D, adv) = sim.simFn S₀ D adv := by
    simp [g, unpairStrings_pairStrings]
  rw [hgVal] at hApp
  have hSelf := prefixComplexityCond_self_le (pairStrings S₀ D)
  omega

/-- Chosen universal simulation constant `cSim` depending solely on `sim` (completely independent
of $S_0$, $\mathcal{D}$, $\mathrm{adv}$, $S$, $\sigma$, and $\Herase$). -/
noncomputable def ReversibleAdaptationSim.simConst (sim : ReversibleAdaptationSim) : ℕ :=
  Classical.choose sim.exists_simConst

/-- Bound on $K_U(\mathrm{simFn}(S_0, \mathcal{D}, \mathrm{adv}) \mid \langle S_0, \mathcal{D}
\rangle)$ in terms of `sim.simConst`. -/
theorem ReversibleAdaptationSim.prefixComplexityCond_simFn_le
    (sim : ReversibleAdaptationSim) (S₀ D adv : List Bool) :
    prefixComplexityCond (sim.simFn S₀ D adv) (pairStrings S₀ D) ≤
      prefixComplexityCond adv (pairStrings S₀ D) + sim.simConst :=
  Classical.choose_spec sim.exists_simConst S₀ D adv

/-- Universal additive constant $c_U(\tilde{\mathcal{A}}) := c_{\mathrm{sim}} + c_{\mathrm{trans}}$
of a `ReversibleAdaptationSim`, independent of $S_0, \mathcal{D}, \mathrm{adv}, \sigma$. -/
noncomputable def ReversibleAdaptationSim.univConst (sim : ReversibleAdaptationSim) : ℕ :=
  sim.simConst + prefixTransConst

/-- Definitional expansion of `ReversibleAdaptationSim.univConst`. -/
lemma ReversibleAdaptationSim.univConst_def (sim : ReversibleAdaptationSim) :
    sim.univConst = sim.simConst + prefixTransConst := by
  rfl

/-- Core data-processing inequality (Equation (11)): for every
`S₀, D, adv, σ`,
$$K_U(\sigma \mid \langle S_0, \mathcal{D} \rangle) \le
  K_U(\sigma \mid \mathrm{simFn}(S_0, \mathcal{D}, \mathrm{adv})) +
  K_U(\mathrm{adv} \mid \langle S_0, \mathcal{D} \rangle) + c_U(\tilde{\mathcal{A}}).$$ -/
theorem ReversibleAdaptationSim.prefixComplexityCond_le_add_adv
    (sim : ReversibleAdaptationSim) (S₀ D adv σ : List Bool) :
    prefixComplexityCond σ (pairStrings S₀ D) ≤
      prefixComplexityCond σ (sim.simFn S₀ D adv) +
        prefixComplexityCond adv (pairStrings S₀ D) + sim.univConst := by
  have hSim : prefixComplexityCond (sim.simFn S₀ D adv) (pairStrings S₀ D) ≤
      prefixComplexityCond adv (pairStrings S₀ D) + sim.simConst :=
    Classical.choose_spec sim.exists_simConst S₀ D adv
  have hTrans := prefixComplexityCond_le_add_trans σ (sim.simFn S₀ D adv) (pairStrings S₀ D)
  rw [ReversibleAdaptationSim.univConst_def]
  omega

/-- Chosen universal constant $c_{\mathrm{log}} \in \mathbb{N}$ in the standard length-plus-log
bound $K_U(x) \le |x| + 2 \lfloor \log_2 |x| \rfloor + c_{\mathrm{log}}$ on prefix complexity. -/
noncomputable def prefixLogConst : ℕ :=
  Classical.choose prefixComplexity_le_length_add_two_log

/-- Standard prefix complexity upper bound with explicit universal constant `prefixLogConst`. -/
theorem prefixComplexity_le_length_add_two_log_const (x : List Bool) :
    prefixComplexity x ≤ x.length + 2 * Nat.log2 x.length + prefixLogConst :=
  Classical.choose_spec prefixComplexity_le_length_add_two_log x

end ReversibleSimDefs

end Papers.arxiv_2604_20897

end
