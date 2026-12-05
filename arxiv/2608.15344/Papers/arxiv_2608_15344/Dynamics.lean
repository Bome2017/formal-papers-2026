module

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Papers.arxiv_2608_15344.CantorIndependent

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2608_15344.SkorokhodBorel

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Peter Glynn, "A Harris recurrent
   continuous-time Markov process without wide-sense regenerative structure", arXiv:2608.15344,
   https://arxiv.org/abs/2608.15344. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# State Space, Edge Observables, Sample Paths, and Transition Kernel

This module formalizes the state space $\mathcal{S} = \mathcal{V}^2 \times \mathbb{T}$, the
edge-traversal observables $(\gamma, \beta, \alpha, r)$, the deterministic path reconstruction map
$\Psi(x, V)$ from an initial state $x \in \mathcal{S}$ and iid vertex sequence
$V = (V_1, V_2, \dots) \in \mathcal{V}^{\mathbb{N}}$, its càdlàg sample-path property, its Borel
measurability into the Skorokhod space $D([0, \infty), \mathcal{S})$, and the resulting Markov
path-law kernel $x \mapsto P_x$ in Yanlin Qu and Peter Glynn, *A Harris recurrent continuous-time
Markov process without wide-sense regenerative structure* (`arXiv:2608.15344`). All proofs use
standard Lean axioms.

## Main declarations

- **State space and canonical representative**: `CircleSpace`, `StateSpace`,
  `instMetricSpaceStateSpace`, `circleRep`, `circleRep_mem_Ico`, `zero_le_circleRep`,
  `circleRep_lt_one`, `measurable_circleRep`, `coe_circleRep`, `circleRep_coe_of_mem_Ico`,
  `circleRep_zero`.
- **State observables**: `currentEdge`, `currentStart`, `currentEnd`, `remTime`, `elapsedTime`,
  `remTime_pos`, `elapsedTime_nonneg`, `elapsedTime_add_remTime`, `measurable_remTime`,
  `measurable_elapsedTime`.
- **Jump times and interval index**: `vertexAt`, `jumpTime`, `jumpTime_strictMono`,
  `jumpTime_ge_nat`, `exists_lt_jumpTime`, `tendsto_jumpTime_atTop`, `measurable_jumpTime`,
  `stepIndex`, `jumpTime_stepIndex_le`, `lt_jumpTime_stepIndex_succ`, `stepIndex_eq_of_mem_Ico`.
- **Sample paths and path-law kernel**: `SkorokhodState`, `pathEval`, `pathEval_zero`,
  `pathEval_of_lt_remTime`, `pathEval_of_jumpTime`, `pathEval_jumpTime_succ`, `isCadlag_pathEval`,
  `constructPath`, `measurable_pathEval`, `measurable_constructPath`, `markProdMeasure`,
  `markProdMeasure_def`, `instIsProbabilityMeasureMarkProdMeasure`, `pathKernel`,
  `instIsMarkovKernelPathKernel`, `pathLaw`, `pathLaw_def`, `instIsProbabilityMeasurePathLaw`,
  `pathLaw_eq_map`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{sec_counter}` (Section 2): `CircleSpace`, `StateSpace`, `circleRep`, `remTime`,
    `pathEval`, `isCadlag_pathEval`.
  - Section 4 edge helpers: `currentEdge` ($\gamma$), `currentStart` ($\beta$),
    `elapsedTime` ($\alpha$).
  - `\label{sec_details}` (Section 6.4): `vertexAt`, `jumpTime`, `stepIndex`, `constructPath`,
    `measurable_pathEval`, `measurable_constructPath`, `markProdMeasure`, `markProdMeasure_def`,
    `pathKernel`, `pathLaw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology

/-! ### State Space and Canonical Circle Representative -/

/-- The unit circle $\mathbb{T} = \mathbb{R} / \mathbb{Z}$. -/
abbrev CircleSpace := UnitAddCircle

/-- The compact Polish state space $\mathcal{S} = \mathcal{V}^2 \times \mathbb{T}$ recording the
directed edge $(u, v)$ being traversed and the normalized position $z \in \mathbb{T}$. -/
abbrev StateSpace := (VertexSpace × VertexSpace) × CircleSpace

/-- Scoped metrizable metric space structure on `StateSpace` compatible with its product
topology. -/
noncomputable scoped instance instMetricSpaceStateSpace : MetricSpace StateSpace :=
  TopologicalSpace.metrizableSpaceMetric StateSpace

/-- Canonical representative $\bar{z} \in [0, 1)$ of a point $z \in \mathbb{T}$. -/
noncomputable def circleRep (z : CircleSpace) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)

theorem circleRep_mem_Ico (z : CircleSpace) : circleRep z ∈ Set.Ico (0 : ℝ) 1 := by
  simpa [circleRep] using (AddCircle.equivIco (1 : ℝ) 0 z).2

theorem zero_le_circleRep (z : CircleSpace) : 0 ≤ circleRep z := (circleRep_mem_Ico z).1

theorem circleRep_lt_one (z : CircleSpace) : circleRep z < 1 := (circleRep_mem_Ico z).2

theorem measurable_circleRep : Measurable circleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable

@[simp]
theorem coe_circleRep (z : CircleSpace) : (circleRep z : CircleSpace) = z := AddCircle.coe_equivIco

theorem circleRep_coe_of_mem_Ico {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    circleRep (r : CircleSpace) = r := by
  have hr' : r ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hr
  simp [circleRep, AddCircle.equivIco_coe_eq hr']

@[simp]
theorem circleRep_zero : circleRep (0 : CircleSpace) = 0 := by
  simpa using circleRep_coe_of_mem_Ico ⟨le_rfl, zero_lt_one⟩

/-! ### State Observables ($\gamma, \beta, \alpha, r$) -/

/-- Current directed edge $\gamma(x) = (u, v)$ for $x = ((u, v), z) \in \mathcal{S}$. -/
@[expose] def currentEdge (x : StateSpace) : VertexSpace × VertexSpace := x.1

@[simp]
theorem currentEdge_apply (x : StateSpace) : currentEdge x = x.1 := rfl

/-- Initial vertex $\beta(x) = u$ of the current directed edge for $x = ((u, v), z)$. -/
@[expose] def currentStart (x : StateSpace) : VertexSpace := x.1.1

@[simp]
theorem currentStart_apply (x : StateSpace) : currentStart x = x.1.1 := rfl

/-- Terminal vertex $v$ of the current directed edge for $x = ((u, v), z)$. -/
@[expose] def currentEnd (x : StateSpace) : VertexSpace := x.1.2

@[simp]
theorem currentEnd_apply (x : StateSpace) : currentEnd x = x.1.2 := rfl

/-- Remaining traversal time $r(x) = (1 - \bar{z}) l(u, v)$ on the current edge. -/
noncomputable def remTime (x : StateSpace) : ℝ := (1 - circleRep x.2) * edgeLen x.1

/-- Elapsed traversal time $\alpha(x) = \bar{z}\, l(u, v)$ on the current edge. -/
noncomputable def elapsedTime (x : StateSpace) : ℝ := circleRep x.2 * edgeLen x.1

theorem remTime_def (x : StateSpace) : remTime x = (1 - circleRep x.2) * edgeLen x.1 := by
  dsimp [remTime]

theorem elapsedTime_def (x : StateSpace) : elapsedTime x = circleRep x.2 * edgeLen x.1 := by
  dsimp [elapsedTime]

theorem remTime_pos (x : StateSpace) : 0 < remTime x :=
  mul_pos (sub_pos.mpr (circleRep_lt_one x.2)) (zero_lt_one.trans_le (one_le_edgeLen x.1))

theorem elapsedTime_nonneg (x : StateSpace) : 0 ≤ elapsedTime x :=
  mul_nonneg (zero_le_circleRep x.2) (zero_le_one.trans (one_le_edgeLen x.1))

theorem elapsedTime_add_remTime (x : StateSpace) : elapsedTime x + remTime x = edgeLen x.1 := by
  dsimp [elapsedTime, remTime]; ring

theorem measurable_currentEdge : Measurable currentEdge := measurable_fst

theorem measurable_currentStart : Measurable currentStart := measurable_fst.comp measurable_fst

theorem measurable_currentEnd : Measurable currentEnd := measurable_snd.comp measurable_fst

theorem measurable_remTime : Measurable remTime :=
  (measurable_const.sub (measurable_circleRep.comp measurable_snd)).mul
    (measurable_edgeLen.comp measurable_fst)

theorem measurable_elapsedTime : Measurable elapsedTime :=
  (measurable_circleRep.comp measurable_snd).mul (measurable_edgeLen.comp measurable_fst)

/-! ### Jump Times, Vertex Sequence, and Interval Index -/

/-- Successive vertices visited after completing the initial edge, with $V_0 = x.1.2$ and
$V_{n+1} = V(n)$ for 0-indexed $V : \mathbb{N} \to \mathcal{V}$. -/
def vertexAt (x : StateSpace) (V : ℕ → VertexSpace) : ℕ → VertexSpace
  | 0 => x.1.2
  | n + 1 => V n

@[simp]
theorem vertexAt_zero (x : StateSpace) (V : ℕ → VertexSpace) : vertexAt x V 0 = x.1.2 := by
  simp [vertexAt]

@[simp]
theorem vertexAt_succ (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    vertexAt x V (n + 1) = V n := by simp [vertexAt]

theorem measurable_vertexAt (n : ℕ) :
    Measurable (fun p : StateSpace × (ℕ → VertexSpace) ↦ vertexAt p.1 p.2 n) := by
  cases n with
  | zero => exact measurable_snd.comp (measurable_fst.comp measurable_fst)
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

/-- Jump times $0 = J_0 < J_1 < J_2 < \cdots$ given by $J_0 = 0$, $J_1 = r(x)$, and
$J_{n+2} = J_{n+1} + l(V_n, V_{n+1})$. -/
noncomputable def jumpTime (x : StateSpace) (V : ℕ → VertexSpace) : ℕ → ℝ
  | 0 => 0
  | 1 => remTime x
  | n + 2 => jumpTime x V (n + 1) + edgeLen (vertexAt x V n, vertexAt x V (n + 1))

@[simp]
theorem jumpTime_zero (x : StateSpace) (V : ℕ → VertexSpace) : jumpTime x V 0 = 0 := by
  simp [jumpTime]

@[simp]
theorem jumpTime_one (x : StateSpace) (V : ℕ → VertexSpace) : jumpTime x V 1 = remTime x := by
  simp [jumpTime]

theorem jumpTime_succ_succ (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    jumpTime x V (n + 2) =
      jumpTime x V (n + 1) + edgeLen (vertexAt x V n, vertexAt x V (n + 1)) := by
  simp [jumpTime]

theorem jumpTime_strictMono (x : StateSpace) (V : ℕ → VertexSpace) :
    StrictMono (jumpTime x V) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => exact remTime_pos x
  | succ n =>
    rw [jumpTime_succ_succ]; linarith [one_le_edgeLen (vertexAt x V n, vertexAt x V (n + 1))]

theorem jumpTime_ge_nat (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    (n : ℝ) ≤ jumpTime x V (n + 1) := by
  induction n with
  | zero => simpa using (remTime_pos x).le
  | succ n ih =>
    rw [jumpTime_succ_succ, Nat.cast_succ]
    linarith [one_le_edgeLen (vertexAt x V n, vertexAt x V (n + 1))]

theorem exists_lt_jumpTime (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ) :
    ∃ n : ℕ, t < jumpTime x V n := by
  obtain ⟨n, hn⟩ := exists_nat_gt t; exact ⟨n + 1, hn.trans_le (jumpTime_ge_nat x V n)⟩

theorem tendsto_jumpTime_atTop (x : StateSpace) (V : ℕ → VertexSpace) :
    Tendsto (jumpTime x V) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (jumpTime_strictMono x V).monotone fun b ↦ ?_
  obtain ⟨n, hn⟩ := exists_lt_jumpTime x V b; exact ⟨n, hn.le⟩

theorem measurable_jumpTime (n : ℕ) :
    Measurable (fun p : StateSpace × (ℕ → VertexSpace) ↦ jumpTime p.1 p.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    cases n with
    | zero => exact measurable_remTime.comp measurable_fst
    | succ n =>
      exact ih.add (measurable_edgeLen.comp
        ((measurable_vertexAt n).prodMk (measurable_vertexAt (n + 1))))

/-- Unique interval index $N_t = \max\{n \ge 0 : J_n \le t\}$ for $t \ge 0$, defined as
$\min\{m \ge 0 : t < J_m\} - 1$. -/
noncomputable def stepIndex (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ) : ℕ :=
  Nat.find (exists_lt_jumpTime x V t) - 1

theorem stepIndex_def (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ) :
    stepIndex x V t = Nat.find (exists_lt_jumpTime x V t) - 1 := by
  dsimp [stepIndex]

private theorem find_lt_jumpTime_pos {x : StateSpace} {V : ℕ → VertexSpace} {t : ℝ} (ht : 0 ≤ t) :
    0 < Nat.find (exists_lt_jumpTime x V t) := by
  by_contra! h0
  have hspec := Nat.find_spec (exists_lt_jumpTime x V t)
  rw [Nat.le_zero.mp h0, jumpTime_zero] at hspec; linarith

theorem lt_jumpTime_stepIndex_succ (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ) :
    t < jumpTime x V (stepIndex x V t + 1) := by
  have hspec := Nat.find_spec (exists_lt_jumpTime x V t)
  by_cases h0 : Nat.find (exists_lt_jumpTime x V t) = 0
  · have hlt0 : t < 0 := by simpa [h0] using hspec
    have h1 : stepIndex x V t + 1 = 1 := by simp [stepIndex, h0]
    rw [h1, jumpTime_one]; exact hlt0.trans (remTime_pos x)
  · rwa [stepIndex, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

theorem jumpTime_stepIndex_le {x : StateSpace} {V : ℕ → VertexSpace} {t : ℝ} (ht : 0 ≤ t) :
    jumpTime x V (stepIndex x V t) ≤ t := by
  have hpos := find_lt_jumpTime_pos (x := x) (V := V) ht
  exact not_lt.mp (Nat.find_min (exists_lt_jumpTime x V t) (Nat.sub_lt hpos zero_lt_one))

theorem stepIndex_eq_of_mem_Ico {x : StateSpace} {V : ℕ → VertexSpace} {n : ℕ} {t : ℝ}
    (hlo : jumpTime x V n ≤ t) (hhi : t < jumpTime x V (n + 1)) :
    stepIndex x V t = n := by
  have hle : Nat.find (exists_lt_jumpTime x V t) ≤ n + 1 :=
    Nat.find_min' (exists_lt_jumpTime x V t) hhi
  have hge : n + 1 ≤ Nat.find (exists_lt_jumpTime x V t) := by
    by_contra! hlt
    have hspec := Nat.find_spec (exists_lt_jumpTime x V t)
    have hmon := (jumpTime_strictMono x V).monotone (Nat.le_of_lt_succ hlt); linarith
  simp [stepIndex, le_antisymm hle hge]

theorem stepIndex_eq_zero_iff {x : StateSpace} {V : ℕ → VertexSpace} {t : ℝ} (ht : 0 ≤ t) :
    stepIndex x V t = 0 ↔ t < remTime x := by
  constructor
  · intro h; have := lt_jumpTime_stepIndex_succ x V t; rwa [h, zero_add, jumpTime_one] at this
  · intro h; exact stepIndex_eq_of_mem_Ico (by simpa using ht) (by simpa using h)

theorem stepIndex_eq_succ_iff {x : StateSpace} {V : ℕ → VertexSpace} {n : ℕ} {t : ℝ} :
    stepIndex x V t = n + 1 ↔ jumpTime x V (n + 1) ≤ t ∧ t < jumpTime x V (n + 2) := by
  constructor
  · intro h
    have ht0 : 0 ≤ t := by
      have hpos : 0 < Nat.find (exists_lt_jumpTime x V t) := by
        by_contra! h0; simp [stepIndex] at h; omega
      have hle : jumpTime x V (n + 1) ≤ t := by
        have := Nat.find_min (exists_lt_jumpTime x V t)
          (show stepIndex x V t < Nat.find (exists_lt_jumpTime x V t) from
            Nat.sub_lt hpos zero_lt_one)
        rw [h] at this; exact not_lt.mp this
      exact ((jumpTime_strictMono x V).monotone (Nat.zero_le (n + 1))).trans hle
    exact ⟨by rw [← h]; exact jumpTime_stepIndex_le ht0,
      by change t < jumpTime x V (n + 1 + 1); rw [← h]; exact lt_jumpTime_stepIndex_succ x V t⟩
  · rintro ⟨hlo, hhi⟩
    exact stepIndex_eq_of_mem_Ico hlo hhi

/-! ### Deterministic Trajectory, Càdlàg Property, and Path-Law Kernel -/

/-- Deterministic trajectory $t \mapsto X(t) \in \mathcal{S}$ determined by initial state
$x \in \mathcal{S}$ and mark sequence $V : \mathbb{N} \to \mathcal{V}$. -/
noncomputable def pathEval (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ) : StateSpace :=
  if t < remTime x then
    (x.1, ((circleRep x.2 + t / edgeLen x.1 : ℝ) : CircleSpace))
  else
    let n := stepIndex x V t
    ((vertexAt x V (n - 1), vertexAt x V n),
      (((t - jumpTime x V n) / edgeLen (vertexAt x V (n - 1), vertexAt x V n) : ℝ) : CircleSpace))

theorem pathEval_of_lt_remTime {x : StateSpace} {V : ℕ → VertexSpace} {t : ℝ} (ht : t < remTime x) :
    pathEval x V t = (x.1, ((circleRep x.2 + t / edgeLen x.1 : ℝ) : CircleSpace)) := by
  simp [pathEval, ht]

@[simp]
theorem pathEval_zero (x : StateSpace) (V : ℕ → VertexSpace) : pathEval x V 0 = x := by
  rw [pathEval_of_lt_remTime (remTime_pos x)]; simp

theorem pathEval_of_jumpTime {x : StateSpace} {V : ℕ → VertexSpace} {n : ℕ} {t : ℝ}
    (hlo : jumpTime x V (n + 1) ≤ t) (hhi : t < jumpTime x V (n + 2)) :
    pathEval x V t =
      ((vertexAt x V n, vertexAt x V (n + 1)),
        (((t - jumpTime x V (n + 1)) /
          edgeLen (vertexAt x V n, vertexAt x V (n + 1)) : ℝ) : CircleSpace)) := by
  have h1 : jumpTime x V 1 ≤ jumpTime x V (n + 1) :=
    (jumpTime_strictMono x V).monotone (Nat.succ_le_succ (Nat.zero_le n))
  have hnot : ¬ t < remTime x := not_lt.mpr ((jumpTime_one x V ▸ h1).trans hlo)
  simp [pathEval, hnot, stepIndex_eq_of_mem_Ico hlo hhi]

theorem pathEval_jumpTime_succ (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) :
    pathEval x V (jumpTime x V (n + 1)) =
      ((vertexAt x V n, vertexAt x V (n + 1)), (0 : CircleSpace)) := by
  rw [pathEval_of_jumpTime le_rfl ((jumpTime_strictMono x V) (Nat.lt_succ_self (n + 1)))]; simp

private lemma continuousAt_seg0 (x : StateSpace) (t : ℝ≥0) :
    ContinuousAt
      (fun s : ℝ≥0 ↦ (x.1, ((circleRep x.2 + (s : ℝ) / edgeLen x.1 : ℝ) : CircleSpace))) t :=
  ContinuousAt.prodMk continuousAt_const
    ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
      (continuousAt_const.add (NNReal.continuous_coe.continuousAt.div_const _)))

private lemma continuousAt_segSucc (x : StateSpace) (V : ℕ → VertexSpace) (n : ℕ) (t : ℝ≥0) :
    ContinuousAt
      (fun s : ℝ≥0 ↦ ((vertexAt x V n, vertexAt x V (n + 1)),
        ((((s : ℝ) - jumpTime x V (n + 1)) /
          edgeLen (vertexAt x V n, vertexAt x V (n + 1)) : ℝ) : CircleSpace))) t :=
  ContinuousAt.prodMk continuousAt_const
    ((AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
      ((NNReal.continuous_coe.continuousAt.sub continuousAt_const).div_const _))

private lemma tendsto_nhdsLT_of_segSucc {x : StateSpace} {V : ℕ → VertexSpace} {k : ℕ} {t : ℝ≥0}
    (hlo : jumpTime x V (k + 1) < (t : ℝ)) (hhi : (t : ℝ) ≤ jumpTime x V (k + 2)) :
    ∃ l : StateSpace, Tendsto (fun s : ℝ≥0 ↦ pathEval x V (s : ℝ)) (𝓝[<] t) (𝓝 l) := by
  refine ⟨((vertexAt x V k, vertexAt x V (k + 1)),
      ((((t : ℝ) - jumpTime x V (k + 1)) /
        edgeLen (vertexAt x V k, vertexAt x V (k + 1)) : ℝ) : CircleSpace)),
    ((continuousAt_segSucc x V k t).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((isOpen_lt continuous_const NNReal.continuous_coe).mem_nhds hlo)] with s hst hs_lo
  exact (pathEval_of_jumpTime hs_lo.le ((NNReal.coe_lt_coe.mpr hst).trans_le hhi)).symm

/-- Sample paths $t \mapsto X(t)$ on $\mathbb{R}_{\ge 0}$ are right-continuous with left limits. -/
theorem isCadlag_pathEval (x : StateSpace) (V : ℕ → VertexSpace) :
    IsCadlag (fun t : ℝ≥0 ↦ pathEval x V (t : ℝ)) where
  isRightContinuous t := by
    rcases lt_or_ge (t : ℝ) (remTime x) with ht | ht
    · refine (continuousAt_seg0 x t).continuousWithinAt.congr_of_eventuallyEq ?_
        (pathEval_of_lt_remTime ht)
      filter_upwards [nhdsWithin_le_nhds
        ((isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds ht)] with s hs
      exact pathEval_of_lt_remTime hs
    · have hne : stepIndex x V (t : ℝ) ≠ 0 :=
        mt (stepIndex_eq_zero_iff (NNReal.coe_nonneg t)).mp (not_lt.mpr ht)
      let n : ℕ := stepIndex x V (t : ℝ) - 1
      have hn1 : stepIndex x V (t : ℝ) = n + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)).symm
      have hlo : jumpTime x V (n + 1) ≤ (t : ℝ) := by
        rw [← hn1]; exact jumpTime_stepIndex_le (NNReal.coe_nonneg t)
      have hhi : (t : ℝ) < jumpTime x V (n + 2) := by
        change (t : ℝ) < jumpTime x V (n + 1 + 1)
        rw [← hn1]; exact lt_jumpTime_stepIndex_succ x V (t : ℝ)
      refine (continuousAt_segSucc x V n t).continuousWithinAt.congr_of_eventuallyEq ?_
        (pathEval_of_jumpTime hlo hhi)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds hhi)] with s hts hs
      exact pathEval_of_jumpTime (hlo.trans (NNReal.coe_le_coe.mpr hts.le)) hs
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · exact ⟨pathEval x V 0, by
        rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext s; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · rcases le_or_gt (t : ℝ) (remTime x) with ht | ht
      · refine ⟨(x.1, ((circleRep x.2 + (t : ℝ) / edgeLen x.1 : ℝ) : CircleSpace)),
          ((continuousAt_seg0 x t).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (pathEval_of_lt_remTime ((NNReal.coe_lt_coe.mpr hs).trans_le ht)).symm
      · have hne : stepIndex x V (t : ℝ) ≠ 0 :=
          mt (stepIndex_eq_zero_iff (NNReal.coe_nonneg t)).mp (not_lt.mpr ht.le)
        let m : ℕ := stepIndex x V (t : ℝ) - 1
        have hm1 : stepIndex x V (t : ℝ) = m + 1 :=
          (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)).symm
        have hlo : jumpTime x V (m + 1) ≤ (t : ℝ) := by
          rw [← hm1]; exact jumpTime_stepIndex_le (NNReal.coe_nonneg t)
        have hhi : (t : ℝ) < jumpTime x V (m + 2) := by
          change (t : ℝ) < jumpTime x V (m + 1 + 1)
          rw [← hm1]; exact lt_jumpTime_stepIndex_succ x V (t : ℝ)
        rcases eq_or_lt_of_le hlo with heq | hgt
        · rcases eq_or_ne m 0 with hm0 | hm0
          · rw [hm0] at heq; change jumpTime x V 1 = (t : ℝ) at heq; rw [jumpTime_one] at heq
            refine ⟨(x.1, ((circleRep x.2 + (t : ℝ) / edgeLen x.1 : ℝ) : CircleSpace)),
              ((continuousAt_seg0 x t).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (pathEval_of_lt_remTime ((NNReal.coe_lt_coe.mpr hs).trans_eq heq.symm)).symm
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            rw [hk] at heq
            have hlt_k : jumpTime x V (k + 1) < (t : ℝ) := by
              rw [← heq]; exact (jumpTime_strictMono x V) (by omega)
            exact tendsto_nhdsLT_of_segSucc hlt_k heq.symm.le
        · exact tendsto_nhdsLT_of_segSucc hgt hhi.le

/-- Abbreviation for the Skorokhod path space $D([0, \infty), \mathcal{S})$. -/
abbrev SkorokhodState := ProbabilityTheory.SkorokhodSpace StateSpace

/-- Path-construction map $\Psi : \mathcal{S} \times \mathcal{V}^{\mathbb{N}} \to
D([0, \infty), \mathcal{S})$ sending $(x, V)$ to its càdlàg trajectory. -/
noncomputable def constructPath (x : StateSpace) (V : ℕ → VertexSpace) :
    ProbabilityTheory.SkorokhodSpace StateSpace :=
  ⟨fun t : ℝ≥0 ↦ pathEval x V (t : ℝ), isCadlag_pathEval x V⟩

@[simp]
theorem constructPath_apply (x : StateSpace) (V : ℕ → VertexSpace) (t : ℝ≥0) :
    constructPath x V t = pathEval x V (t : ℝ) := by
  dsimp [constructPath]

private lemma measurable_coe_circleSpace : Measurable (fun r : ℝ ↦ (r : CircleSpace)) :=
  (AddCircle.continuous_mk' (1 : ℝ)).measurable

theorem measurable_pathEval (t : ℝ) :
    Measurable (fun p : StateSpace × (ℕ → VertexSpace) ↦ pathEval p.1 p.2 t) := by
  classical
  let f₀ : StateSpace × (ℕ → VertexSpace) → StateSpace := fun p ↦
    (p.1.1, ((circleRep p.1.2 + t / edgeLen p.1.1 : ℝ) : CircleSpace))
  have hf₀ : Measurable f₀ :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_coe_circleSpace.comp
      ((measurable_circleRep.comp (measurable_snd.comp measurable_fst)).add
        (measurable_const.div (measurable_edgeLen.comp (measurable_fst.comp measurable_fst)))))
  let fn : ℕ → StateSpace × (ℕ → VertexSpace) → StateSpace := fun n p ↦
    ((vertexAt p.1 p.2 n, vertexAt p.1 p.2 (n + 1)),
      (((t - jumpTime p.1 p.2 (n + 1)) /
        edgeLen (vertexAt p.1 p.2 n, vertexAt p.1 p.2 (n + 1)) : ℝ) : CircleSpace))
  have hfn : ∀ n, Measurable (fn n) := fun n ↦
    ((measurable_vertexAt n).prodMk (measurable_vertexAt (n + 1))).prodMk
      (measurable_coe_circleSpace.comp ((measurable_const.sub (measurable_jumpTime (n + 1))).div
        (measurable_edgeLen.comp ((measurable_vertexAt n).prodMk (measurable_vertexAt (n + 1))))))
  have hA₀ : MeasurableSet {p : StateSpace × (ℕ → VertexSpace) | t < remTime p.1} :=
    measurableSet_lt measurable_const (measurable_remTime.comp measurable_fst)
  let An : ℕ → Set (StateSpace × (ℕ → VertexSpace)) := fun n ↦
    {p | jumpTime p.1 p.2 (n + 1) ≤ t ∧ t < jumpTime p.1 p.2 (n + 2)}
  have hAn : ∀ n, MeasurableSet (An n) := fun n ↦
    (measurableSet_le (measurable_jumpTime (n + 1)) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_jumpTime (n + 2)))
  have hpart : ∀ p : StateSpace × (ℕ → VertexSpace), ¬ t < remTime p.1 → ∃! n, p ∈ An n := by
    intro p hnot
    have ht0 : 0 ≤ t := (remTime_pos p.1).le.trans (not_lt.mp hnot)
    have hne : stepIndex p.1 p.2 t ≠ 0 := mt (stepIndex_eq_zero_iff ht0).mp hnot
    let n := stepIndex p.1 p.2 t - 1
    have hn1 : stepIndex p.1 p.2 t = n + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)).symm
    refine ⟨n, ⟨by rw [← hn1]; exact jumpTime_stepIndex_le ht0, ?_⟩, fun m hm ↦ ?_⟩
    · change t < jumpTime p.1 p.2 (n + 1 + 1); rw [← hn1]
      exact lt_jumpTime_stepIndex_succ p.1 p.2 t
    have heq : stepIndex p.1 p.2 t = m + 1 := stepIndex_eq_of_mem_Ico hm.1 hm.2
    omega
  let rest : StateSpace × (ℕ → VertexSpace) → StateSpace := fun p ↦
    if h : ∃ n, p ∈ An n then fn (Classical.choose h) p else f₀ p
  have hrest_meas : Measurable rest := by
    intro B hB
    have heq : rest ⁻¹' B = (⋃ n, (fn n ⁻¹' B ∩ An n)) ∪ ((⋃ n, An n)ᶜ ∩ f₀ ⁻¹' B) := by
      ext p; simp only [rest, mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      by_cases hex : ∃ n, p ∈ An n
      · simp only [hex, ↓reduceDIte]
        refine ⟨fun hpB ↦ Or.inl ⟨Classical.choose hex, hpB, Classical.choose_spec hex⟩, ?_⟩
        rintro (⟨n, hpB, hpn⟩ | ⟨hnot', _⟩)
        · have hnot : ¬ t < remTime p.1 := not_lt.mpr
            ((jumpTime_one p.1 p.2).symm.trans_le
              (((jumpTime_strictMono p.1 p.2).monotone (Nat.succ_le_succ (Nat.zero_le n))).trans
                hpn.1))
          rwa [(hpart p hnot).unique (Classical.choose_spec hex) hpn]
        · exact (hnot' trivial).elim
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun hpB ↦ Or.inr ⟨not_false, hpB⟩, fun h ↦ h.elim
          (fun ⟨n, _, hpn⟩ ↦ (hex ⟨n, hpn⟩).elim) (fun h ↦ h.2)⟩
    rw [heq]
    exact (MeasurableSet.iUnion fun n ↦ (hfn n hB).inter (hAn n)).union
      ((MeasurableSet.iUnion hAn).compl.inter (hf₀ hB))
  have heq_fun : (fun p : StateSpace × (ℕ → VertexSpace) ↦ pathEval p.1 p.2 t) =
      fun p ↦ if t < remTime p.1 then f₀ p else rest p := by
    funext p
    by_cases hlt : t < remTime p.1
    · simp [hlt, pathEval_of_lt_remTime hlt, f₀]
    · obtain ⟨n, hn, _⟩ := hpart p hlt
      have hex : ∃ k, p ∈ An k := ⟨n, hn⟩
      simp only [hlt, ↓reduceIte, rest, hex, ↓reduceDIte]
      rw [(hpart p hlt).unique (Classical.choose_spec hex) hn]
      exact pathEval_of_jumpTime hn.1 hn.2
  rw [heq_fun]
  exact Measurable.ite hA₀ hf₀ hrest_meas

attribute [local instance] instMetricSpaceStateSpace in
theorem measurable_constructPath :
    Measurable (fun p : StateSpace × (ℕ → VertexSpace) ↦ constructPath p.1 p.2) :=
  measurable_skorokhod_of_forall_eval fun t ↦ by
    simp only [constructPath_apply]
    exact measurable_pathEval (t : ℝ)

/-- Infinite iid product measure $\mu^{\otimes \mathbb{N}}$ of vertex marks on
$\mathcal{V}^{\mathbb{N}}$. -/
@[expose] noncomputable def markProdMeasure : Measure (ℕ → VertexSpace) :=
  Measure.infinitePi (fun _ : ℕ ↦ vertexMeasure)

theorem markProdMeasure_def :
    markProdMeasure = Measure.infinitePi (fun _ : ℕ ↦ vertexMeasure) := rfl

instance instIsProbabilityMeasureMarkProdMeasure : IsProbabilityMeasure markProdMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- Markov kernel $x \mapsto P_x$ on $D([0, \infty), \mathcal{S})$ pushing forward
$\delta_x \otimes \mu^{\otimes \mathbb{N}}$ via `constructPath`. -/
noncomputable def pathKernel :
    ProbabilityTheory.Kernel StateSpace (ProbabilityTheory.SkorokhodSpace StateSpace) :=
  (ProbabilityTheory.Kernel.id.prod (ProbabilityTheory.Kernel.const StateSpace markProdMeasure)).map
    (fun p : StateSpace × (ℕ → VertexSpace) ↦ constructPath p.1 p.2)

instance instIsMarkovKernelPathKernel : ProbabilityTheory.IsMarkovKernel pathKernel :=
  ProbabilityTheory.Kernel.IsMarkovKernel.map _ measurable_constructPath

/-- Path distribution $P_x$ of the counterexample process starting from $x \in \mathcal{S}$. -/
noncomputable def pathLaw (x : StateSpace) :
    Measure (ProbabilityTheory.SkorokhodSpace StateSpace) := pathKernel x

theorem pathLaw_def (x : StateSpace) : pathLaw x = pathKernel x := by dsimp [pathLaw]

instance instIsProbabilityMeasurePathLaw (x : StateSpace) : IsProbabilityMeasure (pathLaw x) :=
  ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure x

theorem pathLaw_eq_map (x : StateSpace) : pathLaw x = markProdMeasure.map (constructPath x) := by
  rw [pathLaw, pathKernel, ProbabilityTheory.Kernel.map_apply _ measurable_constructPath,
    ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
    ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod]
  exact Measure.map_map measurable_constructPath measurable_prodMk_left

end Papers.arxiv_2608_15344
