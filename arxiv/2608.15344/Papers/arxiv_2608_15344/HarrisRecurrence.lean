module

public import Papers.arxiv_2608_15344.Dynamics
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.Probability.StrongLaw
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
# Harris Recurrence of the Counterexample Process

This module formalizes Definition 1 (Harris recurrence for continuous-time processes with càdlàg
sample paths in Skorokhod space) and Section 3 (the expected edge occupation measure $\eta$ and
Proposition 1 proving Harris recurrence of the counterexample process) in Yanlin Qu and Peter
Glynn, *A Harris recurrent continuous-time Markov process without wide-sense regenerative
structure* (`arXiv:2608.15344`). All proofs use standard Lean axioms.

## Main declarations

- **Harris recurrence**: `IsHarrisRecurrent`, `isHarrisRecurrent_def`.
- **Expected edge occupation measure**: `edgeOccupationTime`, `edgeOccupationTime_def`,
  `edgeOccupationTime_mono`, `edgeOccupationTime_univ`, `one_le_edgeOccupationTime_univ`,
  `edgeOccupationTime_le_two`, `measurable_edgeOccupationTime`, `occupationMeasure`,
  `occupationMeasure_apply`, `one_le_occupationMeasure_univ`, `occupationMeasure_univ_le_two`,
  `occupationMeasure_ne_zero`, `instIsFiniteMeasureOccupationMeasure`.
- **Strong law and path occupation bounds**: `ae_tendsto_oddStep_edgeOccupationTime`,
  `tsum_edgeOccupationTime_eq_top_of_tendsto`, `tsum_edgeOccupationTime_le_pathOccupation`.
- **Main recurrence theorem**: `harrisRecurrent_counterexample`.

## Source correspondence

- Specification file: `aap-template.tex`
  - `\label{def:harris}` (Section 1, Definition 1): `IsHarrisRecurrent`.
  - `\label{sec_harris}` (Section 3): `edgeOccupationTime`, `occupationMeasure`,
    `occupationMeasure_apply`, `occupationMeasure_ne_zero`,
    `instIsFiniteMeasureOccupationMeasure`.
  - `\label{prop_harris}` (Section 3, Proposition 1): `harrisRecurrent_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15344

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal Function NNReal Topology

attribute [local instance] instMetricSpaceStateSpace

/-! ### Definition 1: Harris Recurrence in Continuous Time -/

/-- A continuous-time process with path laws `x ↦ P x` on Skorokhod space $D([0, \infty), S)$ is
Harris recurrent if there exists a non-trivial $\sigma$-finite measure $\eta$ on $S$ such that
$\eta(A) > 0$ implies $\int_0^\infty \mathbf{1}_A(\omega(t))\,dt = \infty$ $P_x$-almost surely for
every initial state $x \in S$. -/
def IsHarrisRecurrent {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSpace (ProbabilityTheory.SkorokhodSpace S)]
    (P : S → Measure (ProbabilityTheory.SkorokhodSpace S)) : Prop :=
  ∃ η : Measure S, η ≠ 0 ∧ SigmaFinite η ∧
    ∀ A : Set S, MeasurableSet A → 0 < η A →
      ∀ x : S, ∀ᵐ ω ∂P x,
        (∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω t) ∂TauCeti.nnvolume) = ⊤

/-- Unfolding characterization of `IsHarrisRecurrent`. -/
theorem isHarrisRecurrent_def {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSpace (ProbabilityTheory.SkorokhodSpace S)]
    (P : S → Measure (ProbabilityTheory.SkorokhodSpace S)) :
    IsHarrisRecurrent P ↔
      ∃ η : Measure S, η ≠ 0 ∧ SigmaFinite η ∧
        ∀ A : Set S, MeasurableSet A → 0 < η A →
          ∀ x : S, ∀ᵐ ω ∂P x,
            (∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω t) ∂TauCeti.nnvolume) = ⊤ :=
  Iff.rfl

/-! ### Expected Edge Occupation Measure $\eta$ -/

/-- Expected occupation time
$g_A(u, v) = \int_0^{l(u, v)} \mathbf{1}_A(u, v, [t / l(u, v)]_{\mathbb{T}})\,dt$
of a set $A \subseteq \mathcal{S}$ during a complete traversal of the directed edge $(u, v)$. -/
noncomputable def edgeOccupationTime (A : Set StateSpace) (u v : VertexSpace) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, (Set.Ico (0 : ℝ) (edgeLen (u, v))).indicator
    (fun s ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))
      ((u, v), ((s / edgeLen (u, v) : ℝ) : CircleSpace))) t

/-- Defining integral formula for `edgeOccupationTime`. -/
theorem edgeOccupationTime_def (A : Set StateSpace) (u v : VertexSpace) :
    edgeOccupationTime A u v =
      ∫⁻ t : ℝ, (Set.Ico (0 : ℝ) (edgeLen (u, v))).indicator
        (fun s ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((u, v), ((s / edgeLen (u, v) : ℝ) : CircleSpace))) t := by
  dsimp [edgeOccupationTime]

/-- Monotonicity of `edgeOccupationTime` in the target set $A \subseteq \mathcal{S}$. -/
theorem edgeOccupationTime_mono {A B : Set StateSpace} (hAB : A ⊆ B) (u v : VertexSpace) :
    edgeOccupationTime A u v ≤ edgeOccupationTime B u v := by
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ Set.Ico (0 : ℝ) (edgeLen (u, v))
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
    by_cases hA : ((u, v), ((t / edgeLen (u, v) : ℝ) : CircleSpace)) ∈ A
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (hAB hA)]
    · rw [Set.indicator_of_notMem hA]; exact zero_le
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

/-- Complete traversal of the directed edge $(u, v)$ spends total time $l(u, v)$ in
$\mathcal{S}$. -/
theorem edgeOccupationTime_univ (u v : VertexSpace) :
    edgeOccupationTime Set.univ u v = ENNReal.ofReal (edgeLen (u, v)) := by
  have h1 : ∀ t : ℝ, (Set.Ico (0 : ℝ) (edgeLen (u, v))).indicator
      (fun s ↦ (Set.univ : Set StateSpace).indicator (fun _ ↦ (1 : ℝ≥0∞))
        ((u, v), ((s / edgeLen (u, v) : ℝ) : CircleSpace))) t =
      (Set.Ico (0 : ℝ) (edgeLen (u, v))).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ↦ by simp
  simp_rw [edgeOccupationTime_def, h1]
  rw [lintegral_indicator_const measurableSet_Ico, one_mul, Real.volume_Ico, sub_zero]

/-- For every edge $(u, v)$, $1 \le g_{\mathcal{S}}(u, v)$. -/
theorem one_le_edgeOccupationTime_univ (u v : VertexSpace) :
    1 ≤ edgeOccupationTime Set.univ u v := by
  rw [edgeOccupationTime_univ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_edgeLen (u, v))

/-- For every subset $A \subseteq \mathcal{S}$ and edge $(u, v)$, $g_A(u, v) \le 2$. -/
theorem edgeOccupationTime_le_two (A : Set StateSpace) (u v : VertexSpace) :
    edgeOccupationTime A u v ≤ 2 := by
  calc
    edgeOccupationTime A u v ≤ edgeOccupationTime Set.univ u v :=
      edgeOccupationTime_mono (Set.subset_univ A) u v
    _ = ENNReal.ofReal (edgeLen (u, v)) := edgeOccupationTime_univ u v
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (edgeLen_le_two (u, v))
    _ = 2 := by norm_num

private def edgeRegion : Set ((VertexSpace × VertexSpace) × ℝ) :=
  {p | p.2 ∈ Set.Ico (0 : ℝ) (edgeLen p.1)}

private noncomputable def edgePoint (p : (VertexSpace × VertexSpace) × ℝ) : StateSpace :=
  (p.1, ((p.2 / edgeLen p.1 : ℝ) : CircleSpace))

private lemma measurableSet_edgeRegion : MeasurableSet edgeRegion := by
  have heq : edgeRegion = {p : (VertexSpace × VertexSpace) × ℝ | 0 ≤ p.2} ∩
      {p : (VertexSpace × VertexSpace) × ℝ | p.2 < edgeLen p.1} := by
    ext p; simp [edgeRegion, Set.mem_Ico]
  rw [heq]
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_edgeLen.comp measurable_fst))

private lemma measurable_edgePoint : Measurable edgePoint :=
  measurable_fst.prodMk ((AddCircle.continuous_mk' (1 : ℝ)).measurable.comp
    (measurable_snd.div (measurable_edgeLen.comp measurable_fst)))

private lemma edgeIndicator_eq_inter (A : Set StateSpace) :
    (fun p : (VertexSpace × VertexSpace) × ℝ ↦
      (Set.Ico (0 : ℝ) (edgeLen p.1)).indicator
        (fun s ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (p.1, ((s / edgeLen p.1 : ℝ) : CircleSpace))) p.2) =
      (edgePoint ⁻¹' A ∩ edgeRegion).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
  funext p
  by_cases hpR : p.2 ∈ Set.Ico (0 : ℝ) (edgeLen p.1)
  · by_cases hpA : edgePoint p ∈ A
    · have hp : p ∈ edgePoint ⁻¹' A ∩ edgeRegion := ⟨hpA, hpR⟩
      rw [Set.indicator_of_mem hpR, Set.indicator_of_mem hp]
      change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (edgePoint p) = 1
      rw [Set.indicator_of_mem hpA]
    · have hp : p ∉ edgePoint ⁻¹' A ∩ edgeRegion := fun h ↦ hpA h.1
      rw [Set.indicator_of_mem hpR, Set.indicator_of_notMem hp]
      change A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (edgePoint p) = 0
      rw [Set.indicator_of_notMem hpA]
  · have hp : p ∉ edgePoint ⁻¹' A ∩ edgeRegion := fun h ↦ hpR h.2
    rw [Set.indicator_of_notMem hpR, Set.indicator_of_notMem hp]

private lemma measurable_edgeIndicator {A : Set StateSpace} (hA : MeasurableSet A) :
    Measurable (fun p : (VertexSpace × VertexSpace) × ℝ ↦
      (Set.Ico (0 : ℝ) (edgeLen p.1)).indicator
        (fun s ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (p.1, ((s / edgeLen p.1 : ℝ) : CircleSpace))) p.2) := by
  rw [edgeIndicator_eq_inter]
  exact measurable_const.indicator ((measurable_edgePoint hA).inter measurableSet_edgeRegion)

/-- Borel measurability of $(u, v) \mapsto g_A(u, v)$ for measurable $A \subseteq \mathcal{S}$. -/
theorem measurable_edgeOccupationTime {A : Set StateSpace} (hA : MeasurableSet A) :
    Measurable (fun p : VertexSpace × VertexSpace ↦ edgeOccupationTime A p.1 p.2) := by
  simpa [edgeOccupationTime] using (measurable_edgeIndicator hA).lintegral_prod_right'

/-- Expected occupation measure $\eta$ on $\mathcal{S}$ during a complete traversal of an edge
whose endpoints are sampled independently from $\mu$. -/
noncomputable def occupationMeasure : Measure StateSpace :=
  (((vertexMeasure.prod vertexMeasure).prod volume).restrict edgeRegion).map edgePoint

/-- Fubini/Tonelli formula
$\eta(A) = \int_{\mathcal{V}} \int_{\mathcal{V}} g_A(u, v)\,\mu(du)\,\mu(dv)$
for every measurable set $A \subseteq \mathcal{S}$. -/
theorem occupationMeasure_apply {A : Set StateSpace} (hA : MeasurableSet A) :
    occupationMeasure A =
      ∫⁻ u : VertexSpace, ∫⁻ v : VertexSpace,
        edgeOccupationTime A u v ∂vertexMeasure ∂vertexMeasure := by
  rw [occupationMeasure, Measure.map_apply measurable_edgePoint hA,
    Measure.restrict_apply (measurable_edgePoint hA),
    ← lintegral_indicator_one ((measurable_edgePoint hA).inter measurableSet_edgeRegion)]
  have hrew : (∫⁻ p : (VertexSpace × VertexSpace) × ℝ,
      (edgePoint ⁻¹' A ∩ edgeRegion).indicator 1 p
      ∂((vertexMeasure.prod vertexMeasure).prod volume)) =
      ∫⁻ p : (VertexSpace × VertexSpace) × ℝ,
      (Set.Ico (0 : ℝ) (edgeLen p.1)).indicator
        (fun s ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (p.1, ((s / edgeLen p.1 : ℝ) : CircleSpace))) p.2
      ∂((vertexMeasure.prod vertexMeasure).prod volume) :=
    lintegral_congr fun p ↦ congrFun (edgeIndicator_eq_inter A).symm p
  rw [hrew, lintegral_prod _ (measurable_edgeIndicator hA).aemeasurable]
  exact lintegral_prod (fun p : VertexSpace × VertexSpace ↦ edgeOccupationTime A p.1 p.2)
    (measurable_edgeOccupationTime hA).aemeasurable

/-- Total mass lower bound $1 \le \eta(\mathcal{S})$. -/
theorem one_le_occupationMeasure_univ : 1 ≤ occupationMeasure Set.univ := by
  rw [occupationMeasure_apply MeasurableSet.univ]
  have h1 : ∀ u : VertexSpace,
      (1 : ℝ≥0∞) ≤ ∫⁻ v : VertexSpace, edgeOccupationTime Set.univ u v ∂vertexMeasure :=
    fun u ↦ by
      simpa using lintegral_mono (μ := vertexMeasure) fun v ↦ one_le_edgeOccupationTime_univ u v
  simpa using lintegral_mono (μ := vertexMeasure) h1

/-- Total mass upper bound $\eta(\mathcal{S}) \le 2$. -/
theorem occupationMeasure_univ_le_two : occupationMeasure Set.univ ≤ 2 := by
  rw [occupationMeasure_apply MeasurableSet.univ]
  have h2 : ∀ u : VertexSpace,
      (∫⁻ v : VertexSpace, edgeOccupationTime Set.univ u v ∂vertexMeasure) ≤ 2 :=
    fun u ↦ by
      simpa using
        lintegral_mono (μ := vertexMeasure) fun v ↦ edgeOccupationTime_le_two Set.univ u v
  simpa using lintegral_mono (μ := vertexMeasure) h2

/-- The expected edge occupation measure $\eta$ is nonzero. -/
theorem occupationMeasure_ne_zero : occupationMeasure ≠ 0 := by
  intro h0; have h1 := one_le_occupationMeasure_univ; rw [h0] at h1; simp at h1

/-- The expected edge occupation measure $\eta$ is a finite (and hence $\sigma$-finite)
measure. -/
instance instIsFiniteMeasureOccupationMeasure : IsFiniteMeasure occupationMeasure :=
  ⟨occupationMeasure_univ_le_two.trans_lt (by norm_num)⟩

/-! ### Strong Law for Odd-Step Edge Occupation Times -/

private noncomputable def pairAt (k : ℕ) (V : ℕ → VertexSpace) : VertexSpace × VertexSpace :=
  (V (2 * k), V (2 * k + 1))

private lemma measurable_pairAt (k : ℕ) : Measurable (pairAt k) :=
  (measurable_pi_apply (2 * k)).prodMk (measurable_pi_apply (2 * k + 1))

private lemma map_idx_markProdMeasure {m : ℕ} (idx : Fin m ↪ ℕ) :
    markProdMeasure.map (fun V (i : Fin m) ↦ V (idx i)) =
      Measure.pi (fun _ : Fin m ↦ vertexMeasure) := by
  classical
  refine (Measure.pi_eq fun S hS ↦ ?_).symm
  have hm : Measurable (fun V : ℕ → VertexSpace ↦ fun i : Fin m ↦ V (idx i)) := by fun_prop
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  let I : Finset ℕ := Finset.univ.image idx
  let T : ℕ → Set VertexSpace := fun n ↦
    if h : ∃ i : Fin m, idx i = n then S (Classical.choose h) else Set.univ
  have hT : ∀ i : Fin m, T (idx i) = S i := fun i ↦ by
    have hex : ∃ j : Fin m, idx j = idx i := ⟨i, rfl⟩
    simp only [T, hex, ↓reduceDIte, idx.injective (Classical.choose_spec hex)]
  have hpre : ((fun V : ℕ → VertexSpace ↦ fun i : Fin m ↦ V (idx i)) ⁻¹' Set.univ.pi S) =
      (I : Set ℕ).pi T := by
    ext V; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
      Finset.mem_image, I]
    refine ⟨fun hV n hn ↦ ?_, fun hV i ↦ ?_⟩
    · rcases hn with ⟨i, _, rfl⟩; simpa [hT i] using hV i
    · simpa [hT i] using hV (idx i) ⟨i, Finset.mem_univ i, rfl⟩
  rw [hpre, markProdMeasure_def, Measure.infinitePi_pi]
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ idx.injective h)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hT i]
  · rintro n hn; rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    simpa [hT i] using hS i

private lemma map_pairAt_markProdMeasure (k : ℕ) :
    markProdMeasure.map (pairAt k) = vertexMeasure.prod vertexMeasure := by
  let idx : Fin 2 ↪ ℕ :=
    { toFun := fun i ↦ if i = 0 then 2 * k else 2 * k + 1
      inj' := by intro a b; fin_cases a <;> fin_cases b <;> simp }
  have hcomp : pairAt k = (fun w : Fin 2 → VertexSpace ↦ (w 0, w 1)) ∘
      (fun V : ℕ → VertexSpace ↦ fun i : Fin 2 ↦ V (idx i)) := by funext V; rfl
  have hm1 : Measurable (fun V : ℕ → VertexSpace ↦ fun i : Fin 2 ↦ V (idx i)) := by fun_prop
  have hm2 : Measurable (fun w : Fin 2 → VertexSpace ↦ (w 0, w 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [hcomp, ← Measure.map_map hm2 hm1, map_idx_markProdMeasure]
  refine (Measure.prod_eq fun E F hE hF ↦ ?_).symm
  rw [Measure.map_apply hm2 (hE.prod hF)]
  have hpre : ((fun w : Fin 2 → VertexSpace ↦ (w 0, w 1)) ⁻¹' (E ×ˢ F)) =
      Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then E else F) := by
    ext w; simp [Fin.forall_fin_two]
  rw [hpre, Measure.pi_pi, Fin.prod_univ_two]; simp

private lemma identDistrib_pairAt_markProdMeasure (k : ℕ) :
    IdentDistrib (pairAt k) (pairAt 0) markProdMeasure markProdMeasure where
  aemeasurable_fst := (measurable_pairAt k).aemeasurable
  aemeasurable_snd := (measurable_pairAt 0).aemeasurable
  map_eq := by rw [map_pairAt_markProdMeasure k, map_pairAt_markProdMeasure 0]

private lemma indepFun_pairAt_markProdMeasure {i j : ℕ} (hij : i ≠ j) :
    IndepFun (pairAt i) (pairAt j) markProdMeasure := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pairAt i).aemeasurable
    (measurable_pairAt j).aemeasurable,
    map_pairAt_markProdMeasure i, map_pairAt_markProdMeasure j]
  let idx : Fin 4 ↪ ℕ :=
    { toFun := ![2 * i, 2 * i + 1, 2 * j, 2 * j + 1]
      inj' := by
        intro a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> omega }
  have hcomp : (fun V : ℕ → VertexSpace ↦ (pairAt i V, pairAt j V)) =
      (fun w : Fin 4 → VertexSpace ↦ ((w 0, w 1), (w 2, w 3))) ∘
      (fun V : ℕ → VertexSpace ↦ fun m : Fin 4 ↦ V (idx m)) := by funext V; rfl
  have hm1 : Measurable (fun V : ℕ → VertexSpace ↦ fun m : Fin 4 ↦ V (idx m)) := by fun_prop
  have hm2 : Measurable (fun w : Fin 4 → VertexSpace ↦ ((w 0, w 1), (w 2, w 3))) :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk
      ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3))
  rw [hcomp, ← Measure.map_map hm2 hm1, map_idx_markProdMeasure]
  let Q : Measure (Fin 4 → VertexSpace) := Measure.pi (fun _ : Fin 4 ↦ vertexMeasure)
  let e : (Fin 4 → VertexSpace) ≃ᵐ (VertexSpace × VertexSpace) × (VertexSpace × VertexSpace) :=
    { toFun := fun w ↦ ((w 0, w 1), (w 2, w 3))
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun w ↦ by ext m; fin_cases m <;> rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
      measurable_toFun := hm2
      measurable_invFun := measurable_pi_iff.mpr fun m ↦ by
        fin_cases m
        · exact measurable_fst.comp measurable_fst
        · exact measurable_snd.comp measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd }
  change Q.map e = (vertexMeasure.prod vertexMeasure).prod (vertexMeasure.prod vertexMeasure)
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  refine Measure.pi_eq fun S hS ↦ ?_
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hS)]
  have hpre : (e.symm ⁻¹' Set.univ.pi S) = (S 0 ×ˢ S 1) ×ˢ (S 2 ×ˢ S 3) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, e]
    exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩,
      fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ m ↦ by fin_cases m <;> assumption⟩
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]; ring

/-- By the strong law of large numbers, the Cesàro averages of the odd-step edge occupation
times $g_A(V_{2k}, V_{2k+1})$ converge almost surely under
`Measure.infinitePi (fun _ ↦ vertexMeasure)` to $\eta(A)$. -/
theorem ae_tendsto_oddStep_edgeOccupationTime {A : Set StateSpace} (hA : MeasurableSet A) :
    ∀ᵐ V ∂Measure.infinitePi (fun _ : ℕ ↦ vertexMeasure),
      Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.range n, (edgeOccupationTime A (V (2 * k)) (V (2 * k + 1))).toReal) /
          (n : ℝ))
        atTop (𝓝 (occupationMeasure A).toReal) := by
  rw [← markProdMeasure_def]
  let gNN : VertexSpace × VertexSpace → ℝ≥0 := fun p ↦ (edgeOccupationTime A p.1 p.2).toNNReal
  let g : VertexSpace × VertexSpace → ℝ := fun p ↦ (gNN p : ℝ)
  have hg_meas : Measurable g := ENNReal.measurable_toReal.comp (measurable_edgeOccupationTime hA)
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦ (gNN p).2
  have hg_le : ∀ p, ‖g p‖ ≤ 2 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg p)]
    exact (ENNReal.toReal_mono (by norm_num) (edgeOccupationTime_le_two A p.1 p.2)).trans_eq
      (by norm_num)
  have hg_int : Integrable g (vertexMeasure.prod vertexMeasure) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 2 (Eventually.of_forall hg_le)
  let Y : ℕ → (ℕ → VertexSpace) → ℝ := fun k V ↦ g (pairAt k V)
  have hY0_int : Integrable (Y 0) markProdMeasure :=
    (map_pairAt_markProdMeasure 0 ▸ hg_int).comp_measurable (measurable_pairAt 0)
  have hindep : Pairwise ((· ⟂ᵢ[markProdMeasure] ·) on Y) := fun i j hij ↦
    (indepFun_pairAt_markProdMeasure hij).comp hg_meas hg_meas
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) markProdMeasure markProdMeasure := fun k ↦
    (identDistrib_pairAt_markProdMeasure k).comp hg_meas
  have hmean : (∫ V, Y 0 V ∂markProdMeasure) = (occupationMeasure A).toReal := by
    have h1 : (∫ V, Y 0 V ∂markProdMeasure) =
        ∫ p, g p ∂(vertexMeasure.prod vertexMeasure) := by
      change ∫ V, g (pairAt 0 V) ∂markProdMeasure = _
      rw [← integral_map (measurable_pairAt 0).aemeasurable hg_meas.aestronglyMeasurable,
        map_pairAt_markProdMeasure 0]
    have h2 : ENNReal.ofReal (∫ p, g p ∂(vertexMeasure.prod vertexMeasure)) =
        occupationMeasure A := by
      rw [← lintegral_coe_eq_integral gNN hg_int]
      have hcoe :
          ∀ p : VertexSpace × VertexSpace, (gNN p : ℝ≥0∞) = edgeOccupationTime A p.1 p.2 :=
        fun p ↦ ENNReal.coe_toNNReal
          (ne_top_of_le_ne_top (by norm_num) (edgeOccupationTime_le_two A p.1 p.2))
      simp_rw [hcoe]
      rw [lintegral_prod _ (measurable_edgeOccupationTime hA).aemeasurable,
        occupationMeasure_apply hA]
    rw [h1, ← h2, ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)]
  have hslln := ProbabilityTheory.strong_law_ae_real Y hY0_int hindep hident
  rw [hmean] at hslln; exact hslln

/-- If the Cesàro averages of the odd-step edge occupation times along `V` converge to a strictly
positive limit $m > 0$, then their infinite sum diverges to $\infty$. -/
theorem tsum_edgeOccupationTime_eq_top_of_tendsto {A : Set StateSpace} {V : ℕ → VertexSpace}
    {m : ℝ} (hm : 0 < m)
    (htend : Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n, (edgeOccupationTime A (V (2 * k)) (V (2 * k + 1))).toReal) /
        (n : ℝ))
      atTop (𝓝 m)) :
    ∑' k : ℕ, edgeOccupationTime A (V (2 * k)) (V (2 * k + 1)) = ⊤ := by
  let S : ℕ → ℝ := fun n ↦
    ∑ k ∈ Finset.range n, (edgeOccupationTime A (V (2 * k)) (V (2 * k + 1))).toReal
  have hS_top : Tendsto S atTop atTop := by
    refine (Tendsto.pos_mul_atTop hm htend tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact div_mul_cancel₀ (S n) (Nat.cast_ne_zero.mpr hn)
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp hS_top (r : ℝ)).exists
  calc
    (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (S n) := ENNReal.ofReal_le_ofReal hn
    _ = ∑ k ∈ Finset.range n,
          ENNReal.ofReal (edgeOccupationTime A (V (2 * k)) (V (2 * k + 1))).toReal :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    _ = ∑ k ∈ Finset.range n, edgeOccupationTime A (V (2 * k)) (V (2 * k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_toReal ?_
        exact ne_top_of_le_ne_top (by norm_num)
          (edgeOccupationTime_le_two A (V (2 * k)) (V (2 * k + 1)))
    _ ≤ ∑' k : ℕ, edgeOccupationTime A (V (2 * k)) (V (2 * k + 1)) :=
        sum_le_tsum (Finset.range n)

/-! ### Path Occupation Bound and Proposition 1 (Harris Recurrence) -/

private lemma measurable_pathEval_nnreal (x : StateSpace) (V : ℕ → VertexSpace) :
    Measurable (fun t : ℝ≥0 ↦ pathEval x V (t : ℝ)) :=
  (ProbabilityTheory.stronglyMeasurable_of_isRightContinuous
    (isCadlag_pathEval x V).isRightContinuous).measurable

/-- For every initial state $x \in \mathcal{S}$ and vertex sequence
$V : \mathbb{N} \to \mathcal{V}$, the total occupation time of $A$ by `constructPath x V`
dominates the sum of the occupation times over all odd-indexed edge traversals
$[J_{2k+2}, J_{2k+3})$. -/
theorem tsum_edgeOccupationTime_le_pathOccupation {A : Set StateSpace} (hA : MeasurableSet A)
    (x : StateSpace) (V : ℕ → VertexSpace) :
    ∑' k : ℕ, edgeOccupationTime A (V (2 * k)) (V (2 * k + 1)) ≤
      ∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (constructPath x V t)
        ∂TauCeti.nnvolume := by
  let clamp : ℝ → ℝ≥0 := fun s ↦ ⟨max s 0, le_max_right s 0⟩
  have hclamp : Measurable clamp := (measurable_id.max measurable_const).subtype_mk
  let fR : ℝ → ℝ≥0∞ := fun s ↦
    A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pathEval x V ((clamp s : ℝ≥0) : ℝ))
  have hfR : Measurable fR :=
    (measurable_const.indicator ((measurable_pathEval_nnreal x V) hA)).comp hclamp
  have hfR_nonneg : ∀ {s : ℝ}, 0 ≤ s →
      fR s = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pathEval x V s) := by
    intro s hs; have hc : ((clamp s : ℝ≥0) : ℝ) = s := max_eq_left hs; simp [fR, hc]
  have hpath_eq : (∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (constructPath x V t)
      ∂TauCeti.nnvolume) = ∫⁻ s : ℝ in Set.Ici (0 : ℝ), fR s := by
    have h1 : (fun t : ℝ≥0 ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (constructPath x V t)) =
        fun t : ℝ≥0 ↦ fR (t : ℝ) := by
      funext t; rw [constructPath_apply]; exact (hfR_nonneg t.2).symm
    rw [h1]; change (∫⁻ t : ℝ≥0, fR (t : ℝ) ∂TauCeti.nnvolume) = _
    rw [← lintegral_map hfR NNReal.continuous_coe.measurable, TauCeti.map_coe_nnvolume]
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico (jumpTime x V (2 * k + 2)) (jumpTime x V (2 * k + 3))
  have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun _ ↦ measurableSet_Ico
  have hI_sub : (⋃ k : ℕ, I k) ⊆ Set.Ici (0 : ℝ) := by
    refine Set.iUnion_subset fun k s hs ↦ ?_
    have h0 : (0 : ℝ) ≤ jumpTime x V (2 * k + 2) := by
      simpa using (jumpTime_strictMono x V).monotone (Nat.zero_le (2 * k + 2))
    exact h0.trans hs.1
  have hI_disj : Pairwise (Disjoint on I) := by
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hle := (jumpTime_strictMono x V).monotone (by omega : 2 * j + 3 ≤ 2 * k + 2)
      linarith [ht1.2, ht2.1]
    · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hle := (jumpTime_strictMono x V).monotone (by omega : 2 * k + 3 ≤ 2 * j + 2)
      linarith [ht1.1, ht2.2]
  have hstep : ∀ k : ℕ,
      edgeOccupationTime A (V (2 * k)) (V (2 * k + 1)) = ∫⁻ s : ℝ in I k, fR s := by
    intro k
    let a : ℝ := jumpTime x V (2 * k + 2)
    let L : ℝ := edgeLen (V (2 * k), V (2 * k + 1))
    have hb : jumpTime x V (2 * k + 3) = a + L := by
      simpa [a, L] using jumpTime_succ_succ x V (2 * k + 1)
    have ha0 : 0 ≤ a := by
      simpa [a] using (jumpTime_strictMono x V).monotone (Nat.zero_le (2 * k + 2))
    have hI_eq : I k = Set.Ico a (a + L) := by simp [I, a, hb]
    rw [hI_eq, ← lintegral_indicator measurableSet_Ico]
    have htr : (∫⁻ s : ℝ, (Set.Ico a (a + L)).indicator fR s) =
        ∫⁻ u : ℝ, (Set.Ico a (a + L)).indicator fR (a + u) := by
      nth_rw 1 [← map_add_left_eq_self volume a]
      rw [lintegral_map (hfR.indicator measurableSet_Ico) (measurable_const_add a)]
    rw [htr, edgeOccupationTime_def]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ico (0 : ℝ) L
    · have hau : a + u ∈ Set.Ico a (a + L) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have heval : pathEval x V (a + u) =
          ((V (2 * k), V (2 * k + 1)), ((u / L : ℝ) : CircleSpace)) := by
        have hp := pathEval_of_jumpTime (x := x) (V := V) (n := 2 * k + 1) (t := a + u)
          hau.1 (hb.symm ▸ hau.2)
        simpa [a, L, add_sub_cancel_left] using hp
      simp [hu, hau, hfR_nonneg (ha0.trans hau.1), heval, L]
    · have hau : a + u ∉ Set.Ico a (a + L) := by
        simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hu ⊢
        rcases hu with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hu' : u ∉ Set.Ico (0 : ℝ) (edgeLen (V (2 * k), V (2 * k + 1))) := hu
      simp [hu', hau]
  rw [hpath_eq]
  calc
    (∑' k : ℕ, edgeOccupationTime A (V (2 * k)) (V (2 * k + 1)))
      = ∑' k : ℕ, ∫⁻ s : ℝ in I k, fR s := tsum_congr hstep
    _ = ∫⁻ s : ℝ in ⋃ k : ℕ, I k, fR s := (lintegral_iUnion hI_meas hI_disj fR).symm
    _ ≤ ∫⁻ s : ℝ in Set.Ici (0 : ℝ), fR s := lintegral_mono_set hI_sub

private lemma measurableSet_skorokhod_lintegral_eq_top {A : Set StateSpace}
    (hA : MeasurableSet A) :
    MeasurableSet {ω : ProbabilityTheory.SkorokhodSpace StateSpace |
      (∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω t) ∂TauCeti.nnvolume) = ⊤} := by
  have hm : Measurable (fun ω : ProbabilityTheory.SkorokhodSpace StateSpace ↦
      ∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω t) ∂TauCeti.nnvolume) :=
    (measurable_const.indicator (measurable_skorokhod_eval_prod hA)).lintegral_prod_right'
  exact hm (measurableSet_singleton ⊤)

/-- The counterexample Markov process with path laws `pathLaw` is Harris recurrent with respect
to the expected edge occupation measure `occupationMeasure`. -/
theorem harrisRecurrent_counterexample : IsHarrisRecurrent pathLaw := by
  refine ⟨occupationMeasure, occupationMeasure_ne_zero, inferInstance, fun A hA hη x ↦ ?_⟩
  have hη_lt_top : occupationMeasure A < ⊤ :=
    (measure_mono (Set.subset_univ A)).trans_lt
      (occupationMeasure_univ_le_two.trans_lt (by norm_num))
  have hm_pos : 0 < (occupationMeasure A).toReal := ENNReal.toReal_pos hη.ne' hη_lt_top.ne
  have hae : ∀ᵐ V ∂Measure.infinitePi (fun _ : ℕ ↦ vertexMeasure),
      (∫⁻ t : ℝ≥0, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (constructPath x V t)
        ∂TauCeti.nnvolume) = ⊤ := by
    filter_upwards [ae_tendsto_oddStep_edgeOccupationTime hA] with V hV
    exact top_unique ((tsum_edgeOccupationTime_eq_top_of_tendsto hm_pos hV) ▸
      tsum_edgeOccupationTime_le_pathOccupation hA x V)
  rw [pathLaw_eq_map x, markProdMeasure_def]
  exact (ae_map_iff (measurable_constructPath.comp measurable_prodMk_left).aemeasurable
    (measurableSet_skorokhod_lintegral_eq_top hA)).mpr hae

end Papers.arxiv_2608_15344
