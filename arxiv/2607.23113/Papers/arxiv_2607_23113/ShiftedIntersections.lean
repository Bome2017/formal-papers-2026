module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.DerivedSet

import PaperLib.Topology.Baire.Pettis
import PaperLib.Topology.Baire.RegularOpen
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Shifted Intersections and Zero-One Dichotomy Modulo Meagre Sets

This module develops the topological and Baire-category analysis of finite intersections and
finite unions of intersections under small coordinatewise translations $A_i + \{x_i\}$ on normed
vector spaces and on the real line $\mathbb{R}$.

First, on an arbitrary real normed space $X$, whenever $\bigcap_{i=1}^k A_i = \emptyset$, the
shifted intersection $\bigcap_{i=1}^k (A_i + \{x_i\})$ is contained in the union of open balls of
radius $2 \max_i \|x_i\|$ around the boundary points $\bigcup_{i=1}^k \mathrm{frontier}(A_i)$.

Second, when each boundary $\mathrm{frontier}(A_i) \subseteq \mathbb{R}$ has empty derived set,
every point $z \in \mathbb{R}$ avoids $\mathrm{frontier}(\bigcap_i (A_i + \{x_i\}))$ for all
sufficiently small coordinatewise nonzero shifts $x$.

Third, for open subsets $A_1, \dots, A_k \subseteq \mathbb{R}$ whose intersection contains
$(a, q]$ with $a \notin \bigcap_i A_i$, small shifts $x$ move the left endpoint of the connected
component of $q$ in $\bigcap_i (A_i + \{x_i\})$ to $a + \max_{a \notin A_i} x_i$. Combining this
local shift formula with unique regular-open Baire representatives shows that if Baire-measurable
non-comeagre sets $A_1, \dots, A_k \subseteq \mathbb{R}$ satisfy
$\bigcap_i (A_i + \{x_{n,i}\}) =_b \bigcap_i A_i$ along a sequence $x_n \to 0$ with all coordinates
nonzero, then $\bigcap_i A_i$ is meagre.

Finally, for subsets $A_1, \dots, A_p \subseteq \mathbb{R}$ whose boundaries have empty derived
sets, if a finite union of block intersections $\bigcup_j \bigcap_{i \in P_j} A_i$ is invariant
modulo meagre sets under arbitrarily small coordinatewise nonzero shifts, then it is either meagre
or comeagre in $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.iInter_add_singleton_subset_iUnion_ball_frontier`,
  `TopologicalSpace.iInter_add_singleton_subset_iUnion_ball_frontier_sup'`:
  inclusion of $\bigcap_i (A_i + \{x_i\})$ into open balls of radius $2 \|x\|$ around boundary
  points when $\bigcap_i A_i = \emptyset$.
- `TopologicalSpace.not_mem_frontier_iInter_add_singleton_of_derivedSet_frontier_eq_empty`:
  avoidance of $\mathrm{frontier}(\bigcap_i (A_i + \{x_i\}))$ under small coordinatewise nonzero
  shifts when each $\mathrm{frontier}(A_i)$ has empty derived set.
- `TopologicalSpace.sInf_connectedComponentIn_lt_and_Ioc_subset_and_notMem`,
  `TopologicalSpace.exists_sInf_connectedComponentIn_iInter_add_singleton_eq`:
  left-endpoint shift formula $a + \max_{a \notin A_i} x_i$ for connected components of finite open
  intersections in $\mathbb{R}$.
- `TopologicalSpace.isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq`:
  meagreness of $\bigcap_i A_i$ for Baire-measurable non-comeagre sets invariant modulo meagre sets
  under coordinatewise nonzero shifts tending to $0$.
- `TopologicalSpace.isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero`,
  `TopologicalSpace.isMeagre_or_mem_residual_biUnion_finpartition_of_tendsto_zero`:
  meagre-or-comeagre dichotomy for finite unions of block intersections under isolated-boundary
  hypotheses and coordinatewise nonzero shifts tending to $0$.

## Source correspondence

- Lemma (`\label{lem:intersection}`):
  `TopologicalSpace.iInter_add_singleton_subset_iUnion_ball_frontier`,
  `TopologicalSpace.iInter_add_singleton_subset_iUnion_ball_frontier_sup'`.
- Lemma (`\label{lem:mainideaintersections}`):
  `TopologicalSpace.not_mem_frontier_iInter_add_singleton_of_derivedSet_frontier_eq_empty`.
- Remark (`\label{rmk:lemmaonedimension}`):
  `TopologicalSpace.sInf_connectedComponentIn_lt_and_Ioc_subset_and_notMem`,
  `TopologicalSpace.exists_sInf_connectedComponentIn_iInter_add_singleton_eq`.
- Lemma (`\label{lem:twodimensionalcase}`):
  `TopologicalSpace.isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq`.
- Proposition (`\label{prop:generaldimensionalcasenew}`):
  `TopologicalSpace.isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero`,
  `TopologicalSpace.isMeagre_or_mem_residual_biUnion_finpartition_of_tendsto_zero`.
-/

public section

open Filter Set
open scoped Pointwise Topology symmDiff

namespace Papers.arxiv_2607_23113

open TopologicalSpace

/-! ### Pointwise shift and connectedness helpers -/

section Helpers

private lemma mem_add_singleton_iff {G : Type*} [AddGroup G] {s : Set G} {x y : G} :
    y ∈ s + {x} ↔ y - x ∈ s := by
  rw [Set.add_singleton, Set.mem_image]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ by rwa [← hax, add_sub_cancel_right],
    fun h ↦ ⟨y - x, h, sub_add_cancel y x⟩⟩

private lemma isPreconnected_inter_frontier_nonempty {X : Type*} [TopologicalSpace X]
    {C s : Set X} (hC : IsPreconnected C) (h1 : (C ∩ s).Nonempty) (h2 : (C ∩ sᶜ).Nonempty) :
    (C ∩ frontier s).Nonempty := by
  by_contra h_emp
  rw [Set.not_nonempty_iff_eq_empty] at h_emp
  have hnot_fr : ∀ w ∈ C, w ∉ frontier s := fun w hwC hwF ↦
    Set.notMem_empty w (h_emp ▸ ⟨hwC, hwF⟩)
  have hcov : C ⊆ interior s ∪ interior sᶜ := fun w hwC ↦ by
    by_cases hws : w ∈ s
    · refine Or.inl (by_contra fun hw_int ↦ hnot_fr w hwC ⟨subset_closure hws, hw_int⟩)
    · refine Or.inr (by_contra fun hw_int ↦ ?_)
      exact hnot_fr w hwC (frontier_compl s ▸ ⟨subset_closure hws, hw_int⟩)
  rcases h1 with ⟨x, hxC, hxs⟩
  rcases h2 with ⟨y, hyC, hys⟩
  have hx_int : x ∈ interior s :=
    by_contra fun hx_i ↦ hnot_fr x hxC ⟨subset_closure hxs, hx_i⟩
  have hy_int : y ∈ interior sᶜ :=
    by_contra fun hy_i ↦ hnot_fr y hyC (frontier_compl s ▸ ⟨subset_closure hys, hy_i⟩)
  rcases hC (interior s) (interior sᶜ) isOpen_interior isOpen_interior hcov
      ⟨x, hxC, hx_int⟩ ⟨y, hyC, hy_int⟩ with ⟨w, -, hw1, hw2⟩
  exact interior_subset hw2 (interior_subset hw1)

private lemma exists_mem_eq_sup' {ι α : Type*} [LinearOrder α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α) : ∃ i ∈ s, s.sup' hs f = f i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simp⟩
  | cons a t hat hne ih =>
    rw [Finset.sup'_cons hne]
    rcases ih with ⟨b, hbt, hb⟩
    rcases le_total (f a) (t.sup' hne f) with hle | hle
    · exact ⟨b, Finset.mem_cons_of_mem hbt, (sup_eq_right.mpr hle).trans hb⟩
    · exact ⟨a, Finset.mem_cons_self a t, sup_eq_left.mpr hle⟩

end Helpers

/-! ### Empty intersections under small shifts -/

section NormedSpaceShifts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In any real normed space $X$, if $\bigcap_{i : \mathrm{Fin}\,k} A_i = \emptyset$, then for
every shift tuple $x : \mathrm{Fin}\,k \to X$, the shifted intersection
$\bigcap_i (A_i + \{x_i\})$ is contained in the union of open balls
$\mathrm{Metric.ball}\,z\,(2 \|x\|)$ over $i : \mathrm{Fin}\,k$ and
$z \in \mathrm{frontier}(A_i)$. -/
theorem iInter_add_singleton_subset_iUnion_ball_frontier
    {k : ℕ} {A : Fin k → Set X} (hinter : (⋂ i, A i) = ∅) (x : Fin k → X) :
    (⋂ i, (A i + {x i})) ⊆ ⋃ (i : Fin k) (z ∈ frontier (A i)), Metric.ball z (2 * ‖x‖) := by
  intro y hy
  have hnot_all : ¬ ∀ i, y ∈ A i := fun hall ↦
    Set.notMem_empty y (hinter ▸ Set.mem_iInter.mpr hall)
  push Not at hnot_all
  rcases hnot_all with ⟨i, hyAi⟩
  have hy_shift : y ∈ A i + {x i} := Set.mem_iInter.mp hy i
  rw [Set.add_singleton, Set.mem_image] at hy_shift
  rcases hy_shift with ⟨a, haAi, haxy⟩
  have hxi_ne : x i ≠ 0 := by
    intro h0
    rw [h0, add_zero] at haxy
    exact hyAi (haxy ▸ haAi)
  have hxi_pos : 0 < ‖x i‖ := norm_pos_iff.mpr hxi_ne
  have hxi_le : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
  let γ : ℝ → X := fun t ↦ a + t • x i
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = y := by simpa [γ] using haxy
  let C : Set X := γ '' Set.Icc (0 : ℝ) 1
  have hC_pre : IsPreconnected C := isPreconnected_Icc.image γ hγ_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hC1 : (C ∩ A i).Nonempty := ⟨a, ⟨0, h0_mem, hγ0⟩, haAi⟩
  have hC2 : (C ∩ (A i)ᶜ).Nonempty := ⟨y, ⟨1, h1_mem, hγ1⟩, hyAi⟩
  rcases isPreconnected_inter_frontier_nonempty hC_pre hC1 hC2 with
    ⟨z, ⟨t₀, ⟨ht0, ht1⟩, rfl⟩, hz_fr⟩
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨γ t₀, hz_fr, ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : y - γ t₀ = (1 - t₀) • x i := by
    dsimp only [γ]
    rw [← haxy, sub_smul, one_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
  have hle1 : (1 - t₀) * ‖x i‖ ≤ ‖x i‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  linarith

/-- Explicit `Finset.sup'` formulation of `iInter_add_singleton_subset_iUnion_ball_frontier` for
nonempty index families (`1 ≤ k`), bounding the ball radius by
$2 \max_{j \in \mathrm{Fin}\,k} \|x_j\|$. -/
theorem iInter_add_singleton_subset_iUnion_ball_frontier_sup'
    {k : ℕ} (hk : 1 ≤ k) {A : Fin k → Set X} (hinter : (⋂ i, A i) = ∅) (x : Fin k → X) :
    (⋂ i, (A i + {x i})) ⊆
      ⋃ (i : Fin k) (z ∈ frontier (A i)),
        Metric.ball z (2 * Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦ ‖x j‖) := by
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hsup : Finset.univ.sup' hne (fun j ↦ ‖x j‖) = ‖x‖ := by
    refine le_antisymm (Finset.sup'_le hne _ fun j _ ↦ norm_le_pi_norm x j) ?_
    refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j ↦
      Finset.le_sup' (fun i ↦ ‖x i‖) (Finset.mem_univ j)
    exact (norm_nonneg (x ⟨0, hk⟩)).trans
      (Finset.le_sup' (fun i ↦ ‖x i‖) (Finset.mem_univ ⟨0, hk⟩))
  simpa only [hsup] using iInter_add_singleton_subset_iUnion_ball_frontier hinter x

end NormedSpaceShifts

/-! ### Isolated boundary points and frontier avoidance under small shifts -/

section IsolatedBoundary

private lemma derivedSet_biUnion_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (f : ι → Set X) :
    derivedSet (⋃ i ∈ s, f i) = ⋃ i ∈ s, derivedSet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [derivedSet, AccPt]
  | insert a t _ ih =>
    have h1 : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext; simp
    have h2 : (⋃ i ∈ insert a t, derivedSet (f i)) =
        derivedSet (f a) ∪ ⋃ i ∈ t, derivedSet (f i) := by ext; simp
    rw [h1, h2, derivedSet_union, ih]

private lemma frontier_biInter_subset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (I : Finset ι) (s : ι → Set X) :
    frontier (⋂ i ∈ I, s i) ⊆ ⋃ i ∈ I, frontier (s i) := by
  have h : (⋂ i ∈ I, s i)ᶜ = ⋃ i ∈ I, (s i)ᶜ := by ext; simp
  calc frontier (⋂ i ∈ I, s i)
      = frontier (⋂ i ∈ I, s i)ᶜ := (frontier_compl _).symm
    _ = frontier (⋃ i ∈ I, (s i)ᶜ) := by rw [h]
    _ ⊆ ⋃ i ∈ I, frontier (s i)ᶜ := I.frontier_biUnion_subset fun i ↦ (s i)ᶜ
    _ = ⋃ i ∈ I, frontier (s i) := by simp_rw [frontier_compl]

/-- For any finite family $A : \mathrm{Fin}\,k \to \mathrm{Set}\,\mathbb{R}$ such that each
$\mathrm{frontier}(A_i)$ has empty derived set, and for every $z \in \mathbb{R}$, there exists
$\varepsilon > 0$ such that $z \notin \mathrm{frontier}(\bigcap_i (A_i + \{x_i\}))$ whenever every
coordinate $x_i$ satisfies $x_i \neq 0$ and $|x_i| < \varepsilon$. -/
theorem not_mem_frontier_iInter_add_singleton_of_derivedSet_frontier_eq_empty
    {k : ℕ} {A : Fin k → Set ℝ}
    (hiso_bd : ∀ i, derivedSet (frontier (A i)) = ∅) (z : ℝ) :
    ∃ ε > 0, ∀ x : Fin k → ℝ, (∀ i, x i ≠ 0) → (∀ i, |x i| < ε) →
      z ∉ frontier (⋂ i, (A i + {x i})) := by
  let T : Set ℝ := ⋃ i ∈ (Finset.univ : Finset (Fin k)), frontier (A i)
  have hT_der : derivedSet T = ∅ := by
    rw [derivedSet_biUnion_finset]
    simp [hiso_bd]
  have hz_not : ¬ AccPt z (𝓟 T) := by
    rw [← mem_derivedSet, hT_der]
    exact Set.notMem_empty z
  rw [accPt_iff_nhds] at hz_not
  push Not at hz_not
  rcases hz_not with ⟨U, hU_nhds, hU_eq⟩
  rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨ε, hε, hballU⟩
  refine ⟨ε, hε, fun x hx_ne hx_lt hz_fr ↦ ?_⟩
  have h_eq : (⋂ i, (A i + {x i})) = ⋂ i ∈ (Finset.univ : Finset (Fin k)), (A i + {x i}) := by
    simp
  rw [h_eq] at hz_fr
  have hz_union := frontier_biInter_subset Finset.univ (fun i ↦ A i + {x i}) hz_fr
  rcases Set.mem_iUnion₂.mp hz_union with ⟨i, -, hz_fr_i⟩
  have hfr_shift : frontier (A i + {x i}) = frontier (A i) + {x i} := by
    rw [Set.add_singleton, Set.add_singleton]
    exact ((Homeomorph.addRight (x i)).image_frontier (A i)).symm
  rw [hfr_shift, mem_add_singleton_iff] at hz_fr_i
  have hmemT : z - x i ∈ T := Set.mem_biUnion (Finset.mem_univ i) hz_fr_i
  have hmemBall : z - x i ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg]
    exact hx_lt i
  have heq : z - x i = z := hU_eq (z - x i) ⟨hballU hmemBall, hmemT⟩
  exact hx_ne i (by linarith)

end IsolatedBoundary

/-! ### Connected-component shift formula and intersection meagreness -/

section ConnectedComponentShifts

/-- If $U \subseteq \mathbb{R}$ is open, $q \in U$, and the connected component
$\mathrm{connectedComponentIn}\,U\,q$ is bounded below with infimum $a$, then $a < q$,
$(a, q] \subseteq U$, and $a \notin U$. -/
theorem sInf_connectedComponentIn_lt_and_Ioc_subset_and_notMem
    {U : Set ℝ} (hU : IsOpen U) {q : ℝ} (hq : q ∈ U)
    (hbdd : BddBelow (connectedComponentIn U q)) :
    sInf (connectedComponentIn U q) < q ∧
      Set.Ioc (sInf (connectedComponentIn U q)) q ⊆ U ∧
      sInf (connectedComponentIn U q) ∉ U := by
  set C := connectedComponentIn U q
  set a := sInf C
  have hqC : q ∈ C := mem_connectedComponentIn hq
  have hC_ne : C.Nonempty := ⟨q, hqC⟩
  have hC_ord : C.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  obtain ⟨r, hr, hballq⟩ := Metric.isOpen_iff.mp hU q hq
  have hIoo_sub : Set.Ioo (q - r) (q + r) ⊆ C := by
    refine isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, by linarith⟩ ?_
    rwa [Real.ball_eq_Ioo] at hballq
  have ha_lt_q : a < q := by
    have hmem : q - r / 2 ∈ C := hIoo_sub ⟨by linarith, by linarith⟩
    exact (csInf_le hbdd hmem).trans_lt (by linarith)
  have hIoc_sub : Set.Ioc a q ⊆ U := by
    rintro z ⟨haz, hzq⟩
    rcases (csInf_lt_iff hbdd hC_ne).mp haz with ⟨y, hyC, hyz⟩
    exact connectedComponentIn_subset U q (hC_ord.out hyC hqC ⟨hyz.le, hzq⟩)
  have ha_notMem : a ∉ U := by
    intro haU
    obtain ⟨s, hs, hballa⟩ := Metric.isOpen_iff.mp hU a haU
    rw [Real.ball_eq_Ioo] at hballa
    rcases (csInf_lt_iff hbdd hC_ne).mp (show a < a + s by linarith) with ⟨y, hyC, hya⟩
    have hay : a ≤ y := csInf_le hbdd hyC
    have hy_in : y ∈ Set.Ioo (a - s) (a + s) := ⟨by linarith, hya⟩
    have hpre : IsPreconnected (Set.Ioo (a - s) (a + s) ∪ C) :=
      isPreconnected_Ioo.union y hy_in hyC isPreconnected_connectedComponentIn
    have hunion_sub : Set.Ioo (a - s) (a + s) ∪ C ⊆ C :=
      hpre.subset_connectedComponentIn (Or.inr hqC)
        (Set.union_subset hballa (connectedComponentIn_subset U q))
    have hleft : a - s / 2 ∈ C := hunion_sub (Or.inl ⟨by linarith, by linarith⟩)
    linarith [csInf_le hbdd hleft]
  exact ⟨ha_lt_q, hIoc_sub, ha_notMem⟩

/-- Local left-endpoint shift formula: if $A_1, \dots, A_k \subseteq \mathbb{R}$ are open,
$a < q$, $(a, q] \subseteq \bigcap_i A_i$, and $a \notin \bigcap_i A_i$, then the index set
$I = \{i \mid a \notin A_i\}$ is nonempty and there exists $\delta \in (0, q - a)$ such that
whenever $|x_i| < \delta / 2$ for all $i$, setting $m = \max_{i \in I} x_i$, one has
$(a + m, q] \subseteq \bigcap_i (A_i + \{x_i\})$, $a + m \notin \bigcap_i (A_i + \{x_i\})$, and the
connected component of $q$ in $\bigcap_i (A_i + \{x_i\})$ is bounded below with infimum $a + m$. -/
theorem exists_sInf_connectedComponentIn_iInter_add_singleton_eq
    {k : ℕ} {A : Fin k → Set ℝ} (hopen : ∀ i, IsOpen (A i))
    {a q : ℝ} (haq : a < q) (hsub : Set.Ioc a q ⊆ ⋂ i, A i) (ha : a ∉ ⋂ i, A i) :
    ∃ (I : Finset (Fin k)) (hI : I.Nonempty) (δ : ℝ),
      (∀ i, i ∈ I ↔ a ∉ A i) ∧ 0 < δ ∧ δ < q - a ∧
      ∀ x : Fin k → ℝ, (∀ i, |x i| < δ / 2) →
        let m := I.sup' hI x
        Set.Ioc (a + m) q ⊆ ⋂ i, (A i + {x i}) ∧
        a + m ∉ ⋂ i, (A i + {x i}) ∧
        BddBelow (connectedComponentIn (⋂ i, (A i + {x i})) q) ∧
        sInf (connectedComponentIn (⋂ i, (A i + {x i})) q) = a + m := by
  classical
  let I : Finset (Fin k) := Finset.univ.filter fun i ↦ a ∉ A i
  have hI_mem : ∀ i, i ∈ I ↔ a ∉ A i := fun i ↦ by simp [I]
  have hI : I.Nonempty := by
    rw [Set.mem_iInter, not_forall] at ha
    rcases ha with ⟨i₀, hi₀⟩
    exact ⟨i₀, (hI_mem i₀).mpr hi₀⟩
  have hqA : ∀ i, q ∈ A i := fun i ↦
    Set.mem_iInter.mp (hsub ⟨haq, le_refl q⟩) i
  have hex_s : ∀ i, ∃ s > 0, Metric.ball q s ⊆ A i := fun i ↦
    Metric.isOpen_iff.mp (hopen i) q (hqA i)
  choose s hs_pos hs_ball using hex_s
  have hex_r : ∀ i, ∃ r > 0, a ∈ A i → Metric.ball a r ⊆ A i := fun i ↦ by
    by_cases hai : a ∈ A i
    · rcases Metric.isOpen_iff.mp (hopen i) a hai with ⟨r, hr, hrb⟩
      exact ⟨r, hr, fun _ ↦ hrb⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hai h)⟩
  choose r hr_pos hr_ball using hex_r
  let S : Finset ℝ :=
    insert ((q - a) / 2) (Finset.univ.image s ∪ Finset.univ.image r)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S.min' hS_ne
  have hδ_pos : 0 < δ := by
    have hδS : δ ∈ S := S.min'_mem hS_ne
    rcases Finset.mem_insert.mp hδS with h_eq | hvu
    · linarith
    · rcases Finset.mem_union.mp hvu with hvs | hvr
      · rcases Finset.mem_image.mp hvs with ⟨i, -, h_eq⟩
        linarith [hs_pos i]
      · rcases Finset.mem_image.mp hvr with ⟨i, -, h_eq⟩
        linarith [hr_pos i]
  have hδ_le_half : δ ≤ (q - a) / 2 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
  have hδ_lt_qa : δ < q - a := by linarith
  have hδ_le_s : ∀ i, δ ≤ s i := fun i ↦
    Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_univ i))))
  have hδ_le_r : ∀ i, δ ≤ r i := fun i ↦
    Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ i))))
  have hIoo_right : ∀ i, Set.Ioo a (q + δ) ⊆ A i := fun i y ⟨hay, hyq⟩ ↦ by
    rcases le_or_gt y q with hy_le | hq_lt
    · exact Set.mem_iInter.mp (hsub ⟨hay, hy_le⟩) i
    · apply hs_ball i
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hδ_le_s i, hs_pos i], by linarith [hδ_le_s i]⟩
  have hIoo_both : ∀ i, a ∈ A i → Set.Ioo (a - δ) (q + δ) ⊆ A i := fun i hai y ⟨hlo, hhi⟩ ↦ by
    rcases le_or_gt y a with hy_le | ha_lt
    · apply hr_ball i hai
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hδ_le_r i], by linarith [hr_pos i]⟩
    · exact hIoo_right i ⟨ha_lt, hhi⟩
  refine ⟨I, hI, δ, hI_mem, hδ_pos, hδ_lt_qa, fun x hx ↦ ?_⟩
  set m := I.sup' hI x with hm_def
  rcases exists_mem_eq_sup' hI x with ⟨i₀, hi₀I, hm_eq⟩
  rw [← hm_def] at hm_eq
  have hm_abs : |m| < δ / 2 := by rw [hm_eq]; exact hx i₀
  have hm_bounds : -(δ / 2) < m ∧ m < δ / 2 := abs_lt.mp hm_abs
  have ham_lt_q : a + m < q := by linarith
  let V : Set ℝ := ⋂ i, (A i + {x i})
  have hIoo_V : Set.Ioo (a + m) (q + δ / 2) ⊆ V := by
    rintro y ⟨hy_lo, hy_hi⟩
    refine Set.mem_iInter.mpr fun i ↦ mem_add_singleton_iff.mpr ?_
    have hxi_bounds : -(δ / 2) < x i ∧ x i < δ / 2 := abs_lt.mp (hx i)
    by_cases hai : a ∈ A i
    · exact hIoo_both i hai ⟨by linarith, by linarith⟩
    · have hiI : i ∈ I := (hI_mem i).mpr hai
      have hxi_le_m : x i ≤ m := Finset.le_sup' x hiI
      exact hIoo_right i ⟨by linarith, by linarith⟩
  have hIoc_V : Set.Ioc (a + m) q ⊆ V := fun y ⟨h1, h2⟩ ↦ hIoo_V ⟨h1, by linarith⟩
  have ham_notMem : a + m ∉ V := by
    intro hmem
    have hi₀_mem := mem_add_singleton_iff.mp (Set.mem_iInter.mp hmem i₀)
    rw [hm_eq, add_sub_cancel_right] at hi₀_mem
    exact ((hI_mem i₀).mp hi₀I) hi₀_mem
  have hqV : q ∈ V := hIoc_V ⟨ham_lt_q, le_refl q⟩
  set C := connectedComponentIn V q
  have hIoo_C : Set.Ioo (a + m) (q + δ / 2) ⊆ C :=
    isPreconnected_Ioo.subset_connectedComponentIn ⟨ham_lt_q, by linarith⟩ hIoo_V
  have hC_lb : a + m ∈ lowerBounds C := by
    intro w hwC
    by_contra! hw_lt
    have ham_in_C : a + m ∈ C :=
      isPreconnected_connectedComponentIn.ordConnected.out hwC (mem_connectedComponentIn hqV)
        ⟨hw_lt.le, ham_lt_q.le⟩
    exact ham_notMem (connectedComponentIn_subset V q ham_in_C)
  have hC_bdd : BddBelow C := ⟨a + m, hC_lb⟩
  have hsInf_eq : sInf C = a + m := by
    refine le_antisymm ?_ (le_csInf ⟨q, mem_connectedComponentIn hqV⟩ hC_lb)
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    let z := min ((a + m + b) / 2) q
    have hzC : z ∈ C := hIoo_C ⟨lt_min (by linarith) ham_lt_q,
      (min_le_right _ _).trans_lt (by linarith)⟩
    exact (csInf_le hC_bdd hzC).trans (min_le_left _ _ |>.trans (by linarith))
  exact ⟨hIoc_V, ham_notMem, hC_bdd, hsInf_eq⟩

private lemma isRegularOpen_iInter_fin {X : Type*} [TopologicalSpace X] {k : ℕ}
    {O : Fin k → Set X} (hO : ∀ i, IsRegularOpen (O i)) :
    IsRegularOpen (⋂ i, O i) := by
  simpa using isRegularOpen_biInter_finset (Finset.univ : Finset (Fin k)) fun i _ ↦ hO i

private lemma isRegularOpen_image_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set X} (hs : IsRegularOpen s) :
    IsRegularOpen (e '' s) := by
  rw [isRegularOpen_iff_isOpen_and_interior_closure_subset]
  refine ⟨e.isOpenMap s hs.isOpen, ?_⟩
  rw [← e.image_closure, ← e.image_interior, hs.interior_closure]

private lemma eventuallyEqSet_biInter_finset {X ι : Type*} [TopologicalSpace X] (I : Finset ι)
    {f g : ι → Set X} (h : ∀ i ∈ I, f i =ᵇ g i) :
    (⋂ i ∈ I, f i) =ᵇ (⋂ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    have h1 : (⋂ i ∈ insert a t, f i) = f a ∩ ⋂ i ∈ t, f i := by ext; simp
    have h2 : (⋂ i ∈ insert a t, g i) = g a ∩ ⋂ i ∈ t, g i := by ext; simp
    rw [h1, h2]
    exact (h a (Finset.mem_insert_self a t)).inter
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eventuallyEqSet_biUnion_finset {X ι : Type*} [TopologicalSpace X] (I : Finset ι)
    {f g : ι → Set X} (h : ∀ i ∈ I, f i =ᵇ g i) :
    (⋃ i ∈ I, f i) =ᵇ (⋃ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a t _ ih =>
    have h1 : (⋃ i ∈ insert a t, f i) = f a ∪ ⋃ i ∈ t, f i := by ext; simp
    have h2 : (⋃ i ∈ insert a t, g i) = g a ∪ ⋃ i ∈ t, g i := by ext; simp
    rw [h1, h2]
    exact (h a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma isMeagre_congr_residualEq {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s =ᵇ t) : IsMeagre s ↔ IsMeagre t := by
  rw [IsMeagre, IsMeagre]
  exact ⟨fun hs ↦ Filter.mem_of_superset (Filter.inter_mem hs (Filter.eventuallyEqSet_iff.mp h))
      fun x ⟨hxs, hiff⟩ hxt ↦ hxs (hiff.mpr hxt),
    fun ht ↦ Filter.mem_of_superset (Filter.inter_mem ht (Filter.eventuallyEqSet_iff.mp h))
      fun x ⟨hxt, hiff⟩ hxs ↦ hxt (hiff.mp hxs)⟩

private lemma eventually_forall_abs_lt_of_tendsto_zero {p : ℕ} {x : ℕ → Fin p → ℝ}
    (hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in Filter.atTop, ∀ i : Fin p, |x n i| < r := by
  rw [tendsto_pi_nhds] at hx_lim
  refine Filter.eventually_all.mpr fun i ↦ ?_
  filter_upwards [(hx_lim i).eventually (Metric.ball_mem_nhds 0 hr)] with n hn
  simpa [Real.dist_eq] using hn

private lemma false_of_forall_iInter_add_singleton_eq
    {k : ℕ} {O : Fin k → Set ℝ} (hO : ∀ i, IsOpen (O i))
    {q : ℝ} (hq : q ∈ ⋂ i, O i)
    (hbdd : BddBelow (connectedComponentIn (⋂ i, O i) q))
    {x : ℕ → Fin k → ℝ} (hx_ne : ∀ n i, x n i ≠ 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0))
    (heq : ∀ n, (⋂ i, (O i + {x n i})) = ⋂ i, O i) : False := by
  set U := ⋂ i, O i
  set a := sInf (connectedComponentIn U q)
  obtain ⟨haq, hIoc, ha_notMem⟩ :=
    sInf_connectedComponentIn_lt_and_Ioc_subset_and_notMem (isOpen_iInter_of_finite hO) hq hbdd
  obtain ⟨I, hI, δ, -, hδ_pos, -, hshift⟩ :=
    exists_sInf_connectedComponentIn_iInter_add_singleton_eq hO haq hIoc ha_notMem
  obtain ⟨n, hn⟩ :=
    (eventually_forall_abs_lt_of_tendsto_zero hx_lim (half_pos hδ_pos)).exists
  obtain ⟨-, -, -, hsInf_n⟩ := hshift (x n) hn
  rw [heq n] at hsInf_n
  have hm_zero : I.sup' hI (x n) = 0 := by linarith
  rcases exists_mem_eq_sup' hI (x n) with ⟨i₁, -, hi₁_eq⟩
  exact hx_ne n i₁ (hi₁_eq ▸ hm_zero)

/-- Let $k \ge 1$ and let $A_1, \dots, A_k \subseteq \mathbb{R}$ be Baire-measurable subsets none
of which is comeagre (`¬ IsMeagre (A i)ᶜ`). If there exists a sequence
$x : \mathbb{N} \to \mathrm{Fin}\,k \to \mathbb{R}$ with $x_{n,i} \neq 0$ for all $n, i$,
$x_n \to 0$, and $\bigcap_i (A_i + \{x_{n,i}\}) =_b \bigcap_i A_i$ for every $n$, then
$\bigcap_i A_i$ is meagre in $\mathbb{R}$. -/
theorem isMeagre_iInter_of_tendsto_zero_iInter_add_singleton_residualEq
    {k : ℕ} (hk : 1 ≤ k) {A : Fin k → Set ℝ}
    (hBaire : ∀ i, BaireMeasurableSet (A i))
    (hnotC : ∀ i, ¬ IsMeagre (A i)ᶜ)
    {x : ℕ → Fin k → ℝ}
    (hx_ne : ∀ n i, x n i ≠ 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0))
    (hsim : ∀ n, (⋂ i, (A i + {x n i})) =ᵇ (⋂ i, A i)) :
    IsMeagre (⋂ i, A i) := by
  let O : Fin k → Set ℝ := fun i ↦ ((hBaire i).regularOpenRep : Set ℝ)
  have hO_reg : ∀ i, IsRegularOpen (O i) := fun i ↦ (hBaire i).regularOpenRep.isRegularOpen
  have hAO : ∀ i, A i =ᵇ O i := fun i ↦ (hBaire i).residualEq_regularOpenRep
  let U : Set ℝ := ⋂ i, O i
  have hAU : (⋂ i, A i) =ᵇ U := by
    simpa using eventuallyEqSet_biInter_finset (Finset.univ : Finset (Fin k))
      fun i _ ↦ hAO i
  rw [isMeagre_congr_residualEq hAU]
  by_contra hU_not_meagre
  have hU_reg : IsRegularOpen U := isRegularOpen_iInter_fin hO_reg
  have hUn_eq : ∀ n, (⋂ i, (O i + {x n i})) = U := by
    intro n
    have hAn : (⋂ i, (A i + {x n i})) =ᵇ (⋂ i, (O i + {x n i})) := by
      refine (by simp : (⋂ i, (A i + {x n i})) =
        ⋂ i ∈ (Finset.univ : Finset (Fin k)), (A i + {x n i})) ▸
        (by simp : (⋂ i, (O i + {x n i})) =
        ⋂ i ∈ (Finset.univ : Finset (Fin k)), (O i + {x n i})) ▸
        eventuallyEqSet_biInter_finset Finset.univ fun i _ ↦ ?_
      rw [Set.add_singleton, Set.add_singleton]
      exact (residualEq_image_add_right_iff (x n i)).mpr (hAO i)
    have hUn_reg : IsRegularOpen (⋂ i, (O i + {x n i})) :=
      isRegularOpen_iInter_fin fun i ↦ by
        rw [Set.add_singleton]
        exact isRegularOpen_image_homeomorph (Homeomorph.addRight (x n i)) (hO_reg i)
    exact (hUn_reg.residualEq_iff_eq hU_reg).mp (hAn.symm.trans ((hsim n).trans hAU))
  have hU_ne : U.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty] at h_emp
    exact hU_not_meagre (h_emp ▸ IsMeagre.empty)
  have hU_ne_univ : U ≠ Set.univ := by
    intro h_univ
    let i₀ : Fin k := ⟨0, hk⟩
    have hO_univ : O i₀ = Set.univ :=
      Set.eq_univ_of_univ_subset (h_univ ▸ Set.iInter_subset O i₀)
    have hAi_compl : (A i₀)ᶜ =ᵇ (∅ : Set ℝ) := by
      simpa [hO_univ] using (hAO i₀).compl
    exact hnotC i₀ ((isMeagre_congr_residualEq hAi_compl).mpr IsMeagre.empty)
  rcases hU_ne with ⟨q, hqU⟩
  rcases Set.nonempty_compl.mpr hU_ne_univ with ⟨p, hpU⟩
  have hp_ne_q : p ≠ q := fun h ↦ hpU (h ▸ hqU)
  rcases lt_or_gt_of_ne hp_ne_q with hpq | hqp
  · have hbdd : BddBelow (connectedComponentIn U q) := by
      refine ⟨p, fun w hwC ↦ ?_⟩
      by_contra! hwp
      have hpC : p ∈ connectedComponentIn U q :=
        isPreconnected_connectedComponentIn.ordConnected.out hwC
          (mem_connectedComponentIn hqU) ⟨hwp.le, hpq.le⟩
      exact hpU (connectedComponentIn_subset U q hpC)
    exact false_of_forall_iInter_add_singleton_eq (fun i ↦ (hO_reg i).isOpen) hqU hbdd
      hx_ne hx_lim hUn_eq
  · let O' : Fin k → Set ℝ := fun i ↦ -O i
    have hO'_open : ∀ i, IsOpen (O' i) := fun i ↦ (hO_reg i).isOpen.neg
    have hq' : -q ∈ ⋂ i, O' i :=
      Set.mem_iInter.mpr fun i ↦ Set.neg_mem_neg.mpr (Set.mem_iInter.mp hqU i)
    have hp' : -p ∉ ⋂ i, O' i := fun h ↦
      hpU (Set.mem_iInter.mpr fun i ↦ Set.neg_mem_neg.mp (Set.mem_iInter.mp h i))
    have hbdd' : BddBelow (connectedComponentIn (⋂ i, O' i) (-q)) := by
      refine ⟨-p, fun w hwC ↦ ?_⟩
      by_contra! hwp
      have hpC : -p ∈ connectedComponentIn (⋂ i, O' i) (-q) :=
        isPreconnected_connectedComponentIn.ordConnected.out hwC
          (mem_connectedComponentIn hq') ⟨hwp.le, (neg_lt_neg hqp).le⟩
      exact hp' (connectedComponentIn_subset _ (-q) hpC)
    let x' : ℕ → Fin k → ℝ := fun n ↦ -x n
    have hx'_ne : ∀ n i, x' n i ≠ 0 := fun n i ↦ neg_ne_zero.mpr (hx_ne n i)
    have hx'_lim : Filter.Tendsto x' Filter.atTop (𝓝 0) := by
      simpa only [neg_zero] using hx_lim.neg
    have hUn'_eq : ∀ n, (⋂ i, (O' i + {x' n i})) = ⋂ i, O' i := by
      intro n
      ext y
      simp only [Set.mem_iInter, mem_add_singleton_iff, O', x', Pi.neg_apply, Set.mem_neg,
        sub_neg_eq_add]
      have hmem := Set.ext_iff.mp (hUn_eq n) (-y)
      simp only [Set.mem_iInter, mem_add_singleton_iff, U] at hmem
      have h_neg : ∀ i, -(y + x n i) = -y - x n i := fun i ↦ by ring
      simp_rw [h_neg]
      exact hmem
    exact false_of_forall_iInter_add_singleton_eq hO'_open hq' hbdd' hx'_ne hx'_lim hUn'_eq

end ConnectedComponentShifts

/-! ### Meagre-or-comeagre dichotomy for unions of block intersections -/

section BlockIntersections

private lemma isMeagre_frontier_of_derivedSet_eq_empty {s : Set ℝ}
    (h : derivedSet (frontier s) = ∅) : IsMeagre (frontier s) := by
  refine IsNowhereDense.isMeagre ?_
  rw [isClosed_frontier.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hy_acc : y ∈ derivedSet (frontier s) := by
    rw [mem_derivedSet, accPt_iff_nhds]
    intro W hW
    obtain ⟨δ, hδ, hWball⟩ := Metric.mem_nhds_iff.mp hW
    let t := min (r / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ)
    refine ⟨y + t, ⟨hWball ?_, interior_subset (hball ?_)⟩, by linarith⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
  rw [h] at hy_acc
  exact hy_acc

private lemma residualEq_interior_closure_of_isMeagre_frontier {X : Type*} [TopologicalSpace X]
    {s : Set X} (hfr : IsMeagre (frontier s)) :
    s =ᵇ interior (closure s) := by
  have hsub : s ∆ interior (closure s) ⊆ frontier s := by
    rintro x (⟨hxs, hx_nint⟩ | ⟨hx_int, hx_ns⟩)
    · exact ⟨subset_closure hxs, fun h ↦ hx_nint (interior_mono subset_closure h)⟩
    · exact ⟨interior_subset hx_int, fun h ↦ hx_ns (interior_subset h)⟩
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [hfr.mono hsub] with x hx
  by_contra hiff
  apply hx
  rw [Set.mem_symmDiff]
  tauto

/-- Let $A_1, \dots, A_p \subseteq \mathbb{R}$ satisfy $\mathrm{derivedSet}(\mathrm{frontier}(A_i))
= \emptyset$ for every $i$, and let $P_1, \dots, P_q \subseteq \mathrm{Fin}\,p$ be finite index
blocks. If there exists a sequence $x : \mathbb{N} \to \mathrm{Fin}\,p \to \mathbb{R}$ with
$x_{n,i} \neq 0$ for all $n, i$, $x_n \to 0$, and
$\bigcup_j \bigcap_{i \in P_j} (A_i + \{x_{n,i}\}) =_b \bigcup_j \bigcap_{i \in P_j} A_i$ for
every $n$, then $\bigcup_j \bigcap_{i \in P_j} A_i$ is either meagre or comeagre in
$\mathbb{R}$. -/
theorem isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero
    {p q : ℕ} {A : Fin p → Set ℝ} {P : Fin q → Finset (Fin p)} {x : ℕ → Fin p → ℝ}
    (hiso_bd : ∀ i, derivedSet (frontier (A i)) = ∅)
    (hx_ne : ∀ n i, x n i ≠ 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0))
    (hsim : ∀ n, (⋃ j, ⋂ i ∈ P j, (A i + {x n i})) =ᵇ (⋃ j, ⋂ i ∈ P j, A i)) :
    IsMeagre (⋃ j, ⋂ i ∈ P j, A i) ∨ (⋃ j, ⋂ i ∈ P j, A i) ∈ residual ℝ := by
  let O : Fin p → Set ℝ := fun i ↦ interior (closure (A i))
  have hO_open : ∀ i, IsOpen (O i) := fun _ ↦ isOpen_interior
  have hAO : ∀ i, A i =ᵇ O i := fun i ↦
    residualEq_interior_closure_of_isMeagre_frontier
      (isMeagre_frontier_of_derivedSet_eq_empty (hiso_bd i))
  have hO_bd : ∀ i, derivedSet (frontier (O i)) = ∅ := fun i ↦
    Set.eq_empty_of_subset_empty
      (hiso_bd i ▸ derivedSet_mono _ _ (frontier_interior_subset.trans frontier_closure_subset))
  let U : Set ℝ := ⋃ j, ⋂ i ∈ P j, O i
  have hAU : (⋃ j, ⋂ i ∈ P j, A i) =ᵇ U := by
    have h1 : (⋃ j, ⋂ i ∈ P j, A i) =
      ⋃ j ∈ (Finset.univ : Finset (Fin q)), ⋂ i ∈ P j, A i := by simp
    have h2 : U = ⋃ j ∈ (Finset.univ : Finset (Fin q)), ⋂ i ∈ P j, O i := by simp [U]
    rw [h1, h2]
    exact eventuallyEqSet_biUnion_finset Finset.univ fun j _ ↦
      eventuallyEqSet_biInter_finset (P j) fun i _ ↦ hAO i
  by_cases hU_meagre : IsMeagre U
  · exact Or.inl ((isMeagre_congr_residualEq hAU).mpr hU_meagre)
  by_cases hU_res : U ∈ residual ℝ
  · refine Or.inr ?_
    filter_upwards [hU_res, Filter.eventuallyEqSet_iff.mp hAU] with z hzU hziff
    exact hziff.mpr hzU
  exfalso
  have hU_open : IsOpen U :=
    isOpen_iUnion fun j ↦ isOpen_biInter_finset fun i _ ↦ hO_open i
  have hU_ne : U.Nonempty := by
    by_contra h_emp
    rw [Set.not_nonempty_iff_eq_empty] at h_emp
    exact hU_meagre (h_emp ▸ IsMeagre.empty)
  have hU_not_dense : ¬ Dense U := fun hd ↦ hU_res (residual_of_dense_open hU_open hd)
  have hclU_ne_univ : closure U ≠ Set.univ :=
    fun hcl ↦ hU_not_dense (dense_iff_closure_eq.mpr hcl)
  obtain ⟨a, ha_fr_cl⟩ : (frontier (closure U)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hU_ne.closure, hclU_ne_univ⟩
  rw [isClosed_closure.frontier_eq] at ha_fr_cl
  rcases ha_fr_cl with ⟨ha_clU, ha_not_int_clU⟩
  let V : ℕ → Fin q → Set ℝ := fun n j ↦ ⋂ i ∈ P j, (O i + {x n i})
  have hV_open : ∀ n j, IsOpen (V n j) := fun n j ↦
    isOpen_biInter_finset fun i _ ↦ by
      rw [Set.add_singleton]
      exact (Homeomorph.addRight (x n i)).isOpenMap _ (hO_open i)
  have hVn_res : ∀ n, (⋃ j, V n j) =ᵇ U := by
    intro n
    have hAn : (⋃ j, ⋂ i ∈ P j, (A i + {x n i})) =ᵇ (⋃ j, V n j) := by
      have h1 : (⋃ j, ⋂ i ∈ P j, (A i + {x n i})) =
        ⋃ j ∈ (Finset.univ : Finset (Fin q)), ⋂ i ∈ P j, (A i + {x n i}) := by simp
      have h2 : (⋃ j, V n j) = ⋃ j ∈ (Finset.univ : Finset (Fin q)), V n j := by simp
      rw [h1, h2]
      refine eventuallyEqSet_biUnion_finset Finset.univ fun j _ ↦
        eventuallyEqSet_biInter_finset (P j) fun i _ ↦ ?_
      rw [Set.add_singleton, Set.add_singleton]
      exact (residualEq_image_add_right_iff (x n i)).mpr (hAO i)
    exact hAn.symm.trans ((hsim n).trans hAU)
  have hcl_eq : ∀ n, closure (⋃ j, V n j) = closure U := fun n ↦ by
    rw [← (isOpen_iUnion (hV_open n)).meagreSupport_eq_closure, ← hU_open.meagreSupport_eq_closure]
    exact meagreSupport_congr (hVn_res n)
  have ha_not_V : ∀ n j, a ∉ V n j := fun n j haV ↦ by
    have hsub_int : V n j ⊆ interior (closure U) := by
      rw [← hcl_eq n]
      exact interior_maximal ((Set.subset_iUnion (V n) j).trans subset_closure) (hV_open n j)
    exact ha_not_int_clU (hsub_int haV)
  have hex_eps : ∀ j : Fin q, ∃ ε > 0, ∀ n, (∀ i, |x n i| < ε) → a ∉ frontier (V n j) := by
    intro j
    let e : Fin (P j).card ≃ {i // i ∈ P j} := (P j).equivFin.symm
    obtain ⟨ε, hε, hfr⟩ :=
      not_mem_frontier_iInter_add_singleton_of_derivedSet_frontier_eq_empty
        (A := fun r ↦ O (e r)) (fun r ↦ hO_bd (e r)) a
    refine ⟨ε, hε, fun n hlt ↦ ?_⟩
    have hV_reindex : V n j = ⋂ r : Fin (P j).card, (O (e r) + {x n (e r)}) := by
      ext z
      simp only [V, Set.mem_iInter]
      exact ⟨fun h r ↦ h (e r).1 (e r).2, fun h i hi ↦ by
        simpa [e.apply_symm_apply] using h (e.symm ⟨i, hi⟩)⟩
    rw [hV_reindex]
    exact hfr (fun r ↦ x n (e r)) (fun r ↦ hx_ne n (e r)) (fun r ↦ hlt (e r))
  choose ε hε_pos hε_fr using hex_eps
  have hev : ∀ᶠ n in Filter.atTop, ∀ j : Fin q, ∀ i : Fin p, |x n i| < ε j :=
    Filter.eventually_all.mpr fun j ↦ eventually_forall_abs_lt_of_tendsto_zero hx_lim (hε_pos j)
  rcases hev.exists with ⟨n, hn⟩
  have ha_clVn : a ∈ closure (⋃ j, V n j) := (hcl_eq n).symm ▸ ha_clU
  rw [closure_iUnion_of_finite] at ha_clVn
  rcases Set.mem_iUnion.mp ha_clVn with ⟨j, ha_clVnj⟩
  have ha_frVnj : a ∈ frontier (V n j) := by
    rw [(hV_open n j).frontier_eq]
    exact ⟨ha_clVnj, ha_not_V n j⟩
  exact hε_fr j n (hn j) ha_frVnj

/-- Specialization of `isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero` to a finite
partition `P : Finpartition (Finset.univ : Finset (Fin p))` of `{1, ..., p}` into nonempty
pairwise-disjoint blocks: if each $\mathrm{frontier}(A_i)$ has empty derived set and
$\bigcup_{B \in P.\mathrm{parts}} \bigcap_{i \in B} (A_i + \{x_{n,i}\}) =_b
\bigcup_{B \in P.\mathrm{parts}} \bigcap_{i \in B} A_i$ along a sequence $x_n \to 0$ with
$x_{n,i} \neq 0$ for all $n, i$, then $\bigcup_{B \in P.\mathrm{parts}} \bigcap_{i \in B} A_i$ is
either meagre or comeagre in $\mathbb{R}$. -/
theorem isMeagre_or_mem_residual_biUnion_finpartition_of_tendsto_zero
    {p : ℕ} {A : Fin p → Set ℝ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {x : ℕ → Fin p → ℝ}
    (hiso_bd : ∀ i, derivedSet (frontier (A i)) = ∅)
    (hx_ne : ∀ n i, x n i ≠ 0)
    (hx_lim : Filter.Tendsto x Filter.atTop (𝓝 0))
    (hsim : ∀ n, (⋃ B ∈ P.parts, ⋂ i ∈ B, (A i + {x n i})) =ᵇ
      (⋃ B ∈ P.parts, ⋂ i ∈ B, A i)) :
    IsMeagre (⋃ B ∈ P.parts, ⋂ i ∈ B, A i) ∨
      (⋃ B ∈ P.parts, ⋂ i ∈ B, A i) ∈ residual ℝ := by
  let e : Fin P.parts.card ≃ {B // B ∈ P.parts} := P.parts.equivFin.symm
  let P' : Fin P.parts.card → Finset (Fin p) := fun j ↦ (e j).1
  have hrew : ∀ S : Fin p → Set ℝ,
      (⋃ B ∈ P.parts, ⋂ i ∈ B, S i) = ⋃ j, ⋂ i ∈ P' j, S i := fun S ↦ by
    ext z
    simp only [Set.mem_iUnion, P']
    exact ⟨fun ⟨B, hB, hz⟩ ↦ ⟨e.symm ⟨B, hB⟩, by simpa [e.apply_symm_apply] using hz⟩,
      fun ⟨j, hz⟩ ↦ ⟨(e j).1, (e j).2, hz⟩⟩
  rw [hrew A]
  refine isMeagre_or_mem_residual_iUnion_biInter_of_tendsto_zero hiso_bd hx_ne hx_lim fun n ↦ ?_
  rw [← hrew fun i ↦ A i + {x n i}, ← hrew A]
  exact hsim n

end BlockIntersections

end Papers.arxiv_2607_23113
