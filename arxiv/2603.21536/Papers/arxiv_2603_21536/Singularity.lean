module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Singularity for
   graph-directed conjugate equations indexed by a two-vertex digraph", arXiv:2603.21536,
   https://arxiv.org/abs/2603.21536v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21536.Solution
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Singularity Criterion and Graph-Directed Invariant Sets (Section 2)

This module formalizes the singularity predicate, monotone differentiation reduction, cylinder
difference-quotient limit, and graph-directed Hutchinson fixed-point property from Section 2 of
Kazuki Okamura, *Singularity for graph-directed conjugate equations indexed
by a two-vertex digraph* (`arXiv:2603.21536v1`).

## Main declarations

* `IsSingularOnUnitInterval`, `isSingularOnUnitInterval_of_ae_not_pos_deriv`,
  `tendsto_cylinderRatio_of_hasDerivAt`: singularity predicate $\varphi'(x) = 0$ a.e. on
  $(0, 1)$, monotone differentiation criterion, and cylinder difference-quotient lemma.
* `IsCompatibleSystem.tendsto_cylinderLength_div_of_hasDerivAt`,
  `conjSol_isSingular_of_ae_ratio_absurd`: cylinder ratio convergence for `conjSol` and
  almost-everywhere ratio-contradiction reduction for proving singularity.
* `graphStepMap`, `graphHutchinsonOp`, `solutionGraph`, `graphHutchinsonOp_solutionGraph`:
  fixed-point equation $T(K_0, K_1) = (K_0, K_1)$ for the solution graphs.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{fig:digraph}` — `graphStepMap`, `graphHutchinsonOp`, `solutionGraph`,
    `graphHutchinsonOp_solutionGraph`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_21536

/-! ### Singularity on `(0, 1)` and difference-quotient criteria -/

section Singularity

/-- A real function $\psi : \mathbb{R} \to \mathbb{R}$ is *singular* on $[0, 1]$ if
$\psi'(x) = 0$ for Lebesgue-almost every $x \in (0, 1)$. -/
def IsSingularOnUnitInterval (ψ : ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), HasDerivAt ψ 0 x

/-- Unfolding identity for `IsSingularOnUnitInterval`. -/
theorem isSingularOnUnitInterval_def (ψ : ℝ → ℝ) :
    IsSingularOnUnitInterval ψ =
      (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), HasDerivAt ψ 0 x) :=
  rfl

/-- Unfolding characterization of `IsSingularOnUnitInterval`. -/
@[simp]
theorem isSingularOnUnitInterval_iff {ψ : ℝ → ℝ} :
    IsSingularOnUnitInterval ψ ↔
      ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), HasDerivAt ψ 0 x :=
  Iff.rfl

/-- Singularity implies `deriv ψ x = 0` Lebesgue-almost everywhere on $(0, 1)$. -/
theorem IsSingularOnUnitInterval.ae_deriv_eq_zero {ψ : ℝ → ℝ}
    (hψ : IsSingularOnUnitInterval ψ) :
    ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), deriv ψ x = 0 := by
  filter_upwards [hψ] with x hx
  exact hx.deriv

/-- By the monotone differentiation theorem, any function $\psi$ that is monotone on $[0, 1]$ and
has no strictly positive derivative at Lebesgue-almost every $x \in (0, 1)$ is singular. -/
theorem isSingularOnUnitInterval_of_ae_not_pos_deriv {ψ : ℝ → ℝ}
    (hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1))
    (hnotpos : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ d > 0, ¬ HasDerivAt ψ d x) :
    IsSingularOnUnitInterval ψ := by
  have hae_diff : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      DifferentiableWithinAt ℝ ψ (Set.Icc (0 : ℝ) 1) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with x hx hxIoo
    exact hx (Set.Ioo_subset_Icc_self hxIoo)
  filter_upwards [hae_diff, hnotpos, ae_restrict_mem measurableSet_Ioo] with x hdiff hnp hxIoo
  have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hxIoo.1 hxIoo.2
  have hderiv : HasDerivAt ψ (deriv ψ x) x :=
    (hdiff.differentiableAt hnhds).hasDerivAt
  have hnonneg : 0 ≤ deriv ψ x := by
    have hwithin : HasDerivWithinAt ψ (deriv ψ x) (Set.Ioo (0 : ℝ) 1) x :=
      hderiv.hasDerivWithinAt
    rw [← hwithin.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hxIoo)]
    exact (hmono.mono Set.Ioo_subset_Icc_self).derivWithin_nonneg
  rcases lt_or_eq_of_le hnonneg with hpos | hzero
  · exact absurd hderiv (hnp (deriv ψ x) hpos)
  · rwa [← hzero] at hderiv

/-- Difference-quotient convergence along nested shrinking intervals $[a_n, b_n] \ni x$: if
$\psi$ is differentiable at $x$ with derivative $d$, $a_n \le x \le b_n$, $a_n < b_n$, and
$a_n, b_n \to x$, then $(\psi(b_n) - \psi(a_n)) / (b_n - a_n) \to d$. -/
theorem tendsto_cylinderRatio_of_hasDerivAt {ψ : ℝ → ℝ} {d x : ℝ}
    (hderiv : HasDerivAt ψ d x) {a b : ℕ → ℝ}
    (hmem : ∀ n : ℕ, a n ≤ x ∧ x ≤ b n) (hlt : ∀ n : ℕ, a n < b n)
    (ha : Tendsto a atTop (nhds x)) (hb : Tendsto b atTop (nhds x)) :
    Tendsto (fun n : ℕ ↦ (ψ (b n) - ψ (a n)) / (b n - a n)) atTop (nhds d) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsl := hasDerivAt_iff_tendsto_slope.mp hderiv
  rw [Metric.tendsto_nhdsWithin_nhds] at hsl
  obtain ⟨δ, hδ_pos, hδ⟩ := hsl ε hε
  obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp ha δ hδ_pos
  obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hb δ hδ_pos
  refine ⟨max Na Nb, fun n hn ↦ ?_⟩
  have hxa : dist (a n) x < δ := hNa n ((le_max_left Na Nb).trans hn)
  have hxb : dist (b n) x < δ := hNb n ((le_max_right Na Nb).trans hn)
  have hlen : 0 < b n - a n := sub_pos.mpr (hlt n)
  obtain ⟨hax, hxb_le⟩ := hmem n
  rcases eq_or_lt_of_le hax with rfl | hax_lt
  · have hne : b n ∈ ({a n} : Set ℝ)ᶜ := mem_compl_singleton_iff.mpr (hlt n).ne'
    have hb_bound := hδ hne hxb
    simpa [slope_def_field, Real.dist_eq] using hb_bound
  · rcases eq_or_lt_of_le hxb_le with hbx_eq | hbx_lt
    · have hne : a n ∈ ({x} : Set ℝ)ᶜ := mem_compl_singleton_iff.mpr (hbx_eq ▸ hlt n).ne
      have ha_bound := hδ hne hxa
      rw [hbx_eq] at ha_bound
      have hslope_eq : slope ψ (b n) (a n) = (ψ (b n) - ψ (a n)) / (b n - a n) := by
        simp only [slope_def_field]
        rw [← neg_sub (ψ (b n)) (ψ (a n)), ← neg_sub (b n) (a n), neg_div_neg_eq]
      simpa [hslope_eq, Real.dist_eq] using ha_bound
    · have ha_bound := hδ (mem_compl_singleton_iff.mpr hax_lt.ne) hxa
      have hb_bound := hδ (mem_compl_singleton_iff.mpr hbx_lt.ne') hxb
      simp only [slope_def_field, Real.dist_eq] at ha_bound hb_bound
      have hw1 : 0 < (x - a n) / (b n - a n) := div_pos (sub_pos.mpr hax_lt) hlen
      have hw2 : 0 < (b n - x) / (b n - a n) := div_pos (sub_pos.mpr hbx_lt) hlen
      have hw_sum : (x - a n) / (b n - a n) + (b n - x) / (b n - a n) = 1 := by
        field_simp [hlen.ne']
        ring
      have hdecomp :
          (ψ (b n) - ψ (a n)) / (b n - a n) - d =
            ((x - a n) / (b n - a n)) * ((ψ (a n) - ψ x) / (a n - x) - d) +
              ((b n - x) / (b n - a n)) * ((ψ (b n) - ψ x) / (b n - x) - d) := by
        have h1 : (x - a n) / (b n - a n) * ((ψ (a n) - ψ x) / (a n - x)) =
            (ψ x - ψ (a n)) / (b n - a n) := by
          have hne1 : a n - x ≠ 0 := sub_ne_zero.mpr hax_lt.ne
          field_simp [hlen.ne', hne1]
          ring
        have h2 : (b n - x) / (b n - a n) * ((ψ (b n) - ψ x) / (b n - x)) =
            (ψ (b n) - ψ x) / (b n - a n) := by
          have hne2 : b n - x ≠ 0 := sub_ne_zero.mpr hbx_lt.ne'
          field_simp [hlen.ne', hne2]
        calc
          (ψ (b n) - ψ (a n)) / (b n - a n) - d
              = ((ψ x - ψ (a n)) / (b n - a n) + (ψ (b n) - ψ x) / (b n - a n)) -
                  ((x - a n) / (b n - a n) + (b n - x) / (b n - a n)) * d := by
                rw [hw_sum, one_mul]
                field_simp [hlen.ne']
                ring
          _ = _ := by rw [← h1, ← h2]; ring
      rw [Real.dist_eq, hdecomp]
      calc
        |((x - a n) / (b n - a n)) * ((ψ (a n) - ψ x) / (a n - x) - d) +
            ((b n - x) / (b n - a n)) * ((ψ (b n) - ψ x) / (b n - x) - d)|
          ≤ |((x - a n) / (b n - a n)) * ((ψ (a n) - ψ x) / (a n - x) - d)| +
              |((b n - x) / (b n - a n)) * ((ψ (b n) - ψ x) / (b n - x) - d)| := abs_add_le _ _
        _ = ((x - a n) / (b n - a n)) * |(ψ (a n) - ψ x) / (a n - x) - d| +
              ((b n - x) / (b n - a n)) * |(ψ (b n) - ψ x) / (b n - x) - d| := by
            rw [abs_mul, abs_mul, abs_of_pos hw1, abs_of_pos hw2]
        _ < ((x - a n) / (b n - a n)) * ε + ((b n - x) / (b n - a n)) * ε := by
            gcongr
        _ = ε := by rw [← add_mul, hw_sum, one_mul]

/-- Along any coding `c` of `x ∈ [0, 1]` under `f`, if `conjSol φ f g i` has derivative `d` at `x`,
then the cylinder length ratio `|I^g_i(prefix n c)| / |I^f_i(prefix n c)|` converges to `d`. -/
theorem IsCompatibleSystem.tendsto_cylinderLength_div_of_hasDerivAt
    {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    {x d : ℝ} (hderiv : HasDerivAt (conjSol φ f g i) d x) {c : ℕ → Fin 2}
    (hc : ∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k)) :
    Tendsto (fun n : ℕ ↦
      cylinderLength g i (List.ofFn fun k : Fin n ↦ c k) /
        cylinderLength f i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds d) := by
  let a : ℕ → ℝ := fun n ↦ cylinderLeft f i (List.ofFn fun k : Fin n ↦ c k)
  let b : ℕ → ℝ := fun n ↦ cylinderRight f i (List.ofFn fun k : Fin n ↦ c k)
  have hmem : ∀ n : ℕ, a n ≤ x ∧ x ≤ b n := fun n ↦ mem_cylinderInterval_iff.mp (hc n)
  have hlt : ∀ n : ℕ, a n < b n := fun n ↦ hf.cylinderLeft_lt_cylinderRight i _
  have ha : Tendsto a atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf.tendsto_cylinderLength i c) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hf.cylinderLength_pos i _)] at hN'
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmem n).1)]
    exact (sub_le_sub_right (hmem n).2 (a n)).trans_lt hN'
  have hb : Tendsto b atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hf.tendsto_cylinderLength i c) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hf.cylinderLength_pos i _)] at hN'
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmem n).2)]
    exact (sub_le_sub_left (hmem n).1 (b n)).trans_lt hN'
  have hratio := tendsto_cylinderRatio_of_hasDerivAt hderiv hmem hlt ha hb
  refine hratio.congr' ?_
  filter_upwards with n
  simp only [a, b, cylinderLength_apply, cylinderLeft_apply, cylinderRight_apply]
  rw [show (0 : ℝ) = ((0 : Fin 2) : ℕ) by simp, show (1 : ℝ) = ((1 : Fin 2) : ℕ) by simp,
    ← conjSol_wordComp_endpoint hf hg i _ 0, ← conjSol_wordComp_endpoint hf hg i _ 1]

/-- General singularity reduction: if for Lebesgue-a.e. `x ∈ (0, 1)` outside `endpointSet f i`,
the existence of a coding `c` of `x` with cylinder ratio limit `d > 0` leads to a contradiction,
then `conjSol φ f g i` is singular on `[0, 1]`. -/
theorem conjSol_isSingular_of_ae_ratio_absurd
    {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) (i : Fin 2)
    (hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      x ∉ endpointSet f i → ∀ d > 0, ∀ c : ℕ → Fin 2,
        (∀ n : ℕ, x ∈ cylinderInterval f i (List.ofFn fun k : Fin n ↦ c k)) →
        Tendsto (fun n : ℕ ↦
          cylinderLength g i (List.ofFn fun k : Fin n ↦ c k) /
            cylinderLength f i (List.ofFn fun k : Fin n ↦ c k)) atTop (nhds d) → False) :
    IsSingularOnUnitInterval (conjSol φ f g i) := by
  refine isSingularOnUnitInterval_of_ae_not_pos_deriv (conjSol_monotoneOn hf hg i) ?_
  have hnot_ep : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      x ∉ endpointSet f i :=
    (countable_endpointSet f i).ae_notMem _
  filter_upwards [hae, hnot_ep, ae_restrict_mem measurableSet_Ioo] with x hbad hx_ep hxIoo d hd
    hderiv
  obtain ⟨c, hc⟩ := hf.exists_coding i (Set.Ioo_subset_Icc_self hxIoo)
  exact hbad hx_ep d hd c hc (hf.tendsto_cylinderLength_div_of_hasDerivAt hg i hderiv hc)

end Singularity

/-! ### Graph-directed invariant set connection -/

section GraphDirected

/-- Edge transformation $\Phi_{i,j}(x, y) = (f_{i,j}(x), g_{i,j}(y))$ on $[0, 1]^2$. -/
def graphStepMap (f g : Fin 2 → Fin 2 → ℝ → ℝ) (i j : Fin 2) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f i j p.1, g i j p.2)

/-- Evaluation formula for `graphStepMap`. -/
@[simp]
theorem graphStepMap_apply (f g : Fin 2 → Fin 2 → ℝ → ℝ) (i j : Fin 2) (p : ℝ × ℝ) :
    graphStepMap f g i j p = (f i j p.1, g i j p.2) :=
  rfl

/-- Graph-directed Hutchinson operator
$T(H_0, H_1) = (\Phi_{0,0}(H_0) \cup \Phi_{0,1}(H_1), \Phi_{1,0}(H_0) \cup \Phi_{1,1}(H_1))$
associated with the complete two-vertex digraph with self-loops. -/
def graphHutchinsonOp (f g : Fin 2 → Fin 2 → ℝ → ℝ) (H : Fin 2 → Set (ℝ × ℝ)) (i : Fin 2) :
    Set (ℝ × ℝ) :=
  graphStepMap f g i 0 '' H 0 ∪ graphStepMap f g i 1 '' H 1

/-- Membership characterization for `graphHutchinsonOp`. -/
@[simp]
theorem mem_graphHutchinsonOp_iff {f g : Fin 2 → Fin 2 → ℝ → ℝ} {H : Fin 2 → Set (ℝ × ℝ)}
    {i : Fin 2} {p : ℝ × ℝ} :
    p ∈ graphHutchinsonOp f g H i ↔
      p ∈ graphStepMap f g i 0 '' H 0 ∨ p ∈ graphStepMap f g i 1 '' H 1 :=
  Iff.rfl

/-- Graph $K_i = \{(x, \varphi_i(x)) \mid x \in [0, 1]\}$ of the solution component $\varphi_i$. -/
def solutionGraph (φ : ℝ → ℝ) (f g : Fin 2 → Fin 2 → ℝ → ℝ) (i : Fin 2) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = conjSol φ f g i p.1 }

/-- Membership characterization for `solutionGraph`. -/
@[simp]
theorem mem_solutionGraph_iff {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ} {i : Fin 2}
    {p : ℝ × ℝ} :
    p ∈ solutionGraph φ f g i ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = conjSol φ f g i p.1 :=
  Iff.rfl

/-- The pair of solution graphs $(K_0, K_1)$ is a fixed point of the graph-directed Hutchinson
operator: $T(K_0, K_1) = (K_0, K_1)$ (`\label{sec:frame}`, line 235). -/
theorem graphHutchinsonOp_solutionGraph {φ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf : IsCompatibleSystem φ f) (hg : IsCompatibleSystem φ g) :
    graphHutchinsonOp f g (solutionGraph φ f g) = solutionGraph φ f g := by
  ext i ⟨u, v⟩
  simp only [mem_graphHutchinsonOp_iff, mem_solutionGraph_iff, graphStepMap_apply, Set.mem_image,
    Prod.exists, Prod.mk.injEq]
  constructor
  · rintro (⟨x, y, ⟨hx, rfl⟩, rfl, rfl⟩ | ⟨x, y, ⟨hx, rfl⟩, rfl, rfl⟩)
    · exact ⟨hf.mapsTo i 0 hx, conjSol_eq hf hg i 0 hx⟩
    · exact ⟨hf.mapsTo i 1 hx, conjSol_eq hf hg i 1 hx⟩
  · rintro ⟨hu, rfl⟩
    have hunion : Set.Icc (0 : ℝ) 1 = cylinderInterval f i [0] ∪ cylinderInterval f i [1] := by
      simpa using hf.cylinderInterval_eq_union i []
    rw [hunion] at hu
    rcases hu with hu0 | hu1
    · have himg := intermediate_value_Icc zero_le_one (hf.continuousOn i 0)
      obtain ⟨x, hx, hfx⟩ :=
        himg (by simpa [cylinderInterval_eq_Icc] using hu0)
      left
      refine ⟨x, conjSol φ f g 0 x, ⟨hx, rfl⟩, hfx, ?_⟩
      rw [conjSol_eq hf hg i 0 hx, hfx]
    · have himg := intermediate_value_Icc zero_le_one (hf.continuousOn i 1)
      obtain ⟨x, hx, hfx⟩ :=
        himg (by simpa [cylinderInterval_eq_Icc] using hu1)
      right
      refine ⟨x, conjSol φ f g 1 x, ⟨hx, rfl⟩, hfx, ?_⟩
      rw [conjSol_eq hf hg i 1 hx, hfx]

end GraphDirected

end Papers.arxiv_2603_21536
