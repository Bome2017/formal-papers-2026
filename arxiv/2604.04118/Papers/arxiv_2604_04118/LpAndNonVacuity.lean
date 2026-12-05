module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Routh, Shuyang Bai, "Heavy Tailed
   Homogeneous Structural Causal Models", arXiv:2604.04118, https://arxiv.org/abs/2604.04118.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04118.Examples
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Pareto.PDF

/-!
# `ℓ_p` Structural Causal Model Example and Joint Non-Vacuity

This module formalizes Section 3.2, item 3 of Routh and Bai
(`arXiv:2604.04118`), proving that `ℓ_p`-norm structural equations (`p > 0`) satisfy all structural
axioms of an `HTHSCM` with `p`-powered path-sum AIRs, and constructs a joint non-vacuity witness on
a non-degenerate 3-node DAG driven by i.i.d. `Pareto(1, α)` noise.

## Main declarations

- `Papers.arxiv_2604_04118.lpLocalFn`,
  `Papers.arxiv_2604_04118.isCoordMono_lpLocalFn`,
  `Papers.arxiv_2604_04118.isLocalStructuralFn_lpLocalFn`,
  `Papers.arxiv_2604_04118.ancestralAgg_lp_rpow_single`,
  `Papers.arxiv_2604_04118.ancestralAgg_lp_single_of_p_eq_one`,
  `Papers.arxiv_2604_04118.ancestralAgg_lp_single_of_subsingleton_walk`: `ℓ_p`-norm local
  equations, structural axioms, `p`-power reduction to linear AIRs with
  `p`-powered weights, and agreement with linear AIRs when `p = 1` or when directed walks between
  pairs are unique.
- `Papers.arxiv_2604_04118.exists_nondegenerate_HTHSCM`: joint non-vacuity witness for `HTHSCM`
  on the 3-node transitive-triangle DAG `0 → 1`, `0 → 2`, `1 → 2` with unit linear weights and
  i.i.d. `Pareto(1, α)` driving noise.

## Source correspondence

- `main.tex`:
  - Section 3.2, item 3: `lpLocalFn`, `isCoordMono_lpLocalFn`,
    `isLocalStructuralFn_lpLocalFn`, `ancestralAgg_lp_rpow_single`,
    `ancestralAgg_lp_single_of_p_eq_one`, `ancestralAgg_lp_single_of_subsingleton_walk`.
  - Definition  & Section 2.2: `exists_nondegenerate_HTHSCM`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Relation Set
open scoped Asymptotics ENNReal NNReal Topology

namespace Papers.arxiv_2604_04118

/-! ### 1. Example 3: `ℓ_p` Model -/

section LpSCM

/-- Local structural function `f_{pa(i)}(x_{pa(i)}, z) = ‖((c_{ui} x_u)_{u ∈ pa(i)}, z)‖_p`
for an `ℓ_p` SCM with `p > 0`. -/
noncomputable def lpLocalFn {ι : Type*} [Fintype ι] (p : ℝ) (c : ι → ℝ≥0) (x : ι → ℝ≥0)
    (z : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (((∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p) ^ (1 / p))

/-- Definitional unfolding of `lpLocalFn`. -/
lemma lpLocalFn_def {ι : Type*} [Fintype ι] (p : ℝ) (c : ι → ℝ≥0) :
    lpLocalFn p c = fun (x : ι → ℝ≥0) (z : ℝ≥0) ↦
      Real.toNNReal (((∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p) ^ (1 / p)) := by
  unfold lpLocalFn; rfl

/-- Pointwise evaluation of `lpLocalFn`. -/
@[simp] lemma lpLocalFn_apply {ι : Type*} [Fintype ι] (p : ℝ) (c : ι → ℝ≥0) (x : ι → ℝ≥0)
    (z : ℝ≥0) :
    lpLocalFn p c x z =
      Real.toNNReal (((∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p) ^ (1 / p)) := by
  unfold lpLocalFn; rfl

private lemma lpSum_nonneg {ι : Type*} [Fintype ι] (p : ℝ) (c : ι → ℝ≥0) (x : ι → ℝ≥0)
    (z : ℝ≥0) :
    0 ≤ (∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p :=
  add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (mul_nonneg (NNReal.coe_nonneg _)
      (NNReal.coe_nonneg _)) p)
    (Real.rpow_nonneg (NNReal.coe_nonneg z) p)

private lemma coe_lpLocalFn_rpow {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) (c : ι → ℝ≥0)
    (x : ι → ℝ≥0) (z : ℝ≥0) :
    ((lpLocalFn p c x z : ℝ≥0) : ℝ) ^ p =
      (∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p := by
  have hS := lpSum_nonneg p c x z
  rw [lpLocalFn_apply, Real.coe_toNNReal _ (Real.rpow_nonneg hS _),
    ← Real.rpow_mul hS, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ u ∈ s, Continuous (g u)) :
    Continuous (fun a ↦ ∑ u ∈ s, g u a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert u s hu ih =>
    have hfun : (fun a ↦ ∑ v ∈ insert u s, g v a) =
        fun a ↦ g u a + ∑ v ∈ s, g v a := by
      funext a; exact Finset.sum_insert hu
    rw [hfun]
    exact (hg u (Finset.mem_insert_self u s)).add
      (ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))

/-- Coordinatewise monotonicity of the `ℓ_p` local structural function for `p > 0`. -/
theorem isCoordMono_lpLocalFn {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p) {c : ι → ℝ≥0}
    (_hc : ∀ u, 0 < c u) : IsCoordMono (lpLocalFn p c) :=
  IsCoordMono.of_le fun x₁ x₂ z₁ z₂ hx hz ↦ by
    simp only [lpLocalFn_apply]
    refine Real.toNNReal_le_toNNReal (Real.rpow_le_rpow (lpSum_nonneg p c x₁ z₁) ?_
      (one_div_nonneg.mpr hp.le))
    refine add_le_add (Finset.sum_le_sum fun u _ ↦ ?_)
      (Real.rpow_le_rpow (NNReal.coe_nonneg z₁) (NNReal.coe_le_coe.mpr hz) hp.le)
    exact Real.rpow_le_rpow (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hx u)) (NNReal.coe_nonneg _)) hp.le

/-- Properties 1–5 (`IsLocalStructuralFn`) of the `ℓ_p` local structural function when `p > 0`
and all edge coefficients are strictly positive (`Section 3.2, item 3`). -/
theorem isLocalStructuralFn_lpLocalFn {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {c : ι → ℝ≥0} (hc : ∀ u, 0 < c u) : IsLocalStructuralFn (lpLocalFn p c) where
  vanish_iff_zero x z := by
    have hS := lpSum_nonneg p c x z
    have hpow0 : (((∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p) ^ (1 / p) ≤ 0) ↔
        (∑ u : ι, ((c u * x u : ℝ) ^ p)) + (z : ℝ) ^ p = 0 :=
      ⟨fun hle ↦ (Real.rpow_eq_zero hS (one_div_ne_zero hp.ne')).mp
        (le_antisymm hle (Real.rpow_nonneg hS _)),
       fun heq ↦ by rw [heq, Real.zero_rpow (one_div_ne_zero hp.ne')]⟩
    rw [lpLocalFn_apply, Real.toNNReal_eq_zero, hpow0,
      add_eq_zero_iff_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) p)
        (Real.rpow_nonneg (NNReal.coe_nonneg z) p),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg
        (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) p]
    simp only [Finset.mem_univ, forall_true_left,
      Real.rpow_eq_zero (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) hp.ne',
      Real.rpow_eq_zero (NNReal.coe_nonneg z) hp.ne', mul_eq_zero, NNReal.coe_eq_zero,
      (hc _).ne', false_or, funext_iff, Pi.zero_apply]
  continuous := by
    have hfun : (fun q : (ι → ℝ≥0) × ℝ≥0 ↦ lpLocalFn p c q.1 q.2) =
        fun q ↦ Real.toNNReal
          (((∑ u : ι, ((c u * q.1 u : ℝ) ^ p)) + (q.2 : ℝ) ^ p) ^ (1 / p)) := by
      funext q; exact lpLocalFn_apply p c q.1 q.2
    rw [hfun]
    have hcont_toNNReal : Continuous Real.toNNReal :=
      Continuous.subtype_mk (continuous_id.max continuous_const) _
    refine hcont_toNNReal.comp
      ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).comp (Continuous.add ?_ ?_))
    · refine continuous_finset_sum_real Finset.univ
        (fun u (q : (ι → ℝ≥0) × ℝ≥0) ↦ ((c u * q.1 u : ℝ) ^ p))
        (fun u _ ↦ (Real.continuous_rpow_const hp.le).comp ?_)
      exact continuous_const.mul
        (NNReal.continuous_coe.comp ((continuous_apply u).comp continuous_fst))
    · exact (Real.continuous_rpow_const hp.le).comp (NNReal.continuous_coe.comp continuous_snd)
  homogeneous a x z := by
    simp only [lpLocalFn_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    have hsum : (∑ u : ι, ((c u : ℝ) * ((a : ℝ) * (x u : ℝ))) ^ p) + ((a : ℝ) * (z : ℝ)) ^ p =
        (a : ℝ) ^ p * ((∑ u : ι, ((c u : ℝ) * (x u : ℝ)) ^ p) + (z : ℝ) ^ p) := by
      have hterm : ∀ u : ι, ((c u : ℝ) * ((a : ℝ) * (x u : ℝ))) ^ p =
          (a : ℝ) ^ p * ((c u : ℝ) * (x u : ℝ)) ^ p := by
        intro u
        rw [show (c u : ℝ) * ((a : ℝ) * (x u : ℝ)) = (a : ℝ) * ((c u : ℝ) * (x u : ℝ)) by ring]
        exact Real.mul_rpow (NNReal.coe_nonneg a)
          (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
      simp_rw [hterm]
      rw [Real.mul_rpow (NNReal.coe_nonneg a) (NNReal.coe_nonneg z), ← Finset.mul_sum, mul_add]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg a) p) (lpSum_nonneg p c x z),
      ← Real.rpow_mul (NNReal.coe_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one,
      Real.toNNReal_mul (NNReal.coe_nonneg a), Real.toNNReal_coe]
  coordDeletionMono := (isCoordMono_lpLocalFn hp hc).coordDeletionMono

/-- Power-map relation between `ℓ_p` ancestral aggregation and linear ancestral aggregation with
`p`-powered weights `c_{uv}^p`. -/
private theorem ancestralAgg_lp_rpow_eq_linear {V : Type*} [Finite V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) {p : ℝ} (hp : 0 < p)
    (c : V → V → ℝ≥0) (i : V) (e : An D i → ℝ≥0) :
    ((ancestralAgg hD (fun v x z ↦ lpLocalFn p (fun u ↦ c u.1 v) x z) i e : ℝ≥0) : ℝ) ^ p =
      (ancestralAgg hD (fun v x z ↦
        linearLocalFn (fun u ↦ Real.toNNReal ((c u.1 v : ℝ) ^ p)) x z) i
        (fun k ↦ Real.toNNReal ((e k : ℝ) ^ p)) : ℝ) := by
  induction i using (wellFounded_transGen_adj hD).induction with
  | h v ih =>
    rw [ancestralAgg_eq, coe_lpLocalFn_rpow hp, ancestralAgg_eq, linearLocalFn_apply,
      NNReal.coe_add, NNReal.coe_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
        Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) p),
        ih u.1 (mem_an_iff.mp (mem_an_of_adj (mem_pa_iff.mp u.2)))]
    · rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) p)]

/-- Exact `p`-th power AIR formula for the `ℓ_p` model (`Section 3.2, item 3`): raising the `ℓ_p`
AIR entry to the `p`-th power yields the linear SCM AIR entry with `p`-powered weights
`c_{uv}^p`. -/
theorem ancestralAgg_lp_rpow_single {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) {p : ℝ} (hp : 0 < p)
    (c : V → V → ℝ≥0) {h i : V} (hh : h ∈ An D i) :
    ((ancestralAgg hD (fun v x z ↦ lpLocalFn p (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) : ℝ≥0) : ℝ) ^ p =
      (ancestralAgg hD (fun v x z ↦
        linearLocalFn (fun u ↦ Real.toNNReal ((c u.1 v : ℝ) ^ p)) x z) i
        (Pi.single ⟨h, hh⟩ 1) : ℝ) := by
  rw [ancestralAgg_lp_rpow_eq_linear hD hp c i (Pi.single ⟨h, hh⟩ 1)]
  congr 2
  funext k
  by_cases hk : k = ⟨h, hh⟩
  · subst hk; simp
  · simp [hk, Real.zero_rpow hp.ne']

/-- When `p = 1`, the `ℓ_1` AIR entry agrees identically with the linear SCM AIR entry. -/
theorem ancestralAgg_lp_single_of_p_eq_one {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) (c : V → V → ℝ≥0)
    {h i : V} (hh : h ∈ An D i) :
    ancestralAgg hD (fun v x z ↦ lpLocalFn 1 (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) =
      ancestralAgg hD (fun v x z ↦ linearLocalFn (fun u ↦ c u.1 v) x z) i
        (Pi.single ⟨h, hh⟩ 1) := by
  apply NNReal.coe_injective
  have h1 := ancestralAgg_lp_rpow_single hD zero_lt_one c hh
  simp only [Real.rpow_one, Real.toNNReal_coe] at h1
  exact h1

private lemma prod_rpow_edges {V : Type*} (p : ℝ) (c : V → V → ℝ≥0) (l : List (V × V)) :
    (l.map fun e ↦ Real.toNNReal ((c e.1 e.2 : ℝ) ^ p)).prod =
      Real.toNNReal (((l.map fun e ↦ c e.1 e.2).prod : ℝ) ^ p) := by
  apply NNReal.coe_injective
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, NNReal.coe_mul, ih]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) p),
      Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) p),
      Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
      Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) p)
        (Real.rpow_nonneg (NNReal.coe_nonneg _) p))]

/-- When at most one directed walk runs from `h` to `i`, the `ℓ_p` AIR entry equals the linear
SCM AIR entry for every `p > 0`. -/
theorem ancestralAgg_lp_single_of_subsingleton_walk {V : Type*} [Finite V] [DecidableEq V]
    {D : Digraph V} [∀ v, Fintype (pa D v)] (hD : D.IsAcyclic) {p : ℝ} (hp : 0 < p)
    {c : V → V → ℝ≥0} (hc : ∀ u v, D.Adj u v → 0 < c u v) {h i : V} (hh : h ∈ An D i)
    [Subsingleton (TauCeti.ArrowWalk D.AdjHom h i)] :
    ancestralAgg hD (fun v x z ↦ lpLocalFn p (fun u ↦ c u.1 v) x z) i
      (Pi.single ⟨h, hh⟩ 1) =
      ancestralAgg hD (fun v x z ↦ linearLocalFn (fun u ↦ c u.1 v) x z) i
        (Pi.single ⟨h, hh⟩ 1) := by
  let _ := fintypeArrowWalkOfIsAcyclic hD h i
  have hcPow : ∀ u v, D.Adj u v → 0 < Real.toNNReal ((c u v : ℝ) ^ p) := by
    intro u v huv
    rw [Real.toNNReal_pos]
    exact Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hc u v huv)) p
  have hlp := ancestralAgg_lp_rpow_single hD hp c hh
  rw [ancestralAgg_linear_single_eq_sum_walks hD hcPow hh] at hlp
  rw [ancestralAgg_linear_single_eq_sum_walks hD hc hh]
  obtain ⟨π⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (mem_An_iff.mp hh)
  have huniv : (Finset.univ : Finset (TauCeti.ArrowWalk D.AdjHom h i)) = {π} := by
    ext q
    simp [Subsingleton.elim q π]
  rw [huniv, Finset.sum_singleton, prod_rpow_edges,
    Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) p)] at hlp
  apply NNReal.coe_injective
  have hpow_lhs :
      (((ancestralAgg hD (fun v x z ↦ lpLocalFn p (fun u ↦ c u.1 v) x z) i
          (Pi.single ⟨h, hh⟩ 1) : ℝ≥0) : ℝ) ^ p) ^ (1 / p) =
        ((ancestralAgg hD (fun v x z ↦ lpLocalFn p (fun u ↦ c u.1 v) x z) i
          (Pi.single ⟨h, hh⟩ 1) : ℝ≥0) : ℝ) := by
    rw [← Real.rpow_mul (NNReal.coe_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hpow_rhs :
      ((((walkEdgeList π).map fun e ↦ c e.1 e.2).prod : ℝ) ^ p) ^ (1 / p) =
        (((walkEdgeList π).map fun e ↦ c e.1 e.2).prod : ℝ≥0) := by
    rw [← Real.rpow_mul (NNReal.coe_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [← hpow_lhs, hlp, hpow_rhs, huniv, Finset.sum_singleton]

end LpSCM

/-! ### 2. Joint Non-Vacuity Witness with Pareto Driving Noise -/

section NonVacuity

private def diamondDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

private lemma isAcyclic_diamondDigraph : diamondDigraph.IsAcyclic := by
  refine Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v h ↦ ?_⟩
  change (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) at h
  fin_cases u <;> fin_cases v <;> simp_all

private lemma nullSingletonClass_paretoMeasure (α : ℝ) :
    NullSingletonClass (ProbabilityTheory.paretoMeasure 1 α) := by
  refine ⟨fun x ↦ ?_⟩
  have hac : ProbabilityTheory.paretoMeasure 1 α ≪ volume := by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _
  exact hac (measure_singleton x)

private lemma nullSingletonClass_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hY : Measurable Y)
    (hZ : Measurable Z) (hind : IndepFun Y Z μ) [NullSingletonClass (μ.map Z)] :
    NullSingletonClass (μ.map (Y + Z)) := by
  refine ⟨fun c ↦ ?_⟩
  have hYZ : Measurable (fun ω ↦ (Y ω, Z ω)) := hY.prodMk hZ
  have hset_eq : (Y + Z) ⁻¹' {c} = (fun ω ↦ (Y ω, Z ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c} := by
    ext ω; simp
  have hmeas_diag : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = c} :=
    measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  rw [Measure.map_apply (hY.add hZ) (measurableSet_singleton c), hset_eq,
    ← Measure.map_apply hYZ hmeas_diag,
    hind.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable,
    Measure.prod_apply hmeas_diag]
  have hzero : (fun y ↦ (μ.map Z) (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c})) = fun _ ↦ 0 := by
    funext y
    have hpre : Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = c} = {c - y} := by
      ext z; simp [eq_sub_iff_add_eq']
    rw [hpre, measure_singleton]
  rw [hzero, lintegral_zero]

private noncomputable def diamondNoise (i : Fin 3) (ω : Fin 3 → ℝ) : ℝ≥0 :=
  Real.toNNReal (ω i)

private noncomputable def diamondVar : Fin 3 → (Fin 3 → ℝ) → ℝ≥0
  | 0, ω => diamondNoise 0 ω
  | 1, ω => diamondNoise 0 ω + diamondNoise 1 ω
  | 2, ω => diamondNoise 0 ω + (diamondNoise 0 ω + diamondNoise 1 ω) + diamondNoise 2 ω

private lemma diamond_iid_noise {α : ℝ} (hα : 0 < α) :
    ProbabilityTheory.IsIIDSample (fun i (ω : Fin 3 → ℝ) ↦ (diamondNoise i ω : ℝ))
      (ProbabilityTheory.paretoMeasure 1 α)
      (Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.paretoMeasure 1 α) := by
  let ν : Measure ℝ := ProbabilityTheory.paretoMeasure 1 α
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hcoord : ProbabilityTheory.IsIIDSample (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) ν μ := by
    rw [ProbabilityTheory.isIIDSample_iff]
    refine ⟨ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 3 ↦ (id : ℝ → ℝ))
        fun _ ↦ aemeasurable_id,
      fun i ↦ measurable_pi_apply i,
      fun i ↦ ?_⟩
    simp [μ, Measure.pi_map_eval]
  let φ : ℝ → ℝ := fun x ↦ (Real.toNNReal x : ℝ)
  have hφ_meas : Measurable φ :=
    NNReal.continuous_coe.measurable.comp (measurable_id.max measurable_const).subtype_mk
  have hcomp := hcoord.comp_measurable hφ_meas
  have hmap_ν : Measure.map φ ν = ν := by
    have hae : φ =ᶠ[ae ν] id := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with x hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      dsimp only [φ, id_eq]
      exact Real.coe_toNNReal x hx0
    rw [Measure.map_congr hae, Measure.map_id]
  simpa only [φ, diamondNoise, Function.comp_def, hmap_ν] using hcomp

private lemma diamond_rv_noise {α : ℝ} (hα : 0 < α) (i : Fin 3) :
    IsRVPos (Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.paretoMeasure 1 α)
      (fun ω ↦ (diamondNoise i ω : ℝ)) α := by
  let ν : Measure ℝ := ProbabilityTheory.paretoMeasure 1 α
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hiid := diamond_iid_noise hα
  rw [isRVPos_iff_exists_slowlyVarying]
  refine ⟨hα, hiid.measurable i, fun _ ↦ NNReal.coe_nonneg _, fun _ ↦ 1,
    Asymptotics.isSlowlyVarying_const zero_lt_one, ?_⟩
  have heq : (fun x ↦ μ.real {ω | x < (diamondNoise i ω : ℝ)}) =ᶠ[atTop]
      fun x : ℝ ↦ 1 * x ^ (-α) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpre : {ω : Fin 3 → ℝ | x < (diamondNoise i ω : ℝ)} =
        (fun ω ↦ (diamondNoise i ω : ℝ)) ⁻¹' Set.Ioi x := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply (hiid.measurable i) measurableSet_Ioi,
      hiid.map_eq i, ← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hα x,
      ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hx))]
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [sub_sub_cancel, one_div, Real.inv_rpow hx0.le, Real.rpow_neg hx0.le, one_mul]
  exact Filter.EventuallyEq.isEquivalent heq

/-- Joint non-vacuity witness for `HTHSCM`: on the 3-node diamond/transitive-triangle DAG
`0 → 1`, `0 → 2`, `1 → 2` with unit linear weights and i.i.d. `Pareto(1, α)` (`α > 0`) driving
noise, all structural, regular-variation, independence, and CDF-continuity axioms of `HTHSCM`
hold simultaneously. -/
theorem exists_nondegenerate_HTHSCM {α : ℝ} (hα : 0 < α) :
    ∃ M : HTHSCM (Fin 3) (Fin 3 → ℝ)
        (Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.paretoMeasure 1 α),
      M.α = α ∧
      M.D.Adj 0 1 ∧ M.D.Adj 0 2 ∧ M.D.Adj 1 2 ∧
      (∀ u v, M.D.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)) := by
  classical
  let ν : Measure ℝ := ProbabilityTheory.paretoMeasure 1 α
  let μ : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ ν
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hα
  have hnull_ν : NullSingletonClass ν := nullSingletonClass_paretoMeasure α
  have hiid := diamond_iid_noise hα
  have hμ : IsProbabilityMeasure μ := hiid.isProbabilityMeasure_left
  let _ : ∀ v, Fintype (pa diamondDigraph v) := fun _ ↦ Fintype.ofFinite _
  let M : HTHSCM (Fin 3) (Fin 3 → ℝ) μ :=
    { D := diamondDigraph
      acyclic := isAcyclic_diamondDigraph
      nonempty := inferInstance
      α := α
      α_pos := hα
      noiseLaw := ν
      ε := diamondNoise
      iid_ε := hiid
      rv_ε := diamond_rv_noise hα
      f := fun i x z ↦ linearLocalFn (fun _ : pa diamondDigraph i ↦ 1) x z
      local_fn := fun _ ↦ isLocalStructuralFn_linearLocalFn fun _ ↦ zero_lt_one
      local_coordMono := fun _ ↦ isCoordMono_linearLocalFn fun _ ↦ zero_lt_one
      X := diamondVar
      structural_eq := by
        intro i ω
        fin_cases i
        · change diamondVar 0 ω = linearLocalFn _ _ (diamondNoise 0 ω)
          simp only [diamondVar, linearLocalFn_apply, one_mul]
          have hempty : (Finset.univ : Finset (pa diamondDigraph 0)) = ∅ := by
            ext u
            have hadj := u.2
            rw [mem_pa_iff] at hadj
            rcases u with ⟨u, _⟩
            fin_cases u <;> simp [diamondDigraph] at hadj
          rw [hempty, Finset.sum_empty, zero_add]
        · change diamondVar 1 ω = linearLocalFn _ _ (diamondNoise 1 ω)
          simp only [diamondVar, linearLocalFn_apply, one_mul]
          have hadj01 : 0 ∈ pa diamondDigraph 1 :=
            mem_pa_iff.mpr (show (0 : Fin 3) = 0 ∧ (1 : Fin 3) = 1 ∨ _ by exact Or.inl ⟨rfl, rfl⟩)
          have huniv : (Finset.univ : Finset (pa diamondDigraph 1)) = {⟨0, hadj01⟩} := by
            ext u
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            have hadj := u.2
            rw [mem_pa_iff] at hadj
            rcases u with ⟨u, _⟩
            fin_cases u <;> simp_all [diamondDigraph]
          rw [huniv, Finset.sum_singleton]
        · change diamondVar 2 ω = linearLocalFn _ _ (diamondNoise 2 ω)
          simp only [diamondVar, linearLocalFn_apply, one_mul]
          have hadj02 : 0 ∈ pa diamondDigraph 2 :=
            mem_pa_iff.mpr (show _ ∨ ((0 : Fin 3) = 0 ∧ (2 : Fin 3) = 2) ∨ _ by
              exact Or.inr (Or.inl ⟨rfl, rfl⟩))
          have hadj12 : 1 ∈ pa diamondDigraph 2 :=
            mem_pa_iff.mpr (show _ ∨ _ ∨ ((1 : Fin 3) = 1 ∧ (2 : Fin 3) = 2) by
              exact Or.inr (Or.inr ⟨rfl, rfl⟩))
          have hne01 : (⟨0, hadj02⟩ : pa diamondDigraph 2) ≠ ⟨1, hadj12⟩ := by
            intro h
            have h01 : (0 : Fin 3) = 1 := congrArg Subtype.val h
            exact absurd h01 (by decide)
          have huniv : (Finset.univ : Finset (pa diamondDigraph 2)) =
              {⟨0, hadj02⟩, ⟨1, hadj12⟩} := by
            ext u
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have hadj := u.2
            rw [mem_pa_iff] at hadj
            rcases u with ⟨u, _⟩
            fin_cases u <;> simp_all [diamondDigraph]
          rw [huniv, Finset.sum_insert (by simp [hne01]), Finset.sum_singleton]
      continuous_cdf := by
        intro i
        have hmeas_ε : ∀ k : Fin 3, Measurable (fun ω : Fin 3 → ℝ ↦ (diamondNoise k ω : ℝ)) :=
          hiid.measurable
        fin_cases i
        · change Continuous (ProbabilityTheory.cdf (μ.map fun ω ↦ (diamondVar 0 ω : ℝ)))
          have hmap0 : (μ.map fun ω ↦ (diamondVar 0 ω : ℝ)) = ν := hiid.map_eq 0
          rw [hmap0]
          exact Measure.continuous_cdf_of_noAtoms ν
        · change Continuous (ProbabilityTheory.cdf (μ.map fun ω ↦ (diamondVar 1 ω : ℝ)))
          have hfun1 : (fun ω : Fin 3 → ℝ ↦ (diamondVar 1 ω : ℝ)) =
              (fun ω ↦ (diamondNoise 0 ω : ℝ)) + (fun ω ↦ (diamondNoise 1 ω : ℝ)) := by
            ext ω; simp [diamondVar]
          have hind01 : IndepFun (fun ω ↦ (diamondNoise 0 ω : ℝ))
              (fun ω ↦ (diamondNoise 1 ω : ℝ)) μ :=
            hiid.iIndepFun.indepFun (show (0 : Fin 3) ≠ 1 by decide)
          have hmap1 : μ.map (fun ω ↦ (diamondNoise 1 ω : ℝ)) = ν := hiid.map_eq 1
          have hnull1 : NullSingletonClass (μ.map fun ω ↦ (diamondNoise 1 ω : ℝ)) := by
            rw [hmap1]; exact hnull_ν
          rw [hfun1]
          have hnull_sum1 : NullSingletonClass (μ.map ((fun ω ↦ (diamondNoise 0 ω : ℝ)) +
              (fun ω ↦ (diamondNoise 1 ω : ℝ)))) :=
            nullSingletonClass_map_add_of_indepFun (hmeas_ε 0) (hmeas_ε 1) hind01
          exact Measure.continuous_cdf_of_noAtoms _
        · change Continuous (ProbabilityTheory.cdf (μ.map fun ω ↦ (diamondVar 2 ω : ℝ)))
          have hfun2 : (fun ω : Fin 3 → ℝ ↦ (diamondVar 2 ω : ℝ)) =
              ((fun ω ↦ 2 * (diamondNoise 0 ω : ℝ)) + (fun ω ↦ (diamondNoise 1 ω : ℝ))) +
                (fun ω ↦ (diamondNoise 2 ω : ℝ)) := by
            ext ω; simp only [diamondVar, NNReal.coe_add, Pi.add_apply]; ring
          let g : Fin 3 → (Fin 3 → ℝ) → ℝ :=
            fun k ω ↦ if k = 0 then 2 * (diamondNoise 0 ω : ℝ) else (diamondNoise k ω : ℝ)
          have hg_meas : ∀ k : Fin 3, Measurable (g k) := by
            intro k
            fin_cases k <;> dsimp only [g]
            · exact (hmeas_ε 0).const_mul 2
            · exact hmeas_ε 1
            · exact hmeas_ε 2
          have hg_indep : iIndepFun g μ := by
            have hcomp := hiid.iIndepFun.comp
              (fun (k : Fin 3) (x : ℝ) ↦ if k = 0 then 2 * x else x)
              (fun k ↦ by split_ifs <;> fun_prop)
            refine hcomp.congr fun k ↦ ae_of_all _ fun ω ↦ ?_
            fin_cases k <;> simp [g]
          have hind012 : IndepFun ((fun ω ↦ 2 * (diamondNoise 0 ω : ℝ)) +
              (fun ω ↦ (diamondNoise 1 ω : ℝ))) (fun ω ↦ (diamondNoise 2 ω : ℝ)) μ := by
            simpa [g] using hg_indep.indepFun_add_left hg_meas 0 1 2 (by decide) (by decide)
          have hmap2 : μ.map (fun ω ↦ (diamondNoise 2 ω : ℝ)) = ν := hiid.map_eq 2
          have hnull2 : NullSingletonClass (μ.map fun ω ↦ (diamondNoise 2 ω : ℝ)) := by
            rw [hmap2]; exact hnull_ν
          rw [hfun2]
          have hnull_sum2 : NullSingletonClass (μ.map
              (((fun ω ↦ 2 * (diamondNoise 0 ω : ℝ)) + (fun ω ↦ (diamondNoise 1 ω : ℝ))) +
                (fun ω ↦ (diamondNoise 2 ω : ℝ)))) :=
            nullSingletonClass_map_add_of_indepFun ((hmeas_ε 0).const_mul 2 |>.add (hmeas_ε 1))
              (hmeas_ε 2) hind012
          exact Measure.continuous_cdf_of_noAtoms _ }
  exact ⟨M, rfl, Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩),
    fun _ _ ↦ Iff.rfl⟩

end NonVacuity

end Papers.arxiv_2604_04118
