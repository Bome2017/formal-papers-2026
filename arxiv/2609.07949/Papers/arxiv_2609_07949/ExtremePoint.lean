module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Extreme-Point Structure of the Tree Multicommodity Flow Relaxation

This module formalizes the polyhedral representation, compact extreme-point maximization, and
contracted-tree counting contradiction underlying the Könemann–Parekh–Pritchard iterated
relaxation method for unit-demand multicommodity flow on trees, proved under standard Lean
axioms.

Given a finite tree `T`, a nonempty active request set `F'`, an active edge set `E'` whose
edges each satisfy `edgeLoad hT s t F' e ≥ c' e + 3` with `c' e ≥ 1`, and an extreme point
`y_star` of the active LP polyhedron, we show that `y_star` cannot have strictly fractional
coordinates `(0 < y_star u < 1` for all `u : F')`:
1. The tight edge-incidence rows at `y_star` span `F' → ℝ`, yielding a subset `E'' ⊆ E'` of
   `|F'|` tight edges with pairwise distinct incidence rows.
2. Contracting `E(T) \ E''` via `SimpleGraph.contractCompl` yields a tree `T''` on `|F'| + 1`
   vertices and `|F'|` edges.
3. Every leaf of `T''` contains at least `c' e + 3 ≥ 4` endpoints of requests in `F'`, and
   every degree-two vertex of `T''` contains at least `2` endpoints of requests in `F'` (since
   having `0` endpoints makes its two incident edge rows identical, while having `1` endpoint
   equates a coordinate `y_star u₀ ∈ (0, 1)` to an integer capacity difference).
4. Hence `endPts(v) + 2 * deg_{T''}(v) ≥ 6` at every vertex `v` of `T''`, contradicting
   `∑_v endPts(v) ≤ 2 |F'|` and `∑_v deg_{T''}(v) = 2 |F'|`.

## Main declarations

- `Papers.arxiv_2609_07949.kppRowVec`: zero-one edge-request incidence row on `F'`.
- `Papers.arxiv_2609_07949.kppDual`, `Papers.arxiv_2609_07949.kppRhs`: linear functionals
  and right-hand sides encoding `{y : F' → ℝ | (∀ u, 0 ≤ y u ≤ 1) ∧ ∀ e ∈ E', load(e) ≤ c' e}`
  as a `TauCeti.polyhedron`.
- `Papers.arxiv_2609_07949.mem_kppPolyhedron_iff`: membership equivalence for the active KPP
  polyhedron.
- `Papers.arxiv_2609_07949.exists_extreme_maximizer_kppPolyhedron`: existence of an
  extreme-point maximizer of the linear objective `∑ u : F', w u.1 * y u`.
- `Papers.arxiv_2609_07949.false_of_strictly_fractional_tightEdges`: contracted-tree degree
  and endpoint counting contradiction ruling out strictly fractional extreme points when all
  active edges have load at least `c' e + 3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:rounding` (`thm:kpp`, lines 130--146).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Polyhedral Representation and Extreme-Point Maximizer Existence -/

section PolyhedronRepresentation

variable {V ι : Type*} {T : SimpleGraph V}

/-- Zero-one edge-request incidence row `1_{e ∈ Path(u)}` of edge `e` restricted to an active
request finset `F'`. -/
noncomputable def kppRowVec (hT : T.IsTree) {F' : Finset ι} (s t : ι → V) (e : Sym2 V)
    (u : F') : ℝ :=
  @ite ℝ (usesEdge hT s t u.1 e) (Classical.propDecidable _) 1 0

theorem kppRowVec_def (hT : T.IsTree) {F' : Finset ι} (s t : ι → V) (e : Sym2 V) :
    kppRowVec (F' := F') hT s t e = fun u : F' ↦
      @ite ℝ (usesEdge hT s t u.1 e) (Classical.propDecidable _) 1 0 := by rfl

theorem kppRowVec_apply (hT : T.IsTree) {F' : Finset ι} (s t : ι → V) (e : Sym2 V) (u : F') :
    kppRowVec hT s t e u =
      @ite ℝ (usesEdge hT s t u.1 e) (Classical.propDecidable _) 1 0 := by rfl

theorem kppRowVec_of_usesEdge {hT : T.IsTree} {F' : Finset ι} {s t : ι → V} {e : Sym2 V}
    {u : F'} (h : usesEdge hT s t u.1 e) : kppRowVec hT s t e u = 1 := by
  rw [kppRowVec_apply]
  split_ifs
  rfl

theorem kppRowVec_of_not_usesEdge {hT : T.IsTree} {F' : Finset ι} {s t : ι → V} {e : Sym2 V}
    {u : F'} (h : ¬usesEdge hT s t u.1 e) : kppRowVec hT s t e u = 0 := by
  rw [kppRowVec_apply]
  split_ifs
  rfl

theorem kppRowVec_nonneg (hT : T.IsTree) {F' : Finset ι} (s t : ι → V) (e : Sym2 V) (u : F') :
    0 ≤ kppRowVec hT s t e u := by
  rw [kppRowVec_apply]
  split_ifs <;> norm_num

/-- Dual linear functionals defining the active KPP LP polyhedron on `F' → ℝ`:
lower box bounds `y u ≥ 0`, upper box bounds `-y u ≥ -1`, and edge capacity constraints
`-∑ u : F', kppRowVec hT s t e.1 u * y u ≥ -(c' e.1)`. -/
noncomputable def kppDual (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)}
    (s t : ι → V) : F' ⊕ F' ⊕ E' → Module.Dual ℝ (F' → ℝ)
  | .inl u => LinearMap.proj u
  | .inr (.inl u) => -LinearMap.proj u
  | .inr (.inr e) =>
    -(∑ u : F', kppRowVec hT s t e.1 u • (LinearMap.proj u : Module.Dual ℝ (F' → ℝ)))

/-- Right-hand side thresholds paired with `kppDual` in `TauCeti.polyhedron`. -/
def kppRhs (F' : Finset ι) (E' : Finset (Sym2 V)) (c' : Sym2 V → ℕ) : F' ⊕ F' ⊕ E' → ℝ
  | .inl _ => 0
  | .inr (.inl _) => -1
  | .inr (.inr e) => -(c' e.1 : ℝ)

@[simp, grind =]
theorem kppDual_inl_apply (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)}
    (s t : ι → V) (u : F') (y : F' → ℝ) :
    kppDual (E' := E') hT s t (.inl u) y = y u := by rfl

@[simp, grind =]
theorem kppDual_inr_inl_apply (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)}
    (s t : ι → V) (u : F') (y : F' → ℝ) :
    kppDual (E' := E') hT s t (.inr (.inl u)) y = -y u := by rfl

@[simp, grind =]
theorem kppDual_inr_inr_apply (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)}
    (s t : ι → V) (e : E') (y : F' → ℝ) :
    kppDual hT s t (.inr (.inr e)) y = -∑ u : F', kppRowVec hT s t e.1 u * y u := by
  simp [kppDual, LinearMap.sum_apply, smul_eq_mul]

@[simp, grind =]
theorem kppRhs_inl (F' : Finset ι) (E' : Finset (Sym2 V)) (c' : Sym2 V → ℕ) (u : F') :
    kppRhs F' E' c' (.inl u) = 0 := by rfl

@[simp, grind =]
theorem kppRhs_inr_inl (F' : Finset ι) (E' : Finset (Sym2 V)) (c' : Sym2 V → ℕ) (u : F') :
    kppRhs F' E' c' (.inr (.inl u)) = -1 := by rfl

@[simp, grind =]
theorem kppRhs_inr_inr (F' : Finset ι) (E' : Finset (Sym2 V)) (c' : Sym2 V → ℕ) (e : E') :
    kppRhs F' E' c' (.inr (.inr e)) = -(c' e.1 : ℝ) := by rfl

/-- Characterization of membership in the active KPP polyhedron on `F' → ℝ`. -/
theorem mem_kppPolyhedron_iff (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)}
    (s t : ι → V) (c' : Sym2 V → ℕ) (y : F' → ℝ) :
    y ∈ TauCeti.polyhedron (kppDual (F' := F') (E' := E') hT s t) (kppRhs F' E' c') ↔
      (∀ u : F', 0 ≤ y u ∧ y u ≤ 1) ∧
        ∀ e : E', (∑ u : F', kppRowVec hT s t e.1 u * y u) ≤ (c' e.1 : ℝ) := by
  rw [TauCeti.mem_polyhedron]
  constructor
  · intro h
    refine ⟨fun u ↦ ⟨h (.inl u), ?_⟩, fun e ↦ ?_⟩
    · have h1 := h (.inr (.inl u))
      simp only [kppRhs_inr_inl, kppDual_inr_inl_apply, neg_le_neg_iff] at h1
      exact h1
    · have he := h (.inr (.inr e))
      simp only [kppRhs_inr_inr, kppDual_inr_inr_apply, neg_le_neg_iff] at he
      exact he
  · rintro ⟨hbox, hedge⟩ j
    rcases j with u | u | e
    · exact (hbox u).1
    · simp only [kppRhs_inr_inl, kppDual_inr_inl_apply, neg_le_neg_iff]
      exact (hbox u).2
    · simp only [kppRhs_inr_inr, kppDual_inr_inr_apply, neg_le_neg_iff]
      exact hedge e

private theorem isCompact_kppPolyhedron (hT : T.IsTree) {F' : Finset ι} {E' : Finset (Sym2 V)}
    (s t : ι → V) (c' : Sym2 V → ℕ) :
    IsCompact (TauCeti.polyhedron (kppDual (F' := F') (E' := E') hT s t) (kppRhs F' E' c')) := by
  set φ := kppDual (F' := F') (E' := E') hT s t
  set b := kppRhs F' E' c'
  set P := TauCeti.polyhedron φ b
  have hP_eq : P = ⋂ j : F' ⊕ F' ⊕ E', {y : F' → ℝ | b j ≤ φ j y} := by
    ext y
    simp [P, TauCeti.mem_polyhedron]
  have hP_closed : IsClosed P := by
    rw [hP_eq]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const (φ j).continuous_of_finiteDimensional
  have hP_sub : P ⊆ Set.pi Set.univ fun _ : F' ↦ Set.Icc (0 : ℝ) 1 := fun y hy u _ ↦
    ((mem_kppPolyhedron_iff hT s t c' y).mp hy).1 u
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hP_closed hP_sub

/-- Every nonempty active KPP polyhedron contains an extreme point `y_star` whose objective
value `∑ u : F', w u.1 * y_star u` is at least that of any given feasible point `y₀`. -/
theorem exists_extreme_maximizer_kppPolyhedron (hT : T.IsTree) {F' : Finset ι}
    {E' : Finset (Sym2 V)} (s t : ι → V) (c' : Sym2 V → ℕ) (w : ι → ℝ) (y₀ : F' → ℝ)
    (hy₀ : y₀ ∈ TauCeti.polyhedron (kppDual (F' := F') (E' := E') hT s t) (kppRhs F' E' c')) :
    ∃ y_star ∈ (TauCeti.polyhedron
        (kppDual (F' := F') (E' := E') hT s t) (kppRhs F' E' c')).extremePoints ℝ,
      (∑ u : F', w u.1 * y₀ u) ≤ ∑ u : F', w u.1 * y_star u := by
  classical
  set φ := kppDual (F' := F') (E' := E') hT s t
  set b := kppRhs F' E' c'
  set P := TauCeti.polyhedron φ b
  let L : (F' → ℝ) →ₗ[ℝ] ℝ := ∑ u : F', w u.1 • LinearMap.proj u
  have hL_apply : ∀ y : F' → ℝ, L y = ∑ u : F', w u.1 * y u := fun y ↦ by
    simp [L, LinearMap.sum_apply, smul_eq_mul]
  have hP_compact : IsCompact P := isCompact_kppPolyhedron hT s t c'
  obtain ⟨y₁, hy₁P, hy₁_max⟩ :=
    hP_compact.exists_isMaxOn ⟨y₀, hy₀⟩ L.continuous_of_finiteDimensional.continuousOn
  let M : Set (F' → ℝ) := {y ∈ P | L y₁ ≤ L y}
  let actFinset : (F' → ℝ) → Finset (F' ⊕ F' ⊕ E') :=
    fun y ↦ Finset.univ.filter fun j ↦ φ j y = b j
  let S_cards : Finset ℕ :=
    (Finset.Iic (Fintype.card (F' ⊕ F' ⊕ E'))).filter fun k ↦ ∃ y ∈ M, (actFinset y).card = k
  have hS_ne : S_cards.Nonempty := by
    refine ⟨(actFinset y₁).card, Finset.mem_filter.mpr ⟨?_, y₁, ⟨hy₁P, le_rfl⟩, rfl⟩⟩
    exact Finset.mem_Iic.mpr (Finset.card_filter_le _ _)
  have hk_mem : S_cards.max' hS_ne ∈ S_cards := Finset.max'_mem S_cards hS_ne
  obtain ⟨_, y_star, ⟨hy_starP, hy_starL⟩, hy_star_card⟩ := Finset.mem_filter.mp hk_mem
  have h_card_max : ∀ y ∈ M, (actFinset y).card ≤ (actFinset y_star).card := fun y hyM ↦ by
    rw [hy_star_card]
    exact Finset.le_max' S_cards _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Iic.mpr (Finset.card_filter_le _ _), y, hyM, rfl⟩)
  refine ⟨y_star, (TauCeti.mem_extremePoints_polyhedron_iff).mpr ⟨hy_starP, ?_⟩, ?_⟩
  · intro d hd_act
    by_contra hd_ne
    let d' : F' → ℝ := if 0 ≤ L d then d else -d
    have hd'_ne : d' ≠ 0 := by
      dsimp only [d']
      split_ifs <;> simp [hd_ne]
    have hd'_L : 0 ≤ L d' := by
      dsimp only [d']
      split_ifs with h
      · exact h
      · rw [map_neg]
        linarith
    have hd'_act : ∀ j ∈ TauCeti.activeSet φ b y_star, φ j d' = 0 := fun j hj ↦ by
      dsimp only [d']
      split_ifs
      · exact hd_act j hj
      · rw [map_neg, hd_act j hj, neg_zero]
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hd'_ne
    have hB_ne : (Finset.univ.filter fun j : F' ⊕ F' ⊕ E' ↦ φ j d' < 0).Nonempty := by
      rcases lt_or_gt_of_ne hu₀ with hlt | hgt
      · exact ⟨.inl u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      · refine ⟨.inr (.inl u₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp only [φ, kppDual_inr_inl_apply, Left.neg_neg_iff]
        exact hgt
    set B := Finset.univ.filter fun j : F' ⊕ F' ⊕ E' ↦ φ j d' < 0
    obtain ⟨j_min, hj_minB, hj_min⟩ :=
      B.exists_min_image (fun j ↦ (φ j y_star - b j) / (-φ j d')) hB_ne
    set t_step : ℝ := (φ j_min y_star - b j_min) / (-φ j_min d')
    have hj_min_neg : φ j_min d' < 0 := (Finset.mem_filter.mp hj_minB).2
    have hj_min_not_act : φ j_min y_star ≠ b j_min := fun heq ↦ by
      have h0 := hd'_act j_min (TauCeti.mem_activeSet.mpr heq)
      linarith
    have hj_min_slack : 0 < φ j_min y_star - b j_min := by
      have hle : b j_min ≤ φ j_min y_star := (TauCeti.mem_polyhedron.mp hy_starP) j_min
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) (sub_ne_zero.mpr hj_min_not_act).symm
    have ht_pos : 0 < t_step := div_pos hj_min_slack (neg_pos.mpr hj_min_neg)
    let y_next : F' → ℝ := y_star + t_step • d'
    have hy_nextP : y_next ∈ P := by
      rw [TauCeti.mem_polyhedron]
      intro j
      have hmap : φ j y_next = φ j y_star + t_step * φ j d' := by
        simp [y_next, map_add, map_smul, smul_eq_mul]
      rw [hmap]
      have hle_j : b j ≤ φ j y_star := (TauCeti.mem_polyhedron.mp hy_starP) j
      by_cases hjd : φ j d' < 0
      · have hjB : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjd⟩
        have hstep_le : t_step ≤ (φ j y_star - b j) / (-φ j d') := hj_min j hjB
        have hmul := (le_div_iff₀ (neg_pos.mpr hjd)).mp hstep_le
        linarith
      · push Not at hjd
        have hnn : 0 ≤ t_step * φ j d' := mul_nonneg ht_pos.le hjd
        linarith
    have hy_nextM : y_next ∈ M := by
      refine ⟨hy_nextP, ?_⟩
      have hmap : L y_next = L y_star + t_step * L d' := by
        simp [y_next, map_add, map_smul, smul_eq_mul]
      have hnn : 0 ≤ t_step * L d' := mul_nonneg ht_pos.le hd'_L
      linarith
    have hsub_act : actFinset y_star ⊂ actFinset y_next := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj ↦ ?_, fun heq_set ↦ ?_⟩
      · have hj_eq : φ j y_star = b j := (Finset.mem_filter.mp hj).2
        have hjd0 : φ j d' = 0 := hd'_act j (TauCeti.mem_activeSet.mpr hj_eq)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp [y_next, map_add, map_smul, hjd0, hj_eq]
      · have hj_in_next : j_min ∈ actFinset y_next := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hne_denom : -φ j_min d' ≠ 0 := ne_of_gt (neg_pos.mpr hj_min_neg)
          have hmap : φ j_min y_next = φ j_min y_star + t_step * φ j_min d' := by
            simp [y_next, map_add, map_smul, smul_eq_mul]
          rw [hmap]
          have hmul : t_step * (-φ j_min d') = φ j_min y_star - b j_min :=
            div_mul_cancel₀ _ hne_denom
          linarith
        rw [← heq_set] at hj_in_next
        exact hj_min_not_act (Finset.mem_filter.mp hj_in_next).2
    exact not_lt_of_ge (h_card_max y_next hy_nextM) (Finset.card_lt_card hsub_act)
  · rw [← hL_apply, ← hL_apply]
    exact (hy₁_max hy₀).trans hy_starL

end PolyhedronRepresentation

/-! ### 2. Full-Rank Tight Edges and Degree-Two Tree Path Lemmas -/

section TightEdgeRankAndPaths

private theorem exists_fullRank_tightEdges {V ι : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {F' : Finset ι} {E'_tight : Finset (Sym2 V)} (s t : ι → V)
    (h_sep : ∀ d : F' → ℝ,
      (∀ e ∈ E'_tight, ∑ u : F', kppRowVec hT s t e u * d u = 0) → d = 0) :
    ∃ E'' ⊆ E'_tight, E''.card = F'.card ∧
      Set.InjOn (kppRowVec hT s t (F' := F')) (E'' : Set (Sym2 V)) := by
  classical
  let R : Sym2 V → (F' → ℝ) := kppRowVec hT s t (F' := F')
  set W : Submodule ℝ (F' → ℝ) := Submodule.span ℝ (R '' (E'_tight : Set (Sym2 V)))
  have hcard_le_finrank : Fintype.card F' ≤ Module.finrank ℝ W := by
    by_contra! hlt
    let B := Module.finBasis ℝ W
    let ψ : (F' → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
      LinearMap.pi fun i ↦ ∑ u : F', (B i).1 u • LinearMap.proj u
    have hψ_apply : ∀ (d : F' → ℝ) (i : Fin (Module.finrank ℝ W)),
        ψ d i = ∑ u : F', (B i).1 u * d u := fun d i ↦ by
      simp [ψ, LinearMap.sum_apply, smul_eq_mul]
    have hdim := LinearMap.finrank_range_add_finrank_ker ψ
    rw [Module.finrank_pi] at hdim
    have hran : Module.finrank ℝ (LinearMap.range ψ) ≤ Module.finrank ℝ W := by
      refine (Submodule.finrank_le _).trans_eq ?_
      rw [Module.finrank_pi, Fintype.card_fin]
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ψ) := by omega
    have hker_ne : LinearMap.ker ψ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let φ_d : (F' → ℝ) →ₗ[ℝ] ℝ := ∑ u : F', d u • LinearMap.proj u
    have hφ_d : ∀ v : F' → ℝ, φ_d v = ∑ u : F', v u * d u := fun v ↦ by
      simp [φ_d, LinearMap.sum_apply, smul_eq_mul, mul_comm]
    have hd_B : ∀ i : Fin (Module.finrank ℝ W), φ_d (B i).1 = 0 := fun i ↦ by
      rw [hφ_d, ← hψ_apply d i, show ψ d = 0 from LinearMap.mem_ker.mp hd_ker, Pi.zero_apply]
    have hd_orth_W : ∀ v ∈ W, φ_d v = 0 := by
      intro v hv
      have hv_eq : (⟨v, hv⟩ : W) = ∑ i, B.repr ⟨v, hv⟩ i • B i := (B.sum_repr ⟨v, hv⟩).symm
      change (φ_d.comp W.subtype) ⟨v, hv⟩ = 0
      rw [hv_eq, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, LinearMap.comp_apply, Submodule.coe_subtype, hd_B i, smul_zero]
    exact hd_ne (h_sep d fun e he ↦ by
      rw [← hφ_d]
      exact hd_orth_W (R e) (Submodule.subset_span ⟨e, he, rfl⟩))
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent ℝ (R '' (E'_tight : Set (Sym2 V)))
  have hb_fin : b.Finite := (E'_tight.finite_toSet.image R).subset hb_sub
  let bFin : Finset (F' → ℝ) := hb_fin.toFinset
  have hpick : ∀ v ∈ bFin, ∃ e ∈ E'_tight, R e = v := fun v hv ↦ by
    obtain ⟨e, he, rfl⟩ := hb_sub (hb_fin.mem_toFinset.mp hv)
    exact ⟨e, he, rfl⟩
  choose g hg_mem hg_eq using hpick
  let E'' : Finset (Sym2 V) := bFin.attach.image fun v ↦ g v.1 v.2
  have hE''_sub : E'' ⊆ E'_tight := by
    intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact hg_mem v.1 v.2
  have hg_inj : ∀ v₁ v₂ : bFin, g v₁.1 v₁.2 = g v₂.1 v₂.2 → v₁ = v₂ := fun v₁ v₂ hgeq ↦
    Subtype.ext (by rw [← hg_eq v₁.1 v₁.2, ← hg_eq v₂.1 v₂.2, hgeq])
  have hE''_card : E''.card = bFin.card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_attach]
  have hR_inj : Set.InjOn R (E'' : Set (Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ hReq
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    rw [hg_eq v₁.1 v₁.2, hg_eq v₂.1 v₂.2] at hReq
    rw [Subtype.ext hReq]
  have hb_card_le : bFin.card ≤ Fintype.card F' := by
    let incl : bFin → b := fun v ↦ ⟨v.1, hb_fin.mem_toFinset.mp v.2⟩
    have hincl_inj : Function.Injective incl := fun v₁ v₂ h ↦
      Subtype.ext (congrArg (fun x : b ↦ x.1) h)
    have hli' : LinearIndependent ℝ (fun v : bFin ↦ (v : F' → ℝ)) :=
      hb_li.comp incl hincl_inj
    simpa [Module.finrank_pi, Fintype.card_coe] using hli'.fintype_card_le_finrank
  have hW_le_b : Module.finrank ℝ W ≤ bFin.card := by
    have hW_eq : W = Submodule.span ℝ (bFin : Set (F' → ℝ)) := by
      dsimp only [W]
      rw [← hb_span]
      congr 1
      exact hb_fin.coe_toFinset.symm
    rw [hW_eq]
    simpa using finrank_span_le_card (bFin : Set (F' → ℝ))
  refine ⟨E'', hE''_sub, ?_, hR_inj⟩
  rw [Fintype.card_coe] at hcard_le_finrank hb_card_le
  omega

private theorem uniquePath_mem_both_of_degree_two {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsTree) {v w₁ w₂ : W} (hw : w₁ ≠ w₂)
    (hnb : G.neighborFinset v = {w₁, w₂}) {a b : W} (ha : a ≠ v) (hb : b ≠ v) :
    s(v, w₁) ∈ (hG.uniquePath a b).edges ↔ s(v, w₂) ∈ (hG.uniquePath a b).edges := by
  suffices haux : ∀ {x₁ x₂ : W}, x₁ ≠ x₂ → G.neighborFinset v = {x₁, x₂} →
      s(v, x₁) ∈ (hG.uniquePath a b).edges → s(v, x₂) ∈ (hG.uniquePath a b).edges by
    refine ⟨haux hw hnb, haux hw.symm ?_⟩
    rw [hnb, Finset.pair_comm]
  intro x₁ x₂ _ hnb' hmem₁
  have hv_supp : v ∈ (hG.uniquePath a b).support :=
    Walk.fst_mem_support_of_mem_edges _ hmem₁
  have happ := hG.uniquePath_append_of_mem_support hv_supp
  generalize hq₁ : hG.uniquePath v a = q₁
  cases q₁ with
  | nil => exact (ha.symm rfl).elim
  | @cons _ y₁ _ hadj₁ rest₁ =>
    generalize hq₂ : hG.uniquePath v b = q₂
    cases q₂ with
    | nil => exact (hb.symm rfl).elim
    | @cons _ y₂ _ hadj₂ rest₂ =>
      have hy₁_mem_p₁ : y₁ ∈ (hG.uniquePath a v).support := by
        rw [← hG.uniquePath_reverse v a, Walk.support_reverse, List.mem_reverse, hq₁]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      have hy₂_mem_p₂ : y₂ ∈ (hG.uniquePath v b).support := by
        rw [hq₂]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      have hy_ne : y₁ ≠ y₂ := fun heq ↦ by
        have hpath : ((hG.uniquePath a v).append (hG.uniquePath v b)).IsPath :=
          happ ▸ hG.uniquePath_isPath a b
        rw [heq] at hy₁_mem_p₁
        exact (hpath.ne_of_mem_support_of_append hadj₂.ne.symm hy₁_mem_p₁ hy₂_mem_p₂) rfl
      have hy₁_nb : y₁ ∈ ({x₁, x₂} : Finset W) :=
        hnb' ▸ (G.mem_neighborFinset v y₁).mpr hadj₁
      have hy₂_nb : y₂ ∈ ({x₁, x₂} : Finset W) :=
        hnb' ▸ (G.mem_neighborFinset v y₂).mpr hadj₂
      have hx₂_eq : x₂ = y₁ ∨ x₂ = y₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_nb hy₂_nb
        rcases hy₁_nb with rfl | rfl <;> rcases hy₂_nb with rfl | rfl
        · exact (hy_ne rfl).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact (hy_ne rfl).elim
      rw [← happ, Walk.edges_append, List.mem_append]
      rcases hx₂_eq with rfl | rfl
      · left
        rw [← hG.uniquePath_reverse v a, Walk.edges_reverse, List.mem_reverse, hq₁,
          Walk.edges_cons]
        exact List.mem_cons_self
      · right
        rw [hq₂, Walk.edges_cons]
        exact List.mem_cons_self

private theorem uniquePath_mem_xor_of_degree_two_start {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsTree) {v w₁ w₂ : W} (hw : w₁ ≠ w₂)
    (hnb : G.neighborFinset v = {w₁, w₂}) {b : W} (hb : b ≠ v) :
    (s(v, w₁) ∈ (hG.uniquePath v b).edges ∧ s(v, w₂) ∉ (hG.uniquePath v b).edges) ∨
      (s(v, w₁) ∉ (hG.uniquePath v b).edges ∧ s(v, w₂) ∈ (hG.uniquePath v b).edges) := by
  have hpath := hG.uniquePath_isPath v b
  generalize hp : hG.uniquePath v b = p
  cases p with
  | nil => exact (hb.symm rfl).elim
  | @cons _ y _ hadj rest =>
    rw [hp] at hpath
    obtain ⟨_, hv_not_rest⟩ := (Walk.cons_isPath_iff hadj rest).mp hpath
    have hnot_mem_rest : ∀ z : W, s(v, z) ∉ rest.edges := fun z hmem ↦
      hv_not_rest (Walk.fst_mem_support_of_mem_edges rest hmem)
    have hy_nb : y ∈ ({w₁, w₂} : Finset W) := hnb ▸ (G.mem_neighborFinset v y).mpr hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_nb
    have hw₂_adj : G.Adj v w₂ := (G.mem_neighborFinset v w₂).mp (by simp [hnb])
    have hneq_edges : s(v, w₁) ≠ s(v, w₂) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h12⟩ | ⟨hv₂, _⟩
      · exact hw h12
      · exact hw₂_adj.ne hv₂
    rcases hy_nb with rfl | rfl
    · left
      refine ⟨List.mem_cons_self, fun hmem ↦ ?_⟩
      rcases List.mem_cons.mp hmem with heq | hrest
      · exact hneq_edges heq.symm
      · exact hnot_mem_rest w₂ hrest
    · right
      refine ⟨fun hmem ↦ ?_, List.mem_cons_self⟩
      rcases List.mem_cons.mp hmem with heq | hrest
      · exact hneq_edges heq
      · exact hnot_mem_rest w₁ hrest

end TightEdgeRankAndPaths

/-! ### 3. Contracted-Tree Counting Contradiction for Strictly Fractional Extreme Points -/

section StrictlyFractionalContradiction

/-- **Contracted-tree counting contradiction**: in any finite tree `T`, if `F'` is nonempty,
every active edge `e ∈ E'` satisfies `c' e ≥ 1` and `edgeLoad hT s t F' e ≥ c' e + 3`, and the
tight edge-incidence rows at `y_star` separate points on `F' → ℝ`, then `y_star` cannot satisfy
`0 < y_star u < 1` for every `u : F'`. -/
theorem false_of_strictly_fractional_tightEdges {V ι : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {F' : Finset ι} (hF' : F'.Nonempty)
    {E' : Finset (Sym2 V)} (hE'_sub : (E' : Set (Sym2 V)) ⊆ T.edgeSet)
    {c' : Sym2 V → ℕ} (hc' : ∀ e ∈ E', 1 ≤ c' e)
    {s t : ι → V} (hunrel : ∀ e ∈ E', c' e + 3 ≤ edgeLoad hT s t F' e)
    {y_star : F' → ℝ} (hy_frac : ∀ u : F', 0 < y_star u ∧ y_star u < 1)
    {E'_tight : Finset (Sym2 V)} (hEt_sub : E'_tight ⊆ E')
    (hEt_eq : ∀ e ∈ E'_tight, (∑ u : F', kppRowVec hT s t e u * y_star u) = (c' e : ℝ))
    (h_sep : ∀ d : F' → ℝ,
      (∀ e ∈ E'_tight, ∑ u : F', kppRowVec hT s t e u * d u = 0) → d = 0) :
    False := by
  classical
  cases nonempty_fintype V
  obtain ⟨E'', hE''_tight, hE''_card, hR_inj⟩ :=
    exists_fullRank_tightEdges hT s t h_sep
  have hE''_E' : E'' ⊆ E' := hE''_tight.trans hEt_sub
  have hE''_T : E'' ⊆ T.edgeFinset := fun e he ↦ T.mem_edgeFinset.mpr (hE'_sub (hE''_E' he))
  set H := T.deleteEdges (E'' : Set (Sym2 V))
  set q := H.connectedComponentMk
  set T'' := T.contractCompl E''
  have hT'' : T''.IsTree := hT.isTree_contractCompl E''
  have hcard_V'' : Fintype.card H.ConnectedComponent = F'.card + 1 := by
    rw [hT.card_contractCompl hE''_T, hE''_card]
  have hcard_E''_T'' : T''.edgeFinset.card = F'.card := by
    have hbij := Fintype.card_congr (hT.contractComplEdgeEquiv hE''_T)
    rw [Fintype.card_coe, Fintype.card_coe] at hbij
    exact hbij.trans hE''_card
  have hF'_pos : 1 ≤ F'.card := Finset.card_pos.mpr hF'
  have htwo_le_V'' : 2 ≤ Fintype.card H.ConnectedComponent := by omega
  let endPts : H.ConnectedComponent → Finset F' :=
    fun v ↦ Finset.univ.filter fun u : F' ↦ q (s u.1) = v ∨ q (t u.1) = v
  have hsum_endPts_le : (∑ v : H.ConnectedComponent, (endPts v).card) ≤ 2 * F'.card := by
    calc
      (∑ v : H.ConnectedComponent, (endPts v).card)
        = ∑ u : F', (Finset.univ.filter fun v : H.ConnectedComponent ↦
            q (s u.1) = v ∨ q (t u.1) = v).card := by
          simp only [endPts, Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _u : F', 2 := Finset.sum_le_sum fun u _ ↦ by
          have hset_eq : (Finset.univ.filter fun v : H.ConnectedComponent ↦
              q (s u.1) = v ∨ q (t u.1) = v) = {q (s u.1), q (t u.1)} := by
            ext v
            simp [eq_comm]
          rw [hset_eq]
          exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * F'.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
  have hpointwise : ∀ v : H.ConnectedComponent,
      6 ≤ (endPts v).card + 2 * T''.degree v := by
    intro v
    have hdeg_ge_one : 1 ≤ T''.degree v := hT''.one_le_degree htwo_le_V'' v
    by_cases hdeg1 : T''.degree v = 1
    · have hv_leaf : v ∈ T''.leaves := T''.mem_leaves_iff.mpr hdeg1
      obtain ⟨w, hvw, -⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
      obtain ⟨_, x, y, hqx, hqy, hxy, he_mem⟩ := (T.contractCompl_adj E'' v w).mp hvw
      have he_E' : s(x, y) ∈ E' := hE''_E' he_mem
      have hload_le : edgeLoad hT s t F' s(x, y) ≤ (endPts v).card := by
        rw [edgeLoad_eq_card_filter, ← Finset.card_image_of_injective (endPts v)
          Subtype.val_injective]
        refine Finset.card_le_card fun f hf ↦ ?_
        obtain ⟨hf_F', hf_use⟩ := Finset.mem_filter.mp hf
        have hcorr := hT.mem_uniquePath_edges_contractCompl_iff (s f) (t f) hxy he_mem
        have hmem_T'' : s(v, w) ∈ (hT''.uniquePath (q (s f)) (q (t f))).edges := by
          rw [← hqx, ← hqy]
          exact hcorr.1.mpr hf_use
        have hq_ne : q (s f) ≠ q (t f) := fun hq_eq ↦
          hcorr.2.mp hq_eq s(x, y) he_mem hf_use
        have hend := (usesEdge_leaf_edge_iff hT'' (s := fun g ↦ q (s g))
          (t := fun g ↦ q (t g)) hq_ne hv_leaf hvw).mp (usesEdge_iff.mpr hmem_T'')
        exact Finset.mem_image.mpr
          ⟨⟨f, hf_F'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hend⟩, rfl⟩
      have hc_one : 1 ≤ c' s(x, y) := hc' s(x, y) he_E'
      have hunr := hunrel s(x, y) he_E'
      omega
    · by_cases hdeg2 : T''.degree v = 2
      · have hnb_card : (T''.neighborFinset v).card = 2 := by
          rw [T''.card_neighborFinset_eq_degree]
          exact hdeg2
        obtain ⟨w₁, w₂, hw_ne, hnb_eq⟩ := Finset.card_eq_two.mp hnb_card
        have hvw₁ : T''.Adj v w₁ := (T''.mem_neighborFinset v w₁).mp (by simp [hnb_eq])
        have hvw₂ : T''.Adj v w₂ := (T''.mem_neighborFinset v w₂).mp (by simp [hnb_eq])
        obtain ⟨_, x₁, y₁, hqx₁, hqy₁, hxy₁, he₁_mem⟩ := (T.contractCompl_adj E'' v w₁).mp hvw₁
        obtain ⟨_, x₂, y₂, hqx₂, hqy₂, hxy₂, he₂_mem⟩ := (T.contractCompl_adj E'' v w₂).mp hvw₂
        set e₁ := s(x₁, y₁)
        set e₂ := s(x₂, y₂)
        have he_ne : e₁ ≠ e₂ := by
          intro heq
          have hmap_eq : Sym2.map q e₁ = Sym2.map q e₂ := congrArg (Sym2.map q) heq
          have hm₁ : Sym2.map q e₁ = s(v, w₁) := by
            simp only [e₁, Sym2.map_mk]
            exact congrArg₂ (fun a b ↦ s(a, b)) hqx₁ hqy₁
          have hm₂ : Sym2.map q e₂ = s(v, w₂) := by
            simp only [e₂, Sym2.map_mk]
            exact congrArg₂ (fun a b ↦ s(a, b)) hqx₂ hqy₂
          rw [hm₁, hm₂] at hmap_eq
          rcases Sym2.eq_iff.mp hmap_eq with ⟨_, h12⟩ | ⟨hv₂, _⟩
          · exact hw_ne h12
          · exact hvw₂.ne hv₂
        have hrow_iff₁ : ∀ u : F', usesEdge hT s t u.1 e₁ ↔
            s(v, w₁) ∈ (hT''.uniquePath (q (s u.1)) (q (t u.1))).edges := fun u ↦ by
          rw [usesEdge_iff, ← hqx₁, ← hqy₁]
          exact (hT.mem_uniquePath_edges_contractCompl_iff (s u.1) (t u.1) hxy₁ he₁_mem).1.symm
        have hrow_iff₂ : ∀ u : F', usesEdge hT s t u.1 e₂ ↔
            s(v, w₂) ∈ (hT''.uniquePath (q (s u.1)) (q (t u.1))).edges := fun u ↦ by
          rw [usesEdge_iff, ← hqx₂, ← hqy₂]
          exact (hT.mem_uniquePath_edges_contractCompl_iff (s u.1) (t u.1) hxy₂ he₂_mem).1.symm
        have hrow_eq_off : ∀ u : F', u ∉ endPts v →
            kppRowVec hT s t e₁ u = kppRowVec hT s t e₂ u := fun u hu_not ↦ by
          have hnot_or : ¬(q (s u.1) = v ∨ q (t u.1) = v) := fun hor ↦
            hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hor⟩)
          push Not at hnot_or
          have hiff := uniquePath_mem_both_of_degree_two hT'' hw_ne hnb_eq hnot_or.1 hnot_or.2
          have hu_iff : usesEdge hT s t u.1 e₁ ↔ usesEdge hT s t u.1 e₂ :=
            (hrow_iff₁ u).trans (hiff.trans (hrow_iff₂ u).symm)
          by_cases h1 : usesEdge hT s t u.1 e₁
          · rw [kppRowVec_of_usesEdge h1, kppRowVec_of_usesEdge (hu_iff.mp h1)]
          · rw [kppRowVec_of_not_usesEdge h1,
              kppRowVec_of_not_usesEdge (fun hm ↦ h1 (hu_iff.mpr hm))]
        have htwo_le_endPts : 2 ≤ (endPts v).card := by
          by_contra! hlt2
          interval_cases hcard_pv : (endPts v).card
          · have hempty : endPts v = ∅ := Finset.card_eq_zero.mp hcard_pv
            have hfun_eq : kppRowVec hT s t (F' := F') e₁ = kppRowVec hT s t (F' := F') e₂ := by
              funext u
              exact hrow_eq_off u (by simp [hempty])
            exact he_ne (hR_inj he₁_mem he₂_mem hfun_eq)
          · obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hcard_pv
            by_cases hq_eq : q (s u₀.1) = q (t u₀.1)
            · have h1_not : ¬usesEdge hT s t u₀.1 e₁ := by
                rw [hrow_iff₁, hq_eq, hT''.uniquePath_self]
                simp
              have h2_not : ¬usesEdge hT s t u₀.1 e₂ := by
                rw [hrow_iff₂, hq_eq, hT''.uniquePath_self]
                simp
              have hfun_eq : kppRowVec hT s t (F' := F') e₁ = kppRowVec hT s t (F' := F') e₂ := by
                funext u
                by_cases hu : u = u₀
                · subst hu
                  rw [kppRowVec_of_not_usesEdge h1_not, kppRowVec_of_not_usesEdge h2_not]
                · exact hrow_eq_off u (by simp [hu₀_eq, hu])
              exact he_ne (hR_inj he₁_mem he₂_mem hfun_eq)
            · have hu₀_mem : u₀ ∈ endPts v := by simp [hu₀_eq]
              have hor : q (s u₀.1) = v ∨ q (t u₀.1) = v := (Finset.mem_filter.mp hu₀_mem).2
              have hxor : (usesEdge hT s t u₀.1 e₁ ∧ ¬usesEdge hT s t u₀.1 e₂) ∨
                  (¬usesEdge hT s t u₀.1 e₁ ∧ usesEdge hT s t u₀.1 e₂) := by
                rw [hrow_iff₁, hrow_iff₂]
                rcases hor with hsv | htv
                · have hvt : q (t u₀.1) ≠ v := fun h ↦ hq_eq (hsv.trans h.symm)
                  rw [hsv]
                  exact uniquePath_mem_xor_of_degree_two_start hT'' hw_ne hnb_eq hvt
                · have hvs : q (s u₀.1) ≠ v := fun h ↦ hq_eq (h.trans htv.symm)
                  rw [← hT''.uniquePath_reverse (q (t u₀.1)) (q (s u₀.1)), Walk.edges_reverse,
                    List.mem_reverse, List.mem_reverse, htv]
                  exact uniquePath_mem_xor_of_degree_two_start hT'' hw_ne hnb_eq hvs
              have ht₁ : (∑ u : F', kppRowVec hT s t e₁ u * y_star u) = (c' e₁ : ℝ) :=
                hEt_eq e₁ (hE''_tight he₁_mem)
              have ht₂ : (∑ u : F', kppRowVec hT s t e₂ u * y_star u) = (c' e₂ : ℝ) :=
                hEt_eq e₂ (hE''_tight he₂_mem)
              have hdiff_sum : (c' e₁ : ℝ) - (c' e₂ : ℝ) =
                  (kppRowVec hT s t e₁ u₀ - kppRowVec hT s t e₂ u₀) * y_star u₀ := by
                rw [← ht₁, ← ht₂, ← Finset.sum_sub_distrib]
                simp only [← sub_mul]
                refine Finset.sum_eq_single u₀ (fun u _ hu_ne ↦ ?_)
                  (fun h ↦ (h (Finset.mem_univ _)).elim)
                have heq_u := hrow_eq_off u (by simp [hu₀_eq, hu_ne])
                rw [heq_u, sub_self, zero_mul]
              obtain ⟨hy_pos, hy_lt_one⟩ := hy_frac u₀
              rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hval : ((c' e₁ : ℤ) - (c' e₂ : ℤ) : ℝ) = y_star u₀ := by
                  push_cast
                  rw [hdiff_sum, kppRowVec_of_usesEdge h1, kppRowVec_of_not_usesEdge h2]
                  ring
                have hz_pos : (0 : ℤ) < (c' e₁ : ℤ) - (c' e₂ : ℤ) := by
                  exact_mod_cast (hval.symm ▸ hy_pos : (0 : ℝ) < ((c' e₁ : ℤ) - (c' e₂ : ℤ) : ℝ))
                have hz_lt : (c' e₁ : ℤ) - (c' e₂ : ℤ) < (1 : ℤ) := by
                  exact_mod_cast (hval.symm ▸ hy_lt_one :
                    (((c' e₁ : ℤ) - (c' e₂ : ℤ) : ℝ)) < (1 : ℝ))
                omega
              · have hval : ((c' e₂ : ℤ) - (c' e₁ : ℤ) : ℝ) = y_star u₀ := by
                  push_cast
                  have hneg := congrArg Neg.neg hdiff_sum
                  rw [neg_sub, kppRowVec_of_not_usesEdge h1, kppRowVec_of_usesEdge h2] at hneg
                  linarith
                have hz_pos : (0 : ℤ) < (c' e₂ : ℤ) - (c' e₁ : ℤ) := by
                  exact_mod_cast (hval.symm ▸ hy_pos : (0 : ℝ) < ((c' e₂ : ℤ) - (c' e₁ : ℤ) : ℝ))
                have hz_lt : (c' e₂ : ℤ) - (c' e₁ : ℤ) < (1 : ℤ) := by
                  exact_mod_cast (hval.symm ▸ hy_lt_one :
                    (((c' e₂ : ℤ) - (c' e₁ : ℤ) : ℝ)) < (1 : ℝ))
                omega
        omega
      · omega
  have hsum_lower : 6 * (F'.card + 1) ≤
      (∑ v : H.ConnectedComponent, (endPts v).card) +
        2 * ∑ v : H.ConnectedComponent, T''.degree v := by
    calc
      6 * (F'.card + 1) = ∑ _v : H.ConnectedComponent, 6 := by
        rw [Finset.sum_const, Finset.card_univ, hcard_V'', smul_eq_mul, mul_comm]
      _ ≤ ∑ v : H.ConnectedComponent, ((endPts v).card + 2 * T''.degree v) :=
        Finset.sum_le_sum fun v _ ↦ hpointwise v
      _ = (∑ v : H.ConnectedComponent, (endPts v).card) +
          2 * ∑ v : H.ConnectedComponent, T''.degree v := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_deg : (∑ v : H.ConnectedComponent, T''.degree v) = 2 * F'.card := by
    rw [T''.sum_degrees_eq_twice_card_edges, hcard_E''_T'']
  omega

end StrictlyFractionalContradiction

end Papers.arxiv_2609_07949
