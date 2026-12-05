module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_06029.GraphIdlenessBridge

import Mathlib.Data.Fin.VecNotation

/-!
# Endpoint Linearity Intervals for Graph Idleness Functions

Establishes the sharp low-idleness `[0, 1 / (lcm(d_x, d_y) + 1)]` and high-idleness
`[1 / (max(d_x, d_y) + 1), 1]` linearity intervals and equal-degree `2`-piece collapse for
`α ↦ graphLazyOllivierRicci G α x y` on locally finite simple graphs (Bourne et al., 2018).

## Main declarations

- `Papers.arxiv_2608_06029.graphLazyOllivierRicci_isAffineOn_low`: linearity of
  `α ↦ graphLazyOllivierRicci G α x y` on `[0, 1 / (Nat.lcm (G.degree x) (G.degree y) + 1)]`.
- `Papers.arxiv_2608_06029.graphLazyOllivierRicci_isAffineOn_high`: linearity of
  `α ↦ graphLazyOllivierRicci G α x y` on `[1 / (max (G.degree x) (G.degree y) + 1), 1]`.
- `Papers.arxiv_2608_06029.graphLazyOllivierRicci_isPiecewiseAffineOnIcc_two_of_degree_eq`:
  `2`-piece collapse when `G.degree x = G.degree y`.

## Source correspondence

- `\\label{thm:piecewise linear property for graphs}` (endpoint intervals and equal-degree
  collapse): `graphLazyOllivierRicci_isAffineOn_low`, `graphLazyOllivierRicci_isAffineOn_high`,
  `graphLazyOllivierRicci_isPiecewiseAffineOnIcc_two_of_degree_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Hypergraph ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2608_06029

section GraphBourneEtAlIntervals

variable {W : Type*}

/-- Exact `3`-piece max representation of the lazy Wasserstein distance on a locally finite
simple graph `G`, expressing `W₁(μ_x^α, μ_y^α)` as the maximum of three affine lines indexed by
`j ∈ {-1, 0, 1}` with slopes `1 - c₁`, `-c₀`, `-1 - c_{-1}` and intercepts `c₁`, `c₀`, `c_{-1}`
that are integer multiples of `(Nat.lcm (G.degree x) (G.degree y))⁻¹` and satisfy
`c₀ - c₁ ≤ (max (G.degree x) (G.degree y))⁻¹`, `c_{-1} - c₀ ≤ (max (G.degree x) (G.degree y))⁻¹`,
and `c₁ + c_{-1} ≤ 2 * c₀`. -/
private lemma exists_three_lines_graphLazyWasserstein (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) :
    ∃ (cN1 c0 c1 : ℝ),
      (∃ a b c : ℤ,
        cN1 = (a : ℝ) / (Nat.lcm (G.degree x) (G.degree y) : ℝ) ∧
        c0 = (b : ℝ) / (Nat.lcm (G.degree x) (G.degree y) : ℝ) ∧
        c1 = (c : ℝ) / (Nat.lcm (G.degree x) (G.degree y) : ℝ)) ∧
      c1 + cN1 ≤ 2 * c0 ∧
      c0 - c1 ≤ ((max (G.degree x) (G.degree y) : ℝ)⁻¹) ∧
      cN1 - c0 ≤ ((max (G.degree x) (G.degree y) : ℝ)⁻¹) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        (TauCeti.wassersteinEDist 1 (graphLazyMeasure G α x) (graphLazyMeasure G α y)).toReal =
          max (-α + (1 - α) * cN1) (max ((1 - α) * c0) (α + (1 - α) * c1)) := by
  classical
  let L : ℕ := Nat.lcm (G.degree x) (G.degree y)
  let M : ℕ := max (G.degree x) (G.degree y)
  have hdx_pos : 0 < G.degree x := G.degree_pos_of_adj hxy
  have hdy_pos : 0 < G.degree y := G.degree_pos_of_adj hxy.symm
  have hL_pos : 0 < L := Nat.lcm_pos hdx_pos hdy_pos
  have hM_pos : 0 < M := lt_of_lt_of_le hdx_pos (le_max_left _ _)
  let S : Finset W := insert x (G.neighborFinset x) ∪ insert y (G.neighborFinset y)
  have hxS : x ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hyS : y ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hS_ne : S.Nonempty := ⟨y, hyS⟩
  have hreachS : ∀ z : S, G.Reachable x z.1 := fun z ↦ by
    rcases Finset.mem_union.mp z.2 with hz | hz
    · rcases Finset.mem_insert.mp hz with hzx | hzx
      · rw [hzx]
      · exact ((G.mem_neighborFinset x z.1).mp hzx).reachable
    · rcases Finset.mem_insert.mp hz with hzy | hzy
      · rw [hzy]; exact hxy.reachable
      · exact hxy.reachable.trans ((G.mem_neighborFinset y z.1).mp hzy).reachable
  let cVal : (W → ℝ) → ℝ := fun f ↦
    (G.degree x : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset x, f z) -
    (G.degree y : ℝ)⁻¹ * (∑ w ∈ G.neighborFinset y, f w)
  let cand (j : ℤ) : Set (S → ℤ) :=
    {φ | φ ⟨y, hyS⟩ = 0 ∧ φ ⟨x, hxS⟩ = j ∧
      ∀ a b : S, |φ a - φ b| ≤ (G.dist a.1 b.1 : ℤ)}
  have hcand_fin : ∀ j : ℤ, (cand j).Finite := fun j ↦ by
    have hsub : cand j ⊆ {φ : S → ℤ | ∀ a : S, φ a ∈ Set.Icc (-2 : ℤ) 2} := fun φ hφ a ↦ by
      rcases Finset.mem_union.mp a.2 with ha | ha
      · rcases Finset.mem_insert.mp ha with hax | hax
        · have h1 := abs_le.mp (hφ.2.2 a ⟨y, hyS⟩)
          have heq : a.1 = x := hax
          rw [heq, SimpleGraph.dist_eq_one_iff_adj.mpr hxy, hφ.1, sub_zero] at h1
          exact ⟨by omega, by omega⟩
        · have h1 := abs_le.mp (hφ.2.2 a ⟨x, hxS⟩)
          have h2 := abs_le.mp (hφ.2.2 ⟨x, hxS⟩ ⟨y, hyS⟩)
          have hadj : G.Adj x a.1 := (G.mem_neighborFinset x a.1).mp hax
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at h1
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy, hφ.1, sub_zero] at h2
          exact ⟨by omega, by omega⟩
      · rcases Finset.mem_insert.mp ha with hay | hay
        · have heq : a = ⟨y, hyS⟩ := Subtype.ext hay
          rw [heq, hφ.1]; exact ⟨by decide, by decide⟩
        · have h1 := abs_le.mp (hφ.2.2 a ⟨y, hyS⟩)
          have hadj : G.Adj y a.1 := (G.mem_neighborFinset y a.1).mp hay
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm, hφ.1, sub_zero] at h1
          exact ⟨by omega, by omega⟩
    exact (Set.Finite.pi' fun _ : S ↦ Set.finite_Icc (-2 : ℤ) 2).subset hsub
  let liftCand : (S → ℤ) → (W → ℝ) := fun φ ↦
    G.graphInfPotential hS_ne x (fun a : S ↦ -(φ a : ℝ))
  have h_lift_lip : ∀ φ : S → ℤ, ∀ u v : W, G.Adj u v → |liftCand φ u - liftCand φ v| ≤ 1 :=
    fun φ ↦ G.lipschitz_graphInfPotential hS_ne x (fun a : S ↦ -(φ a : ℝ))
  have h_lift_eq : ∀ j : ℤ, ∀ φ ∈ cand j, ∀ a : S, liftCand φ a.1 = (φ a : ℝ) :=
    fun j φ hφ a ↦ by
      dsimp only [liftCand]
      rw [G.graphInfPotential_of_reachable hS_ne x _ (hreachS a)]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun b _ ↦ ?_)
      · have hle := Finset.inf'_le (fun b : S ↦ (G.dist a.1 b.1 : ℝ) - -(φ b : ℝ))
          (Finset.mem_univ a)
        rw [SimpleGraph.dist_self, Nat.cast_zero, sub_neg_eq_add, zero_add] at hle
        exact hle
      · have h1 := hφ.2.2 a b
        have h1r : ((φ a - φ b : ℤ) : ℝ) ≤ (G.dist a.1 b.1 : ℝ) :=
          by exact_mod_cast (abs_le.mp h1).2
        push_cast at h1r
        linarith
  have hcand_ne : ∀ j ∈ ({-1, 0, 1} : Finset ℤ), (cand j).Nonempty := fun j hj ↦ by
    refine ⟨fun a ↦ if a = ⟨x, hxS⟩ then j else 0, ?_, ?_, fun a b ↦ ?_⟩
    · have hne : (⟨y, hyS⟩ : S) ≠ ⟨x, hxS⟩ := fun h ↦ hxy.ne (congrArg Subtype.val h).symm
      simp [hne]
    · simp
    · rcases eq_or_ne a b with rfl | hab
      · simp
      · have hdist1 : 1 ≤ (G.dist a.1 b.1 : ℤ) := by
          have hr : G.Reachable a.1 b.1 := (hreachS a).symm.trans (hreachS b)
          have hne1 : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
          exact_mod_cast hr.pos_dist_of_ne hne1
        have hvals : j = -1 ∨ j = 0 ∨ j = 1 := by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hj' with rfl | hj''
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Finset.mem_singleton.mp hj''))
        dsimp only
        by_cases ha : a = ⟨x, hxS⟩ <;> by_cases hb : b = ⟨x, hxS⟩
        · exact False.elim (hab (ha.trans hb.symm))
        · rw [ite_eq_left ha, ite_eq_right hb, sub_zero]; exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [ite_eq_right ha, ite_eq_left hb, zero_sub]; exact abs_le.mpr ⟨by omega, by omega⟩
        · rw [ite_eq_right ha, ite_eq_right hb]; simp
  let cMax (j : ℤ) (hj : j ∈ ({-1, 0, 1} : Finset ℤ)) : ℝ :=
    (hcand_fin j).toFinset.sup' ((Set.Finite.toFinset_nonempty (hcand_fin j)).mpr (hcand_ne j hj))
      (fun φ ↦ cVal (liftCand φ))
  have hc_int_mul : ∀ (j : ℤ) (hj : j ∈ ({-1, 0, 1} : Finset ℤ)),
      ∃ k : ℤ, cMax j hj = (k : ℝ) / (L : ℝ) := fun j hj ↦ by
    obtain ⟨φ₀, hφ₀_mem, hφ₀_eq⟩ := Finset.exists_mem_eq_sup'
      ((Set.Finite.toFinset_nonempty (hcand_fin j)).mpr (hcand_ne j hj))
      (fun φ ↦ cVal (liftCand φ))
    have hφ₀_cand : φ₀ ∈ cand j := (Set.Finite.mem_toFinset (hcand_fin j)).mp hφ₀_mem
    obtain ⟨kx, hkx⟩ := Nat.dvd_lcm_left (G.degree x) (G.degree y)
    obtain ⟨ky, hky⟩ := Nat.dvd_lcm_right (G.degree x) (G.degree y)
    let k : ℤ := (kx : ℤ) * (∑ z ∈ (G.neighborFinset x).attach,
        φ₀ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩) -
      (ky : ℤ) * (∑ w ∈ (G.neighborFinset y).attach,
        φ₀ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩)
    refine ⟨k, ?_⟩
    dsimp only [cMax]
    rw [hφ₀_eq]
    dsimp only [cVal]
    have hsx : ∑ z ∈ G.neighborFinset x, liftCand φ₀ z =
        ∑ z ∈ (G.neighborFinset x).attach,
          (φ₀ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
      rw [← Finset.sum_attach (G.neighborFinset x) (liftCand φ₀)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      exact h_lift_eq j φ₀ hφ₀_cand ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩
    have hsy : ∑ w ∈ G.neighborFinset y, liftCand φ₀ w =
        ∑ w ∈ (G.neighborFinset y).attach,
          (φ₀ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
      rw [← Finset.sum_attach (G.neighborFinset y) (liftCand φ₀)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      exact h_lift_eq j φ₀ hφ₀_cand ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩
    rw [hsx, hsy]
    have hLx : (L : ℝ) = (G.degree x : ℝ) * (kx : ℝ) := by exact_mod_cast hkx
    have hLy : (L : ℝ) = (G.degree y : ℝ) * (ky : ℝ) := by exact_mod_cast hky
    have hdx_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdx_pos.ne'
    have hdy_ne : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdy_pos.ne'
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    dsimp only [k]
    push_cast
    have hterm1 : (G.degree x : ℝ)⁻¹ * (∑ z ∈ (G.neighborFinset x).attach,
        (φ₀ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ)) =
        ((kx : ℝ) * (∑ z ∈ (G.neighborFinset x).attach,
          (φ₀ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ))) /
        ((G.degree x : ℝ) * (kx : ℝ)) := by
      have hkx_ne : (kx : ℝ) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hLx; exact hL_ne hLx
      field_simp [hdx_ne, hkx_ne]
    have hterm2 : (G.degree y : ℝ)⁻¹ * (∑ w ∈ (G.neighborFinset y).attach,
        (φ₀ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ)) =
        ((ky : ℝ) * (∑ w ∈ (G.neighborFinset y).attach,
          (φ₀ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ))) /
        ((G.degree y : ℝ) * (ky : ℝ)) := by
      have hky_ne : (ky : ℝ) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hLy; exact hL_ne hLy
      field_simp [hdy_ne, hky_ne]
    rw [hterm1, hterm2, ← hLx, ← hLy, sub_div]
  have hW_eq : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (TauCeti.wassersteinEDist 1 (graphLazyMeasure G α x) (graphLazyMeasure G α y)).toReal =
        max (-α + (1 - α) * cMax (-1) (by decide))
          (max ((1 - α) * cMax 0 (by decide)) (α + (1 - α) * cMax 1 (by decide))) := by
    intro α hα
    have hLF := simpleGraphToHypergraph_isLocallyFinite G
    have hFL := simpleGraphToHypergraph_isFiniteLoopless G
    have hP := isNeighborStepKernel_eeStepProb hLF hFL
    have hxyH := (simpleGraphToHypergraph_hAdj_iff G).mpr hxy
    have hW_hyper : (TauCeti.wassersteinEDist 1
        (graphLazyMeasure G α x) (graphLazyMeasure G α y)).toReal =
        wassersteinDist1 (simpleGraphToHypergraph G)
          (lazyEEMeasure (simpleGraphToHypergraph G) α x)
          (lazyEEMeasure (simpleGraphToHypergraph G) α y) := by
      have h1 := graphLazyOllivierRicci_eq_ollivierRicci_simpleGraphToHypergraph G hα hxy
      rw [graphLazyOllivierRicci_def, ollivierRicci_of_hAdj α hxyH,
        SimpleGraph.dist_eq_one_iff_adj.mpr hxy, Nat.cast_one, div_one] at h1
      linarith
    rw [hW_hyper]
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg_opt, hg_int⟩ := exists_int_isOptimalPotential hLF hFL hxyH hα
      obtain ⟨kx, hkx⟩ := hg_int ⟨x, ⟨y, hxy⟩⟩
      obtain ⟨ky, hky⟩ := hg_int ⟨y, ⟨x, hxy.symm⟩⟩
      choose kfun hkfun using hg_int
      let j₀ : ℤ := kx - ky
      have hj₀_bound : |j₀| ≤ 1 := by
        have hlip := ((isOptimalPotential_def _ _ _ _).mp hg_opt).1
          ⟨x, ⟨y, hxy⟩⟩ ⟨y, ⟨x, hxy.symm⟩⟩ hxyH
        rw [hkx, hky] at hlip
        have hreal : |(j₀ : ℝ)| ≤ 1 := by dsimp only [j₀]; push_cast; exact hlip
        exact_mod_cast hreal
      have hj₀_mem : j₀ ∈ ({-1, 0, 1} : Finset ℤ) := by
        rcases abs_le.mp hj₀_bound with ⟨h1, h2⟩
        have h3 : j₀ = -1 ∨ j₀ = 0 ∨ j₀ = 1 := by omega
        rcases h3 with h_neg | h_zero | h_one
        · rw [h_neg]; decide
        · rw [h_zero]; decide
        · rw [h_one]; decide
      let φ₀ : S → ℤ := fun a ↦
        if ha : a.1 ∈ V(simpleGraphToHypergraph G) then kfun ⟨a.1, ha⟩ - ky else 0
      have haV : ∀ a : S, a.1 ∈ V(simpleGraphToHypergraph G) := fun a ↦ by
        rcases Finset.mem_union.mp a.2 with ha | ha
        · rcases Finset.mem_insert.mp ha with hax | hax
          · rw [hax]; exact ⟨y, hxy⟩
          · exact ⟨x, ((G.mem_neighborFinset x a.1).mp hax).symm⟩
        · rcases Finset.mem_insert.mp ha with hay | hay
          · rw [hay]; exact ⟨x, hxy.symm⟩
          · exact ⟨y, ((G.mem_neighborFinset y a.1).mp hay).symm⟩
      have hφ₀_cand : φ₀ ∈ cand j₀ := by
        refine ⟨?_, ?_, fun a b ↦ ?_⟩
        · dsimp only [φ₀]
          rw [dite_eq_left (haV ⟨y, hyS⟩)]
          have h1 : (kfun ⟨y, haV ⟨y, hyS⟩⟩ : ℝ) = (ky : ℝ) :=
            (hkfun ⟨y, haV ⟨y, hyS⟩⟩).symm.trans hky
          exact sub_eq_zero.mpr (Int.cast_injective h1)
        · dsimp only [φ₀, j₀]
          rw [dite_eq_left (haV ⟨x, hxS⟩)]
          have h1 : (kfun ⟨x, haV ⟨x, hxS⟩⟩ : ℝ) = (kx : ℝ) :=
            (hkfun ⟨x, haV ⟨x, hxS⟩⟩).symm.trans hkx
          rw [Int.cast_injective h1]
        · dsimp only [φ₀]
          rw [dite_eq_left (haV a), dite_eq_left (haV b)]
          have hvr : (simpleGraphToHypergraph G).VertReachable a.1 b.1 := by
            have hrG : G.Reachable a.1 b.1 := (hreachS a).symm.trans (hreachS b)
            obtain ⟨w, _⟩ := hrG.exists_walk_length_eq_dist
            have walk_vr : ∀ {u v : W} (w' : G.Walk u v), u ∈ V(simpleGraphToHypergraph G) →
                (simpleGraphToHypergraph G).VertReachable u v := by
              intro u v w' hu
              induction w' with
              | nil => exact Hypergraph.VertReachable.refl hu
              | @cons u' v' _ huv _ ih =>
                exact ((simpleGraphToHypergraph_hAdj_iff G).mpr huv).vertReachable.trans
                  (ih ⟨u', huv.symm⟩)
            exact walk_vr w (haV a)
          have hbound := (isOneLipschitz_iff_forall_vertReachable _ g).mp
            ((isOptimalPotential_def _ _ _ _).mp hg_opt).1 ⟨a.1, haV a⟩ ⟨b.1, haV b⟩ hvr
          rw [hkfun _, hkfun _] at hbound
          have hdist_eq : (simpleGraphToHypergraph G).dist a.1 b.1 = G.dist a.1 b.1 := by
            rw [Hypergraph.dist_def, SimpleGraph.dist,
              simpleGraphToHypergraph_edist_eq G (haV a) (haV b)]
          rw [hdist_eq] at hbound
          have hreal : |(kfun ⟨a.1, haV a⟩ - ky - (kfun ⟨b.1, haV b⟩ - ky) : ℝ)| ≤
              (G.dist a.1 b.1 : ℝ) := by
            convert hbound using 2; ring
          exact_mod_cast hreal
      have hc_le : cVal (liftCand φ₀) ≤ cMax j₀ hj₀_mem :=
        Finset.le_sup' (fun φ ↦ cVal (liftCand φ))
          ((Set.Finite.mem_toFinset (hcand_fin j₀)).mpr hφ₀_cand)
      have hW_val := ((isOptimalPotential_def _ _ _ _).mp hg_opt).2
      rw [lazyEEMeasure_def, lazyEEMeasure_def,
        integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxyH hα g] at hW_val
      have hsum_x : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
          (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
          (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, (liftCand φ₀ z + (ky : ℝ)) := by
        have hsub : Function.support (fun w ↦ eeStepProb (simpleGraphToHypergraph G) x w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) ⊆
            (G.neighborFinset x : Set W) := fun w hw ↦ by
          rw [Function.mem_support] at hw
          have hne := left_ne_zero_of_mul hw
          rw [simpleGraphToHypergraph_eeStepProb_eq] at hne
          by_cases hadj : G.Adj x w
          · exact Finset.mem_coe.mpr ((G.mem_neighborFinset x w).mpr hadj)
          · rw [ite_eq_right hadj] at hne; exact False.elim (hne rfl)
        rw [finsum_eq_sum_of_support_subset _ hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hadj : G.Adj x z := (G.mem_neighborFinset x z).mp hz
        have hzS : z ∈ S := Finset.mem_union_left _ (Finset.mem_insert_of_mem hz)
        rw [simpleGraphToHypergraph_eeStepProb_eq, ite_eq_left hadj, dite_eq_left (haV ⟨z, hzS⟩),
          h_lift_eq j₀ φ₀ hφ₀_cand ⟨z, hzS⟩]
        dsimp only [φ₀]
        rw [dite_eq_left (haV ⟨z, hzS⟩), hkfun ⟨z, haV ⟨z, hzS⟩⟩]
        push_cast; ring
      have hsum_y : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
          (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
          (G.degree y : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, (liftCand φ₀ w + (ky : ℝ)) := by
        have hsub : Function.support (fun w ↦ eeStepProb (simpleGraphToHypergraph G) y w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) ⊆
            (G.neighborFinset y : Set W) := fun w hw ↦ by
          rw [Function.mem_support] at hw
          have hne := left_ne_zero_of_mul hw
          rw [simpleGraphToHypergraph_eeStepProb_eq] at hne
          by_cases hadj : G.Adj y w
          · exact Finset.mem_coe.mpr ((G.mem_neighborFinset y w).mpr hadj)
          · rw [ite_eq_right hadj] at hne; exact False.elim (hne rfl)
        rw [finsum_eq_sum_of_support_subset _ hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hadj : G.Adj y w := (G.mem_neighborFinset y w).mp hw
        have hwS : w ∈ S := Finset.mem_union_right _ (Finset.mem_insert_of_mem hw)
        rw [simpleGraphToHypergraph_eeStepProb_eq, ite_eq_left hadj, dite_eq_left (haV ⟨w, hwS⟩),
          h_lift_eq j₀ φ₀ hφ₀_cand ⟨w, hwS⟩]
        dsimp only [φ₀]
        rw [dite_eq_left (haV ⟨w, hwS⟩), hkfun ⟨w, haV ⟨w, hwS⟩⟩]
        push_cast; ring
      have hcancel : (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, (liftCand φ₀ z + (ky : ℝ)) -
          (G.degree y : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, (liftCand φ₀ w + (ky : ℝ)) =
          cVal (liftCand φ₀) := by
        have hx0 : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdx_pos.ne'
        have hy0 : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdy_pos.ne'
        simp only [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hx0, inv_mul_cancel₀ hy0, one_mul]
        dsimp only [cVal]; ring
      have hgxy : g ⟨x, ⟨y, hxy⟩⟩ - g ⟨y, ⟨x, hxy.symm⟩⟩ = (j₀ : ℝ) := by
        dsimp only [j₀]; rw [hkx, hky]; push_cast; ring
      have hW_le_j₀ : wassersteinDist1 (simpleGraphToHypergraph G)
          (lazyEEMeasure (simpleGraphToHypergraph G) α x)
          (lazyEEMeasure (simpleGraphToHypergraph G) α y) ≤
          α * (j₀ : ℝ) + (1 - α) * cMax j₀ hj₀_mem := by
        rw [← lazyEEMeasure_def, ← lazyEEMeasure_def] at hW_val
        rw [← hW_val]
        dsimp only
        change α * (g ⟨x, ⟨y, hxy⟩⟩ - g ⟨y, ⟨x, hxy.symm⟩⟩) + (1 - α) *
          ((∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) -
           (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0))) ≤
          α * (j₀ : ℝ) + (1 - α) * cMax j₀ hj₀_mem
        rw [hsum_x, hsum_y, hcancel, hgxy]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hc_le (sub_nonneg.mpr hα.2)) _
      have h_cases : ∀ (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ)), j₀ = k →
          wassersteinDist1 (simpleGraphToHypergraph G)
            (lazyEEMeasure (simpleGraphToHypergraph G) α x)
            (lazyEEMeasure (simpleGraphToHypergraph G) α y) ≤
            α * (k : ℝ) + (1 - α) * cMax k hk := fun k hk heq ↦ by
        subst heq; exact hW_le_j₀
      rcases Finset.mem_insert.mp hj₀_mem with h_neg | hj₀'
      · exact (h_cases (-1) (by decide) h_neg).trans (by simp)
      · rcases Finset.mem_insert.mp hj₀' with h_zero | h_one
        · exact (h_cases 0 (by decide) h_zero).trans (by simp)
        · rw [Finset.mem_singleton] at h_one
          exact (h_cases 1 (by decide) h_one).trans (by simp)
    · have hcMax_le : ∀ (j : ℤ) (hj : j ∈ ({-1, 0, 1} : Finset ℤ)),
          α * (j : ℝ) + (1 - α) * cMax j hj ≤
            wassersteinDist1 (simpleGraphToHypergraph G)
              (lazyEEMeasure (simpleGraphToHypergraph G) α x)
              (lazyEEMeasure (simpleGraphToHypergraph G) α y) := fun j hj ↦ by
        obtain ⟨φ₀, hφ₀_mem, hφ₀_eq⟩ := Finset.exists_mem_eq_sup'
          ((Set.Finite.toFinset_nonempty (hcand_fin j)).mpr (hcand_ne j hj))
          (fun φ ↦ cVal (liftCand φ))
        have hφ₀_cand : φ₀ ∈ cand j := (Set.Finite.mem_toFinset (hcand_fin j)).mp hφ₀_mem
        let g : V(simpleGraphToHypergraph G) → ℝ := fun u ↦ liftCand φ₀ u.1
        have hglip : IsOneLipschitz (simpleGraphToHypergraph G) g := fun a b hab ↦
          h_lift_lip φ₀ a.1 b.1 ((simpleGraphToHypergraph_hAdj_iff G).mp hab)
        have hle := integral_sub_integral_le_wassersteinDist1_lazyWalkMeasure hLF hFL hP hxyH hα
          hglip
        rw [integral_sub_integral_lazyWalkMeasure_eq hLF hFL hP hxyH hα g,
          ← lazyEEMeasure_def, ← lazyEEMeasure_def] at hle
        have hgx : g ⟨x, ⟨y, hxy⟩⟩ = (j : ℝ) := by
          dsimp only [g]; rw [h_lift_eq j φ₀ hφ₀_cand ⟨x, hxS⟩, hφ₀_cand.2.1]
        have hgy : g ⟨y, ⟨x, hxy.symm⟩⟩ = 0 := by
          dsimp only [g]; rw [h_lift_eq j φ₀ hφ₀_cand ⟨y, hyS⟩, hφ₀_cand.1]; simp
        have hf_sum_g : ∀ (u : W) (f : W → ℝ),
            (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) u w *
              (if hw : w ∈ V(simpleGraphToHypergraph G) then f w else 0)) =
              (G.degree u : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset u, f z := fun u f ↦ by
          have hsub : Function.support (fun w ↦ eeStepProb (simpleGraphToHypergraph G) u w *
              (if hw : w ∈ V(simpleGraphToHypergraph G) then f w else 0)) ⊆
              (G.neighborFinset u : Set W) := fun w hw ↦ by
            rw [Function.mem_support] at hw
            have hne := left_ne_zero_of_mul hw
            rw [simpleGraphToHypergraph_eeStepProb_eq] at hne
            by_cases hadj : G.Adj u w
            · exact Finset.mem_coe.mpr ((G.mem_neighborFinset u w).mpr hadj)
            · rw [ite_eq_right hadj] at hne; exact False.elim (hne rfl)
          rw [finsum_eq_sum_of_support_subset _ hsub, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hadj : G.Adj u z := (G.mem_neighborFinset u z).mp hz
          have hzV : z ∈ V(simpleGraphToHypergraph G) := ⟨u, hadj.symm⟩
          rw [simpleGraphToHypergraph_eeStepProb_eq, ite_eq_left hadj]
          congr 1
          exact dite_eq_left hzV
        have hsum_eq : (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) -
            (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
              (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) =
            cVal (liftCand φ₀) := by
          rw [hf_sum_g x (liftCand φ₀), hf_sum_g y (liftCand φ₀)]
        dsimp only at hle
        change α * (g ⟨x, ⟨y, hxy⟩⟩ - g ⟨y, ⟨x, hxy.symm⟩⟩) + (1 - α) *
          ((∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) x w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0)) -
           (∑ᶠ w, eeStepProb (simpleGraphToHypergraph G) y w *
            (if hw : w ∈ V(simpleGraphToHypergraph G) then g ⟨w, hw⟩ else 0))) ≤
          wassersteinDist1 (simpleGraphToHypergraph G)
            (lazyEEMeasure (simpleGraphToHypergraph G) α x)
            (lazyEEMeasure (simpleGraphToHypergraph G) α y) at hle
        rw [hgx, hgy, sub_zero, hsum_eq] at hle
        dsimp only [cMax]
        rw [hφ₀_eq]
        exact hle
      exact max_le (by simpa using hcMax_le (-1) (by decide))
        (max_le (by simpa using hcMax_le 0 (by decide)) (by simpa using hcMax_le 1 (by decide)))
  have hmid : cMax 1 (by decide) + cMax (-1) (by decide) ≤ 2 * cMax 0 (by decide) := by
    obtain ⟨φ₁, hφ₁_mem, hφ₁_eq⟩ := Finset.exists_mem_eq_sup'
      ((Set.Finite.toFinset_nonempty (hcand_fin 1)).mpr (hcand_ne 1 (by decide)))
      (fun φ ↦ cVal (liftCand φ))
    obtain ⟨φN1, hφN1_mem, hφN1_eq⟩ := Finset.exists_mem_eq_sup'
      ((Set.Finite.toFinset_nonempty (hcand_fin (-1))).mpr (hcand_ne (-1) (by decide)))
      (fun φ ↦ cVal (liftCand φ))
    have hφ₁_cand : φ₁ ∈ cand 1 := (Set.Finite.mem_toFinset (hcand_fin 1)).mp hφ₁_mem
    have hφN1_cand : φN1 ∈ cand (-1) := (Set.Finite.mem_toFinset (hcand_fin (-1))).mp hφN1_mem
    let ψ₁ : S → ℤ := fun a ↦ (φ₁ a + φN1 a) / 2
    let ψ₂ : S → ℤ := fun a ↦ (φ₁ a + φN1 a) - (φ₁ a + φN1 a) / 2
    have hψ₁_cand : ψ₁ ∈ cand 0 := by
      refine ⟨?_, ?_, fun a b ↦ ?_⟩
      · dsimp only [ψ₁]; rw [hφ₁_cand.1, hφN1_cand.1]; decide
      · dsimp only [ψ₁]; rw [hφ₁_cand.2.1, hφN1_cand.2.1]; decide
      · have h1 := abs_le.mp (hφ₁_cand.2.2 a b)
        have h2 := abs_le.mp (hφN1_cand.2.2 a b)
        dsimp only [ψ₁]
        rw [abs_le]
        omega
    have hψ₂_cand : ψ₂ ∈ cand 0 := by
      refine ⟨?_, ?_, fun a b ↦ ?_⟩
      · dsimp only [ψ₂]; rw [hφ₁_cand.1, hφN1_cand.1]; decide
      · dsimp only [ψ₂]; rw [hφ₁_cand.2.1, hφN1_cand.2.1]; decide
      · have h1 := abs_le.mp (hφ₁_cand.2.2 a b)
        have h2 := abs_le.mp (hφN1_cand.2.2 a b)
        dsimp only [ψ₂]
        rw [abs_le]
        omega
    have hsum_c : cVal (liftCand φ₁) + cVal (liftCand φN1) =
        cVal (liftCand ψ₁) + cVal (liftCand ψ₂) := by
      have hsub_x : ∀ z ∈ G.neighborFinset x,
          liftCand φ₁ z + liftCand φN1 z = liftCand ψ₁ z + liftCand ψ₂ z := fun z hz ↦ by
        let a : S := ⟨z, Finset.mem_union_left _ (Finset.mem_insert_of_mem hz)⟩
        rw [h_lift_eq 1 φ₁ hφ₁_cand a, h_lift_eq (-1) φN1 hφN1_cand a,
          h_lift_eq 0 ψ₁ hψ₁_cand a, h_lift_eq 0 ψ₂ hψ₂_cand a]
        dsimp only [ψ₁, ψ₂]; push_cast; ring
      have hsub_y : ∀ w ∈ G.neighborFinset y,
          liftCand φ₁ w + liftCand φN1 w = liftCand ψ₁ w + liftCand ψ₂ w := fun w hw ↦ by
        let a : S := ⟨w, Finset.mem_union_right _ (Finset.mem_insert_of_mem hw)⟩
        rw [h_lift_eq 1 φ₁ hφ₁_cand a, h_lift_eq (-1) φN1 hφN1_cand a,
          h_lift_eq 0 ψ₁ hψ₁_cand a, h_lift_eq 0 ψ₂ hψ₂_cand a]
        dsimp only [ψ₁, ψ₂]; push_cast; ring
      dsimp only [cVal]
      have hx_eq : ∑ z ∈ G.neighborFinset x, liftCand φ₁ z +
          ∑ z ∈ G.neighborFinset x, liftCand φN1 z =
          ∑ z ∈ G.neighborFinset x, liftCand ψ₁ z +
          ∑ z ∈ G.neighborFinset x, liftCand ψ₂ z := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsub_x
      have hy_eq : ∑ w ∈ G.neighborFinset y, liftCand φ₁ w +
          ∑ w ∈ G.neighborFinset y, liftCand φN1 w =
          ∑ w ∈ G.neighborFinset y, liftCand ψ₁ w +
          ∑ w ∈ G.neighborFinset y, liftCand ψ₂ w := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hsub_y
      calc (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, liftCand φ₁ z -
              (G.degree y : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, liftCand φ₁ w +
            ((G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, liftCand φN1 z -
              (G.degree y : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, liftCand φN1 w)
          = (G.degree x : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset x, liftCand φ₁ z +
              ∑ z ∈ G.neighborFinset x, liftCand φN1 z) -
            (G.degree y : ℝ)⁻¹ * (∑ w ∈ G.neighborFinset y, liftCand φ₁ w +
              ∑ w ∈ G.neighborFinset y, liftCand φN1 w) := by ring
        _ = (G.degree x : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset x, liftCand ψ₁ z +
              ∑ z ∈ G.neighborFinset x, liftCand ψ₂ z) -
            (G.degree y : ℝ)⁻¹ * (∑ w ∈ G.neighborFinset y, liftCand ψ₁ w +
              ∑ w ∈ G.neighborFinset y, liftCand ψ₂ w) := by rw [hx_eq, hy_eq]
        _ = (G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, liftCand ψ₁ z -
              (G.degree y : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, liftCand ψ₁ w +
            ((G.degree x : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, liftCand ψ₂ z -
              (G.degree y : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset y, liftCand ψ₂ w) := by ring
    have hle1 : cVal (liftCand ψ₁) ≤ cMax 0 (by decide) :=
      Finset.le_sup' (fun φ ↦ cVal (liftCand φ))
        ((Set.Finite.mem_toFinset (hcand_fin 0)).mpr hψ₁_cand)
    have hle2 : cVal (liftCand ψ₂) ≤ cMax 0 (by decide) :=
      Finset.le_sup' (fun φ ↦ cVal (liftCand φ))
        ((Set.Finite.mem_toFinset (hcand_fin 0)).mpr hψ₂_cand)
    have hc1_eq : cMax 1 (by decide) = cVal (liftCand φ₁) := hφ₁_eq
    have hcN1_eq : cMax (-1) (by decide) = cVal (liftCand φN1) := hφN1_eq
    linarith
  have hc_step_max_deg : ∀ {j : ℤ} (hj : j ∈ ({-1, 0, 1} : Finset ℤ))
      (hj1 : j + 1 ∈ ({-1, 0, 1} : Finset ℤ))
      (_hj_le0 : j ≤ 0),
      cMax j hj - cMax (j + 1) hj1 ≤ (M : ℝ)⁻¹ := by
    intro j hj hj1 _hj_le0
    let step_xy : ∀ {j' : ℤ} (hj' : j' ∈ ({-1, 0, 1} : Finset ℤ))
        (hj'1 : j' + 1 ∈ ({-1, 0, 1} : Finset ℤ)) (_hj'_le0 : j' ≤ 0)
        (hdeg : G.degree y ≤ G.degree x),
        cMax j' hj' - cMax (j' + 1) hj'1 ≤ (G.degree x : ℝ)⁻¹ := by
      intro j' hj' hj'1 _hj'_le0 hdeg
      obtain ⟨φ, hφ_mem, hφ_eq⟩ := Finset.exists_mem_eq_sup'
        ((Set.Finite.toFinset_nonempty (hcand_fin j')).mpr (hcand_ne j' hj'))
        (fun φ ↦ cVal (liftCand φ))
      have hφ_cand : φ ∈ cand j' := (Set.Finite.mem_toFinset (hcand_fin j')).mp hφ_mem
      let ψ : S → ℤ := fun a ↦ min (φ a + 1) (G.dist a.1 y : ℤ)
      have hψ_cand : ψ ∈ cand (j' + 1) := by
        refine ⟨?_, ?_, fun a b ↦ ?_⟩
        · dsimp only [ψ]; rw [hφ_cand.1, SimpleGraph.dist_self]; simp
        · dsimp only [ψ]; rw [hφ_cand.2.1, SimpleGraph.dist_eq_one_iff_adj.mpr hxy]; omega
        · have h1 := hφ_cand.2.2 a b
          have h2 := hφ_cand.2.2 b a
          have ht1 : (G.dist a.1 y : ℤ) ≤ (G.dist b.1 y : ℤ) + (G.dist a.1 b.1 : ℤ) := by
            have htri := ((hreachS a).symm.trans (hreachS b)).dist_triangle_left y
            omega
          have ht2 : (G.dist b.1 y : ℤ) ≤ (G.dist a.1 y : ℤ) + (G.dist a.1 b.1 : ℤ) := by
            have htri := ((hreachS b).symm.trans (hreachS a)).dist_triangle_left y
            have hcomm : G.dist b.1 a.1 = G.dist a.1 b.1 := SimpleGraph.dist_comm
            omega
          have hcomm_ab : G.dist b.1 a.1 = G.dist a.1 b.1 := SimpleGraph.dist_comm
          have hs1 : ψ a - ψ b ≤ (G.dist a.1 b.1 : ℤ) := by
            dsimp only [ψ]; rcases abs_le.mp h1 with ⟨_, h1r⟩; omega
          have hs2 : ψ b - ψ a ≤ (G.dist a.1 b.1 : ℤ) := by
            dsimp only [ψ]; rcases abs_le.mp h2 with ⟨_, h2r⟩; omega
          exact abs_le.mpr ⟨by omega, hs1⟩
      have hdiff_01 : ∀ a : S, 0 ≤ ψ a - φ a ∧ ψ a - φ a ≤ 1 := fun a ↦ by
        have ha := hφ_cand.2.2 a ⟨y, hyS⟩
        rw [hφ_cand.1, sub_zero] at ha
        change |φ a| ≤ (G.dist a.1 y : ℤ) at ha
        rcases abs_le.mp ha with ⟨_, har⟩
        dsimp only [ψ]
        omega
      let B : Finset W := (G.neighborFinset x ∩ G.neighborFinset y).filter
        (fun z ↦ ∃ hz : z ∈ S, 0 < φ ⟨z, hz⟩)
      have hB_sub_x : B ⊆ G.neighborFinset x :=
        (Finset.filter_subset _ _).trans Finset.inter_subset_left
      have hB_sub_y : B ⊆ G.neighborFinset y :=
        (Finset.filter_subset _ _).trans Finset.inter_subset_right
      have hy_nB : y ∉ B := fun hyB ↦ (G.mem_neighborFinset y y).mp (hB_sub_y hyB) |>.ne rfl
      have hy_nx : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      have hsum_x : ∑ z ∈ (G.neighborFinset x).attach,
          (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
           φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) =
          (G.degree x : ℝ) - 1 - (B.card : ℝ) := by
        have heq_term : ∀ z ∈ G.neighborFinset x,
            (if hzm : z ∈ S then (ψ ⟨z, hzm⟩ - φ ⟨z, hzm⟩ : ℝ) else 0) =
              if z = y then 0 else if z ∈ B then 0 else 1 := fun z hz ↦ by
          have hzS : z ∈ S := Finset.mem_union_left _ (Finset.mem_insert_of_mem hz)
          rw [dite_eq_left hzS]
          by_cases hzy : z = y
          · subst hzy; simp [ψ, hφ_cand.1]
          · rw [ite_eq_right hzy]
            have hz_adj_x : G.Adj x z := (G.mem_neighborFinset x z).mp hz
            by_cases hzy_adj : G.Adj y z
            · have hdist_zy : G.dist z y = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr hzy_adj.symm
              have hz_bound : φ ⟨z, hzS⟩ ≤ 1 := by
                have := hφ_cand.2.2 ⟨z, hzS⟩ ⟨y, hyS⟩
                rw [hφ_cand.1, sub_zero] at this
                change |φ ⟨z, hzS⟩| ≤ (G.dist z y : ℤ) at this
                rw [hdist_zy] at this
                rcases abs_le.mp this with ⟨_, hr⟩; omega
              by_cases hzB : z ∈ B
              · have hz_pos : 0 < φ ⟨z, hzS⟩ := by
                  obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hzB
                  obtain ⟨hz', hpos⟩ := hmem
                  exact hpos
                rw [ite_eq_left hzB]
                have hval : φ ⟨z, hzS⟩ = 1 := by omega
                dsimp only [ψ]; rw [hdist_zy, hval]; norm_num
              · have hz_le0 : φ ⟨z, hzS⟩ ≤ 0 := by
                  by_contra hgt
                  apply hzB
                  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hz,
                    (G.mem_neighborFinset y z).mpr hzy_adj⟩, hzS, by omega⟩
                rw [ite_eq_right hzB]
                dsimp only [ψ]; rw [hdist_zy, min_eq_left (by omega)]; push_cast; ring
            · have hz_nB : z ∉ B := fun h ↦ hzy_adj ((G.mem_neighborFinset y z).mp (hB_sub_y h))
              rw [ite_eq_right hz_nB]
              have hdist_zy : 2 ≤ G.dist z y := by
                have hr : G.Reachable z y := (hz_adj_x.symm.reachable).trans hxy.reachable
                have hpos : 0 < G.dist z y := hr.pos_dist_of_ne hzy
                have hne1 : G.dist z y ≠ 1 := fun h1 ↦
                  hzy_adj ((SimpleGraph.dist_eq_one_iff_adj.mp h1).symm)
                omega
              have hz_le1 : φ ⟨z, hzS⟩ ≤ 1 := by
                have := hφ_cand.2.2 ⟨z, hzS⟩ ⟨x, hxS⟩
                rw [hφ_cand.2.1] at this
                change |φ ⟨z, hzS⟩ - j'| ≤ (G.dist z x : ℤ) at this
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz_adj_x.symm] at this
                rcases abs_le.mp this with ⟨_, hr⟩; omega
              dsimp only [ψ]
              rw [min_eq_left (by omega : φ ⟨z, hzS⟩ + 1 ≤ (G.dist z y : ℤ))]
              push_cast; ring
        have h1 : ∑ z ∈ (G.neighborFinset x).attach,
            (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
             φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) =
            ∑ z ∈ G.neighborFinset x,
              (if hzm : z ∈ S then (ψ ⟨z, hzm⟩ - φ ⟨z, hzm⟩ : ℝ) else 0) := by
          rw [← Finset.sum_attach (G.neighborFinset x)
            (fun z ↦ if hzm : z ∈ S then (ψ ⟨z, hzm⟩ - φ ⟨z, hzm⟩ : ℝ) else 0)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [dite_eq_left (Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2))]
        rw [h1, Finset.sum_congr rfl heq_term]
        have h2 : ∑ z ∈ G.neighborFinset x, (if z = y then (0 : ℝ) else if z ∈ B then 0 else 1) =
            ∑ z ∈ (G.neighborFinset x).erase y, (if z ∈ B then (0 : ℝ) else 1) := by
          rw [← Finset.add_sum_erase _ _ hy_nx, ite_eq_left rfl, zero_add]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hz)]
        rw [h2]
        have hB_sub_erase : B ⊆ (G.neighborFinset x).erase y := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hy_nB (h ▸ hz), hB_sub_x hz⟩
        have h3 : ∑ z ∈ (G.neighborFinset x).erase y, (if z ∈ B then (0 : ℝ) else (1 : ℝ)) =
            ∑ z ∈ ((G.neighborFinset x).erase y) \ B, (1 : ℝ) := by
          rw [← Finset.sum_sdiff hB_sub_erase]
          have hB0 : ∑ z ∈ B, (if z ∈ B then (0 : ℝ) else (1 : ℝ)) = 0 :=
            Finset.sum_eq_zero fun z hz ↦ ite_eq_left hz
          rw [hB0, add_zero]
          refine Finset.sum_congr rfl fun z hz ↦ ite_eq_right (Finset.mem_sdiff.mp hz).2
        rw [h3, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff_of_subset hB_sub_erase, Finset.card_erase_of_mem hy_nx,
          G.card_neighborFinset_eq_degree]
        have hle_card : B.card ≤ G.degree x - 1 := by
          have := Finset.card_le_card hB_sub_erase
          rwa [Finset.card_erase_of_mem hy_nx, G.card_neighborFinset_eq_degree] at this
        have h1_le : 1 ≤ G.degree x := hdx_pos
        rw [Nat.cast_sub hle_card, Nat.cast_sub h1_le, Nat.cast_one]
      have hsum_y : ∑ w ∈ (G.neighborFinset y).attach,
          (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
           φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) ≤
          (G.degree y : ℝ) - (B.card : ℝ) := by
        have h1 : ∑ w ∈ (G.neighborFinset y).attach,
            (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
             φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) =
            ∑ w ∈ G.neighborFinset y,
              (if hwm : w ∈ S then (ψ ⟨w, hwm⟩ - φ ⟨w, hwm⟩ : ℝ) else 0) := by
          rw [← Finset.sum_attach (G.neighborFinset y)
            (fun w ↦ if hwm : w ∈ S then (ψ ⟨w, hwm⟩ - φ ⟨w, hwm⟩ : ℝ) else 0)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [dite_eq_left (Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2))]
        rw [h1]
        have hle_term : ∀ w ∈ G.neighborFinset y,
            (if hwm : w ∈ S then (ψ ⟨w, hwm⟩ - φ ⟨w, hwm⟩ : ℝ) else 0) ≤
              if w ∈ B then 0 else 1 := fun w hw ↦ by
          have hwS : w ∈ S := Finset.mem_union_right _ (Finset.mem_insert_of_mem hw)
          rw [dite_eq_left hwS]
          by_cases hwB : w ∈ B
          · rw [ite_eq_left hwB]
            obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hwB
            obtain ⟨hw', hpos⟩ := hmem
            have hw_adj_y : G.Adj y w := (G.mem_neighborFinset y w).mp hw
            have hdist_wy : G.dist w y = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr hw_adj_y.symm
            have hw_bound : φ ⟨w, hwS⟩ ≤ 1 := by
              have := hφ_cand.2.2 ⟨w, hwS⟩ ⟨y, hyS⟩
              rw [hφ_cand.1, sub_zero] at this
              change |φ ⟨w, hwS⟩| ≤ (G.dist w y : ℤ) at this
              rw [hdist_wy] at this
              rcases abs_le.mp this with ⟨_, hr⟩; omega
            have hval : φ ⟨w, hwS⟩ = 1 := by omega
            dsimp only [ψ]; rw [hdist_wy, hval]; norm_num
          · rw [ite_eq_right hwB]
            exact_mod_cast (hdiff_01 ⟨w, hwS⟩).2
        refine (Finset.sum_le_sum hle_term).trans_eq ?_
        rw [← Finset.sum_sdiff hB_sub_y]
        have hB0 : ∑ w ∈ B, (if w ∈ B then (0 : ℝ) else (1 : ℝ)) = 0 :=
          Finset.sum_eq_zero fun w hw ↦ ite_eq_left hw
        have hcard_le : B.card ≤ G.degree y := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_le_card hB_sub_y
        rw [hB0, add_zero,
          Finset.sum_congr rfl (fun w hw ↦ ite_eq_right (Finset.mem_sdiff.mp hw).2),
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hB_sub_y,
          G.card_neighborFinset_eq_degree, Nat.cast_sub hcard_le]
      have hc_diff : cVal (liftCand ψ) - cVal (liftCand φ) ≥ -(G.degree x : ℝ)⁻¹ := by
        have hsx_ψ : ∑ z ∈ G.neighborFinset x, liftCand ψ z =
            ∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset x) (liftCand ψ)]
          exact Finset.sum_congr rfl fun z _ ↦ h_lift_eq (j' + 1) ψ hψ_cand
            ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩
        have hsx_φ : ∑ z ∈ G.neighborFinset x, liftCand φ z =
            ∑ z ∈ (G.neighborFinset x).attach,
              (φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset x) (liftCand φ)]
          exact Finset.sum_congr rfl fun z _ ↦ h_lift_eq j' φ hφ_cand
            ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩
        have hsy_ψ : ∑ w ∈ G.neighborFinset y, liftCand ψ w =
            ∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset y) (liftCand ψ)]
          exact Finset.sum_congr rfl fun w _ ↦ h_lift_eq (j' + 1) ψ hψ_cand
            ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩
        have hsy_φ : ∑ w ∈ G.neighborFinset y, liftCand φ w =
            ∑ w ∈ (G.neighborFinset y).attach,
              (φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset y) (liftCand φ)]
          exact Finset.sum_congr rfl fun w _ ↦ h_lift_eq j' φ hφ_cand
            ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩
        have hdiff_c : cVal (liftCand ψ) - cVal (liftCand φ) =
            (G.degree x : ℝ)⁻¹ * (∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
               φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ)) -
            (G.degree y : ℝ)⁻¹ * (∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
               φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ)) := by
          dsimp only [cVal]
          rw [hsx_ψ, hsx_φ, hsy_ψ, hsy_φ]
          have hx_sub : ∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) -
              ∑ z ∈ (G.neighborFinset x).attach,
              (φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) =
              ∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
               φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
            rw [← Finset.sum_sub_distrib]
          have hy_sub : ∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) -
              ∑ w ∈ (G.neighborFinset y).attach,
              (φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) =
              ∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
               φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
            rw [← Finset.sum_sub_distrib]
          rw [← hx_sub, ← hy_sub]
          ring
        rw [hdiff_c, hsum_x]
        have h1 : (G.degree y : ℝ)⁻¹ * (∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
               φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ)) ≤
            (G.degree y : ℝ)⁻¹ * ((G.degree y : ℝ) - (B.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_y (by positivity)
        have hinv_le : (G.degree x : ℝ)⁻¹ ≤ (G.degree y : ℝ)⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr hdy_pos) (by exact_mod_cast hdeg)
        have hdx_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdx_pos.ne'
        have hdy_ne : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdy_pos.ne'
        have hB_nn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
        have halg : (G.degree x : ℝ)⁻¹ * ((G.degree x : ℝ) - 1 - (B.card : ℝ)) -
            (G.degree y : ℝ)⁻¹ * ((G.degree y : ℝ) - (B.card : ℝ)) =
            -(G.degree x : ℝ)⁻¹ + (B.card : ℝ) * ((G.degree y : ℝ)⁻¹ - (G.degree x : ℝ)⁻¹) := by
          field_simp [hdx_ne, hdy_ne]
          ring
        nlinarith [mul_nonneg hB_nn (sub_nonneg.mpr hinv_le)]
      have hle_sup : cVal (liftCand ψ) ≤ cMax (j' + 1) hj'1 :=
        Finset.le_sup' (fun φ' ↦ cVal (liftCand φ'))
          ((Set.Finite.mem_toFinset (hcand_fin (j' + 1))).mpr hψ_cand)
      dsimp only [cMax]
      rw [hφ_eq]
      linarith
    rcases le_or_gt (G.degree y) (G.degree x) with hdeg | hdeg
    · have hM : M = G.degree x := max_eq_left hdeg
      rw [hM]
      exact step_xy hj hj1 _hj_le0 hdeg
    · have hM : M = G.degree y := max_eq_right hdeg.le
      rw [hM]
      obtain ⟨φ, hφ_mem, hφ_eq⟩ := Finset.exists_mem_eq_sup'
        ((Set.Finite.toFinset_nonempty (hcand_fin j)).mpr (hcand_ne j hj))
        (fun φ ↦ cVal (liftCand φ))
      have hφ_cand : φ ∈ cand j := (Set.Finite.mem_toFinset (hcand_fin j)).mp hφ_mem
      let ψ : S → ℤ := fun a ↦ max (φ a) (j + 1 - (G.dist a.1 x : ℤ))
      have hψ_cand : ψ ∈ cand (j + 1) := by
        refine ⟨?_, ?_, fun a b ↦ ?_⟩
        · dsimp only [ψ]; rw [hφ_cand.1, SimpleGraph.dist_eq_one_iff_adj.mpr hxy.symm]; omega
        · dsimp only [ψ]; rw [hφ_cand.2.1, SimpleGraph.dist_self]; omega
        · have h1 := hφ_cand.2.2 a b
          have h2 := hφ_cand.2.2 b a
          have ht1 : (G.dist b.1 x : ℤ) ≤ (G.dist a.1 x : ℤ) + (G.dist a.1 b.1 : ℤ) := by
            have htri := ((hreachS b).symm.trans (hreachS a)).dist_triangle_left x
            have hcomm : G.dist b.1 a.1 = G.dist a.1 b.1 := SimpleGraph.dist_comm
            omega
          have ht2 : (G.dist a.1 x : ℤ) ≤ (G.dist b.1 x : ℤ) + (G.dist a.1 b.1 : ℤ) :=
            Int.ofNat_le.mpr (by
              have htri := ((hreachS a).symm.trans (hreachS b)).dist_triangle_left x
              linarith)
          have hcomm_ab : G.dist b.1 a.1 = G.dist a.1 b.1 := SimpleGraph.dist_comm
          have hs1 : ψ a - ψ b ≤ (G.dist a.1 b.1 : ℤ) := by
            dsimp only [ψ]; rcases abs_le.mp h1 with ⟨_, h1r⟩; omega
          have hs2 : ψ b - ψ a ≤ (G.dist a.1 b.1 : ℤ) := by
            dsimp only [ψ]; rcases abs_le.mp h2 with ⟨_, h2r⟩; omega
          exact abs_le.mpr ⟨by omega, hs1⟩
      have hdiff_01 : ∀ a : S, 0 ≤ ψ a - φ a ∧ ψ a - φ a ≤ 1 := fun a ↦ by
        have ha := hφ_cand.2.2 ⟨x, hxS⟩ a
        rw [hφ_cand.2.1] at ha
        change |j - φ a| ≤ (G.dist x a.1 : ℤ) at ha
        rw [SimpleGraph.dist_comm] at ha
        rcases abs_le.mp ha with ⟨_, har⟩
        dsimp only [ψ]
        omega
      let B : Finset W := (G.neighborFinset x ∩ G.neighborFinset y).filter
        (fun z ↦ ∃ hz : z ∈ S, φ ⟨z, hz⟩ < j)
      have hB_sub_x : B ⊆ G.neighborFinset x :=
        (Finset.filter_subset _ _).trans Finset.inter_subset_left
      have hB_sub_y : B ⊆ G.neighborFinset y :=
        (Finset.filter_subset _ _).trans Finset.inter_subset_right
      have hx_nB : x ∉ B := fun hxB ↦ (G.mem_neighborFinset x x).mp (hB_sub_x hxB) |>.ne rfl
      have hx_ny : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).mpr hxy.symm
      have hsum_y : ∑ w ∈ (G.neighborFinset y).attach,
          (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
           φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) =
          1 + (B.card : ℝ) := by
        have heq_term : ∀ w ∈ G.neighborFinset y,
            (if hwm : w ∈ S then (ψ ⟨w, hwm⟩ - φ ⟨w, hwm⟩ : ℝ) else 0) =
              if w = x then 1 else if w ∈ B then 1 else 0 := fun w hw ↦ by
          have hwS : w ∈ S := Finset.mem_union_right _ (Finset.mem_insert_of_mem hw)
          rw [dite_eq_left hwS]
          by_cases hwx : w = x
          · subst hwx; dsimp only [ψ]; rw [hφ_cand.2.1, SimpleGraph.dist_self]; norm_num
          · rw [ite_eq_right hwx]
            have hw_adj_y : G.Adj y w := (G.mem_neighborFinset y w).mp hw
            by_cases hwx_adj : G.Adj x w
            · have hdist_wx : G.dist w x = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr hwx_adj.symm
              have hw_ge : j - 1 ≤ φ ⟨w, hwS⟩ := by
                have := hφ_cand.2.2 ⟨x, hxS⟩ ⟨w, hwS⟩
                rw [hφ_cand.2.1] at this
                change |j - φ ⟨w, hwS⟩| ≤ (G.dist x w : ℤ) at this
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx_adj] at this
                rcases abs_le.mp this with ⟨_, hr⟩; omega
              by_cases hwB : w ∈ B
              · obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hwB
                obtain ⟨hw', hlt⟩ := hmem
                rw [ite_eq_left hwB]
                have hval : φ ⟨w, hwS⟩ = j - 1 := by omega
                have hpsi_val : ψ ⟨w, hwS⟩ = j := by
                  dsimp only [ψ]; rw [hdist_wx, hval]; omega
                rw [hpsi_val, hval]; push_cast; ring
              · have hw_gej : j ≤ φ ⟨w, hwS⟩ := by
                  by_contra hlt
                  apply hwB
                  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
                    ⟨(G.mem_neighborFinset x w).mpr hwx_adj, hw⟩, hwS, by omega⟩
                rw [ite_eq_right hwB]
                dsimp only [ψ]; rw [hdist_wx, max_eq_left (by omega)]; ring
            · have hw_nB : w ∉ B := fun h ↦ hwx_adj ((G.mem_neighborFinset x w).mp (hB_sub_x h))
              rw [ite_eq_right hw_nB]
              have hdist_wx : 2 ≤ G.dist w x := by
                have hr : G.Reachable w x := (hw_adj_y.symm.reachable).trans hxy.symm.reachable
                have hpos : 0 < G.dist w x := hr.pos_dist_of_ne hwx
                have hne1 : G.dist w x ≠ 1 := fun h1 ↦
                  hwx_adj ((SimpleGraph.dist_eq_one_iff_adj.mp h1).symm)
                omega
              have hw_ge : -1 ≤ φ ⟨w, hwS⟩ := by
                have := hφ_cand.2.2 ⟨y, hyS⟩ ⟨w, hwS⟩
                rw [hφ_cand.1, zero_sub] at this
                change |-φ ⟨w, hwS⟩| ≤ (G.dist y w : ℤ) at this
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw_adj_y] at this
                rcases abs_le.mp this with ⟨_, hr⟩; omega
              dsimp only [ψ]
              rw [max_eq_left (by omega : j + 1 - (G.dist w x : ℤ) ≤ φ ⟨w, hwS⟩)]
              ring
        have h1 : ∑ w ∈ (G.neighborFinset y).attach,
            (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
             φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) =
            ∑ w ∈ G.neighborFinset y,
              (if hwm : w ∈ S then (ψ ⟨w, hwm⟩ - φ ⟨w, hwm⟩ : ℝ) else 0) := by
          rw [← Finset.sum_attach (G.neighborFinset y)
            (fun w ↦ if hwm : w ∈ S then (ψ ⟨w, hwm⟩ - φ ⟨w, hwm⟩ : ℝ) else 0)]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [dite_eq_left (Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2))]
        rw [h1, Finset.sum_congr rfl heq_term, ← Finset.add_sum_erase _ _ hx_ny, ite_eq_left rfl]
        have hB_sub_erase : B ⊆ (G.neighborFinset y).erase x := fun w hw ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hx_nB (h ▸ hw), hB_sub_y hw⟩
        have h2 : ∑ w ∈ (G.neighborFinset y).erase x,
            (if w = x then (1 : ℝ) else if w ∈ B then 1 else 0) =
            ∑ w ∈ B, (1 : ℝ) := by
          rw [← Finset.sum_sdiff hB_sub_erase]
          have h0 : ∑ w ∈ ((G.neighborFinset y).erase x) \ B,
              (if w = x then (1 : ℝ) else if w ∈ B then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun w hw ↦ by
              have hne := Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hw).1
              have hnB := (Finset.mem_sdiff.mp hw).2
              rw [ite_eq_right hne, ite_eq_right hnB]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase (hB_sub_erase hw)), ite_eq_left hw]
        rw [h2, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_x : (B.card : ℝ) ≤ ∑ z ∈ (G.neighborFinset x).attach,
          (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
           φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
        have h1 : ∑ z ∈ (G.neighborFinset x).attach,
            (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
             φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) =
            ∑ z ∈ G.neighborFinset x,
              (if hzm : z ∈ S then (ψ ⟨z, hzm⟩ - φ ⟨z, hzm⟩ : ℝ) else 0) := by
          rw [← Finset.sum_attach (G.neighborFinset x)
            (fun z ↦ if hzm : z ∈ S then (ψ ⟨z, hzm⟩ - φ ⟨z, hzm⟩ : ℝ) else 0)]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [dite_eq_left (Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2))]
        rw [h1]
        have hge_term : ∀ z ∈ G.neighborFinset x, (if z ∈ B then (1 : ℝ) else 0) ≤
            if hzm : z ∈ S then (ψ ⟨z, hzm⟩ - φ ⟨z, hzm⟩ : ℝ) else 0 := fun z hz ↦ by
          have hzS : z ∈ S := Finset.mem_union_left _ (Finset.mem_insert_of_mem hz)
          rw [dite_eq_left hzS]
          by_cases hzB : z ∈ B
          · rw [ite_eq_left hzB]
            obtain ⟨_, hmem⟩ := Finset.mem_filter.mp hzB
            obtain ⟨hz', hlt⟩ := hmem
            have hdist_zx : G.dist z x = 1 :=
              SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x z).mp hz).symm
            have hge : j - 1 ≤ φ ⟨z, hzS⟩ := by
              have := hφ_cand.2.2 ⟨x, hxS⟩ ⟨z, hzS⟩
              rw [hφ_cand.2.1] at this
              change |j - φ ⟨z, hzS⟩| ≤ (G.dist x z : ℤ) at this
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr
                ((G.mem_neighborFinset x z).mp hz)] at this
              rcases abs_le.mp this with ⟨_, hr⟩; omega
            have hval : φ ⟨z, hzS⟩ = j - 1 := by omega
            have hpsi_val : ψ ⟨z, hzS⟩ = j := by
              dsimp only [ψ]; rw [hdist_zx, hval]; omega
            rw [hpsi_val, hval]; push_cast; linarith
          · rw [ite_eq_right hzB]
            exact_mod_cast (hdiff_01 ⟨z, hzS⟩).1
        refine le_trans ?_ (Finset.sum_le_sum hge_term)
        rw [← Finset.sum_sdiff hB_sub_x]
        have h0 : ∑ z ∈ G.neighborFinset x \ B, (if z ∈ B then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ ite_eq_right (Finset.mem_sdiff.mp hz).2
        rw [h0, zero_add, Finset.sum_congr rfl (fun z hz ↦ ite_eq_left hz),
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc_diff : cVal (liftCand ψ) - cVal (liftCand φ) ≥ -(G.degree y : ℝ)⁻¹ := by
        have hsx_ψ : ∑ z ∈ G.neighborFinset x, liftCand ψ z =
            ∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset x) (liftCand ψ)]
          exact Finset.sum_congr rfl fun z _ ↦ h_lift_eq (j + 1) ψ hψ_cand
            ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩
        have hsx_φ : ∑ z ∈ G.neighborFinset x, liftCand φ z =
            ∑ z ∈ (G.neighborFinset x).attach,
              (φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset x) (liftCand φ)]
          exact Finset.sum_congr rfl fun z _ ↦ h_lift_eq j φ hφ_cand
            ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩
        have hsy_ψ : ∑ w ∈ G.neighborFinset y, liftCand ψ w =
            ∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset y) (liftCand ψ)]
          exact Finset.sum_congr rfl fun w _ ↦ h_lift_eq (j + 1) ψ hψ_cand
            ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩
        have hsy_φ : ∑ w ∈ G.neighborFinset y, liftCand φ w =
            ∑ w ∈ (G.neighborFinset y).attach,
              (φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
          rw [← Finset.sum_attach (G.neighborFinset y) (liftCand φ)]
          exact Finset.sum_congr rfl fun w _ ↦ h_lift_eq j φ hφ_cand
            ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩
        have hdiff_c : cVal (liftCand ψ) - cVal (liftCand φ) =
            (G.degree x : ℝ)⁻¹ * (∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
               φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ)) -
            (G.degree y : ℝ)⁻¹ * (∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
               φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ)) := by
          dsimp only [cVal]
          rw [hsx_ψ, hsx_φ, hsy_ψ, hsy_φ]
          have hx_sub : ∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) -
              ∑ z ∈ (G.neighborFinset x).attach,
              (φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) =
              ∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
               φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ) := by
            rw [← Finset.sum_sub_distrib]
          have hy_sub : ∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) -
              ∑ w ∈ (G.neighborFinset y).attach,
              (φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) =
              ∑ w ∈ (G.neighborFinset y).attach,
              (ψ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ -
               φ ⟨w.1, Finset.mem_union_right _ (Finset.mem_insert_of_mem w.2)⟩ : ℝ) := by
            rw [← Finset.sum_sub_distrib]
          rw [← hx_sub, ← hy_sub]
          ring
        rw [hdiff_c, hsum_y]
        have h1 : (G.degree x : ℝ)⁻¹ * (B.card : ℝ) ≤
            (G.degree x : ℝ)⁻¹ * (∑ z ∈ (G.neighborFinset x).attach,
              (ψ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ -
               φ ⟨z.1, Finset.mem_union_left _ (Finset.mem_insert_of_mem z.2)⟩ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_x (by positivity)
        have hinv_le : (G.degree y : ℝ)⁻¹ ≤ (G.degree x : ℝ)⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr hdx_pos) (by exact_mod_cast hdeg.le)
        have hB_nn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
        have halg : (G.degree x : ℝ)⁻¹ * (B.card : ℝ) -
            (G.degree y : ℝ)⁻¹ * (1 + (B.card : ℝ)) =
            -(G.degree y : ℝ)⁻¹ + (B.card : ℝ) * ((G.degree x : ℝ)⁻¹ - (G.degree y : ℝ)⁻¹) := by
          ring
        nlinarith [mul_nonneg hB_nn (sub_nonneg.mpr hinv_le)]
      have hle_sup : cVal (liftCand ψ) ≤ cMax (j + 1) hj1 :=
        Finset.le_sup' (fun φ' ↦ cVal (liftCand φ'))
          ((Set.Finite.mem_toFinset (hcand_fin (j + 1))).mpr hψ_cand)
      dsimp only [cMax]
      rw [hφ_eq]
      linarith
  have hc0_sub_c1 : cMax 0 (by decide) - cMax 1 (by decide) ≤ (M : ℝ)⁻¹ :=
    hc_step_max_deg (by decide) (by decide) le_rfl
  have hcN1_sub_c0 : cMax (-1) (by decide) - cMax 0 (by decide) ≤ (M : ℝ)⁻¹ :=
    hc_step_max_deg (by decide) (by decide) (by decide)
  exact ⟨cMax (-1) (by decide), cMax 0 (by decide), cMax 1 (by decide),
    ⟨_, _, _, (hc_int_mul (-1) (by decide)).choose_spec,
      (hc_int_mul 0 (by decide)).choose_spec,
      (hc_int_mul 1 (by decide)).choose_spec⟩,
    by linarith, by simpa [M] using hc0_sub_c1, by simpa [M] using hcN1_sub_c0, hW_eq⟩

/-- Low-idleness linearity interval on a locally finite simple graph (Bourne et al., 2018):
`α ↦ graphLazyOllivierRicci G α x y` is affine on
`[0, 1 / (Nat.lcm (G.degree x) (G.degree y) + 1)]`. -/
theorem graphLazyOllivierRicci_isAffineOn_low (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) :
    IsAffineOn (Set.Icc 0 (1 / ((Nat.lcm (G.degree x) (G.degree y) : ℝ) + 1)))
      (fun α ↦ graphLazyOllivierRicci G α x y) := by
  obtain ⟨cN1, c0, c1, ⟨a, b, c, rfl, rfl, rfl⟩, hmid, _, _, hW_eq⟩ :=
    exists_three_lines_graphLazyWasserstein G hxy
  let L : ℕ := Nat.lcm (G.degree x) (G.degree y)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr
    (Nat.lcm_pos (G.degree_pos_of_adj hxy) (G.degree_pos_of_adj hxy.symm))
  let α₀ : ℝ := 1 / ((L : ℝ) + 1)
  have hα₀_le : α₀ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hW_curv : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      graphLazyOllivierRicci G α x y =
        1 - max (-α + (1 - α) * ((a : ℝ) / L))
          (max ((1 - α) * ((b : ℝ) / L)) (α + (1 - α) * ((c : ℝ) / L))) := fun α hα ↦ by
    rw [graphLazyOllivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.mpr hxy, Nat.cast_one, div_one,
      hW_eq α hα]
  have hsub_01 : Set.Icc (0 : ℝ) α₀ ⊆ Set.Icc (0 : ℝ) 1 := fun α hα ↦ ⟨hα.1, hα.2.trans hα₀_le⟩
  have h_alpha_le : ∀ α : ℝ, α ≤ α₀ → α ≤ (1 - α) / L := fun α hα_le ↦ by
    have hmul : α * ((L : ℝ) + 1) ≤ 1 := by
      simpa [α₀] using (le_div_iff₀ (by linarith : (0 : ℝ) < L + 1)).mp hα_le
    rw [le_div_iff₀ hL_pos]; linarith
  rcases lt_or_ge b a with hba | hab
  · have hbc : c + 1 ≤ b := by
      have h1 : (a : ℝ) / L + (c : ℝ) / L ≤ 2 * ((b : ℝ) / L) := by
        dsimp only [L]
        linarith
      rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hL_pos] at h1
      have h2 : a + c ≤ 2 * b := by exact_mod_cast h1
      omega
    refine ⟨1 + (a : ℝ) / L, 1 - (a : ℝ) / L, fun α hα ↦ ?_⟩
    dsimp only
    rw [hW_curv α (hsub_01 hα)]
    have h1 := h_alpha_le α hα.2
    have h_ab : (1 - α) * ((b : ℝ) / L) ≤ -α + (1 - α) * ((a : ℝ) / L) := by
      have hle_diff : (1 : ℝ) / L ≤ (a : ℝ) / L - (b : ℝ) / L := by
        rw [← sub_div, div_le_div_iff_of_pos_right hL_pos]
        exact_mod_cast (by omega : (1 : ℤ) ≤ a - b)
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans hα₀_le)
      have hmul := mul_le_mul_of_nonneg_left hle_diff h1α
      rw [mul_one_div] at hmul
      linarith
    have h_ac : α + (1 - α) * ((c : ℝ) / L) ≤ -α + (1 - α) * ((a : ℝ) / L) := by
      have hle_diff : (2 : ℝ) / L ≤ (a : ℝ) / L - (c : ℝ) / L := by
        rw [← sub_div, div_le_div_iff_of_pos_right hL_pos]
        exact_mod_cast (by omega : (2 : ℤ) ≤ a - c)
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans hα₀_le)
      have hmul := mul_le_mul_of_nonneg_left hle_diff h1α
      rw [mul_div_assoc', mul_comm (1 - α) 2, ← mul_div_assoc'] at hmul
      linarith
    rw [max_eq_left (max_le h_ab h_ac)]; ring
  · rcases lt_or_ge c b with hcb | hbc
    · refine ⟨(b : ℝ) / L, 1 - (b : ℝ) / L, fun α hα ↦ ?_⟩
      dsimp only
      rw [hW_curv α (hsub_01 hα)]
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans hα₀_le)
      have h_ab : -α + (1 - α) * ((a : ℝ) / L) ≤ (1 - α) * ((b : ℝ) / L) := by
        have h1 : (a : ℝ) / L ≤ (b : ℝ) / L :=
          div_le_div_of_nonneg_right (by exact_mod_cast hab) hL_pos.le
        nlinarith [hα.1, h1α]
      have h_bc : α + (1 - α) * ((c : ℝ) / L) ≤ (1 - α) * ((b : ℝ) / L) := by
        have hle_diff : (1 : ℝ) / L ≤ (b : ℝ) / L - (c : ℝ) / L := by
          rw [← sub_div, div_le_div_iff_of_pos_right hL_pos]
          exact_mod_cast (by omega : (1 : ℤ) ≤ b - c)
        have h1 := h_alpha_le α hα.2
        have hmul := mul_le_mul_of_nonneg_left hle_diff h1α
        rw [mul_one_div] at hmul
        linarith
      rw [max_eq_right (le_max_of_le_left h_ab), max_eq_left h_bc]; ring
    · refine ⟨-(1 - (c : ℝ) / L), 1 - (c : ℝ) / L, fun α hα ↦ ?_⟩
      dsimp only
      rw [hW_curv α (hsub_01 hα)]
      have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans hα₀_le)
      have h_bc : (1 - α) * ((b : ℝ) / L) ≤ α + (1 - α) * ((c : ℝ) / L) := by
        have h1 : (b : ℝ) / L ≤ (c : ℝ) / L :=
          div_le_div_of_nonneg_right (by exact_mod_cast hbc) hL_pos.le
        nlinarith [hα.1, h1α]
      have h_ac : -α + (1 - α) * ((a : ℝ) / L) ≤ α + (1 - α) * ((c : ℝ) / L) := by
        have h1 : (a : ℝ) / L ≤ (c : ℝ) / L :=
          div_le_div_of_nonneg_right (by exact_mod_cast (hab.trans hbc)) hL_pos.le
        nlinarith [hα.1, h1α]
      rw [max_eq_right (le_max_of_le_right h_ac), max_eq_right h_bc]; ring

/-- High-idleness linearity interval on a locally finite simple graph (Bourne et al., 2018):
`α ↦ graphLazyOllivierRicci G α x y` is affine on `[1 / (max (G.degree x) (G.degree y) + 1), 1]`. -/
theorem graphLazyOllivierRicci_isAffineOn_high (G : SimpleGraph W) [G.LocallyFinite]
    {x y : W} (hxy : G.Adj x y) :
    IsAffineOn (Set.Icc (1 / (((max (G.degree x) (G.degree y) : ℕ) : ℝ) + 1)) 1)
      (fun α ↦ graphLazyOllivierRicci G α x y) := by
  obtain ⟨cN1, c0, c1, _, _, hc0_c1, hcN1_c0, hW_eq⟩ :=
    exists_three_lines_graphLazyWasserstein G hxy
  let M : ℕ := max (G.degree x) (G.degree y)
  have hM_eq : (max (G.degree x) (G.degree y) : ℝ) = (M : ℝ) := by dsimp only [M]; push_cast; rfl
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr
    (lt_of_lt_of_le (G.degree_pos_of_adj hxy) (le_max_left _ _))
  refine ⟨-(1 - c1), 1 - c1, fun α hα ↦ ?_⟩
  have hα_ge : 1 / ((M : ℝ) + 1) ≤ α := hα.1
  have hge0 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hge0.trans hα_ge, hα.2⟩
  have h_le : (1 - α) / M ≤ α := by
    have hmul : 1 ≤ α * ((M : ℝ) + 1) := by
      simpa using (div_le_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp hα_ge
    rw [div_le_iff₀ hM_pos]; linarith
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hc0_c1' : c0 - c1 ≤ (M : ℝ)⁻¹ := by simpa [hM_eq] using hc0_c1
  have hcN1_c0' : cN1 - c0 ≤ (M : ℝ)⁻¹ := by simpa [hM_eq] using hcN1_c0
  have h_01 : (1 - α) * c0 ≤ α + (1 - α) * c1 := by
    have h1 : (1 - α) * (c0 - c1) ≤ (1 - α) * (M : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hc0_c1' h1α
    rw [← div_eq_mul_inv] at h1
    linarith
  have h_N10 : -α + (1 - α) * cN1 ≤ (1 - α) * c0 := by
    have h1 : (1 - α) * (cN1 - c0) ≤ (1 - α) * (M : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hcN1_c0' h1α
    rw [← div_eq_mul_inv] at h1
    linarith
  dsimp only
  rw [graphLazyOllivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.mpr hxy, Nat.cast_one, div_one,
    hW_eq α hα01, max_eq_right (le_max_of_le_right (h_N10.trans h_01)), max_eq_right h_01]
  ring

/-- Equal-degree two-piece collapse on a locally finite simple graph (Bourne et al., 2018): if
`G.degree x = G.degree y`, then `α ↦ graphLazyOllivierRicci G α x y` has at most `2` affine pieces
on `[0, 1]`. -/
theorem graphLazyOllivierRicci_isPiecewiseAffineOnIcc_two_of_degree_eq (G : SimpleGraph W)
    [G.LocallyFinite] {x y : W} (hxy : G.Adj x y) (hdeg : G.degree x = G.degree y) :
    IsPiecewiseAffineOnIcc 2 0 1 (fun α ↦ graphLazyOllivierRicci G α x y) := by
  let t : ℝ := 1 / ((G.degree x : ℝ) + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    linarith [show (0 : ℝ) ≤ G.degree x from Nat.cast_nonneg _]
  have hlow := graphLazyOllivierRicci_isAffineOn_low G hxy
  have hhigh := graphLazyOllivierRicci_isAffineOn_high G hxy
  rw [hdeg, Nat.lcm_self] at hlow
  rw [hdeg, max_self] at hhigh
  refine ⟨![0, t, 1], rfl, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · intro i; fin_cases i
    · simpa [t, hdeg] using hlow
    · simpa [t, hdeg] using hhigh

end GraphBourneEtAlIntervals

end Papers.arxiv_2608_06029
