module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxu Zhong, Yong Lu, "Sufficient
   conditions for fractional $k$-factor-critical graphs with minimum degree to be
   $k$-factor-critical", arXiv:2605.27173, https://arxiv.org/abs/2605.27173. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_27173/README.md.
-/

public import Papers.arxiv_2605_27173.ExtremalSectionOneComparisons
public import Papers.arxiv_2605_27173.ExtremalSpectralComparisons
public import Papers.arxiv_2605_27173.SizeCriticality
public import Papers.arxiv_2605_27173.SpectralCaseOne
public import Papers.arxiv_2605_27173.SpectralCaseThree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Radius Sufficient Condition for Fractional $k$-Factor-Critical Graphs (Theorem 1.4)

This module formalizes the second main theorem of Zhong and Lu (`arXiv:2605.27173`, Section 4),
together with the Section 1 comparison corollaries relating
Theorem 1.4 to Theorem 1.2 and Theorem 1.5, and a joint
non-vacuity and sharpness witness:

- `isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge` (**Theorem 1.4**):
  let $G$ be a $(k+1)$-connected fractional $k$-factor-critical graph of order
  $n \ge \max\{8\delta - 5k + 20,\, \delta(\delta - k - 1)^2 - 2\delta - 1\}$ with minimum degree
  $\delta = \delta(G)$, $k \ge 1$, and $n \equiv k \pmod{2}$. If
  $$\rho(G) \ge \rho(K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)),$$
  then $G$ is $k$-factor-critical unless
  $G \cong K_\delta \vee (K_{n - 2\delta + k - 3} \cup K_3 \cup (\delta - k) K_1)$.
- `isKFactorCritical_of_adjSpectralRadius_ge_connected` (Section 1 comparison with Theorem 1.2):
  under the hypotheses of Theorem 1.4, $\rho(G) \ge \rho(K_k \vee (K_{n - k - 3} \cup K_3))$
  unconditionally implies $G$ is $k$-factor-critical.
- `isKFactorCritical_of_adjSpectralRadius_ge_fanLin` (Section 1 comparison with Theorem 1.5):
  under the hypotheses of Theorem 1.4,
  $\rho(G) \ge \rho(K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1) K_1))$
  unconditionally implies $G$ is $k$-factor-critical.
- `theorem_1_4_extremal_witness`: concrete joint non-vacuity and sharpness witness on
  `extremalCriticalGraph 31 2 1`.

## Main declarations

- `isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge` (Theorem 1.4)
- `isKFactorCritical_of_adjSpectralRadius_ge_connected`
- `isKFactorCritical_of_adjSpectralRadius_ge_fanLin`
- `theorem_1_4_extremal_witness`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 4:
  `isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge`.
- Section 1 (`\label{th:1.2.}`, `\label{th:1.5.}` remarks):
  `isKFactorCritical_of_adjSpectralRadius_ge_connected`,
  `isKFactorCritical_of_adjSpectralRadius_ge_fanLin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_27173

open SimpleGraph

/-! ### Theorem 1.4: Spectral Radius Condition for $k$-Factor-Criticality -/

section MainTheorem14

/-- **Theorem 1.4**: let `G` be a `(k + 1)`-connected fractional
`k`-factor-critical graph (`k ≥ 1`) of order `n` with `n ≡ k (mod 2)` and
`n ≥ max { 8δ - 5k + 20, δ(δ - k - 1)^2 - 2δ - 1 }`, where `δ = G.minDegree`. If
`ρ(G) ≥ ρ(K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1))`, then `G` is `k`-factor-critical
unless `G ≃g K_δ ∨ (K_{n - 2δ + k - 3} ∪ K_3 ∪ (δ - k) K_1)`. -/
theorem isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.IsVertexConnected (k + 1)) (hfrac : G.IsFractionalKFactorCritical k)
    (heven : Even (Fintype.card V - k))
    (hn : max ((8 * G.minDegree - 5 * k + 20 : ℕ) : ℝ)
        ((G.minDegree : ℝ) * ((G.minDegree - k - 1 : ℕ) : ℝ) ^ 2 -
          2 * (G.minDegree : ℝ) - 1) ≤ (Fintype.card V : ℝ))
    (hspec : (extremalCriticalGraph (Fintype.card V) G.minDegree k).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    G.IsKFactorCritical k ∨
      Nonempty (G ≃g extremalCriticalGraph (Fintype.card V) G.minDegree k) := by
  classical
  by_cases hfc : G.IsKFactorCritical k
  · exact Or.inl hfc
  · right
    obtain ⟨_, hδ⟩ := add_one_le_minDegree_of_isVertexConnected hconn
    have hn_lin : 8 * G.minDegree - 5 * k + 20 ≤ Fintype.card V := by
      exact_mod_cast (le_max_left _ _).trans hn
    have hn_quad : (G.minDegree : ℝ) * ((G.minDegree - k - 1 : ℕ) : ℝ) ^ 2 -
        2 * (G.minDegree : ℝ) - 1 ≤ (Fintype.card V : ℝ) :=
      (le_max_right _ _).trans hn
    obtain ⟨S, P, hs_lo, hP_sep, hP_anti, hP1_ge3, hP_deg, hP_pos, hn_s⟩ :=
      exists_separatedPartition_of_not_isKFactorCritical hconn hfrac heven hfc
    let n : ℕ := Fintype.card V
    let δ : ℕ := G.minDegree
    let s : ℕ := S.card
    let ns : Fin (s - k + 2) → ℕ := fun i ↦ (P i).card
    have hspec' : (extremalCriticalGraph n δ k).adjSpectralRadius ≤ G.adjSpectralRadius := hspec
    have hn_lin' : 8 * δ - 5 * k + 20 ≤ n := hn_lin
    have hns_sum : ∑ i : Fin (s - k + 2), ns i + s = n := by
      have h := hP_sep.card_add_sum_eq
      dsimp only [s, ns, n]
      omega
    let e : V ≃ Fin s ⊕ Σ i : Fin (s - k + 2), Fin (ns i) := hP_sep.vertexEquiv
    let H : SimpleGraph V := (joinCliqueUnion s ns).comap e
    have hG_le_H : G ≤ H := hP_sep.le_comap_joinCliqueUnion
    let eIso : H ≃g joinCliqueUnion s ns :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    have hH_conn : H.Connected :=
      eIso.symm.connected_iff.mp (connected_joinCliqueUnion (by omega : 1 ≤ s) ns)
    have hG_le_G' : G.adjSpectralRadius ≤ (joinCliqueUnion s ns).adjSpectralRadius :=
      (adjSpectralRadius_mono hG_le_H).trans_eq eIso.adjSpectralRadius_eq
    rcases lt_trichotomy s δ with hs_lt_δ | hs_eq_δ | hs_gt_δ
    · -- Case 3: k + 1 ≤ s ≤ δ - 1
      have hG'_le_Gs : (joinCliqueUnion s ns).adjSpectralRadius ≤
          (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
            (s - k) (δ + 1 - s)).adjSpectralRadius :=
        adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle
          (by omega) (by omega) hns_sum hP_anti hP1_ge3 hP_deg
      by_cases hs_k1 : s = k + 1
      · have h_sub : (joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
            (s - k) (δ + 1 - s)).adjSpectralRadius <
            (extremalCriticalGraph n δ k).adjSpectralRadius := by
          have hm_eq : s - k + 2 = 1 + 2 := by omega
          have hiso_k1 : joinCliqueWithTriangle s (n - s - (s - k) * (δ + 1 - s) - 3)
              (s - k) (δ + 1 - s) ≃g
              joinCliqueWithTriangle (k + 1) (n - δ - 4) 1 (δ - k) := by
            refine isoJoinCliqueUnionCongr hs_k1 hm_eq fun i ↦ ?_
            induction i using Fin.cases with
            | zero =>
              have h0 : finCongr hm_eq 0 = 0 := rfl
              rw [h0, triangleProfile_zero, triangleProfile_zero, hs_k1]
              have h1 : k + 1 - k = 1 := by omega
              rw [h1, one_mul]
              omega
            | succ i' =>
              induction i' using Fin.cases with
              | zero =>
                have h1 : finCongr hm_eq (Fin.succ 0) = Fin.succ 0 := rfl
                rw [h1]
                change triangleProfile (n - s - (s - k) * (δ + 1 - s) - 3)
                  (s - k) (δ + 1 - s) 1 =
                  triangleProfile (n - δ - 4) 1 (δ - k) 1
                rw [triangleProfile_one, triangleProfile_one]
              | succ j =>
                have hj : finCongr hm_eq j.succ.succ =
                    (finCongr (by omega : s - k = 1) j).succ.succ := rfl
                rw [hj, triangleProfile_succ_succ, triangleProfile_succ_succ, hs_k1]
                omega
          rw [hiso_k1.adjSpectralRadius_eq]
          have hk2_δ : k + 2 ≤ δ := by
            dsimp only [s, δ] at hs_lt_δ hs_k1 ⊢
            omega
          have hn_lin2 : 8 * δ + 20 ≤ n + 5 * k := by
            have := hn_lin'
            dsimp only [n, δ] at this ⊢
            omega
          exact adjSpectralRadius_kPlusOne_lt_extremalCriticalGraph hk hk2_δ hn_lin2
        exact False.elim (not_le_of_gt ((hG_le_G'.trans hG'_le_Gs).trans_lt h_sub) hspec')
      · have hn_lin2 : 8 * δ + 20 ≤ n + 5 * k := by
          have := hn_lin'
          dsimp only [n, δ] at this ⊢
          omega
        have hs_lo' : k + 2 ≤ s := by
          dsimp only [s] at hs_lo ⊢
          omega
        have hs_hi' : s + 1 ≤ δ := by omega
        have hn_quad' : (δ : ℝ) * ((δ - k - 1 : ℕ) : ℝ) ^ 2 - 2 * (δ : ℝ) - 1 ≤ (n : ℝ) :=
          hn_quad
        have h_sub := adjSpectralRadius_caseThree_lt_extremalCriticalGraph
          hk hs_lo' hs_hi' hn_lin2 hn_quad'
        exact False.elim (not_le_of_gt ((hG_le_G'.trans hG'_le_Gs).trans_lt h_sub) hspec')
    · -- Case 2: s = δ
      have hG'_le_Gδ_tri : (joinCliqueUnion s ns).adjSpectralRadius ≤
          (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).adjSpectralRadius :=
        adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle
          (by omega) le_rfl hns_sum hP_anti hP1_ge3 hP_pos
      have hm_eq : s - k + 2 = δ - k + 2 := by omega
      have hG'_iso : joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1 ≃g
          extremalCriticalGraph n δ k := by
        refine isoJoinCliqueUnionCongr hs_eq_δ hm_eq fun i ↦ ?_
        induction i using Fin.cases with
        | zero =>
          have h0 : finCongr hm_eq 0 = 0 := rfl
          rw [h0, triangleProfile_zero, triangleProfile_zero]
          omega
        | succ i' =>
          induction i' using Fin.cases with
          | zero =>
            have h1 : finCongr hm_eq (Fin.succ 0) = Fin.succ 0 := rfl
            rw [h1]
            change triangleProfile (n - s - (s - k) * 1 - 3) (s - k) 1 1 =
              triangleProfile (n + k - 2 * δ - 3) (δ - k) 1 1
            rw [triangleProfile_one, triangleProfile_one]
          | succ j =>
            have hj : finCongr hm_eq j.succ.succ =
                (finCongr (by omega : s - k = δ - k) j).succ.succ := rfl
            rw [hj, triangleProfile_succ_succ, triangleProfile_succ_succ]
      have hG_eq_H : G.adjSpectralRadius = H.adjSpectralRadius := by
        have hH_eq : H.adjSpectralRadius =
            (extremalCriticalGraph n δ k).adjSpectralRadius := by
          rw [eIso.adjSpectralRadius_eq]
          exact le_antisymm (hG'_le_Gδ_tri.trans_eq hG'_iso.adjSpectralRadius_eq)
            (hspec'.trans hG_le_G')
        exact le_antisymm (adjSpectralRadius_mono hG_le_H) (hH_eq ▸ hspec')
      have hGH : G = H := (hH_conn.adjSpectralRadius_eq_iff_eq_of_le_right hG_le_H).mp hG_eq_H
      have e₁ : G ≃g joinCliqueUnion s ns :=
        { toEquiv := e
          map_rel_iff' := by rw [hGH]; exact fun {_ _} ↦ Iff.rfl }
      have hG'_eq_tri : (joinCliqueUnion s ns).adjSpectralRadius =
          (joinCliqueWithTriangle s (n - s - (s - k) * 1 - 3) (s - k) 1).adjSpectralRadius :=
        le_antisymm hG'_le_Gδ_tri
          (((hG'_iso.adjSpectralRadius_eq ▸ hspec')).trans hG_le_G')
      have hns_prof := (adjSpectralRadius_joinCliqueUnion_eq_joinCliqueWithTriangle_iff
        (by omega) le_rfl hns_sum hP_anti hP1_ge3 hP_pos).mp hG'_eq_tri
      have hG'_iso_full : joinCliqueUnion s ns ≃g extremalCriticalGraph n δ k := by
        refine (isoJoinCliqueUnionCongr (rfl : s = s) rfl fun i ↦ ?_).trans hG'_iso
        rw [hns_prof]
        rfl
      exact ⟨e₁.trans hG'_iso_full⟩
    · -- Case 1: s ≥ δ + 1
      have hG'_le_G'' : (joinCliqueUnion s ns).adjSpectralRadius ≤
          (joinCliqueWithTriangle s (n + k - 2 * s - 3) (s - k) 1).adjSpectralRadius := by
        have hrew : n - s - (s - k) * 1 - 3 = n + k - 2 * s - 3 := by omega
        rw [← hrew]
        exact adjSpectralRadius_joinCliqueUnion_le_joinCliqueWithTriangle
          (by omega) le_rfl hns_sum hP_anti hP1_ge3 hP_pos
      have hn_lin2 : 8 * δ + 20 ≤ n + 5 * k := by
        have := hn_lin'
        dsimp only [n, δ] at this ⊢
        omega
      have h_sub := adjSpectralRadius_joinCliqueWithTriangle_lt_extremalCriticalGraph_of_gt
        hk hδ (by omega) hn_s hn_lin2
      exact False.elim (not_le_of_gt ((hG_le_G'.trans hG'_le_G'').trans_lt h_sub) hspec')

end MainTheorem14

/-! ### Section 1 Corollaries: Comparison with Theorem 1.2 and Theorem 1.5 -/

section Section1Corollaries

/-- **Section 1 Comparison with Theorem 1.2**: under the hypotheses of
Theorem 1.4, if `ρ(G) ≥ ρ(K_k ∨ (K_{n - k - 3} ∪ K_3))`, then `G` is unconditionally
`k`-factor-critical (since `ρ(G_δ) < ρ(K_k ∨ (K_{n - k - 3} ∪ K_3))`). -/
theorem isKFactorCritical_of_adjSpectralRadius_ge_connected
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.IsVertexConnected (k + 1)) (hfrac : G.IsFractionalKFactorCritical k)
    (heven : Even (Fintype.card V - k))
    (hn : max ((8 * G.minDegree - 5 * k + 20 : ℕ) : ℝ)
        ((G.minDegree : ℝ) * ((G.minDegree - k - 1 : ℕ) : ℝ) ^ 2 -
          2 * (G.minDegree : ℝ) - 1) ≤ (Fintype.card V : ℝ))
    (hspec : (extremalConnectedCriticalGraph (Fintype.card V) k).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    G.IsKFactorCritical k := by
  obtain ⟨_, hδ⟩ := add_one_le_minDegree_of_isVertexConnected hconn
  have hn_lin : 8 * G.minDegree - 5 * k + 20 ≤ Fintype.card V := by
    exact_mod_cast (le_max_left _ _).trans hn
  have hlt := adjSpectralRadius_extremalCriticalGraph_lt_connected
    (n := Fintype.card V) (δ := G.minDegree) hk hδ (by omega) (Or.inl (by omega))
  rcases isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge
      hk hconn hfrac heven hn (hlt.le.trans hspec) with hfc | hne
  · exact hfc
  · exfalso
    obtain ⟨e⟩ := hne
    exact not_le_of_gt hlt (hspec.trans_eq e.adjSpectralRadius_eq)

/-- **Section 1 Comparison with Theorem 1.5**: under the hypotheses of
Theorem 1.4, if `ρ(G) ≥ ρ(K_δ ∨ (K_{n - 2δ + k - 1} ∪ (δ - k + 1) K_1))`, then `G` is
unconditionally `k`-factor-critical (since `ρ(G_δ) < ρ(extremalFanLinGraph n δ k)`). -/
theorem isKFactorCritical_of_adjSpectralRadius_ge_fanLin
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hconn : G.IsVertexConnected (k + 1)) (hfrac : G.IsFractionalKFactorCritical k)
    (heven : Even (Fintype.card V - k))
    (hn : max ((8 * G.minDegree - 5 * k + 20 : ℕ) : ℝ)
        ((G.minDegree : ℝ) * ((G.minDegree - k - 1 : ℕ) : ℝ) ^ 2 -
          2 * (G.minDegree : ℝ) - 1) ≤ (Fintype.card V : ℝ))
    (hspec : (extremalFanLinGraph (Fintype.card V) G.minDegree k).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    G.IsKFactorCritical k := by
  obtain ⟨_, hδ⟩ := add_one_le_minDegree_of_isVertexConnected hconn
  have hn_lin : 8 * G.minDegree - 5 * k + 20 ≤ Fintype.card V := by
    exact_mod_cast (le_max_left _ _).trans hn
  have hlt := adjSpectralRadius_extremalCriticalGraph_lt_fanLin
    (n := Fintype.card V) (δ := G.minDegree) hδ (by omega)
  rcases isKFactorCritical_or_iso_extremalCriticalGraph_of_adjSpectralRadius_ge
      hk hconn hfrac heven hn (hlt.le.trans hspec) with hfc | hne
  · exact hfc
  · exfalso
    obtain ⟨e⟩ := hne
    exact not_le_of_gt hlt (hspec.trans_eq e.adjSpectralRadius_eq)

end Section1Corollaries

/-! ### Joint Non-Vacuity and Sharpness Witness for Theorem 1.4 -/

section Witness

/-- Joint non-vacuity witness for **Theorem 1.4**: for `n = 31`, `δ = 2`, `k = 1`, the extremal
graph `G = extremalCriticalGraph 31 2 1` satisfies every hypothesis of Theorem 1.4 (`2`-connected,
fractional `1`-factor-critical, `n = 31 ≥ max { 31, -5 }`, `n - k = 30` even, and
`ρ(G) ≥ ρ(G_δ)`) while failing `IsKFactorCritical 1`. -/
theorem theorem_1_4_extremal_witness :
    let V := Fin 2 ⊕ Σ i : Fin (2 - 1 + 2),
      Fin (triangleProfile (31 + 1 - 2 * 2 - 3) (2 - 1) 1 i)
    let G : SimpleGraph V := extremalCriticalGraph 31 2 1
    G.IsVertexConnected 2 ∧
    G.IsFractionalKFactorCritical 1 ∧
    Even (Fintype.card V - 1) ∧
    max ((8 * G.minDegree - 5 * 1 + 20 : ℕ) : ℝ)
        ((G.minDegree : ℝ) * ((G.minDegree - 1 - 1 : ℕ) : ℝ) ^ 2 -
          2 * (G.minDegree : ℝ) - 1) ≤ (Fintype.card V : ℝ) ∧
    (extremalCriticalGraph (Fintype.card V) G.minDegree 1).adjSpectralRadius ≤
      G.adjSpectralRadius ∧
    ¬ G.IsKFactorCritical 1 := by
  dsimp only
  have hcard : Fintype.card (Fin 2 ⊕ Σ i : Fin (2 - 1 + 2),
      Fin (triangleProfile (31 + 1 - 2 * 2 - 3) (2 - 1) 1 i)) = 31 :=
    card_extremalCriticalGraph_verts (by omega) (by omega)
  have hdeg : (extremalCriticalGraph 31 2 1).minDegree = 2 :=
    minDegree_extremalCriticalGraph (by omega) (by omega) (by omega)
  refine ⟨isVertexConnected_extremalCriticalGraph (by omega) (by omega),
    isFractionalKFactorCritical_extremalCriticalGraph (by omega) (by omega),
    ?_, ?_, ?_,
    not_isKFactorCritical_extremalCriticalGraph (by omega) (by omega) ⟨15, by omega⟩⟩
  · rw [hcard]; exact ⟨15, by omega⟩
  · rw [hcard, hdeg]
    norm_num
  · rw [hcard, hdeg]

end Witness

end Papers.arxiv_2605_27173
