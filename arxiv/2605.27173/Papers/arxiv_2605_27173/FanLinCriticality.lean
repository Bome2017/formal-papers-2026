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

public import Papers.arxiv_2605_27173.FanLinCaseOne
public import Papers.arxiv_2605_27173.FanLinCaseThree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Radius Condition for $k$-Factor-Critical Graphs (Theorem 1.5, Fan–Lin)

This module formalizes **Theorem 1.5** (`\label{th:1.5.}`, Fan and Lin 2026 [BY]), as cited in
Zhong and Lu (`arXiv:2605.27173`, Section 1), together with basic structural properties and a
joint non-vacuity and sharpness witness on `extremalFanLinGraph`:

- `isKFactorCritical_or_iso_extremalFanLinGraph_of_adjSpectralRadius_ge` (**Theorem 1.5**): if
  $G$ is a connected graph of order
  $n \ge \max\{8\delta - 5k + 4,\, \delta(\delta - k)^2 + \delta - 1\}$ with minimum degree
  $\delta = \delta(G) \ge k \ge 1$ and $n \equiv k \pmod{2}$, and
  $$\rho(G) \ge \rho(K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1) K_1)),$$
  then $G$ is $k$-factor-critical unless
  $G \cong K_\delta \vee (K_{n - 2\delta + k - 1} \cup (\delta - k + 1) K_1)$.
- `card_extremalFanLinGraph_verts`, `connected_extremalFanLinGraph`,
  `minDegree_extremalFanLinGraph`, and `not_isKFactorCritical_extremalFanLinGraph`: vertex count,
  connectedness, minimum degree, and non-$k$-factor-criticality of `extremalFanLinGraph n δ k`.
- `theorem_1_5_extremal_witness`: concrete joint non-vacuity and sharpness witness on
  `extremalFanLinGraph 15 2 1`.

## Main declarations

- `isKFactorCritical_or_iso_extremalFanLinGraph_of_adjSpectralRadius_ge` (Theorem 1.5)
- `card_extremalFanLinGraph_verts`
- `connected_extremalFanLinGraph`
- `minDegree_extremalFanLinGraph`
- `not_isKFactorCritical_extremalFanLinGraph`
- `theorem_1_5_extremal_witness`

## Source correspondence

Corresponds to `fractional.tex` (`arXiv:2605.27173`):
- Section 1 (`\label{th:1.5.}`, Fan and Lin [BY]):
  `isKFactorCritical_or_iso_extremalFanLinGraph_of_adjSpectralRadius_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_27173

open SimpleGraph

/-! ### Theorem 1.5: Fan–Lin Spectral Condition for $k$-Factor-Criticality -/

section MainTheorem15

/-- **Theorem 1.5 (`\label{th:1.5.}`, Fan–Lin 2026)**: Let `G` be a connected graph of order
`n ≥ max { 8 * δ - 5 * k + 4, δ * (δ - k)^2 + δ - 1 }` with minimum degree `δ ≥ k`, `k ≥ 1`,
and `n ≡ k (mod 2)`. If `ρ(G) ≥ ρ(K_δ ∨ (K_{n - 2δ + k - 1} ∪ (δ - k + 1) K_1))`, then `G` is
`k`-factor-critical unless `G ≃g K_δ ∨ (K_{n - 2δ + k - 1} ∪ (δ - k + 1) K_1)`. -/
theorem isKFactorCritical_or_iso_extremalFanLinGraph_of_adjSpectralRadius_ge
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hconn : G.Connected) (hkδ : k ≤ G.minDegree)
    (heven : Even (Fintype.card V - k))
    (hn : max ((8 * G.minDegree - 5 * k + 4 : ℕ) : ℝ)
        ((G.minDegree : ℝ) * ((G.minDegree - k : ℕ) : ℝ) ^ 2 +
          (G.minDegree : ℝ) - 1) ≤ (Fintype.card V : ℝ))
    (hspec : (extremalFanLinGraph (Fintype.card V) G.minDegree k).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    G.IsKFactorCritical k ∨
      Nonempty (G ≃g extremalFanLinGraph (Fintype.card V) G.minDegree k) := by
  classical
  by_cases hfc : G.IsKFactorCritical k
  · exact Or.inl hfc
  · right
    let n : ℕ := Fintype.card V
    let δ : ℕ := G.minDegree
    have hn_lin : 8 * δ - 5 * k + 4 ≤ n := by
      exact_mod_cast (le_max_left _ _).trans hn
    have hn_quad : (δ : ℝ) * ((δ - k : ℕ) : ℝ) ^ 2 + (δ : ℝ) - 1 ≤ (n : ℝ) :=
      (le_max_right _ _).trans hn
    have hkn : k < n := by
      dsimp only [n, δ] at hn_lin ⊢
      omega
    obtain ⟨S, P, hs_lo, hP_sep, hP_anti, hP_pos, hn_s⟩ :=
      exists_separatedPartition_of_connected_not_isKFactorCritical hkn heven hfc
    let s : ℕ := S.card
    let ns : Fin (s - k + 2) → ℕ := fun i ↦ (P i).card
    have hspec' : (extremalFanLinGraph n δ k).adjSpectralRadius ≤ G.adjSpectralRadius := hspec
    have hns_sum : ∑ i : Fin (s - k + 2), ns i + s = n := by
      have h := hP_sep.card_add_sum_eq
      dsimp only [s, ns, n]
      omega
    have hP_deg : ∀ i : Fin (s - k + 2), δ + 1 - s ≤ ns i := by
      intro i
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (hP_pos i)
      exact hP_sep.le_card_of_le_degree hv (minDegree_le_degree G v)
    let e : V ≃ Fin s ⊕ Σ i : Fin (s - k + 2), Fin (ns i) := hP_sep.vertexEquiv
    let H : SimpleGraph V := (joinCliqueUnion s ns).comap e
    have hG_le_H : G ≤ H := hP_sep.le_comap_joinCliqueUnion
    let eIso : H ≃g joinCliqueUnion s ns :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    have hG_le_G' : G.adjSpectralRadius ≤ (joinCliqueUnion s ns).adjSpectralRadius :=
      (adjSpectralRadius_mono hG_le_H).trans_eq eIso.adjSpectralRadius_eq
    rcases lt_trichotomy s δ with hs_lt_δ | hs_eq_δ | hs_gt_δ
    · -- Case 3: k ≤ s ≤ δ - 1
      have hG'_le_fan := adjSpectralRadius_joinCliqueUnion_le_fanLin
        (b := s - k + 1) (p := δ + 1 - s)
        (by omega) (by omega) (by omega) hns_sum hP_anti hP_deg
      by_cases hs_k : s = k
      · have hm_eq : s - k + 1 + 1 = 1 + 1 := by omega
        have hiso_k :
            joinCliqueUnion s (fanLinProfile (n - s - (s - k + 1) * (δ + 1 - s))
              (s - k + 1) (δ + 1 - s)) ≃g
            joinCliqueUnion k (fanLinProfile (n - δ - 1) 1 (δ - k + 1)) := by
          refine isoJoinCliqueUnionCongr hs_k hm_eq fun i ↦ ?_
          induction i using Fin.cases with
          | zero =>
            have h0 : finCongr hm_eq 0 = 0 := rfl
            rw [h0, fanLinProfile_zero, fanLinProfile_zero, hs_k]
            have h1 : k - k + 1 = 1 := by omega
            rw [h1, one_mul]
            omega
          | succ j =>
            have hj : finCongr hm_eq j.succ = (finCongr (by omega : s - k + 1 = 1) j).succ :=
              rfl
            rw [hj, fanLinProfile_succ, fanLinProfile_succ, hs_k]
            omega
        have h_lt := adjSpectralRadius_fanLin_k_lt hk (by omega : k + 1 ≤ δ)
          (by omega : 2 * δ + 3 ≤ n + k)
        have h_eq :
            (joinCliqueUnion s (fanLinProfile (n - s - (s - k + 1) * (δ + 1 - s))
              (s - k + 1) (δ + 1 - s))).adjSpectralRadius =
            (extremalJoinClique k (n - δ - 1) 1 (δ - k + 1)).adjSpectralRadius :=
          hiso_k.adjSpectralRadius_eq.trans
            (adjSpectralRadius_joinCliqueUnion_fanLin_eq k (n - δ - 1) 1 (δ - k + 1))
        exact False.elim
          (not_le_of_gt (((hG_le_G'.trans hG'_le_fan).trans_eq h_eq).trans_lt h_lt) hspec')
      · rw [adjSpectralRadius_joinCliqueUnion_fanLin_eq] at hG'_le_fan
        have h_lt := adjSpectralRadius_fanLin_caseThree_lt hk (by omega : k + 1 ≤ s)
          (by omega : s + 1 ≤ δ) hn_quad
        exact False.elim (not_le_of_gt ((hG_le_G'.trans hG'_le_fan).trans_lt h_lt) hspec')
    · -- Case 2: s = δ
      have hs1 : 1 ≤ s := by
        dsimp only [s, δ] at hs_lo hkδ hs_eq_δ ⊢
        omega
      have hG'_le_fan := adjSpectralRadius_joinCliqueUnion_le_fanLin
        (b := s - k + 1) (p := 1) hs1 (by omega) le_rfl hns_sum hP_anti hP_pos
      have hm_eq : s - k + 1 + 1 = δ - k + 1 + 1 := by omega
      have hG'_iso :
          joinCliqueUnion s (fanLinProfile (n - s - (s - k + 1) * 1) (s - k + 1) 1) ≃g
          extremalFanLinGraph n δ k := by
        refine (isoJoinCliqueUnionCongr hs_eq_δ hm_eq fun i ↦ ?_).trans
          (joinCliqueUnionFanLinIso δ (n + k - 2 * δ - 1) (δ - k + 1) 1)
        induction i using Fin.cases with
        | zero =>
          have h0 : finCongr hm_eq 0 = 0 := rfl
          rw [h0, fanLinProfile_zero, fanLinProfile_zero]
          omega
        | succ j =>
          have hj : finCongr hm_eq j.succ =
              (finCongr (by omega : s - k + 1 = δ - k + 1) j).succ := rfl
          rw [hj, fanLinProfile_succ, fanLinProfile_succ]
      have hG_eq_H : G.adjSpectralRadius = H.adjSpectralRadius := by
        have hH_eq : H.adjSpectralRadius = (extremalFanLinGraph n δ k).adjSpectralRadius := by
          rw [eIso.adjSpectralRadius_eq]
          exact le_antisymm (hG'_le_fan.trans_eq hG'_iso.adjSpectralRadius_eq)
            (hspec'.trans hG_le_G')
        exact le_antisymm (adjSpectralRadius_mono hG_le_H) (hH_eq ▸ hspec')
      have hGH : G = H := (hconn.adjSpectralRadius_eq_iff_eq_of_le_left hG_le_H).mp hG_eq_H
      have e₁ : G ≃g joinCliqueUnion s ns :=
        { toEquiv := e
          map_rel_iff' := by rw [hGH]; exact fun {_ _} ↦ Iff.rfl }
      have hG'_eq_fan :
          (joinCliqueUnion s ns).adjSpectralRadius =
          (joinCliqueUnion s (fanLinProfile (n - s - (s - k + 1) * 1)
            (s - k + 1) 1)).adjSpectralRadius :=
        le_antisymm hG'_le_fan ((hG'_iso.adjSpectralRadius_eq ▸ hspec').trans hG_le_G')
      have hns_prof := (adjSpectralRadius_joinCliqueUnion_eq_fanLin_iff
        hs1 (by omega) le_rfl hns_sum hP_anti hP_pos).mp hG'_eq_fan
      have hG'_iso_full : joinCliqueUnion s ns ≃g extremalFanLinGraph n δ k := by
        refine (isoJoinCliqueUnionCongr (rfl : s = s) rfl fun i ↦ ?_).trans hG'_iso
        rw [hns_prof]
        rfl
      exact ⟨e₁.trans hG'_iso_full⟩
    · -- Case 1: s ≥ δ + 1
      have hs1 : 1 ≤ s := by
        dsimp only [s, δ] at hs_lo hkδ hs_gt_δ ⊢
        omega
      have hG'_le_fan := adjSpectralRadius_joinCliqueUnion_le_fanLin
        (b := s - k + 1) (p := 1) hs1 (by omega) le_rfl hns_sum hP_anti hP_pos
      have hfan_iso :
          joinCliqueUnion s (fanLinProfile (n - s - (s - k + 1) * 1) (s - k + 1) 1) ≃g
          extremalFanLinGraph n s k := by
        refine (isoJoinCliqueUnionCongr (rfl : s = s) rfl fun i ↦ ?_).trans
          (joinCliqueUnionFanLinIso s (n + k - 2 * s - 1) (s - k + 1) 1)
        induction i using Fin.cases with
        | zero =>
          change fanLinProfile (n - s - (s - k + 1) * 1) (s - k + 1) 1 0 =
            fanLinProfile (n + k - 2 * s - 1) (s - k + 1) 1 0
          rw [fanLinProfile_zero, fanLinProfile_zero]
          omega
        | succ j =>
          change fanLinProfile (n - s - (s - k + 1) * 1) (s - k + 1) 1 j.succ =
            fanLinProfile (n + k - 2 * s - 1) (s - k + 1) 1 j.succ
          rw [fanLinProfile_succ, fanLinProfile_succ]
      have hn_δ : 8 * δ + 4 ≤ n + 5 * k := by
        dsimp only [n, δ] at hn_lin ⊢
        omega
      have h_lt := adjSpectralRadius_fanLin_lt_of_gt hk hkδ (by omega : δ + 1 ≤ s) hn_s hn_δ
      exact False.elim
        (not_le_of_gt
          (((hG_le_G'.trans hG'_le_fan).trans_eq hfan_iso.adjSpectralRadius_eq).trans_lt h_lt)
          hspec')

end MainTheorem15

/-! ### Properties and Joint Non-Vacuity Witness for `extremalFanLinGraph` -/

section ExtremalFanLinProperties

/-- Vertex count of `extremalFanLinGraph n δ k` when `k ≤ δ` and `2 * δ + 1 ≤ n + k`. -/
theorem card_extremalFanLinGraph_verts {n δ k : ℕ} (hδ : k ≤ δ) (hn : 2 * δ + 1 ≤ n + k) :
    Fintype.card (Fin δ ⊕ (Fin (n + k - 2 * δ - 1) ⊕ Σ _ : Fin (δ - k + 1), Fin 1)) = n := by
  rw [card_extremalJoinClique_verts, mul_one]
  omega

/-- `extremalFanLinGraph n δ k` is connected whenever `δ ≥ 1`. -/
theorem connected_extremalFanLinGraph {n δ k : ℕ} (hδ : 1 ≤ δ) :
    (extremalFanLinGraph n δ k).Connected :=
  connected_extremalJoinClique hδ _ _ _

/-- The minimum degree of `extremalFanLinGraph n δ k` is `δ` when `1 ≤ δ`, `k ≤ δ`, and
`2 * δ + 2 ≤ n + k`. -/
theorem minDegree_extremalFanLinGraph {n δ k : ℕ} (hδ : 1 ≤ δ) (_hkδ : k ≤ δ)
    (hn : 2 * δ + 2 ≤ n + k) :
    (extremalFanLinGraph n δ k).minDegree = δ := by
  have h := minDegree_extremalJoinClique (s := δ) (a := n + k - 2 * δ - 1)
    (b := δ - k + 1) (p := 1) hδ (by omega) le_rfl (by omega)
  change (extremalFanLinGraph n δ k).minDegree = δ + 1 - 1 at h
  omega

private def fanLinPartIdx {n δ k : ℕ} :
    (Fin (n + k - 2 * δ - 1) ⊕ Σ _ : Fin (δ - k + 1), Fin 1) → Fin (δ - k + 2)
  | .inl _ => 0
  | .inr ⟨j, _⟩ => j.succ

/-- `extremalFanLinGraph n δ k` is not `k`-factor-critical when `1 ≤ δ`, `k ≤ δ`,
`2 * δ + 2 ≤ n + k`, and `Even (n - k)`. -/
theorem not_isKFactorCritical_extremalFanLinGraph {n δ k : ℕ} (_hδ : 1 ≤ δ) (hkδ : k ≤ δ)
    (hn : 2 * δ + 2 ≤ n + k) (heven : Even (n - k)) :
    ¬ (extremalFanLinGraph n δ k).IsKFactorCritical k := by
  intro hfc
  let G := extremalFanLinGraph n δ k
  let V := Fin δ ⊕ (Fin (n + k - 2 * δ - 1) ⊕ Σ _ : Fin (δ - k + 1), Fin 1)
  have hcard : Fintype.card V = n := card_extremalFanLinGraph_verts hkδ (by omega)
  have hkn_V : k < Fintype.card V := by omega
  have hfav := (isKFactorCritical_iff_forall_oddComponents_le G hkn_V).mp hfc
  let S : Finset V := Finset.univ.image Sum.inl
  have hS_card : S.card = δ := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hodd_le := hfav.2 S (by omega)
  let K := (⊤ : G.Subgraph).deleteVerts (S : Set V)
  let H := K.coe
  change H.oddComponents.ncard ≤ S.card - k at hodd_le
  have ha_pos : 0 < n + k - 2 * δ - 1 := by omega
  let compOf : Fin (δ - k + 2) → H.ConnectedComponent :=
    Fin.cases
      (H.connectedComponentMk ⟨.inr (.inl ⟨0, ha_pos⟩), by simp [K, S]⟩)
      (fun j : Fin (δ - k + 1) ↦
        H.connectedComponentMk ⟨.inr (.inr ⟨j, ⟨0, Nat.zero_lt_one⟩⟩), by simp [K, S]⟩)
  have hadj_part : ∀ x y : Fin (n + k - 2 * δ - 1) ⊕ Σ _ : Fin (δ - k + 1), Fin 1,
      G.Adj (.inr x) (.inr y) → fanLinPartIdx x = fanLinPartIdx y := by
    rintro (x | ⟨j₁, b₁⟩) (y | ⟨j₂, b₂⟩) hadj
    · rfl
    · exact absurd hadj (not_extremalJoinClique_adj_inr_inl_inr_inr x ⟨j₂, b₂⟩)
    · exact absurd hadj (not_extremalJoinClique_adj_inr_inr_inr_inl ⟨j₁, b₁⟩ y)
    · have hEq : j₁ = j₂ := (extremalJoinClique_adj_inr_inr_inr_inr.mp hadj).2
      subst hEq
      rfl
  have hwalk_part : ∀ {a b : K.verts}, H.Walk a b → ∀ {x y},
      a.1 = (Sum.inr x : V) → b.1 = (Sum.inr y : V) → fanLinPartIdx x = fanLinPartIdx y := by
    intro a b w
    induction w with
    | nil =>
      intro x y ha hb
      rw [ha] at hb
      rw [Sum.inr.inj hb]
    | @cons a b c hab _ ih =>
      intro x y ha hc
      rcases b with ⟨vb | rb, hvb⟩
      · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
          Set.mem_univ, true_and, Finset.mem_coe, S] at hvb
        exact absurd (Finset.mem_image.mpr ⟨vb, Finset.mem_univ vb, rfl⟩) hvb
      · have hadj : G.Adj a.1 (.inr rb) := hab.2.2
        rw [ha] at hadj
        exact (hadj_part x rb hadj).trans (ih rfl hc)
  have hcomp_inj : Function.Injective compOf := by
    intro i₁ i₂ heq
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => rfl
      | succ j₂ =>
        obtain ⟨w⟩ := ConnectedComponent.eq.mp heq
        have h0 := hwalk_part w rfl rfl
        change (0 : Fin (δ - k + 2)) = j₂.succ at h0
        exact absurd h0 (Fin.succ_ne_zero j₂).symm
    | succ j₁ =>
      induction i₂ using Fin.cases with
      | zero =>
        obtain ⟨w⟩ := ConnectedComponent.eq.mp heq
        have h0 := hwalk_part w rfl rfl
        change j₁.succ = (0 : Fin (δ - k + 2)) at h0
        exact absurd h0 (Fin.succ_ne_zero j₁)
      | succ j₂ =>
        obtain ⟨w⟩ := ConnectedComponent.eq.mp heq
        have h0 := hwalk_part w rfl rfl
        change j₁.succ = j₂.succ at h0
        exact congrArg Fin.succ (Fin.succ_inj.mp h0)
  have hcomp_odd : ∀ i : Fin (δ - k + 2), compOf i ∈ H.oddComponents := by
    intro i
    simp only [oddComponents, Set.mem_ofPred_eq]
    induction i using Fin.cases with
    | zero =>
      have hsupp : (compOf 0).supp =
          {x : K.verts | ∃ y : Fin (n + k - 2 * δ - 1), x.1 = (.inr (.inl y) : V)} := by
        ext ⟨v, hv⟩
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_ofPred_eq,
          compOf, Fin.cases_zero]
        constructor
        · intro hreach
          obtain ⟨p⟩ := hreach
          rcases v with u | r
          · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
              Set.mem_univ, true_and, Finset.mem_coe, S] at hv
            exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) hv
          · have h0 := hwalk_part p.reverse rfl rfl
            rcases r with y | ⟨j, b⟩
            · exact ⟨y, rfl⟩
            · change (0 : Fin (δ - k + 2)) = j.succ at h0
              exact absurd h0 (Fin.succ_ne_zero j).symm
        · rintro ⟨y, rfl⟩
          rcases eq_or_ne (⟨0, ha_pos⟩ : Fin (n + k - 2 * δ - 1)) y with h0y | hne
          · have hsub_eq : (⟨.inr (.inl ⟨0, ha_pos⟩), by simp [K, S]⟩ : K.verts) =
                ⟨.inr (.inl y), hv⟩ := by
              ext
              exact congrArg (fun z ↦ (Sum.inr (.inl z) : V)) h0y
            rw [hsub_eq]
          · refine Adj.reachable ?_
            change K.Adj (.inr (.inl y)) (.inr (.inl ⟨0, ha_pos⟩))
            simp only [K, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
              Set.mem_univ, true_and, Finset.mem_coe, S]
            refine ⟨by simp, by simp, ?_⟩
            exact extremalJoinClique_adj_inr_inl_inr_inl.mpr hne.symm
      let emb : Fin (n + k - 2 * δ - 1) ↪ K.verts :=
        ⟨fun y ↦ ⟨.inr (.inl y), by simp [K, S]⟩,
         fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Subtype.mk.inj h))⟩
      have hrange : Set.range emb = (compOf 0).supp := by
        rw [hsupp]
        ext ⟨v, hv⟩
        simp only [Set.mem_range, emb, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨y, (congrArg Subtype.val hy).symm⟩
        · rintro ⟨y, rfl⟩
          exact ⟨y, rfl⟩
      rw [← hrange, Set.ncard_range_of_injective emb.injective, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      obtain ⟨m, hm⟩ := heven
      have hm' : n - k = 2 * m := by omega
      refine ⟨m + k - δ - 1, ?_⟩
      omega
    | succ j =>
      have hsupp : (compOf j.succ).supp =
          {⟨.inr (.inr ⟨j, ⟨0, Nat.zero_lt_one⟩⟩), by simp [K, S]⟩} := by
        ext ⟨v, hv⟩
        simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_singleton_iff,
          compOf, Fin.cases_succ]
        constructor
        · intro hreach
          obtain ⟨p⟩ := hreach
          rcases v with u | r
          · simp only [K, Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
              Set.mem_univ, true_and, Finset.mem_coe, S] at hv
            exact absurd (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩) hv
          · have h0 := hwalk_part p.reverse rfl rfl
            rcases r with y | ⟨j', b⟩
            · change j.succ = (0 : Fin (δ - k + 2)) at h0
              exact absurd h0 (Fin.succ_ne_zero j)
            · change j.succ = j'.succ at h0
              have hj_eq : j' = j := Fin.succ_inj.mp h0.symm
              subst hj_eq
              have hb_eq : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := b.isLt; omega)
              subst hb_eq
              rfl
        · intro hv_eq
          rw [hv_eq]
      rw [hsupp, Set.ncard_singleton]
      exact odd_one
  have hge : δ - k + 2 ≤ H.oddComponents.ncard := by
    have himg : Set.range compOf ⊆ H.oddComponents := by
      rintro _ ⟨i, rfl⟩
      exact hcomp_odd i
    have hle := Set.ncard_le_ncard himg (Set.toFinite _)
    rwa [Set.ncard_range_of_injective hcomp_inj, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle
  omega

/-- Joint non-vacuity and sharpness witness for **Theorem 1.5**: for `n = 15`, `δ = 2`, `k = 1`,
the extremal graph `G = extremalFanLinGraph 15 2 1` satisfies every hypothesis of Theorem 1.5
(`G.Connected`, `G.minDegree = 2 ≥ 1`, `n - k = 14` even, `15 ≥ max { 15, 3 }`, and
`ρ(G) ≥ ρ(extremalFanLinGraph 15 2 1)`) while failing `IsKFactorCritical 1`. -/
theorem theorem_1_5_extremal_witness :
    let V := Fin 2 ⊕ (Fin (15 + 1 - 2 * 2 - 1) ⊕ Σ _ : Fin (2 - 1 + 1), Fin 1)
    let G : SimpleGraph V := extremalFanLinGraph 15 2 1
    G.Connected ∧
    1 ≤ G.minDegree ∧
    Even (Fintype.card V - 1) ∧
    max ((8 * G.minDegree - 5 * 1 + 4 : ℕ) : ℝ)
        ((G.minDegree : ℝ) * ((G.minDegree - 1 : ℕ) : ℝ) ^ 2 +
          (G.minDegree : ℝ) - 1) ≤ (Fintype.card V : ℝ) ∧
    (extremalFanLinGraph (Fintype.card V) G.minDegree 1).adjSpectralRadius ≤
      G.adjSpectralRadius ∧
    ¬ G.IsKFactorCritical 1 := by
  dsimp only
  have hcard :
      Fintype.card (Fin 2 ⊕ (Fin (15 + 1 - 2 * 2 - 1) ⊕ Σ _ : Fin (2 - 1 + 1), Fin 1)) = 15 :=
    card_extremalFanLinGraph_verts (by omega) (by omega)
  have hdeg : (extremalFanLinGraph 15 2 1).minDegree = 2 :=
    minDegree_extremalFanLinGraph (by omega) (by omega) (by omega)
  refine ⟨connected_extremalFanLinGraph (by omega),
    by rw [hdeg]; omega,
    ?_, ?_, ?_,
    not_isKFactorCritical_extremalFanLinGraph (by omega) (by omega) (by omega) ⟨7, by omega⟩⟩
  · rw [hcard]; exact ⟨7, by omega⟩
  · rw [hcard, hdeg]
    norm_num
  · rw [hcard, hdeg]

end ExtremalFanLinProperties

end Papers.arxiv_2605_27173
