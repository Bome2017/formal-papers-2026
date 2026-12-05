module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Section3B_Structure
import Papers.arxiv_2610_06899.Preliminaries
import Papers.arxiv_2610_06899.Section4_Sufficiency

/-!
# Structural Characterization for Diameter `3k` (Lemma 3.9) in `arXiv:2610.06899v1`

This module formalizes Lemma 3.9 (`lem:C-structure`, Section 3.2, lines 587–613) of Jiaxin Guo,
Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less than one"*
(`arXiv:2610.06899v1`), under standard Lean axioms:

For a finite tree $T$ of diameter $d = 3k$ ($k \ge 2$) and a diametral path $P$ such that every
vertex of $T$ has distance at most $2$ from $P$, $T$ belongs to Class (i) or Class (ii) if and
only if $T$ avoids the forbidden subtree patterns `(C1)`, `(C2)`, and `(C3)` under both
orientations of $P$ (`AvoidsForbiddenC`).
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### 1. Basic Utilities and Orientation Symmetry -/

private theorem classTwoStarTree_eq (k r t : ℕ) (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ) :
    classTwoStarTree k r t hr mult =
      bridgeJoin (attachPendants (pathGraph (3 * k + 1)) mult)
        (starGraph (none : Option (Fin t))) (Sum.inl ⟨3 * r, hr⟩) none := rfl

/-- `AvoidsForbiddenC` is symmetric under reversing the diametral path. -/
theorem avoidsForbiddenC_reverse_iff {k : ℕ} {V : Type*} {T : SimpleGraph V}
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hplen : p.length = 3 * k) :
    AvoidsForbiddenC k T p.reverse (by simp [hplen]) ↔ AvoidsForbiddenC k T p hplen := by
  simp only [avoidsForbiddenC_def, Walk.reverse_reverse]
  tauto

private lemma isClassOneExtremalTree_of_eq_diam {d : ℕ} {V : Type*} {T : SimpleGraph V}
    (hd : T.diam = d) (D : Finset (Fin (d + 1))) (mult : Fin (d + 1) → ℕ)
    (hD : (pathGraph (d + 1)).IsMinDominatingSet D)
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ d)
    (e : T ≃g attachPendants (pathGraph (d + 1)) mult) :
    IsClassOneExtremalTree T := by
  subst hd
  exact (isClassOneExtremalTree_def T).mpr ⟨D, mult, hD, hsupp, ⟨e⟩⟩

private lemma unique_adj_of_isPendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {w u₁ u₂ : V} (hp : IsPendant T w) (h1 : T.Adj w u₁)
    (h2 : T.Adj w u₂) : u₁ = u₂ := by
  have hcard : (T.neighborFinset w).card = 1 := by
    rw [card_neighborFinset_eq_degree, ← isPendant_iff]; exact hp
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hu1 : u₁ ∈ T.neighborFinset w := (mem_neighborFinset T w u₁).mpr h1
  have hu2 : u₂ ∈ T.neighborFinset w := (mem_neighborFinset T w u₂).mpr h2
  rw [ha, Finset.mem_singleton] at hu1 hu2
  exact hu1.trans hu2.symm

private lemma unique_path_neighbor {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath) {w : V} (hw : w ∉ p.support)
    {i j : Fin (p.length + 1)} (hi : T.Adj w (p.getVert i.val))
    (hj : T.Adj w (p.getVert j.val)) : i = j := by
  obtain ⟨m, hm, _⟩ := existsUnique_proj_on_path hT hp w
  have hd_pos : 1 ≤ T.dist w (p.getVert m.val) := by
    by_contra hlt
    have h0 : T.dist w (p.getVert m.val) = 0 := by omega
    exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support p m.val)
  have h1 := hm i; have h2 := hm j
  rw [T.dist_eq_one_iff_adj.mpr hi] at h1
  rw [T.dist_eq_one_iff_adj.mpr hj] at h2
  ext; omega

private lemma not_adj_of_both_adj_path_dist2 {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath)
    (hdist2 : HasMaxDistFromPathTwo T p) {w₁ w₂ : V} (hw₁ : w₁ ∉ p.support)
    (hw₂ : w₂ ∉ p.support) {i₁ i₂ : Fin (p.length + 1)}
    (h1 : T.Adj w₁ (p.getVert i₁.val)) (h2 : T.Adj w₂ (p.getVert i₂.val)) :
    ¬ T.Adj w₁ w₂ := fun h12 ↦ by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hp1 := isPendant_of_dist_two_from_path hT hp hdist2 hw₁ hw₂ h12 h2
  have heq := unique_adj_of_isPendant hp1 h12 h1
  exact hw₂ (heq ▸ Walk.getVert_mem_support p i₁.val)

/-! ### 2. Forward Direction of Lemma 3.9 -/

/-- Case (A) of Lemma 3.9: if every outside vertex is adjacent to `p` and `p` avoids `(C1)`,
then `T` is a Class (i) extremal tree. -/
private lemma isClassOne_of_no_dist_two {k : ℕ} {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (hdist2 : HasMaxDistFromPathTwo T p)
    (hno2 : ¬ ∃ w u : V, w ∉ p.support ∧ u ∉ p.support ∧ T.Adj w u ∧
      ∃ i : Fin (3 * k + 1), T.Adj u (p.getVert i.val))
    (hnoC1 : ¬ ContainsForbiddenC1 k T p (((isDiametralPath_iff T p).mp hp).2.1.trans hd)) :
    IsClassOneExtremalTree T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hp_path : p.IsPath := ((isDiametralPath_iff T p).mp hp).1
  have hplen : p.length = 3 * k := ((isDiametralPath_iff T p).mp hp).2.1.trans hd
  have hout_adj : ∀ w, w ∉ p.support → ∃! i : Fin (3 * k + 1), T.Adj w (p.getVert i.val) := by
    intro w hw
    rcases outside_vertex_dichotomy_of_hasMaxDistFromPathTwo hT hp hdist2 hw with
      ⟨i, hi, hu⟩ | ⟨_, u, huP, hwu, i, hui, _⟩
    · refine ⟨⟨i.val, by omega⟩, hi, fun j hj ↦ ?_⟩
      have h' := hu ⟨j.val, by omega⟩ hj
      exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
    · exact absurd ⟨w, u, hw, huP, hwu, ⟨i.val, by omega⟩, hui⟩ hno2
  have hout_int : ∀ {w : V}, w ∉ p.support → ∀ {i : Fin (3 * k + 1)},
      T.Adj w (p.getVert i.val) → 1 ≤ i.val ∧ i.val ≤ 3 * k - 1 := by
    intro w hw i hi
    have hend := no_outside_adj_endpoints_of_diametralPath hT hp hw
    have hi0 : i.val ≠ 0 := fun h0 ↦ hend.1 (h0 ▸ hi)
    have hid : i.val ≠ 3 * k := fun hdk ↦ hend.2 (by rw [hplen, ← hdk]; exact hi)
    omega
  let I : Finset (Fin (3 * k + 1)) :=
    Finset.univ.filter fun i ↦ ∃ w : V, w ∉ p.support ∧ T.Adj w (p.getVert i.val)
  have hI_int : ∀ i ∈ I, 1 ≤ i.val ∧ i.val ≤ 3 * k - 1 := by
    intro i hi; obtain ⟨w, hw, hadj⟩ := (Finset.mem_filter.mp hi).2; exact hout_int hw hadj
  have hI_mono : ∀ i ∈ I, ∀ j ∈ I, i.val < j.val →
      modThreeLabel i.val ≤ modThreeLabel j.val := by
    intro i hi j hj hij
    by_contra hlt; push Not at hlt
    obtain ⟨w₁, hw₁, hadj1⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨w₂, hw₂, hadj2⟩ := (Finset.mem_filter.mp hj).2
    have hi_int := hI_int i hi; have hj_int := hI_int j hj
    exact hnoC1 ((containsForbiddenC1_iff_exists_adj hT hp_path hplen).mpr
      ⟨i, j, hi_int.1, hij, hj_int.2, hlt, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩)
  obtain ⟨D, hD, hID⟩ := (exists_isMinDominatingSet_superset_d0_iff (by omega : 1 ≤ k) hI_int).mpr
    hI_mono
  let S (i : Fin (3 * k + 1)) := {w : V // w ∉ p.support ∧ T.Adj w (p.getVert i.val)}
  let mult : Fin (3 * k + 1) → ℕ := fun i ↦ Fintype.card (S i)
  let eS (i : Fin (3 * k + 1)) : S i ≃ Fin (mult i) := Fintype.equivFin (S i)
  have hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k := by
    intro i hne
    have : Nonempty (S i) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨w, hw, hadj⟩ := Classical.arbitrary (S i)
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, w, hw, hadj⟩
    have hi_int := hI_int i hiI
    exact ⟨hID hiI, hi_int.1, by omega⟩
  let invFun : (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) → V
    | .inl i => p.getVert i.val
    | .inr ⟨i, j⟩ => ((eS i).symm j).1
  have hinv_inj : Function.Injective invFun := by
    rintro (i₁ | ⟨i₁, j₁⟩) (i₂ | ⟨i₂, j₂⟩) heq
    · dsimp only [invFun] at heq; congr 1
      have h' := getVert_injective_of_isTree hT hp_path
        (show p.getVert (⟨i₁.val, by omega⟩ : Fin (p.length + 1)).val =
          p.getVert (⟨i₂.val, by omega⟩ : Fin (p.length + 1)).val from heq)
      exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
    · dsimp only [invFun] at heq
      exact absurd (heq ▸ Walk.getVert_mem_support p i₁.val) ((eS i₂).symm j₂).2.1
    · dsimp only [invFun] at heq
      exact absurd (heq.symm ▸ Walk.getVert_mem_support p i₂.val) ((eS i₁).symm j₁).2.1
    · dsimp only [invFun] at heq
      have h1 := ((eS i₁).symm j₁).2; have h2 := ((eS i₂).symm j₂).2
      have hi_eq : i₁ = i₂ := by
        have h' := unique_path_neighbor hT hp_path h1.1 (i := ⟨i₁.val, by omega⟩)
          (j := ⟨i₂.val, by omega⟩) h1.2 (heq ▸ h2.2)
        exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
      subst hi_eq
      have hj_eq : j₁ = j₂ := (eS i₁).symm.injective (Subtype.ext heq)
      subst hj_eq; rfl
  have hinv_surj : Function.Surjective invFun := by
    intro w
    by_cases hw : w ∈ p.support
    · obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert p w).mp hw
      exact ⟨.inl ⟨i.val, by omega⟩, hi⟩
    · obtain ⟨i, hi, _⟩ := hout_adj w hw
      exact ⟨.inr ⟨i, eS i ⟨w, hw, hi⟩⟩, by simp [invFun]⟩
  have hmap_rel : ∀ a b, T.Adj (invFun a) (invFun b) ↔
      (attachPendants (pathGraph (3 * k + 1)) mult).Adj a b := by
    rintro (i₁ | ⟨i₁, j₁⟩) (i₂ | ⟨i₂, j₂⟩)
    · simp only [invFun, attachPendants_adj_inl_inl]
      rw [adj_getVert_iff_pathGraph hT hp_path ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩]
      simp only [pathGraph_adj]
    · simp only [invFun, attachPendants_adj_inl_inr]
      exact ⟨fun hadj ↦ by
        have h2 := ((eS i₂).symm j₂).2
        have h' := unique_path_neighbor hT hp_path h2.1 (i := ⟨i₁.val, by omega⟩)
          (j := ⟨i₂.val, by omega⟩) hadj.symm h2.2
        exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h'),
        by rintro rfl; exact ((eS i₁).symm j₂).2.2.symm⟩
    · simp only [invFun, attachPendants_adj_inr_inl]
      exact ⟨fun hadj ↦ by
        have h1 := ((eS i₁).symm j₁).2
        have h' := unique_path_neighbor hT hp_path h1.1 (i := ⟨i₂.val, by omega⟩)
          (j := ⟨i₁.val, by omega⟩) hadj h1.2
        exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h'),
        by rintro rfl; exact ((eS i₂).symm j₁).2.2⟩
    · simp only [invFun, attachPendants_adj_inr_inr, iff_false]
      have h1 := ((eS i₁).symm j₁).2; have h2 := ((eS i₂).symm j₂).2
      exact fun hadj ↦ hno2 ⟨_, _, h1.1, h2.1, hadj, i₂, h2.2⟩
  let e_inv : attachPendants (pathGraph (3 * k + 1)) mult ≃g T :=
    { toEquiv := Equiv.ofBijective invFun ⟨hinv_inj, hinv_surj⟩
      map_rel_iff' := fun {a b} ↦ hmap_rel a b }
  exact isClassOneExtremalTree_of_eq_diam hd D mult hD hsupp e_inv.symm

/-- Case (B) of Lemma 3.9: if some distance-2 vertex exists outside `p` and `p` satisfies
`AvoidsForbiddenC`, then `T` is a Class (ii) extremal tree. -/
private lemma isClassTwo_of_exists_dist_two {k : ℕ} {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (hdist2 : HasMaxDistFromPathTwo T p)
    (hex2 : ∃ w u : V, w ∉ p.support ∧ u ∉ p.support ∧ T.Adj w u ∧
      ∃ i : Fin (3 * k + 1), T.Adj u (p.getVert i.val))
    (hav : AvoidsForbiddenC k T p (((isDiametralPath_iff T p).mp hp).2.1.trans hd)) :
    IsClassTwoExtremalTree T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hp_path : p.IsPath := ((isDiametralPath_iff T p).mp hp).1
  have hplen : p.length = 3 * k := ((isDiametralPath_iff T p).mp hp).2.1.trans hd
  obtain ⟨hnoC1, hnoC2, hnoC3, _, _, hnoC3_rev⟩ := (avoidsForbiddenC_def k T p hplen).mp hav
  obtain ⟨w₀, uStar, hw₀, huStar, hwuStar, i₀, hui₀⟩ := hex2
  have hi₀_bd : 2 ≤ i₀.val ∧ i₀.val + 2 ≤ 3 * k := by
    have hbd := no_dist_two_at_one_or_pred_diam_of_diametralPath hT hp hw₀ huStar hwuStar
      (i := ⟨i₀.val, by omega⟩) hui₀
    dsimp only at hbd; omega
  have hi₀_div : 3 ∣ i₀.val := by
    by_contra hndiv
    exact hnoC2 ((containsForbiddenC2_iff_exists_adj hT hp_path hplen).mpr
      ⟨i₀, hi₀_bd.1, by omega, hndiv, uStar, w₀, huStar, hw₀, hui₀, hwuStar⟩)
  set r : ℕ := i₀.val / 3
  have hr_eq : 3 * r = i₀.val := by omega
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k - 1 := by omega
  have huStar_adj : T.Adj uStar (p.getVert (3 * r)) := hr_eq ▸ hui₀
  -- Step 1: Any outside neighbor of `p.getVert (3 * b)` (`1 ≤ b ≤ k - 1`) must equal `uStar`.
  have hmult3_uniq : ∀ (b : ℕ), 1 ≤ b → b ≤ k - 1 → ∀ z : V,
      z ∉ p.support → T.Adj z (p.getVert (3 * b)) → z = uStar := by
    intro b hb1 hbk z hz hzb
    by_contra hne
    rcases le_or_gt r b with hrb | hbr
    · exact hnoC3 ((containsForbiddenC3_iff_exists_adj hT hp_path hplen).mpr
        ⟨r, b, hr1, hrb, hbk, uStar, w₀, z, huStar, hw₀, hz, hne, huStar_adj, hwuStar, hzb⟩)
    · have hp_rev_len : p.reverse.length = 3 * k := by simp [hplen]
      have hrev_supp : ∀ x, x ∉ p.reverse.support ↔ x ∉ p.support := fun x ↦ by
        simp [Walk.support_reverse]
      have hget_a : p.reverse.getVert (3 * (k - r)) = p.getVert (3 * r) := by
        rw [Walk.getVert_reverse, hplen]; congr 1; omega
      have hget_b : p.reverse.getVert (3 * (k - b)) = p.getVert (3 * b) := by
        rw [Walk.getVert_reverse, hplen]; congr 1; omega
      exact hnoC3_rev ((containsForbiddenC3_iff_exists_adj hT hp_path.reverse hp_rev_len).mpr
        ⟨k - r, k - b, by omega, by omega, by omega, uStar, w₀, z,
          (hrev_supp _).mpr huStar, (hrev_supp _).mpr hw₀, (hrev_supp _).mpr hz, hne,
          hget_a.symm ▸ huStar_adj, hwuStar, hget_b.symm ▸ hzb⟩)
  -- Step 2: Every distance-2 vertex outside `p` has `uStar` as its unique neighbor.
  have hdist2_center : ∀ {w u : V}, w ∉ p.support → u ∉ p.support → T.Adj w u →
      ∀ {j : Fin (3 * k + 1)}, T.Adj u (p.getVert j.val) → u = uStar := by
    intro w u hw hu hwu j huj
    have hj_bd := no_dist_two_at_one_or_pred_diam_of_diametralPath hT hp hw hu hwu
      (i := ⟨j.val, by omega⟩) huj
    dsimp only at hj_bd
    have hj_div : 3 ∣ j.val := by
      by_contra hndiv
      exact hnoC2 ((containsForbiddenC2_iff_exists_adj hT hp_path hplen).mpr
        ⟨j, hj_bd.1, by omega, hndiv, u, w, hu, hw, huj, hwu⟩)
    exact hmult3_uniq (j.val / 3) (by omega) (by omega) u hu (by
      have h3 : 3 * (j.val / 3) = j.val := by omega
      rw [h3]; exact huj)
  -- Step 3: Every outside neighbor `z ≠ uStar` of `p.getVert j` has `j ∈ E_r`.
  have hpend_pos : ∀ {z : V}, z ∉ p.support → z ≠ uStar → ∀ {j : Fin (3 * k + 1)},
      T.Adj z (p.getVert j.val) →
        (1 ≤ j.val ∧ j.val ≤ 3 * r - 2 ∧ j.val % 3 = 1) ∨
          (3 * r + 2 ≤ j.val ∧ j.val ≤ 3 * k - 1 ∧ j.val % 3 = 2) := by
    intro z hz hzne j hzj
    have hend := no_outside_adj_endpoints_of_diametralPath hT hp hz
    have hj0 : j.val ≠ 0 := fun h0 ↦ hend.1 (h0 ▸ hzj)
    have hjd : j.val ≠ 3 * k := fun hdk ↦ hend.2 (by rw [hplen, ← hdk]; exact hzj)
    have hj_int : 1 ≤ j.val ∧ j.val ≤ 3 * k - 1 := by omega
    have hj_ndiv : j.val % 3 ≠ 0 := fun h0 ↦ by
      have := hmult3_uniq (j.val / 3) (by omega) (by omega) z hz (by
        have h3 : 3 * (j.val / 3) = j.val := by omega
        rw [h3]; exact hzj)
      exact hzne this
    have hlab_r : modThreeLabel (3 * r) = 1 := (modThreeLabel_eq_one_iff _).mpr (by omega)
    rcases lt_or_gt_of_ne (show j.val ≠ 3 * r by omega) with hlt | hgt
    · left
      have hle : modThreeLabel j.val ≤ modThreeLabel (3 * r) := by
        by_contra hcontra; push Not at hcontra
        exact hnoC1 ((containsForbiddenC1_iff_exists_adj hT hp_path hplen).mpr
          ⟨j, ⟨3 * r, by omega⟩, hj_int.1, hlt, by dsimp only; omega, hcontra,
            ⟨z, hz, hzj⟩, ⟨uStar, huStar, huStar_adj⟩⟩)
      have hj_mod : j.val % 3 = 1 := by
        rw [hlab_r, modThreeLabel_def] at hle; split_ifs at hle <;> omega
      omega
    · right
      have hle : modThreeLabel (3 * r) ≤ modThreeLabel j.val := by
        by_contra hcontra; push Not at hcontra
        exact hnoC1 ((containsForbiddenC1_iff_exists_adj hT hp_path hplen).mpr
          ⟨⟨3 * r, by omega⟩, j, by dsimp only; omega, hgt, hj_int.2, hcontra,
            ⟨uStar, huStar, huStar_adj⟩, ⟨z, hz, hzj⟩⟩)
      have hj_mod : j.val % 3 = 2 := by
        rw [hlab_r, modThreeLabel_def] at hle; split_ifs at hle <;> omega
      omega
  -- Step 4: Build the explicit isomorphism `T ≃g classTwoStarTree k r t _ mult`.
  let SStar := {w : V // w ∉ p.support ∧ T.Adj w uStar}
  let t : ℕ := Fintype.card SStar
  let eStar : SStar ≃ Fin t := Fintype.equivFin SStar
  have ht1 : 1 ≤ t := Fintype.card_pos_iff.mpr ⟨⟨w₀, hw₀, hwuStar⟩⟩
  let SPend (i : Fin (3 * k + 1)) :=
    {z : V // z ∉ p.support ∧ z ≠ uStar ∧ T.Adj z (p.getVert i.val)}
  let mult : Fin (3 * k + 1) → ℕ := fun i ↦ Fintype.card (SPend i)
  let ePend (i : Fin (3 * k + 1)) : SPend i ≃ Fin (mult i) := Fintype.equivFin (SPend i)
  have hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 →
      (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
        (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2) := by
    intro i hne
    have : Nonempty (SPend i) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨z, hz, hzne, hzi⟩ := Classical.arbitrary (SPend i)
    exact hpend_pos hz hzne hzi
  have hstar_pendant : ∀ s : SStar, IsPendant T s.1 := fun s ↦
    isPendant_of_dist_two_from_path hT hp_path hdist2 s.2.1 huStar s.2.2
      (i := ⟨3 * r, by omega⟩) huStar_adj
  have hstar_ne_pend : ∀ (s : SStar) {i : Fin (3 * k + 1)} (z : SPend i), s.1 ≠ z.1 :=
    fun s {i} z heq ↦ not_adj_of_both_adj_path_dist2 hT hp_path hdist2 z.2.1 huStar
      (i₁ := ⟨i.val, by omega⟩) (i₂ := ⟨3 * r, by omega⟩) z.2.2.2 huStar_adj (heq ▸ s.2.2)
  let invFun : ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) → V
    | .inl (.inl i) => p.getVert i.val
    | .inl (.inr ⟨i, j⟩) => ((ePend i).symm j).1
    | .inr none => uStar
    | .inr (some j) => (eStar.symm j).1
  have hinv_inj : Function.Injective invFun := by
    rintro ((i₁ | ⟨i₁, j₁⟩) | (_ | j₁)) ((i₂ | ⟨i₂, j₂⟩) | (_ | j₂)) heq <;>
      dsimp only [invFun] at heq
    · congr 2
      have h' := getVert_injective_of_isTree hT hp_path
        (show p.getVert (⟨i₁.val, by omega⟩ : Fin (p.length + 1)).val =
          p.getVert (⟨i₂.val, by omega⟩ : Fin (p.length + 1)).val from heq)
      exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
    · exact absurd (heq ▸ Walk.getVert_mem_support p i₁.val) ((ePend i₂).symm j₂).2.1
    · exact absurd (heq ▸ Walk.getVert_mem_support p i₁.val) huStar
    · exact absurd (heq ▸ Walk.getVert_mem_support p i₁.val) (eStar.symm j₂).2.1
    · exact absurd (heq.symm ▸ Walk.getVert_mem_support p i₂.val) ((ePend i₁).symm j₁).2.1
    · have h1 := ((ePend i₁).symm j₁).2; have h2 := ((ePend i₂).symm j₂).2
      have hi_eq : i₁ = i₂ := by
        have h' := unique_path_neighbor hT hp_path h1.1 (i := ⟨i₁.val, by omega⟩)
          (j := ⟨i₂.val, by omega⟩) h1.2.2 (heq ▸ h2.2.2)
        exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
      subst hi_eq
      have hj_eq : j₁ = j₂ := (ePend i₁).symm.injective (Subtype.ext heq)
      subst hj_eq; rfl
    · exact absurd heq ((ePend i₁).symm j₁).2.2.1
    · exact absurd heq.symm (hstar_ne_pend (eStar.symm j₂) ((ePend i₁).symm j₁))
    · exact absurd (heq.symm ▸ Walk.getVert_mem_support p i₂.val) huStar
    · exact absurd heq.symm ((ePend i₂).symm j₂).2.2.1
    · rfl
    · exact absurd heq.symm (eStar.symm j₂).2.2.ne
    · exact absurd (heq.symm ▸ Walk.getVert_mem_support p i₂.val) (eStar.symm j₁).2.1
    · exact absurd heq (hstar_ne_pend (eStar.symm j₁) ((ePend i₂).symm j₂))
    · exact absurd heq (eStar.symm j₁).2.2.ne
    · congr 2; exact eStar.symm.injective (Subtype.ext heq)
  have hinv_surj : Function.Surjective invFun := by
    intro x
    by_cases hxP : x ∈ p.support
    · obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert p x).mp hxP
      exact ⟨.inl (.inl ⟨i.val, by omega⟩), hi⟩
    · by_cases hxu : x = uStar
      · exact ⟨.inr none, hxu.symm⟩
      · rcases outside_vertex_dichotomy_of_hasMaxDistFromPathTwo hT hp hdist2 hxP with
          ⟨i, hi, _⟩ | ⟨_, u, huP, hxu_adj, i, hui, _⟩
        · exact ⟨.inl (.inr ⟨⟨i.val, by omega⟩,
            ePend ⟨i.val, by omega⟩ ⟨x, hxP, hxu, hi⟩⟩), by simp [invFun]⟩
        · have hu_eq : u = uStar := hdist2_center hxP huP hxu_adj (j := ⟨i.val, by omega⟩) hui
          subst hu_eq; exact ⟨.inr (some (eStar ⟨x, hxP, hxu_adj⟩)), by simp [invFun]⟩
  have hmap_rel : ∀ a b, T.Adj (invFun a) (invFun b) ↔
      (classTwoStarTree k r t (by omega) mult).Adj a b := by
    have hpend_no_star : ∀ (s : SStar) {y : V}, T.Adj s.1 y → y = uStar :=
      fun s {_} hadj ↦ unique_adj_of_isPendant (hstar_pendant s) hadj s.2.2
    have hpend_spine : ∀ (i₁ : Fin (3 * k + 1)) (i₂ : Fin (3 * k + 1)) (j₂ : Fin (mult i₂)),
        T.Adj (p.getVert i₁.val) ((ePend i₂).symm j₂).1 ↔ i₁ = i₂ := fun i₁ i₂ j₂ ↦
      ⟨fun hadj ↦ Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val)
        (unique_path_neighbor hT hp_path ((ePend i₂).symm j₂).2.1 (i := ⟨i₁.val, by omega⟩)
          (j := ⟨i₂.val, by omega⟩) hadj.symm ((ePend i₂).symm j₂).2.2.2)),
        by rintro rfl; exact ((ePend i₁).symm j₂).2.2.2.symm⟩
    have hustar_spine : ∀ i₁ : Fin (3 * k + 1),
        T.Adj (p.getVert i₁.val) uStar ↔ i₁ = ⟨3 * r, by omega⟩ := fun i₁ ↦
      ⟨fun hadj ↦ Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val)
        (unique_path_neighbor hT hp_path huStar (i := ⟨i₁.val, by omega⟩)
          (j := ⟨3 * r, by omega⟩) hadj.symm huStar_adj)),
        fun h ↦ h ▸ huStar_adj.symm⟩
    rintro ((i₁ | ⟨i₁, j₁⟩) | (_ | j₁)) ((i₂ | ⟨i₂, j₂⟩) | (_ | j₂)) <;>
      simp only [invFun, classTwoStarTree_eq, bridgeJoin_adj_inl_inl, bridgeJoin_adj_inl_inr,
        bridgeJoin_adj_inr_inl, bridgeJoin_adj_inr_inr, attachPendants_adj_inl_inl,
        attachPendants_adj_inl_inr, attachPendants_adj_inr_inl, attachPendants_adj_inr_inr,
        starGraph_adj, Sum.inl.injEq, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
        true_or, or_true, or_self, true_and, false_and, and_true, and_false, and_self, iff_false,
        iff_true]
    · rw [adj_getVert_iff_pathGraph hT hp_path ⟨i₁.val, by omega⟩ ⟨i₂.val, by omega⟩]
      simp only [pathGraph_adj]
    · exact hpend_spine i₁ i₂ j₂
    · exact hustar_spine i₁
    · exact fun h ↦
        huStar (hpend_no_star (eStar.symm j₂) h.symm ▸ Walk.getVert_mem_support p i₁.val)
    · rw [T.adj_comm]; exact hpend_spine i₂ i₁ j₁
    · exact not_adj_of_both_adj_path_dist2 hT hp_path hdist2 ((ePend i₁).symm j₁).2.1
        ((ePend i₂).symm j₂).2.1 (i₁ := ⟨i₁.val, by omega⟩) (i₂ := ⟨i₂.val, by omega⟩)
        ((ePend i₁).symm j₁).2.2.2 ((ePend i₂).symm j₂).2.2.2
    · exact not_adj_of_both_adj_path_dist2 hT hp_path hdist2 ((ePend i₁).symm j₁).2.1 huStar
        (i₁ := ⟨i₁.val, by omega⟩) (i₂ := ⟨3 * r, by omega⟩) ((ePend i₁).symm j₁).2.2.2 huStar_adj
    · exact fun hadj ↦ ((ePend i₁).symm j₁).2.2.1 (hpend_no_star (eStar.symm j₂) hadj.symm)
    · rw [T.adj_comm]; exact hustar_spine i₂
    · exact not_adj_of_both_adj_path_dist2 hT hp_path hdist2 huStar ((ePend i₂).symm j₂).2.1
        (i₁ := ⟨3 * r, by omega⟩) (i₂ := ⟨i₂.val, by omega⟩) huStar_adj ((ePend i₂).symm j₂).2.2.2
    · exact T.loopless.irrefl uStar
    · exact (eStar.symm j₂).2.2.symm
    · exact fun h ↦
        huStar (hpend_no_star (eStar.symm j₁) h ▸ Walk.getVert_mem_support p i₂.val)
    · exact fun hadj ↦ ((ePend i₂).symm j₂).2.2.1 (hpend_no_star (eStar.symm j₁) hadj)
    · exact (eStar.symm j₁).2.2
    · exact fun hadj ↦ (eStar.symm j₂).2.2.ne (hpend_no_star (eStar.symm j₁) hadj)
  let e_inv : classTwoStarTree k r t (by omega) mult ≃g T :=
    { toEquiv := Equiv.ofBijective invFun ⟨hinv_inj, hinv_surj⟩
      map_rel_iff' := fun {a b} ↦ hmap_rel a b }
  exact (isClassTwoExtremalTree_def T).mpr
    ⟨k, r, t, hk, hrk, mult, hr1, ht1, hd, hsupp, ⟨e_inv.symm⟩⟩

/-- **Forward direction of Lemma 3.9 (`lem:C-structure`, Section 3.2, lines 587–611)**:
if `T` is a finite tree of diameter `3 * k` (`k ≥ 2`), `p` is a diametral path with
`HasMaxDistFromPathTwo T p`, and `T` avoids `(C1)`–`(C3)` under both orientations of `p`, then
`T` belongs to Class (i) or Class (ii). -/
theorem isClassOne_or_isClassTwo_of_avoidsForbiddenC {k : ℕ} {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (hdist2 : HasMaxDistFromPathTwo T p)
    (hav : AvoidsForbiddenC k T p (((isDiametralPath_iff T p).mp hp).2.1.trans hd)) :
    IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T := by
  by_cases hex2 : ∃ w u : V, w ∉ p.support ∧ u ∉ p.support ∧ T.Adj w u ∧
      ∃ i : Fin (3 * k + 1), T.Adj u (p.getVert i.val)
  · exact Or.inr (isClassTwo_of_exists_dist_two hT hk hd hp hdist2 hex2 hav)
  · exact Or.inl (isClassOne_of_no_dist_two hT hk hd hp hdist2 hex2
      ((avoidsForbiddenC_def k T p _).mp hav).1)

/-! ### 3. Converse Direction of Lemma 3.9 -/

private def catCoord {n : ℕ} {mult : Fin n → ℕ} :
    (Fin n ⊕ Σ i : Fin n, Fin (mult i)) → ℕ
  | .inl i => i.val
  | .inr s => s.1.val

private def catEps {n : ℕ} {mult : Fin n → ℕ} :
    (Fin n ⊕ Σ i : Fin n, Fin (mult i)) → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def starTreeCoord {k r t : ℕ} {mult : Fin (3 * k + 1) → ℕ} :
    ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) → ℕ
  | .inl x => catCoord x
  | .inr _ => 3 * r

private def starTreeEps {k t : ℕ} {mult : Fin (3 * k + 1) → ℕ} :
    ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) → ℕ
  | .inl x => catEps x
  | .inr none => 1
  | .inr (some _) => 2

private lemma dist_triangle_of_connected {U : Type*} {G : SimpleGraph U} (hG : G.Connected)
    (a b c : U) : G.dist a c ≤ G.dist a b + G.dist b c := by
  obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hG b c).exists_walk_length_eq_dist
  rw [← hp, ← hq, ← Walk.length_append]
  exact G.dist_le (p.append q)

private lemma pathGraph_dist_le_absDiff (n : ℕ) (a b : Fin n) :
    (pathGraph n).dist a b ≤ (a.val - b.val) + (b.val - a.val) := by
  have haux : ∀ (d : ℕ) (x y : Fin n), y.val = x.val + d → (pathGraph n).dist x y ≤ d := by
    intro d
    induction d with
    | zero => intro x y hxy; have : x = y := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      intro x y hxy
      let z : Fin n := ⟨x.val + d, by omega⟩
      have h1 : (pathGraph n).dist x z ≤ d := ih x z rfl
      have h2 : (pathGraph n).Adj z y := by rw [pathGraph_adj]; dsimp only [z]; omega
      have hconn : (pathGraph n).Connected :=
        (isTree_pathGraph.mpr (by have := x.isLt; omega)).connected
      have htri := dist_triangle_of_connected hconn x z y
      have hzy : (pathGraph n).dist z y ≤ 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr h2]
      omega
  rcases le_total a.val b.val with h | h
  · have := haux (b.val - a.val) a b (by omega); omega
  · rw [SimpleGraph.dist_comm]; have := haux (a.val - b.val) b a (by omega); omega

private lemma containsForbiddenC1_of_reverse {k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {q : T.Walk u₀ v₀} (hq : q.IsPath) (hqlen : q.length = 3 * k)
    (hC1 : ContainsForbiddenC1 k T q hqlen) :
    ContainsForbiddenC1 k T q.reverse (by simp [hqlen]) := by
  obtain ⟨i, j, hi1, hij, hjk, hlab, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩ :=
    (containsForbiddenC1_iff_exists_adj hT hq hqlen).mp hC1
  refine (containsForbiddenC1_iff_exists_adj hT hq.reverse (by simp [hqlen])).mpr
    ⟨⟨3 * k - j.val, by omega⟩, ⟨3 * k - i.val, by omega⟩,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_,
      ⟨w₂, by simpa [Walk.support_reverse] using hw₂, ?_⟩,
      ⟨w₁, by simpa [Walk.support_reverse] using hw₁, ?_⟩⟩
  · dsimp only
    rw [modThreeLabel_three_mul_sub (by omega), modThreeLabel_three_mul_sub (by omega)]
    have := modThreeLabel_le_two i.val; have := modThreeLabel_le_two j.val; omega
  · rw [Walk.getVert_reverse, hqlen]; dsimp only
    rw [show 3 * k - (3 * k - j.val) = j.val by omega]; exact hadj2
  · rw [Walk.getVert_reverse, hqlen]; dsimp only
    rw [show 3 * k - (3 * k - i.val) = i.val by omega]; exact hadj1

private lemma containsForbiddenC2_of_reverse {k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {q : T.Walk u₀ v₀} (hq : q.IsPath) (hqlen : q.length = 3 * k)
    (hC2 : ContainsForbiddenC2 k T q hqlen) :
    ContainsForbiddenC2 k T q.reverse (by simp [hqlen]) := by
  obtain ⟨i, hi2, hik, hndiv, u, w, hu, hw, hui, hwu⟩ :=
    (containsForbiddenC2_iff_exists_adj hT hq hqlen).mp hC2
  refine (containsForbiddenC2_iff_exists_adj hT hq.reverse (by simp [hqlen])).mpr
    ⟨⟨3 * k - i.val, by omega⟩, by dsimp only; omega, by dsimp only; omega, ?_, u, w,
      by simpa [Walk.support_reverse] using hu, by simpa [Walk.support_reverse] using hw, ?_, hwu⟩
  · intro ⟨m, hm⟩; dsimp only at hm; exact hndiv ⟨k - m, by omega⟩
  · rw [Walk.getVert_reverse, hqlen]; dsimp only
    rw [show 3 * k - (3 * k - i.val) = i.val by omega]; exact hui

private lemma attachPendants_dist_le_absDiff {k : ℕ} (mult : Fin (3 * k + 1) → ℕ)
    (x y : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) :
    (attachPendants (pathGraph (3 * k + 1)) mult).dist x y ≤
      catEps x + catEps y + ((catCoord x - catCoord y) + (catCoord y - catCoord x)) := by
  let G := attachPendants (pathGraph (3 * k + 1)) mult
  have hGconn : G.Connected := (isTree_attachPendants_pathGraph (3 * k) mult).connected
  have hPconn : (pathGraph (3 * k + 1)).Connected := (isTree_pathGraph.mpr (by omega)).connected
  have hpi_lt : ∀ z : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i),
      catCoord z < 3 * k + 1 := by rintro (i | ⟨i, _⟩) <;> exact i.isLt
  have hinl : ∀ i j : Fin (3 * k + 1),
      G.dist (.inl i) (.inl j) ≤ (i.val - j.val) + (j.val - i.val) := fun i j ↦ by
    let φ : pathGraph (3 * k + 1) →g G :=
      ⟨Sum.inl, fun h ↦ (attachPendants_adj_inl_inl _ _ _ _).mpr h⟩
    obtain ⟨w, hw⟩ := (hPconn i j).exists_walk_length_eq_dist
    exact (G.dist_le (w.map φ)).trans (by
      rw [Walk.length_map, hw]; exact pathGraph_dist_le_absDiff _ i j)
  have hstep : ∀ z, G.dist z (.inl ⟨catCoord z, hpi_lt z⟩) ≤ catEps z := by
    rintro (i | ⟨i, j⟩)
    · simp [catCoord, catEps]
    · have hadj : G.Adj (.inr ⟨i, j⟩) (.inl i) := (attachPendants_adj_inr_inl _ _ ⟨i, j⟩ i).mpr rfl
      simpa [catCoord, catEps] using (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
  have h1 := dist_triangle_of_connected hGconn x (.inl ⟨catCoord x, hpi_lt x⟩) y
  have h2 := dist_triangle_of_connected hGconn (.inl ⟨catCoord x, hpi_lt x⟩)
    (.inl ⟨catCoord y, hpi_lt y⟩) y
  have hx := hstep x
  have hy : G.dist (.inl ⟨catCoord y, hpi_lt y⟩) y ≤ catEps y := by
    rw [SimpleGraph.dist_comm]; exact hstep y
  have hmid := hinl ⟨catCoord x, hpi_lt x⟩ ⟨catCoord y, hpi_lt y⟩
  dsimp only [G] at h1 h2 hx hy hmid; omega

/-- Forward-oriented path characterization in a Class (i) caterpillar: if
`catCoord x₀ ≤ catCoord y₀`, every internal vertex `q.getVert m` (`1 ≤ m ≤ 3 * k - 1`) equals
`Sum.inl m`. -/
private lemma caterpillar_path_internal_of_le {k : ℕ} (hk : 2 ≤ k) (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k)
    {x₀ y₀ : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)}
    {q : (attachPendants (pathGraph (3 * k + 1)) mult).Walk x₀ y₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k) (hle : catCoord x₀ ≤ catCoord y₀) :
    (∀ m : Fin (3 * k + 1), 1 ≤ m.val → m.val ≤ 3 * k - 1 → q.getVert m.val = .inl m) ∧
      (x₀ = .inl ⟨0, by omega⟩ ∨ ∃ j : Fin (mult ⟨1, by omega⟩), x₀ = .inr ⟨⟨1, by omega⟩, j⟩) ∧
      (y₀ = .inl ⟨3 * k, by omega⟩ ∨
        ∃ j : Fin (mult ⟨3 * k - 1, by omega⟩), y₀ = .inr ⟨⟨3 * k - 1, by omega⟩, j⟩) := by
  let G := attachPendants (pathGraph (3 * k + 1)) mult
  have hG : G.IsTree := isTree_attachPendants_pathGraph (3 * k) mult
  have hbd : ∀ z : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i),
      catEps z ≤ catCoord z ∧ catCoord z + catEps z ≤ 3 * k := by
    rintro (i | ⟨i, j⟩)
    · simp only [catCoord, catEps]; omega
    · have hi := hsupp i (by have := j.isLt; omega); simp only [catCoord, catEps]; omega
  have hxy : G.dist x₀ y₀ = 3 * k := by
    have h := dist_getVert_eq_absDiff hG hq ⟨0, by omega⟩ ⟨q.length, by omega⟩
    dsimp only at h; rw [Walk.getVert_zero, Walk.getVert_length, hqlen] at h; omega
  have hdist_xy := attachPendants_dist_le_absDiff mult x₀ y₀
  have hbd_x := hbd x₀; have hbd_y := hbd y₀
  have hx_lo : catCoord x₀ = catEps x₀ := by dsimp only [G] at hxy; omega
  have hy_hi : catCoord y₀ + catEps y₀ = 3 * k := by dsimp only [G] at hxy; omega
  have h1lt : 1 < 3 * k + 1 := by omega
  have hd1lt : 3 * k - 1 < 3 * k + 1 := by omega
  have hlow : ∀ z : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i),
      catCoord z = catEps z →
      z = .inl ⟨0, by omega⟩ ∨ ∃ j : Fin (mult ⟨1, h1lt⟩), z = .inr ⟨⟨1, h1lt⟩, j⟩ := by
    rintro (i | ⟨i, j⟩) h
    · left; congr 1; ext; simpa [catCoord, catEps] using h
    · right; have hi1 : i = ⟨1, h1lt⟩ := Fin.ext (by simpa [catCoord, catEps] using h)
      subst hi1; exact ⟨j, rfl⟩
  have hhigh : ∀ z : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i),
      catCoord z + catEps z = 3 * k →
      z = .inl ⟨3 * k, by omega⟩ ∨
        ∃ j : Fin (mult ⟨3 * k - 1, hd1lt⟩), z = .inr ⟨⟨3 * k - 1, hd1lt⟩, j⟩ := by
    rintro (i | ⟨i, j⟩) h
    · left; congr 1; ext; simpa [catCoord, catEps] using h
    · right
      have hi1 : i = ⟨3 * k - 1, hd1lt⟩ :=
        Fin.ext (by simp [catCoord, catEps] at h; dsimp only; omega)
      subst hi1; exact ⟨j, rfl⟩
  have hx0 := hlow x₀ hx_lo; have hy0 := hhigh y₀ hy_hi
  refine ⟨fun m hm1 hmk ↦ ?_, hx0, hy0⟩
  have hadj_prev : G.Adj (q.getVert (m.val - 1)) (q.getVert m.val) :=
    (adj_getVert_iff_pathGraph hG hq ⟨m.val - 1, by omega⟩ ⟨m.val, by omega⟩).mpr
      (by rw [pathGraph_adj]; dsimp only; omega)
  have hadj_next : G.Adj (q.getVert m.val) (q.getVert (m.val + 1)) :=
    (adj_getVert_iff_pathGraph hG hq ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩).mpr
      (by rw [pathGraph_adj]; dsimp only; omega)
  have hne : q.getVert (m.val - 1) ≠ q.getVert (m.val + 1) := fun heq ↦ by
    have h' := getVert_injective_of_isTree hG hq
      (show q.getVert (⟨m.val - 1, by omega⟩ : Fin (q.length + 1)).val =
        q.getVert (⟨m.val + 1, by omega⟩ : Fin (q.length + 1)).val from heq)
    have hv := congrArg (fun x : Fin (q.length + 1) ↦ x.val) h'; dsimp only at hv; omega
  have hinter : ∃ i : Fin (3 * k + 1), q.getVert m.val = .inl i ∧ 1 ≤ i.val ∧
      i.val ≤ 3 * k - 1 := by
    cases hqm : q.getVert m.val with
    | inr s =>
      rw [hqm] at hadj_prev hadj_next
      have huniq : ∀ z, G.Adj (.inr s) z → z = .inl s.1 := by
        rintro (a | b) hadj
        · rw [attachPendants_adj_inr_inl] at hadj; rw [hadj]
        · exact False.elim (attachPendants_adj_inr_inr _ _ _ _ hadj)
      exact absurd ((huniq _ hadj_prev.symm).trans (huniq _ hadj_next).symm) hne
    | inl i =>
      refine ⟨i, rfl, ?_, ?_⟩
      · by_contra h0
        have hi0 : i.val = 0 := by omega
        have hm0 : mult i = 0 := by by_contra hne0; have := hsupp i hne0; omega
        have huniq : ∀ z, G.Adj (.inl i) z → z = .inl ⟨1, by omega⟩ := by
          rintro (a | ⟨a, j⟩) hadj
          · rw [attachPendants_adj_inl_inl, pathGraph_adj] at hadj; congr 1; ext; dsimp only; omega
          · rw [attachPendants_adj_inl_inr] at hadj; subst hadj; exact absurd j.isLt (by omega)
        rw [hqm] at hadj_prev hadj_next
        exact hne ((huniq _ hadj_prev.symm).trans (huniq _ hadj_next).symm)
      · by_contra htop
        have hid : i.val = 3 * k := by omega
        have hmd : mult i = 0 := by by_contra hne0; have := hsupp i hne0; omega
        have huniq : ∀ z, G.Adj (.inl i) z → z = .inl ⟨3 * k - 1, by omega⟩ := by
          rintro (a | ⟨a, j⟩) hadj
          · rw [attachPendants_adj_inl_inl, pathGraph_adj] at hadj; congr 1; ext; dsimp only; omega
          · rw [attachPendants_adj_inl_inr] at hadj; subst hadj; exact absurd j.isLt (by omega)
        rw [hqm] at hadj_prev hadj_next
        exact hne ((huniq _ hadj_prev.symm).trans (huniq _ hadj_next).symm)
  obtain ⟨i, hi_eq, hi1, hik⟩ := hinter
  have hd1 : G.dist x₀ (.inl i) = m.val := by
    rw [← hi_eq]
    have h := dist_getVert_eq_absDiff hG hq ⟨0, by omega⟩ ⟨m.val, by omega⟩
    dsimp only at h; rw [Walk.getVert_zero] at h; omega
  have hd2 : G.dist (.inl i) y₀ = 3 * k - m.val := by
    rw [← hi_eq]
    have h := dist_getVert_eq_absDiff hG hq ⟨m.val, by omega⟩ ⟨q.length, by omega⟩
    dsimp only at h; rw [Walk.getVert_length, hqlen] at h; omega
  have hb1 := attachPendants_dist_le_absDiff mult x₀ (.inl i)
  have hb2 := attachPendants_dist_le_absDiff mult (.inl i) y₀
  rw [show catCoord (.inl i) = i.val from rfl, show catEps (.inl i) = 0 from rfl] at hb1 hb2
  have hpx_le : catCoord x₀ ≤ 1 := by
    rcases hx0 with hx | ⟨_, hx⟩ <;> rw [hx] <;> simp [catCoord]
  have hpy_ge : 3 * k - 1 ≤ catCoord y₀ := by
    rcases hy0 with hy | ⟨_, hy⟩ <;> rw [hy] <;> simp [catCoord]
  have him : i = m := by ext; dsimp only [G] at hd1 hd2; omega
  exact hi_eq.trans (congrArg Sum.inl him)

/-- Generalized outside-neighbor characterization for a forward path in a caterpillar:
every outside neighbor `u` of `q.getVert m` (`1 ≤ m ≤ 3 * k - 1`) has all its neighbors inside
`q.support`, and `P m` holds whenever `mult` is supported on `P`. -/
private lemma caterpillar_outside_of_le {k : ℕ} (hk : 2 ≤ k)
    (P : Fin (3 * k + 1) → Prop) (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → P i ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k)
    {x₀ y₀ : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)}
    {q : (attachPendants (pathGraph (3 * k + 1)) mult).Walk x₀ y₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k) (hle : catCoord x₀ ≤ catCoord y₀)
    {m : Fin (3 * k + 1)} (hm1 : 1 ≤ m.val) (hmk : m.val ≤ 3 * k - 1)
    {u : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)}
    (hu : u ∉ q.support)
    (hadj : (attachPendants (pathGraph (3 * k + 1)) mult).Adj u (q.getVert m.val)) :
    (∀ w, (attachPendants (pathGraph (3 * k + 1)) mult).Adj w u → w ∈ q.support) ∧ P m := by
  have hsupp_int : ∀ i, mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k := fun i h ↦ (hsupp i h).2
  obtain ⟨hget, hx0, hy0⟩ := caterpillar_path_internal_of_le hk mult hsupp_int hq hqlen hle
  rw [hget m hm1 hmk] at hadj
  cases u with
  | inr s =>
    have hsm : m = s.1 := (attachPendants_adj_inr_inl _ _ s m).mp hadj
    subst hsm
    refine ⟨fun w hw ↦ ?_, (hsupp s.1 (by have := s.2.isLt; omega)).1⟩
    cases w with
    | inr _ => exact False.elim (attachPendants_adj_inr_inr _ _ _ _ hw)
    | inl a =>
      have ha := (attachPendants_adj_inl_inr _ _ a s).mp hw
      rw [ha, ← hget s.1 hm1 hmk]; exact Walk.getVert_mem_support q s.1.val
  | inl a =>
    rw [attachPendants_adj_inl_inl, pathGraph_adj] at hadj
    by_cases ha_int : 1 ≤ a.val ∧ a.val ≤ 3 * k - 1
    · exact absurd (hget a ha_int.1 ha_int.2 ▸ Walk.getVert_mem_support q a.val) hu
    · rcases (by omega : a.val = 0 ∨ a.val = 3 * k) with ha0 | had
      · have hm_eq : m = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq] at hu ⊢
        have h1P : P ⟨1, by omega⟩ := by
          rcases hx0 with hx | ⟨j, _⟩
          · exact absurd (hx ▸ Walk.start_mem_support q) hu
          · exact (hsupp ⟨1, by omega⟩ (by have := j.isLt; omega)).1
        refine ⟨fun w hw ↦ ?_, hm_eq ▸ h1P⟩
        cases w with
        | inr s =>
          have hs0 := (attachPendants_adj_inr_inl _ _ s ⟨0, by omega⟩).mp hw
          have hs_int := hsupp_int s.1 (by have := s.2.isLt; omega)
          have hval := congrArg Fin.val hs0; dsimp only at hval; omega
        | inl b =>
          rw [attachPendants_adj_inl_inl, pathGraph_adj] at hw
          have hb : b = ⟨1, by omega⟩ := Fin.ext (by dsimp only at hw ⊢; omega)
          rw [hb, ← hget ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          exact Walk.getVert_mem_support q 1
      · have hm_eq : m = ⟨3 * k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have ha_eq : a = ⟨3 * k, by omega⟩ := Fin.ext had
        rw [ha_eq] at hu ⊢
        have htopP : P ⟨3 * k - 1, by omega⟩ := by
          rcases hy0 with hy | ⟨j, _⟩
          · exact absurd (hy ▸ Walk.end_mem_support q) hu
          · exact (hsupp ⟨3 * k - 1, by omega⟩ (by have := j.isLt; omega)).1
        refine ⟨fun w hw ↦ ?_, hm_eq ▸ htopP⟩
        cases w with
        | inr s =>
          have hsd := (attachPendants_adj_inr_inl _ _ s ⟨3 * k, by omega⟩).mp hw
          have hs_int := hsupp_int s.1 (by have := s.2.isLt; omega)
          have hval := congrArg Fin.val hsd; dsimp only at hval; omega
        | inl b =>
          rw [attachPendants_adj_inl_inl, pathGraph_adj] at hw
          have hb : b = ⟨3 * k - 1, by omega⟩ := Fin.ext (by dsimp only at hw ⊢; omega)
          rw [hb, ← hget ⟨3 * k - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
          exact Walk.getVert_mem_support q (3 * k - 1)

private lemma classOne_no_forbiddenC_along_path {k : ℕ} (hk : 2 ≤ k)
    (D : Finset (Fin (3 * k + 1))) (mult : Fin (3 * k + 1) → ℕ)
    (hD : (pathGraph (3 * k + 1)).IsMinDominatingSet D)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k)
    {x₀ y₀ : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)}
    {q : (attachPendants (pathGraph (3 * k + 1)) mult).Walk x₀ y₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k) :
    ¬ ContainsForbiddenC1 k (attachPendants (pathGraph (3 * k + 1)) mult) q hqlen ∧
      ¬ ContainsForbiddenC2 k (attachPendants (pathGraph (3 * k + 1)) mult) q hqlen ∧
      ¬ ContainsForbiddenC3 k (attachPendants (pathGraph (3 * k + 1)) mult) q hqlen := by
  let G := attachPendants (pathGraph (3 * k + 1)) mult
  have hG : G.IsTree := isTree_attachPendants_pathGraph (3 * k) mult
  have hle_case : ∀ {a b} {r : G.Walk a b} (hr : r.IsPath) (hrlen : r.length = 3 * k),
      catCoord a ≤ catCoord b →
      ¬ ContainsForbiddenC1 k G r hrlen ∧ ¬ ContainsForbiddenC2 k G r hrlen ∧
        ¬ ContainsForbiddenC3 k G r hrlen := by
    intro a b r hr hrlen hle
    refine ⟨fun hC1 ↦ ?_, fun hC2 ↦ ?_, fun hC3 ↦ ?_⟩
    · obtain ⟨i, j, hi1, hij, hjk, hlab, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩ :=
        (containsForbiddenC1_iff_exists_adj hG hr hrlen).mp hC1
      have h1 := (caterpillar_outside_of_le hk (· ∈ D) mult hsupp hr hrlen hle
        hi1 (by omega) hw₁ hadj1).2
      have h2 := (caterpillar_outside_of_le hk (· ∈ D) mult hsupp hr hrlen hle
        (by omega) hjk hw₂ hadj2).2
      have := modThreeLabel_mono_of_isMinDominatingSet_d0 (by omega : 1 ≤ k) hD h1 h2
        ⟨hi1, by omega⟩ ⟨by omega, hjk⟩ hij
      omega
    · obtain ⟨i, hi2, hik, _, u, w, hu, hw, hui, hwu⟩ :=
        (containsForbiddenC2_iff_exists_adj hG hr hrlen).mp hC2
      exact hw ((caterpillar_outside_of_le hk (· ∈ D) mult hsupp hr hrlen hle
        (by omega) (by omega) hu hui).1 w hwu)
    · obtain ⟨a', _, ha1, hab, hbk, u, w, _, hu, hw, _, _, hua, hwu, _⟩ :=
        (containsForbiddenC3_iff_exists_adj hG hr hrlen).mp hC3
      exact hw ((caterpillar_outside_of_le hk (· ∈ D) mult hsupp hr hrlen hle
        (m := ⟨3 * a', by omega⟩) (by dsimp only; omega) (by dsimp only; omega) hu hua).1 w hwu)
  rcases le_total (catCoord x₀) (catCoord y₀) with hle | hge
  · exact hle_case hq hqlen hle
  · have hrev := hle_case hq.reverse (by simp [hqlen]) hge
    refine ⟨fun hC1 ↦ hrev.1 (containsForbiddenC1_of_reverse hG hq hqlen hC1),
      fun hC2 ↦ hrev.2.1 (containsForbiddenC2_of_reverse hG hq hqlen hC2), fun hC3 ↦ ?_⟩
    obtain ⟨a', _, ha1, hab, hbk, u, w, _, hu, hw, _, _, hua, hwu, _⟩ :=
      (containsForbiddenC3_iff_exists_adj hG hq hqlen).mp hC3
    have hget : q.reverse.getVert (3 * (k - a')) = q.getVert (3 * a') := by
      rw [Walk.getVert_reverse, hqlen]; congr 1; omega
    have hmem := (caterpillar_outside_of_le hk (· ∈ D) mult hsupp hq.reverse (by simp [hqlen]) hge
      (m := ⟨3 * (k - a'), by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      (by simpa [Walk.support_reverse] using hu) (hget.symm ▸ hua)).1 w hwu
    exact hw (by simpa [Walk.support_reverse] using hmem)

private lemma classTwo_dist_le_absDiff {k r t : ℕ} (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (x y : (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) :
    (classTwoStarTree k r t hr mult).dist x y ≤
      starTreeEps x + starTreeEps y +
        ((@starTreeCoord k r t mult x - @starTreeCoord k r t mult y) +
          (@starTreeCoord k r t mult y - @starTreeCoord k r t mult x)) := by
  let G := classTwoStarTree k r t hr mult
  let pi := @starTreeCoord k r t mult
  have hGconn : G.Connected := (isTree_classTwoStarTree hr mult).connected
  have hPconn : (pathGraph (3 * k + 1)).Connected := (isTree_pathGraph.mpr (by omega)).connected
  have hpi_lt : ∀ z, pi z < 3 * k + 1 := by
    rintro ((i | ⟨i, _⟩) | _) <;> [exact i.isLt; exact i.isLt; exact hr]
  have hinl : ∀ i j : Fin (3 * k + 1),
      G.dist (.inl (.inl i)) (.inl (.inl j)) ≤ (i.val - j.val) + (j.val - i.val) := fun i j ↦ by
    let φ : pathGraph (3 * k + 1) →g G := ⟨fun idx ↦ .inl (.inl idx), fun h ↦ by
      dsimp only [G]; rw [classTwoStarTree_eq, bridgeJoin_adj_inl_inl, attachPendants_adj_inl_inl]
      exact h⟩
    obtain ⟨w, hw⟩ := (hPconn i j).exists_walk_length_eq_dist
    exact (G.dist_le (w.map φ)).trans (by
      rw [Walk.length_map, hw]; exact pathGraph_dist_le_absDiff _ i j)
  have hstep : ∀ z, G.dist z (.inl (.inl ⟨pi z, hpi_lt z⟩)) ≤ starTreeEps z := by
    rintro ((i | ⟨i, j⟩) | (_ | j))
    · simp [pi, starTreeCoord, catCoord, starTreeEps, catEps]
    · have hadj : G.Adj (.inl (.inr ⟨i, j⟩)) (.inl (.inl i)) := by
        dsimp only [G]; rw [classTwoStarTree_eq, bridgeJoin_adj_inl_inl, attachPendants_adj_inr_inl]
      simpa [pi, starTreeCoord, catCoord, starTreeEps, catEps] using
        (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    · have hadj : G.Adj (.inr (none : Option (Fin t))) (.inl (.inl ⟨3 * r, hr⟩)) := by
        dsimp only [G]; rw [classTwoStarTree_eq, bridgeJoin_adj_inr_inl]; exact ⟨rfl, rfl⟩
      simpa [pi, starTreeCoord, starTreeEps] using (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
    · have hadj1 : G.Adj (.inr (some j)) (.inr (none : Option (Fin t))) := by
        dsimp only [G]; rw [classTwoStarTree_eq, bridgeJoin_adj_inr_inr, starGraph_adj]; simp
      have hadj2 : G.Adj (.inr (none : Option (Fin t))) (.inl (.inl ⟨3 * r, hr⟩)) := by
        dsimp only [G]; rw [classTwoStarTree_eq, bridgeJoin_adj_inr_inl]; exact ⟨rfl, rfl⟩
      have htri := dist_triangle_of_connected hGconn (.inr (some j)) (.inr none)
        (.inl (.inl ⟨3 * r, hr⟩))
      have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj1
      have hd2 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj2
      simp only [pi, starTreeCoord, starTreeEps]; omega
  have h1 := dist_triangle_of_connected hGconn x (.inl (.inl ⟨pi x, hpi_lt x⟩)) y
  have h2 := dist_triangle_of_connected hGconn (.inl (.inl ⟨pi x, hpi_lt x⟩))
    (.inl (.inl ⟨pi y, hpi_lt y⟩)) y
  have hx := hstep x
  have hy : G.dist (.inl (.inl ⟨pi y, hpi_lt y⟩)) y ≤ starTreeEps y := by
    rw [SimpleGraph.dist_comm]; exact hstep y
  have hmid := hinl ⟨pi x, hpi_lt x⟩ ⟨pi y, hpi_lt y⟩
  dsimp only [G, pi] at h1 h2 hx hy hmid; omega

/-- Every path `q` of length `3 * k` (`k ≥ 2`) in `classTwoStarTree` lies entirely in the
caterpillar summand `Sum.inl`, hence lifts a path `q₁` of length `3 * k` in `attachPendants`. -/
private lemma classTwo_path_lifts_caterpillar {k r t : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k)
    {x₀ y₀ : (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)}
    {q : (classTwoStarTree k r t (by omega) mult).Walk x₀ y₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k) :
    ∃ (a₀ b₀ : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i))
      (_hx : x₀ = .inl a₀) (_hy : y₀ = .inl b₀)
      (q₁ : (attachPendants (pathGraph (3 * k + 1)) mult).Walk a₀ b₀),
      q₁.IsPath ∧ q₁.length = 3 * k ∧ (∀ m, q.getVert m = .inl (q₁.getVert m)) ∧
        (∀ z, z ∈ q.support ↔ ∃ v ∈ q₁.support, z = .inl v) := by
  let P₀ := attachPendants (pathGraph (3 * k + 1)) mult
  let G := classTwoStarTree k r t (by omega) mult
  have hG : G.IsTree := isTree_classTwoStarTree (by omega) mult
  have hP₀ : P₀.IsTree := isTree_attachPendants_pathGraph (3 * k) mult
  let pi := @starTreeCoord k r t mult
  have hbd : ∀ z, starTreeEps z ≤ pi z ∧ pi z + starTreeEps z ≤ 3 * k := by
    rintro ((i | ⟨i, j⟩) | (_ | _)) <;>
      simp only [pi, starTreeCoord, catCoord, starTreeEps, catEps]
    · omega
    · have hi := hsupp i (by have := j.isLt; omega); omega
    · omega
    · omega
  have hxy : G.dist x₀ y₀ = 3 * k := by
    have h := dist_getVert_eq_absDiff hG hq ⟨0, by omega⟩ ⟨q.length, by omega⟩
    dsimp only at h; rw [Walk.getVert_zero, Walk.getVert_length, hqlen] at h; omega
  have hdist_xy := classTwo_dist_le_absDiff (by omega : 3 * r < 3 * k + 1) mult x₀ y₀
  have hbd_x := hbd x₀; have hbd_y := hbd y₀
  have hnot_star : ∀ z, (pi z = starTreeEps z ∨ pi z + starTreeEps z = 3 * k) →
      ∃ v, z = .inl v := by
    rintro (v | (_ | _)) h
    · exact ⟨v, rfl⟩
    · simp only [pi, starTreeCoord, starTreeEps] at h; omega
    · simp only [pi, starTreeCoord, starTreeEps] at h; omega
  have hends : (∃ a₀, x₀ = .inl a₀) ∧ (∃ b₀, y₀ = .inl b₀) := by
    dsimp only [G, pi] at hxy hdist_xy hbd_x hbd_y
    rcases le_total (@starTreeCoord k r t mult x₀) (@starTreeCoord k r t mult y₀) with hle | hge
    · exact ⟨hnot_star x₀ (Or.inl (by dsimp only [pi]; omega)),
        hnot_star y₀ (Or.inr (by dsimp only [pi]; omega))⟩
    · exact ⟨hnot_star x₀ (Or.inr (by dsimp only [pi]; omega)),
        hnot_star y₀ (Or.inl (by dsimp only [pi]; omega))⟩
  obtain ⟨⟨a₀, rfl⟩, ⟨b₀, rfl⟩⟩ := hends
  obtain ⟨q₁, hq₁, _⟩ := hP₀.existsUnique_path a₀ b₀
  let φ : P₀ →g G :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ by
        dsimp only [G]; rw [classTwoStarTree_eq, bridgeJoin_adj_inl_inl]; exact h }
  have hmap_path : (q₁.map φ).IsPath := hq₁.map Sum.inl_injective
  have hq_eq : q = q₁.map φ := (hG.existsUnique_path (.inl a₀) (.inl b₀)).unique hq hmap_path
  refine ⟨a₀, b₀, rfl, rfl, q₁, hq₁, by rw [← Walk.length_map (f := φ), ← hq_eq, hqlen],
    fun m ↦ by rw [hq_eq, Walk.getVert_map]; rfl, fun z ↦ ?_⟩
  rw [hq_eq, Walk.support_map, List.mem_map]
  exact ⟨fun ⟨v, hv, hvz⟩ ↦ ⟨v, hv, hvz.symm⟩, fun ⟨v, hv, hvz⟩ ↦ ⟨v, hv, hvz.symm⟩⟩

private lemma classTwo_outside_of_le {k r t : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 →
      (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
        (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2))
    {x₀ y₀ : (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)}
    {q : (classTwoStarTree k r t (by omega) mult).Walk x₀ y₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k)
    (hle : @starTreeCoord k r t mult x₀ ≤ @starTreeCoord k r t mult y₀)
    {m : Fin (3 * k + 1)} (hm1 : 1 ≤ m.val) (hmk : m.val ≤ 3 * k - 1)
    {u : (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)}
    (hu : u ∉ q.support)
    (hadj : (classTwoStarTree k r t (by omega) mult).Adj u (q.getVert m.val)) :
    (m.val = 3 * r ∧ u = .inr none) ∨
    (((1 ≤ m.val ∧ m.val ≤ 3 * r - 2 ∧ m.val % 3 = 1) ∨
      (3 * r + 2 ≤ m.val ∧ m.val ≤ 3 * k - 1 ∧ m.val % 3 = 2)) ∧
      ∀ w, (classTwoStarTree k r t (by omega) mult).Adj w u → w ∈ q.support) := by
  have hsupp_int : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k := by
    intro i hne; rcases hsupp i hne with h | h <;> omega
  obtain ⟨a₀, b₀, rfl, rfl, q₁, hq₁, hq₁len, hget_eq, hsupp_eq⟩ :=
    classTwo_path_lifts_caterpillar hk hr1 hrk mult hsupp_int hq hqlen
  have hle₁ : catCoord a₀ ≤ catCoord b₀ := hle
  obtain ⟨hget₁, _, _⟩ := caterpillar_path_internal_of_le hk mult hsupp_int hq₁ hq₁len hle₁
  rw [hget_eq m.val] at hadj
  cases u with
  | inr w =>
    rw [hget₁ m hm1 hmk, classTwoStarTree_eq, bridgeJoin_adj_inr_inl] at hadj
    exact Or.inl ⟨congrArg Fin.val (Sum.inl.inj hadj.2), congrArg Sum.inr hadj.1⟩
  | inl v =>
    rw [classTwoStarTree_eq, bridgeJoin_adj_inl_inl] at hadj
    have hv : v ∉ q₁.support := fun hm ↦ hu ((hsupp_eq (.inl v)).mpr ⟨v, hm, rfl⟩)
    let P : Fin (3 * k + 1) → Prop := fun i ↦
      (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
        (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)
    have hsuppP : ∀ i, mult i ≠ 0 → P i ∧ 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k :=
      fun i hne ↦ ⟨hsupp i hne, hsupp_int i hne⟩
    obtain ⟨hnb, hPm⟩ := caterpillar_outside_of_le hk P mult hsuppP hq₁ hq₁len hle₁ hm1 hmk hv hadj
    refine Or.inr ⟨hPm, fun w hw ↦ ?_⟩
    cases w with
    | inl z =>
      rw [classTwoStarTree_eq, bridgeJoin_adj_inl_inl] at hw
      exact (hsupp_eq (.inl z)).mpr ⟨z, hnb z hw, rfl⟩
    | inr s =>
      rw [classTwoStarTree_eq, bridgeJoin_adj_inr_inl] at hw
      have hv_hub : v = q₁.getVert (3 * r) := by
        rw [hw.2, hget₁ ⟨3 * r, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
      exact absurd (hv_hub ▸ Walk.getVert_mem_support q₁ (3 * r)) hv

private lemma classTwo_no_forbiddenC_along_path {k r t : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 →
      (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
        (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2))
    {x₀ y₀ : (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)}
    {q : (classTwoStarTree k r t (by omega) mult).Walk x₀ y₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k) :
    ¬ ContainsForbiddenC1 k (classTwoStarTree k r t (by omega) mult) q hqlen ∧
      ¬ ContainsForbiddenC2 k (classTwoStarTree k r t (by omega) mult) q hqlen ∧
      ¬ ContainsForbiddenC3 k (classTwoStarTree k r t (by omega) mult) q hqlen := by
  let G := classTwoStarTree k r t (by omega) mult
  have hG : G.IsTree := isTree_classTwoStarTree (by omega) mult
  have hle_case : ∀ {a b} {p' : G.Walk a b} (hp' : p'.IsPath) (hp'len : p'.length = 3 * k),
      @starTreeCoord k r t mult a ≤ @starTreeCoord k r t mult b →
      ¬ ContainsForbiddenC1 k G p' hp'len ∧ ¬ ContainsForbiddenC2 k G p' hp'len ∧
        ¬ ContainsForbiddenC3 k G p' hp'len := by
    intro a b p' hp' hp'len hle
    refine ⟨fun hC1 ↦ ?_, fun hC2 ↦ ?_, fun hC3 ↦ ?_⟩
    · obtain ⟨i, j, hi1, hij, hjk, hlab, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩ :=
        (containsForbiddenC1_iff_exists_adj hG hp' hp'len).mp hC1
      have h1 := classTwo_outside_of_le hk hr1 hrk mult hsupp hp' hp'len hle hi1 (by omega)
        hw₁ hadj1
      have h2 := classTwo_outside_of_le hk hr1 hrk mult hsupp hp' hp'len hle (by omega) hjk
        hw₂ hadj2
      rw [modThreeLabel_def, modThreeLabel_def] at hlab
      rcases h1 with ⟨h1r, _⟩ | ⟨h1L | h1R, _⟩ <;> rcases h2 with ⟨h2r, _⟩ | ⟨h2L | h2R, _⟩ <;>
        split_ifs at hlab <;> omega
    · obtain ⟨i, hi2, hik, hndiv, u, w, hu, hw, hui, hwu⟩ :=
        (containsForbiddenC2_iff_exists_adj hG hp' hp'len).mp hC2
      rcases classTwo_outside_of_le hk hr1 hrk mult hsupp hp' hp'len hle
          (by omega) (by omega) hu hui with ⟨hir, _⟩ | ⟨_, hpend⟩
      · exact hndiv ⟨r, hir⟩
      · exact hw (hpend w hwu)
    · obtain ⟨a', b', ha1, hab, hbk, u, _, z, hu, _, hz, hzu, hua, _, hzb⟩ :=
        (containsForbiddenC3_iff_exists_adj hG hp' hp'len).mp hC3
      have h1 := classTwo_outside_of_le hk hr1 hrk mult hsupp hp' hp'len hle
        (m := ⟨3 * a', by omega⟩) (by dsimp only; omega) (by dsimp only; omega) hu hua
      have h2 := classTwo_outside_of_le hk hr1 hrk mult hsupp hp' hp'len hle
        (m := ⟨3 * b', by omega⟩) (by dsimp only; omega) (by dsimp only; omega) hz hzb
      rcases h1 with ⟨_, rfl⟩ | ⟨h1E, _⟩
      · rcases h2 with ⟨_, rfl⟩ | ⟨h2E, _⟩
        · exact hzu rfl
        · dsimp only at h2E; rcases h2E with h | h <;> omega
      · dsimp only at h1E; rcases h1E with h | h <;> omega
  rcases le_total (@starTreeCoord k r t mult x₀) (@starTreeCoord k r t mult y₀) with hle | hge
  · exact hle_case hq hqlen hle
  · have hrev := hle_case hq.reverse (by simp [hqlen]) hge
    refine ⟨fun hC1 ↦ hrev.1 (containsForbiddenC1_of_reverse hG hq hqlen hC1),
      fun hC2 ↦ hrev.2.1 (containsForbiddenC2_of_reverse hG hq hqlen hC2), fun hC3 ↦ ?_⟩
    obtain ⟨a', b', ha1, hab, hbk, u, _, z, hu, _, hz, hzu, hua, _, hzb⟩ :=
      (containsForbiddenC3_iff_exists_adj hG hq hqlen).mp hC3
    have hget_a : q.reverse.getVert (3 * (k - a')) = q.getVert (3 * a') := by
      rw [Walk.getVert_reverse, hqlen]; congr 1; omega
    have hget_b : q.reverse.getVert (3 * (k - b')) = q.getVert (3 * b') := by
      rw [Walk.getVert_reverse, hqlen]; congr 1; omega
    have h1 := classTwo_outside_of_le hk hr1 hrk mult hsupp hq.reverse (by simp [hqlen]) hge
      (m := ⟨3 * (k - a'), by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      (by simpa [Walk.support_reverse] using hu) (hget_a.symm ▸ hua)
    have h2 := classTwo_outside_of_le hk hr1 hrk mult hsupp hq.reverse (by simp [hqlen]) hge
      (m := ⟨3 * (k - b'), by omega⟩) (by dsimp only; omega) (by dsimp only; omega)
      (by simpa [Walk.support_reverse] using hz) (hget_b.symm ▸ hzb)
    rcases h1 with ⟨_, rfl⟩ | ⟨h1E, _⟩
    · rcases h2 with ⟨_, rfl⟩ | ⟨h2E, _⟩
      · exact hzu rfl
      · dsimp only at h2E; rcases h2E with h | h <;> omega
    · dsimp only at h1E; rcases h1E with h | h <;> omega

private lemma transport_no_forbiddenC {k : ℕ} {V W : Type*} {T : SimpleGraph V}
    {G : SimpleGraph W} (hT : T.IsTree) (e : T ≃g G) {u₀ v₀ : V} {q : T.Walk u₀ v₀}
    (hq : q.IsPath) (hqlen : q.length = 3 * k)
    (hGno : ¬ ContainsForbiddenC1 k G (q.map e.toHom) (by rw [Walk.length_map, hqlen]) ∧
      ¬ ContainsForbiddenC2 k G (q.map e.toHom) (by rw [Walk.length_map, hqlen]) ∧
      ¬ ContainsForbiddenC3 k G (q.map e.toHom) (by rw [Walk.length_map, hqlen])) :
    ¬ ContainsForbiddenC1 k T q hqlen ∧
      ¬ ContainsForbiddenC2 k T q hqlen ∧
      ¬ ContainsForbiddenC3 k T q hqlen := by
  have hG : G.IsTree := e.isTree_iff.mp hT
  have hqG : (q.map e.toHom).IsPath := hq.map e.injective
  have hqGlen : (q.map e.toHom).length = 3 * k := by rw [Walk.length_map, hqlen]
  have hsupp : ∀ x, x ∉ q.support → e x ∉ (q.map e.toHom).support := fun x hx hm ↦ by
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    exact hx (e.injective hyx ▸ hy)
  refine ⟨fun hC1 ↦ hGno.1 ?_, fun hC2 ↦ hGno.2.1 ?_, fun hC3 ↦ hGno.2.2 ?_⟩
  · obtain ⟨i, j, hi1, hij, hjk, hlab, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩ :=
      (containsForbiddenC1_iff_exists_adj hT hq hqlen).mp hC1
    exact (containsForbiddenC1_iff_exists_adj hG hqG hqGlen).mpr
      ⟨i, j, hi1, hij, hjk, hlab,
        ⟨e w₁, hsupp w₁ hw₁, by rw [Walk.getVert_map]; exact e.map_rel_iff.mpr hadj1⟩,
        ⟨e w₂, hsupp w₂ hw₂, by rw [Walk.getVert_map]; exact e.map_rel_iff.mpr hadj2⟩⟩
  · obtain ⟨i, hi2, hik, hndiv, u, w, hu, hw, hui, hwu⟩ :=
      (containsForbiddenC2_iff_exists_adj hT hq hqlen).mp hC2
    exact (containsForbiddenC2_iff_exists_adj hG hqG hqGlen).mpr
      ⟨i, hi2, hik, hndiv, e u, e w, hsupp u hu, hsupp w hw,
        by rw [Walk.getVert_map]; exact e.map_rel_iff.mpr hui, e.map_rel_iff.mpr hwu⟩
  · obtain ⟨a, b, ha1, hab, hbk, u, w, z, hu, hw, hz, hzu, hua, hwu, hzb⟩ :=
      (containsForbiddenC3_iff_exists_adj hT hq hqlen).mp hC3
    exact (containsForbiddenC3_iff_exists_adj hG hqG hqGlen).mpr
      ⟨a, b, ha1, hab, hbk, e u, e w, e z, hsupp u hu, hsupp w hw, hsupp z hz,
        fun h ↦ hzu (e.injective h),
        by rw [Walk.getVert_map]; exact e.map_rel_iff.mpr hua,
        e.map_rel_iff.mpr hwu,
        by rw [Walk.getVert_map]; exact e.map_rel_iff.mpr hzb⟩

private lemma avoidsForbiddenC_of_isClassOne_aux {d k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (hk : 2 ≤ k) (hdk : d = 3 * k)
    (D : Finset (Fin (d + 1))) (mult : Fin (d + 1) → ℕ)
    (hD : (pathGraph (d + 1)).IsMinDominatingSet D)
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ d)
    (e : T ≃g attachPendants (pathGraph (d + 1)) mult)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : p.IsPath) (hplen : p.length = 3 * k) :
    AvoidsForbiddenC k T p hplen := by
  subst hdk
  have h1 := transport_no_forbiddenC hT e hp hplen
    (classOne_no_forbiddenC_along_path hk D mult hD hsupp (hp.map e.injective)
      (by rw [Walk.length_map, hplen]))
  have h2 := transport_no_forbiddenC hT e hp.reverse (by simp [hplen])
    (classOne_no_forbiddenC_along_path hk D mult hD hsupp (hp.reverse.map e.injective)
      (by rw [Walk.length_map, Walk.length_reverse, hplen]))
  exact (avoidsForbiddenC_def k T p hplen).mpr ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-- **Converse direction of Lemma 3.9 (`lem:C-structure`, Section 3.2, line 612)**:
every Class (i) or Class (ii) tree of diameter `3 * k` (`k ≥ 2`) avoids `(C1)`–`(C3)` along any
diametral path `p` under both orientations. -/
theorem avoidsForbiddenC_of_isClassOne_or_isClassTwo {k : ℕ} {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (hcls : IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T) :
    AvoidsForbiddenC k T p (((isDiametralPath_iff T p).mp hp).2.1.trans hd) := by
  have hp_path : p.IsPath := ((isDiametralPath_iff T p).mp hp).1
  have hplen : p.length = 3 * k := ((isDiametralPath_iff T p).mp hp).2.1.trans hd
  rcases hcls with h1 | h2
  · obtain ⟨D, mult, hD, hsupp, ⟨e⟩⟩ := (isClassOneExtremalTree_def T).mp h1
    exact avoidsForbiddenC_of_isClassOne_aux hT hk hd D mult hD hsupp e hp_path hplen
  · obtain ⟨k', r, t, _, hrk, mult, hr1, _, hdk', hsupp, ⟨e⟩⟩ :=
      (isClassTwoExtremalTree_def T).mp h2
    have hkk : k' = k := by omega
    subst k'
    have hf := transport_no_forbiddenC hT e hp_path hplen
      (classTwo_no_forbiddenC_along_path hk hr1 hrk mult hsupp (hp_path.map e.injective)
        (by rw [Walk.length_map, hplen]))
    have hr_res := transport_no_forbiddenC hT e hp_path.reverse (by simp [hplen])
      (classTwo_no_forbiddenC_along_path hk hr1 hrk mult hsupp (hp_path.reverse.map e.injective)
        (by rw [Walk.length_map, Walk.length_reverse, hplen]))
    exact (avoidsForbiddenC_def k T p hplen).mpr
      ⟨hf.1, hf.2.1, hf.2.2, hr_res.1, hr_res.2.1, hr_res.2.2⟩

/-! ### 4. Full Equivalence of Lemma 3.9 -/

/-- **Lemma 3.9 (`lem:C-structure`, Section 3.2, lines 587–613)**:
let `T` be a finite tree of diameter `3 * k` (`k ≥ 2`) and `p` be a diametral path such that every
vertex of `T` has distance at most `2` from `p`. Then `T` belongs to Class (i) or Class (ii) if
and only if `T` avoids `(C1)`–`(C3)` under both orientations of `p`. -/
theorem isClassOne_or_isClassTwo_iff_avoidsForbiddenC {k : ℕ} {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (hdist2 : HasMaxDistFromPathTwo T p) :
    (IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T) ↔
      AvoidsForbiddenC k T p (((isDiametralPath_iff T p).mp hp).2.1.trans hd) :=
  ⟨avoidsForbiddenC_of_isClassOne_or_isClassTwo hT hk hd hp,
    isClassOne_or_isClassTwo_of_avoidsForbiddenC hT hk hd hp hdist2⟩

end Papers.arxiv_2610_06899
