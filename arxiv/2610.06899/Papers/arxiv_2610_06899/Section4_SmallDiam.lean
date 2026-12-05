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
import Papers.arxiv_2610_06899.Section2_Spectral
import Papers.arxiv_2610_06899.Section3A_Base
import Papers.arxiv_2610_06899.Section3_Splits
import Papers.arxiv_2610_06899.Section3B_CSpectral

/-!
# Spectral Half of Corollary 3.11 and Small-Diameter Necessity Cases of Theorem 1.4

This module formalizes two components of Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The number of
Laplacian eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), under standard Lean axioms:

1. **`avoidsForbiddenC_of_lapCountLtOne_eq`** (spectral half of Corollary 3.11 `cor:d-zero`,
   lines 679–683): for a finite tree $T$ of diameter $d = 3k$ ($k \ge 2$) with
   $m_T[0,1) = \lceil(d+1)/3\rceil$ and a diametral path $P$, $T$ avoids all forbidden subtrees
   `(C1)`, `(C2)`, and `(C3)` under both orientations $P$ and $P^{\mathrm{rev}}$.
2. **Small-diameter necessity cases of Theorem 1.4** (lines 729–731 and 740):
   - `isClassOneExtremalTree_of_diam_eq_zero`: every finite tree of diameter $0$ belongs to
     Class (i).
   - `isClassOneExtremalTree_of_diam_eq_one`: every finite tree of diameter $1$ belongs to
     Class (i).
   - `isClassOneExtremalTree_of_diam_eq_three`: every finite tree of diameter $3$ is a double star
     (or path $P_4$) and therefore belongs to Class (i).
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### Private Tree-Path Helpers -/

private lemma exists_subpath_getVert {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) (i j : Fin (P.length + 1)) :
    ∃ q : T.Walk (P.getVert i.val) (P.getVert j.val),
      q.IsPath ∧ ∀ z ∈ q.support, z ∈ P.support := by
  let g : pathGraph (P.length + 1) ↪g T :=
    { toFun := fun m ↦ P.getVert m.val
      inj' := fun _ _ h ↦ getVert_injective_of_isTree hT hP h
      map_rel_iff' := fun {a b} ↦ adj_getVert_iff_pathGraph hT hP a b }
  obtain ⟨q₀, hq₀, _⟩ := (isTree_pathGraph.mpr (Nat.succ_ne_zero P.length)).existsUnique_path i j
  refine ⟨q₀.map g.toHom, hq₀.map g.injective, fun z hz ↦ ?_⟩
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨m, _, rfl⟩ := hz
  exact Walk.getVert_mem_support P m.val

private lemma not_adj_of_both_adj_path {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) {w₁ w₂ : U}
    (hw₁ : w₁ ∉ P.support) (hw₂ : w₂ ∉ P.support)
    {i₁ i₂ : Fin (P.length + 1)} (h1 : T.Adj w₁ (P.getVert i₁.val))
    (h2 : T.Adj w₂ (P.getVert i₂.val)) : ¬ T.Adj w₁ w₂ := by
  intro h12
  obtain ⟨q, hq_path, hq_supp⟩ := exists_subpath_getVert hT hP i₁ i₂
  have hp_long : (Walk.cons h1 (q.append (Walk.cons h2.symm .nil))).IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil]
      simp only [List.tail_cons, List.nodup_append, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, ne_eq, true_and]
      exact ⟨hq_path.support_nodup, fun z hz _ hz2 heq ↦ by
        subst hz2; subst heq; exact hw₂ (hq_supp z hz)⟩
    · rw [Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
        List.mem_append, List.mem_singleton]
      push Not
      exact ⟨fun h ↦ hw₁ (hq_supp w₁ h), h12.ne⟩
  have hp_short : (Walk.cons h12 .nil).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simp [h12.ne]⟩
  have hlen := congrArg Walk.length ((hT.existsUnique_path w₁ w₂).unique hp_long hp_short)
  simp only [Walk.length_cons, Walk.length_append, Walk.length_nil] at hlen
  omega

private lemma unique_adj_on_path {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u₀ v₀ : U} {P : T.Walk u₀ v₀} (hP : P.IsPath) {w : U} (hw : w ∉ P.support)
    {i j : Fin (P.length + 1)} (hi : T.Adj w (P.getVert i.val))
    (hj : T.Adj w (P.getVert j.val)) : i = j := by
  obtain ⟨i₀, hi₀, _⟩ := existsUnique_proj_on_path hT hP w
  have hd_pos : 1 ≤ T.dist w (P.getVert i₀.val) := by
    by_contra hlt
    have h0 : T.dist w (P.getVert i₀.val) = 0 := by omega
    exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support P i₀.val)
  have hdi := hi₀ i
  have hdj := hi₀ j
  rw [T.dist_eq_one_iff_adj.mpr hi] at hdi
  rw [T.dist_eq_one_iff_adj.mpr hj] at hdj
  exact Fin.ext (by omega)

private lemma adj_getVert_of_pathGraph_adj' {k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    {a b : Fin (3 * k + 1)} (hab : (pathGraph (3 * k + 1)).Adj a b) :
    T.Adj (P.getVert a.val) (P.getVert b.val) :=
  (adj_getVert_iff_pathGraph hT hP ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).mpr
    (by simpa only [pathGraph_adj] using hab)

private lemma getVert_val_eq_of_eq' {k : ℕ} {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    {a b : Fin (3 * k + 1)} (heq : P.getVert a.val = P.getVert b.val) : a = b :=
  Fin.ext (congrArg (fun x : Fin (P.length + 1) ↦ x.val) (getVert_injective_of_isTree hT hP
    (show P.getVert (⟨a.val, by omega⟩ : Fin (P.length + 1)).val =
      P.getVert (⟨b.val, by omega⟩ : Fin (P.length + 1)).val from heq)))

private lemma ne_getVert_of_notMem_support {U : Type*} {G : SimpleGraph U} {u₀ v₀ : U}
    {P : G.Walk u₀ v₀} {x : U} (hx : x ∉ P.support) (n : ℕ) : x ≠ P.getVert n :=
  fun h ↦ hx (h ▸ Walk.getVert_mem_support P n)

private lemma forbiddenC1_eq (k i j : ℕ) (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    forbiddenC1 k i j hi hj =
      ((pathGraph (3 * k + 1)).adjoinLeaf ⟨i, hi⟩).adjoinLeaf (some ⟨j, hj⟩) := rfl

private lemma forbiddenC2_eq (k i : ℕ) (hi : i < 3 * k + 1) :
    forbiddenC2 k i hi = bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨i, hi⟩ 0 := rfl

private lemma forbiddenC3_eq (k a b : ℕ) (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1) :
    forbiddenC3 k a b ha hb =
      (bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨3 * a, ha⟩ 0).adjoinLeaf
        (.inl ⟨3 * b, hb⟩) := rfl

/-! ### 1. Spectral Half of Corollary 3.11 (`cor:d-zero`, lines 679–683) -/

private lemma not_containsForbiddenC1_of_lapCountLtOne_eq {k : ℕ} {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    (heq : lapCountLtOne T = ceilDivThree T.diam) :
    ¬ ContainsForbiddenC1 k T P hPlen := by
  intro hC1
  rw [containsForbiddenC1_iff_exists_adj hT hP hPlen] at hC1
  obtain ⟨i, j, hi1, hij, hjk, hlab, ⟨w₁, hw₁, hadj1⟩, ⟨w₂, hw₂, hadj2⟩⟩ := hC1
  have hne12 : w₁ ≠ w₂ := fun h ↦ by
    subst h
    have hidx := unique_adj_on_path hT hP hw₁ (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩)
      hadj1 hadj2
    have hval := congrArg Fin.val hidx
    dsimp only at hval
    omega
  let f : forbiddenC1 k i.val j.val i.isLt j.isLt →g T :=
    { toFun := fun | none => w₂ | some none => w₁ | some (some idx) => P.getVert idx.val
      map_rel' := by
        rintro (_ | _ | a) (_ | _ | b) hab <;> rw [forbiddenC1_eq] at hab
        · exact False.elim (SimpleGraph.attachLeaf_adj_none_none _ _ hab)
        · rw [SimpleGraph.attachLeaf_adj_none_some] at hab; cases hab
        · rw [SimpleGraph.attachLeaf_adj_none_some] at hab
          obtain rfl := Option.some.inj hab; exact hadj2
        · rw [SimpleGraph.attachLeaf_adj_some_none] at hab; cases hab
        · rw [SimpleGraph.attachLeaf_adj_some_some] at hab
          exact False.elim (SimpleGraph.attachLeaf_adj_none_none _ _ hab)
        · rw [SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_none_some] at hab
          obtain rfl := hab; exact hadj1
        · rw [SimpleGraph.attachLeaf_adj_some_none] at hab
          obtain rfl := Option.some.inj hab; exact hadj2.symm
        · rw [SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_some_none] at hab
          obtain rfl := hab; exact hadj1.symm
        · rw [SimpleGraph.attachLeaf_adj_some_some, SimpleGraph.attachLeaf_adj_some_some] at hab
          exact adj_getVert_of_pathGraph_adj' hT hP hPlen hab }
  have hf_inj : Function.Injective f := by
    rintro (_ | _ | a) (_ | _ | b) hab
    · rfl
    · exact absurd hab hne12.symm
    · exact absurd hab (ne_getVert_of_notMem_support hw₂ b.val)
    · exact absurd hab hne12
    · rfl
    · exact absurd hab (ne_getVert_of_notMem_support hw₁ b.val)
    · exact absurd hab.symm (ne_getVert_of_notMem_support hw₂ a.val)
    · exact absurd hab.symm (ne_getVert_of_notMem_support hw₁ a.val)
    · congr 2; exact getVert_val_eq_of_eq' hT hP hPlen hab
  have hHtree : (forbiddenC1 k i.val j.val i.isLt j.isLt).IsTree :=
    isTree_attachLeaf (isTree_attachLeaf (isTree_pathGraph.mpr (by omega)) ⟨i.val, i.isLt⟩)
      (some ⟨j.val, j.isLt⟩)
  have hle := lapCountLtOne_le_of_embedding_isTree rfl hHtree hT
    (embeddingOfInjectiveHomToTree hT hHtree.connected f hf_inj)
  have hlb := ceilDivThree_add_one_le_lapCountLtOne_forbiddenC1 hk hi1 hij (by omega) hlab
    i.isLt j.isLt
  rw [heq, hd] at hle
  omega

private lemma not_containsForbiddenC2_of_lapCountLtOne_eq {k : ℕ} {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    (heq : lapCountLtOne T = ceilDivThree T.diam) :
    ¬ ContainsForbiddenC2 k T P hPlen := by
  intro hC2
  rw [containsForbiddenC2_iff_exists_adj hT hP hPlen] at hC2
  obtain ⟨i, hi2, hik, hndiv, u, w, hu, hw, hui, hwu⟩ := hC2
  let f : forbiddenC2 k i.val i.isLt →g T :=
    { toFun := fun | .inl idx => P.getVert idx.val | .inr s => if s.val = 0 then u else w
      map_rel' := by
        rintro (a | a) (b | b) hab <;> rw [forbiddenC2_eq] at hab
        · rw [bridgeJoin_adj_inl_inl] at hab
          exact adj_getVert_of_pathGraph_adj' hT hP hPlen hab
        · rw [bridgeJoin_adj_inl_inr] at hab
          obtain ⟨rfl, rfl⟩ := hab; exact hui.symm
        · rw [bridgeJoin_adj_inr_inl] at hab
          obtain ⟨rfl, rfl⟩ := hab; exact hui
        · rw [bridgeJoin_adj_inr_inr, pathGraph_adj] at hab
          fin_cases a <;> fin_cases b <;>
            first | exact absurd hab (by decide) | exact hwu.symm | exact hwu }
  have hf_inj : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · congr 1; exact getVert_val_eq_of_eq' hT hP hPlen hab
    · fin_cases b
      · exact absurd hab.symm (ne_getVert_of_notMem_support hu a.val)
      · exact absurd hab.symm (ne_getVert_of_notMem_support hw a.val)
    · fin_cases a
      · exact absurd hab (ne_getVert_of_notMem_support hu b.val)
      · exact absurd hab (ne_getVert_of_notMem_support hw b.val)
    · fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd hab hwu.ne | exact absurd hab hwu.ne.symm
  have hHtree : (forbiddenC2 k i.val i.isLt).IsTree :=
    bridgeJoin_isTree (isTree_pathGraph.mpr (by omega))
      (isTree_pathGraph.mpr (by decide)) ⟨i.val, i.isLt⟩ 0
  have hle := lapCountLtOne_le_of_embedding_isTree rfl hHtree hT
    (embeddingOfInjectiveHomToTree hT hHtree.connected f hf_inj)
  have hmod : i.val % 3 ≠ 0 := fun h0 ↦ hndiv (Nat.dvd_of_mod_eq_zero h0)
  have hlb := lapCountLtOne_forbiddenC2 hi2 (by omega) hmod i.isLt
  rw [hlb, heq, hd] at hle
  omega

private lemma not_containsForbiddenC3_of_lapCountLtOne_eq {k : ℕ} {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {P : T.Walk u₀ v₀} (hP : P.IsPath) (hPlen : P.length = 3 * k)
    (heq : lapCountLtOne T = ceilDivThree T.diam) :
    ¬ ContainsForbiddenC3 k T P hPlen := by
  intro hC3
  rw [containsForbiddenC3_iff_exists_adj hT hP hPlen] at hC3
  obtain ⟨a, b, ha1, hab, hbk, u, w, z, hu, hw, hz, hzu, hua, hwu, hzb⟩ := hC3
  have ha : 3 * a < 3 * k + 1 := by omega
  have hb : 3 * b < 3 * k + 1 := by omega
  have hzw : z ≠ w := fun h ↦ by
    subst h
    exact not_adj_of_both_adj_path hT hP hw hu (i₁ := ⟨3 * b, by omega⟩) (i₂ := ⟨3 * a, by omega⟩)
      hzb hua hwu
  let f : forbiddenC3 k a b ha hb →g T :=
    { toFun := fun
        | none => z
        | some (.inl idx) => P.getVert idx.val
        | some (.inr s) => if s.val = 0 then u else w
      map_rel' := by
        rintro (_ | (x | x)) (_ | (y | y)) hxy <;> rw [forbiddenC3_eq] at hxy
        · exact False.elim (SimpleGraph.attachLeaf_adj_none_none _ _ hxy)
        · rw [SimpleGraph.attachLeaf_adj_none_some] at hxy
          obtain rfl := Sum.inl.inj hxy; exact hzb
        · rw [SimpleGraph.attachLeaf_adj_none_some] at hxy; cases hxy
        · rw [SimpleGraph.attachLeaf_adj_some_none] at hxy
          obtain rfl := Sum.inl.inj hxy; exact hzb.symm
        · rw [SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inl_inl] at hxy
          exact adj_getVert_of_pathGraph_adj' hT hP hPlen hxy
        · rw [SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inl_inr] at hxy
          obtain ⟨rfl, rfl⟩ := hxy; exact hua.symm
        · rw [SimpleGraph.attachLeaf_adj_some_none] at hxy; cases hxy
        · rw [SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inr_inl] at hxy
          obtain ⟨rfl, rfl⟩ := hxy; exact hua
        · rw [SimpleGraph.attachLeaf_adj_some_some, bridgeJoin_adj_inr_inr,
            pathGraph_adj] at hxy
          fin_cases x <;> fin_cases y <;>
            first | exact absurd hxy (by decide) | exact hwu.symm | exact hwu }
  have hf_inj : Function.Injective f := by
    rintro (_ | (x | x)) (_ | (y | y)) hxy
    · rfl
    · exact absurd hxy (ne_getVert_of_notMem_support hz y.val)
    · fin_cases y <;> first | exact absurd hxy hzu | exact absurd hxy hzw
    · exact absurd hxy.symm (ne_getVert_of_notMem_support hz x.val)
    · congr 2; exact getVert_val_eq_of_eq' hT hP hPlen hxy
    · fin_cases y
      · exact absurd hxy.symm (ne_getVert_of_notMem_support hu x.val)
      · exact absurd hxy.symm (ne_getVert_of_notMem_support hw x.val)
    · fin_cases x <;> first | exact absurd hxy.symm hzu | exact absurd hxy.symm hzw
    · fin_cases x
      · exact absurd hxy (ne_getVert_of_notMem_support hu y.val)
      · exact absurd hxy (ne_getVert_of_notMem_support hw y.val)
    · fin_cases x <;> fin_cases y <;>
        first | rfl | exact absurd hxy hwu.ne | exact absurd hxy hwu.ne.symm
  have hHtree : (forbiddenC3 k a b ha hb).IsTree :=
    isTree_attachLeaf (bridgeJoin_isTree (isTree_pathGraph.mpr (by omega))
      (isTree_pathGraph.mpr (by decide)) ⟨3 * a, ha⟩ 0) (.inl ⟨3 * b, hb⟩)
  have hle := lapCountLtOne_le_of_embedding_isTree rfl hHtree hT
    (embeddingOfInjectiveHomToTree hT hHtree.connected f hf_inj)
  have hlb := lapCountLtOne_forbiddenC3 hk ha1 hab (by omega) ha hb
  rw [hlb, heq, hd] at hle
  omega

/-- **Spectral half of Corollary 3.11 (`cor:d-zero`, lines 679–683)**:
For any finite tree `T` of diameter `d = 3 * k` (`k ≥ 2`) with
`lapCountLtOne T = ceilDivThree T.diam` and a diametral path `p`, `T` avoids the forbidden
subtrees `(C1)`, `(C2)`, and `(C3)` under both orientations `p` and `p.reverse`. -/
theorem avoidsForbiddenC_of_lapCountLtOne_eq {k : ℕ} {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hk : 2 ≤ k) (hd : T.diam = 3 * k)
    {u₀ v₀ : V} {p : T.Walk u₀ v₀} (hp : IsDiametralPath T p)
    (heq : lapCountLtOne T = ceilDivThree T.diam) :
    AvoidsForbiddenC k T p (((isDiametralPath_iff T p).mp hp).2.1.trans hd) ∧
      AvoidsForbiddenC k T p.reverse
        (Walk.length_reverse p ▸ ((isDiametralPath_iff T p).mp hp).2.1.trans hd) := by
  have hp_path : p.IsPath := ((isDiametralPath_iff T p).mp hp).1
  have hprev_path : p.reverse.IsPath := ((isDiametralPath_iff T p.reverse).mp hp.reverse).1
  have hplen : p.length = 3 * k := ((isDiametralPath_iff T p).mp hp).2.1.trans hd
  have hprev_len : p.reverse.length = 3 * k := by rw [Walk.length_reverse, hplen]
  have h1 : AvoidsForbiddenC k T p hplen := by
    rw [avoidsForbiddenC_def]
    exact ⟨not_containsForbiddenC1_of_lapCountLtOne_eq hT hk hd hp_path hplen heq,
      not_containsForbiddenC2_of_lapCountLtOne_eq hT hk hd hp_path hplen heq,
      not_containsForbiddenC3_of_lapCountLtOne_eq hT hk hd hp_path hplen heq,
      not_containsForbiddenC1_of_lapCountLtOne_eq hT hk hd hprev_path hprev_len heq,
      not_containsForbiddenC2_of_lapCountLtOne_eq hT hk hd hprev_path hprev_len heq,
      not_containsForbiddenC3_of_lapCountLtOne_eq hT hk hd hprev_path hprev_len heq⟩
  refine ⟨h1, ?_⟩
  rw [avoidsForbiddenC_def] at h1 ⊢
  simp only [Walk.reverse_reverse]
  exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2, h1.1, h1.2.1, h1.2.2.1⟩

/-! ### 2. Small-Diameter Necessity Cases of Theorem 1.4 (lines 729–731 & 740) -/

/-- **Theorem 1.4, diameter `0` case (lines 729–731)**:
Every finite tree of diameter `0` is a single-vertex tree $P_1$, hence belongs to Class (i)
(`IsClassOneExtremalTree T`). -/
theorem isClassOneExtremalTree_of_diam_eq_zero {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 0) :
    IsClassOneExtremalTree T := by
  have hne : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  let v₀ : V := hne.some
  have hv_eq : ∀ v : V, v = v₀ := fun v ↦ by
    have hdist : T.dist v v₀ = 0 := by
      have := T.dist_le_diam hed (u := v) (v := v₀)
      omega
    exact hT.connected.dist_eq_zero_iff.mp hdist
  rw [isClassOneExtremalTree_def]
  let D : Finset (Fin (T.diam + 1)) := {⟨0, Nat.succ_pos _⟩}
  let mult : Fin (T.diam + 1) → ℕ := fun _ ↦ 0
  have hD_min : (pathGraph (T.diam + 1)).IsMinDominatingSet D := by
    rw [SimpleGraph.isMinDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
    refine ⟨fun x hx ↦ False.elim (hx ?_), ?_⟩
    · simp only [D, Finset.mem_coe, Finset.mem_singleton]
      exact Fin.ext (by omega)
    · rw [Finset.card_singleton, dominationNumber_pathGraph_eq_ceilDivThree, hd, ceilDivThree_def]
  let e : T ≃g attachPendants (pathGraph (T.diam + 1)) mult :=
    { toFun := fun _ ↦ Sum.inl ⟨0, Nat.succ_pos _⟩
      invFun := fun _ ↦ v₀
      left_inv := fun v ↦ (hv_eq v).symm
      right_inv := fun y ↦ by
        rcases y with i | ⟨_, m⟩
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · exact Fin.elim0 m
      map_rel_iff' := fun {u v} ↦ by
        have huv : u = v := (hv_eq u).trans (hv_eq v).symm
        subst huv
        simp only [SimpleGraph.irrefl] }
  exact ⟨D, mult, hD_min, fun _ h ↦ False.elim (h rfl), ⟨e⟩⟩

/-- **Theorem 1.4, diameter `1` case (lines 729–731)**:
Every finite tree of diameter `1` is isomorphic to $P_2$, hence belongs to Class (i)
(`IsClassOneExtremalTree T`). -/
theorem isClassOneExtremalTree_of_diam_eq_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 1) :
    IsClassOneExtremalTree T := by
  have hne : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨u₀, v₀, p, hp⟩ := exists_diametralPath hT
  have hp_path : p.IsPath := ((isDiametralPath_iff T p).mp hp).1
  have hp_len : p.length = T.diam := ((isDiametralPath_iff T p).mp hp).2.1
  have hmem_all : ∀ w : V, w ∈ p.support := fun w ↦ by
    by_contra hw
    obtain ⟨i, hi, _⟩ := existsUnique_proj_on_path hT hp_path w
    have hge1 : 1 ≤ T.dist w (p.getVert i.val) := by
      by_contra hlt
      have h0 : T.dist w (p.getVert i.val) = 0 := by omega
      exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support p i.val)
    have h0 := hi ⟨0, Nat.succ_pos _⟩
    have h1 := hi ⟨1, by omega⟩
    have hd0 := T.dist_le_diam hed (u := w) (v := p.getVert 0)
    have hd1 := T.dist_le_diam hed (u := w) (v := p.getVert 1)
    dsimp only at h0 h1
    omega
  rw [isClassOneExtremalTree_def]
  let D : Finset (Fin (T.diam + 1)) := {⟨0, Nat.succ_pos _⟩}
  let mult : Fin (T.diam + 1) → ℕ := fun _ ↦ 0
  have hD_min : (pathGraph (T.diam + 1)).IsMinDominatingSet D := by
    rw [SimpleGraph.isMinDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [D, Finset.mem_coe, Finset.mem_singleton] at hx
      have hx1 : x.val = 1 := by
        have hne0 : x.val ≠ 0 := fun h0 ↦ hx (Fin.ext h0)
        omega
      refine ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_coe.mpr (Finset.mem_singleton_self _), ?_⟩
      rw [pathGraph_adj]
      right
      omega
    · rw [Finset.card_singleton, dominationNumber_pathGraph_eq_ceilDivThree, hd, ceilDivThree_def]
  let toFun : Fin (T.diam + 1) ⊕ (Σ i : Fin (T.diam + 1), Fin (mult i)) → V
    | Sum.inl i => p.getVert i.val
    | Sum.inr ⟨_, m⟩ => Fin.elim0 m
  have hinj : Function.Injective toFun := by
    rintro (i | ⟨_, m⟩) (j | ⟨_, m'⟩) h
    · congr 1
      have h' : (⟨i.val, by omega⟩ : Fin (p.length + 1)) = ⟨j.val, by omega⟩ :=
        getVert_injective_of_isTree hT hp_path h
      exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
    · exact Fin.elim0 m'
    · exact Fin.elim0 m
    · exact Fin.elim0 m
  have hsurj : Function.Surjective toFun := fun w ↦ by
    obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert p w).mp (hmem_all w)
    exact ⟨Sum.inl ⟨i.val, by omega⟩, hi⟩
  let e : attachPendants (pathGraph (T.diam + 1)) mult ≃g T :=
    { Equiv.ofBijective toFun ⟨hinj, hsurj⟩ with
      map_rel_iff' := by
        rintro (i | ⟨_, m⟩) (j | ⟨_, m'⟩)
        · change T.Adj (p.getVert i.val) (p.getVert j.val) ↔
            (attachPendants (pathGraph (T.diam + 1)) mult).Adj (Sum.inl i) (Sum.inl j)
          rw [attachPendants_adj_inl_inl]
          have h := adj_getVert_iff_pathGraph hT hp_path ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          simpa only [pathGraph_adj] using h
        · exact Fin.elim0 m'
        · exact Fin.elim0 m
        · exact Fin.elim0 m }
  exact ⟨D, mult, hD_min, fun _ h ↦ False.elim (h rfl), ⟨e.symm⟩⟩

/-- **Theorem 1.4, diameter `3` case (line 740)**:
Every finite tree of diameter `3` has every vertex outside a diametral path $P = v_0 v_1 v_2 v_3$
adjacent to $v_1$ or $v_2$, and $\{v_1, v_2\}$ is a minimum dominating set of $P_4$; hence $T$
belongs to Class (i) (`IsClassOneExtremalTree T`). -/
theorem isClassOneExtremalTree_of_diam_eq_three {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hd : T.diam = 3) :
    IsClassOneExtremalTree T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne : Nonempty V := hT.connected.nonempty
  have hed : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  obtain ⟨u₀, v₀, p, hp⟩ := exists_diametralPath hT
  have hp_path : p.IsPath := ((isDiametralPath_iff T p).mp hp).1
  have hp_len : p.length = T.diam := ((isDiametralPath_iff T p).mp hp).2.1
  have hout : ∀ w : V, w ∉ p.support →
      ∃ i : Fin (T.diam + 1), (i.val = 1 ∨ i.val = 2) ∧ T.Adj w (p.getVert i.val) ∧
        ∀ j : Fin (T.diam + 1), T.Adj w (p.getVert j.val) → j = i := fun w hw ↦ by
    obtain ⟨i₀, hi₀, _⟩ := existsUnique_proj_on_path hT hp_path w
    have hge1 : 1 ≤ T.dist w (p.getVert i₀.val) := by
      by_contra hlt
      have h0 : T.dist w (p.getVert i₀.val) = 0 := by omega
      exact hw ((hT.connected.dist_eq_zero_iff).mp h0 ▸ Walk.getVert_mem_support p i₀.val)
    have h0 := hi₀ ⟨0, Nat.succ_pos _⟩
    have h3 := hi₀ ⟨3, by omega⟩
    have hd0 := T.dist_le_diam hed (u := w) (v := p.getVert 0)
    have hd3 := T.dist_le_diam hed (u := w) (v := p.getVert 3)
    dsimp only at h0 h3
    have hdist1 : T.dist w (p.getVert i₀.val) = 1 := by omega
    have hadj : T.Adj w (p.getVert i₀.val) := T.dist_eq_one_iff_adj.mp hdist1
    refine ⟨⟨i₀.val, by omega⟩, by dsimp only; omega, hadj, fun j hj ↦ ?_⟩
    have huniq := unique_adj_on_path hT hp_path hw (i := ⟨j.val, by omega⟩) (j := i₀) hj hadj
    exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) huniq)
  let leafSet (i : Fin (T.diam + 1)) : Finset V :=
    Finset.univ.filter fun w ↦ w ∉ p.support ∧ T.Adj w (p.getVert i.val)
  let mult : Fin (T.diam + 1) → ℕ := fun i ↦ (leafSet i).card
  let leafEquiv (i : Fin (T.diam + 1)) : Fin (mult i) ≃ {w : V // w ∈ leafSet i} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (leafSet i))).symm
  let toFun : Fin (T.diam + 1) ⊕ (Σ i : Fin (T.diam + 1), Fin (mult i)) → V
    | Sum.inl i => p.getVert i.val
    | Sum.inr ⟨i, m⟩ => (leafEquiv i m).1
  have hinj : Function.Injective toFun := by
    rintro (i | ⟨i, m⟩) (j | ⟨j, m'⟩) h
    · congr 1
      have h' : (⟨i.val, by omega⟩ : Fin (p.length + 1)) = ⟨j.val, by omega⟩ :=
        getVert_injective_of_isTree hT hp_path h
      exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) h')
    · dsimp only [toFun] at h
      have hmem := (Finset.mem_filter.mp (leafEquiv j m').2).2.1
      exact absurd (h ▸ Walk.getVert_mem_support p i.val) hmem
    · dsimp only [toFun] at h
      have hmem := (Finset.mem_filter.mp (leafEquiv i m).2).2.1
      exact absurd (h.symm ▸ Walk.getVert_mem_support p j.val) hmem
    · dsimp only [toFun] at h
      have hmemi := (Finset.mem_filter.mp (leafEquiv i m).2).2
      have hmemj := (Finset.mem_filter.mp (leafEquiv j m').2).2
      have hij : i = j := by
        have huniq := unique_adj_on_path hT hp_path hmemi.1
          (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) hmemi.2 (h ▸ hmemj.2)
        exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) huniq)
      subst hij
      congr 2
      exact (leafEquiv i).injective (Subtype.ext h)
  have hsurj : Function.Surjective toFun := fun w ↦ by
    by_cases hw : w ∈ p.support
    · obtain ⟨i, hi⟩ := (mem_support_iff_exists_getVert p w).mp hw
      exact ⟨Sum.inl ⟨i.val, by omega⟩, hi⟩
    · obtain ⟨i, _, hadj, _⟩ := hout w hw
      have hwmem : w ∈ leafSet i := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hadj⟩
      exact ⟨Sum.inr ⟨i, (leafEquiv i).symm ⟨w, hwmem⟩⟩, by simp [toFun]⟩
  let e : attachPendants (pathGraph (T.diam + 1)) mult ≃g T :=
    { Equiv.ofBijective toFun ⟨hinj, hsurj⟩ with
      map_rel_iff' := by
        rintro (i | ⟨i, m⟩) (j | ⟨j, m'⟩)
        · change T.Adj (p.getVert i.val) (p.getVert j.val) ↔
            (attachPendants (pathGraph (T.diam + 1)) mult).Adj (Sum.inl i) (Sum.inl j)
          rw [attachPendants_adj_inl_inl]
          have h := adj_getVert_iff_pathGraph hT hp_path ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          simpa only [pathGraph_adj] using h
        · change T.Adj (p.getVert i.val) (leafEquiv j m').1 ↔
            (attachPendants (pathGraph (T.diam + 1)) mult).Adj (Sum.inl i) (Sum.inr ⟨j, m'⟩)
          rw [attachPendants_adj_inl_inr]
          have hmem := (Finset.mem_filter.mp (leafEquiv j m').2).2
          refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hmem.2.symm⟩
          have huniq := unique_adj_on_path hT hp_path hmem.1
            (i := ⟨i.val, by omega⟩) (j := ⟨j.val, by omega⟩) hadj.symm hmem.2
          exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) huniq)
        · change T.Adj (leafEquiv i m).1 (p.getVert j.val) ↔
            (attachPendants (pathGraph (T.diam + 1)) mult).Adj (Sum.inr ⟨i, m⟩) (Sum.inl j)
          rw [attachPendants_adj_inr_inl]
          have hmem := (Finset.mem_filter.mp (leafEquiv i m).2).2
          refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ hmem.2⟩
          have huniq := unique_adj_on_path hT hp_path hmem.1
            (i := ⟨j.val, by omega⟩) (j := ⟨i.val, by omega⟩) hadj hmem.2
          exact Fin.ext (congrArg (fun x : Fin (p.length + 1) ↦ x.val) huniq)
        · change T.Adj (leafEquiv i m).1 (leafEquiv j m').1 ↔
            (attachPendants (pathGraph (T.diam + 1)) mult).Adj (Sum.inr ⟨i, m⟩) (Sum.inr ⟨j, m'⟩)
          rw [eq_false (attachPendants_adj_inr_inr _ _ _ _), iff_false]
          have hmemi := (Finset.mem_filter.mp (leafEquiv i m).2).2
          have hmemj := (Finset.mem_filter.mp (leafEquiv j m').2).2
          exact not_adj_of_both_adj_path hT hp_path hmemi.1 hmemj.1
            (i₁ := ⟨i.val, by omega⟩) (i₂ := ⟨j.val, by omega⟩) hmemi.2 hmemj.2 }
  rw [isClassOneExtremalTree_def]
  let D : Finset (Fin (T.diam + 1)) := {⟨1, by omega⟩, ⟨2, by omega⟩}
  have hD_min : (pathGraph (T.diam + 1)).IsMinDominatingSet D := by
    rw [SimpleGraph.isMinDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [D, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      have hx_ne1 : x.val ≠ 1 := fun h1 ↦ hx (Or.inl (Fin.ext h1))
      have hx_ne2 : x.val ≠ 2 := fun h2 ↦ hx (Or.inr (Fin.ext h2))
      have hx03 : x.val = 0 ∨ x.val = 3 := by omega
      rcases hx03 with hx0 | hx3
      · refine ⟨⟨1, by omega⟩, Finset.mem_coe.mpr (by simp [D]), ?_⟩
        rw [pathGraph_adj]
        left
        dsimp only
        omega
      · refine ⟨⟨2, by omega⟩, Finset.mem_coe.mpr (by simp [D]), ?_⟩
        rw [pathGraph_adj]
        right
        dsimp only
        omega
    · have hne12 : (⟨1, by omega⟩ : Fin (T.diam + 1)) ≠ ⟨2, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      rw [Finset.card_pair hne12, dominationNumber_pathGraph_eq_ceilDivThree, hd, ceilDivThree_def]
  refine ⟨D, mult, hD_min, fun i hi ↦ ?_, ⟨e.symm⟩⟩
  have hne_leaf : (leafSet i).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hi)
  obtain ⟨w, hwmem⟩ := hne_leaf
  have hw := (Finset.mem_filter.mp hwmem).2
  obtain ⟨j, hj12, _, hjuniq⟩ := hout w hw.1
  have hij : i = j := hjuniq i hw.2
  subst hij
  refine ⟨?_, by omega, by omega⟩
  simp only [D, Finset.mem_insert, Finset.mem_singleton]
  rcases hj12 with h1 | h2
  · left
    exact Fin.ext h1
  · right
    exact Fin.ext h2

end Papers.arxiv_2610_06899
