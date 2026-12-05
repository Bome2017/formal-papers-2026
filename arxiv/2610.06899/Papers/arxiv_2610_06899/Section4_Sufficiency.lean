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
public import Papers.arxiv_2610_06899.Preliminaries
public import Papers.arxiv_2610_06899.Section2_Spectral

/-!
# Lemmas 3.3 and 3.5 and Sufficiency of Theorem 1.4 for `arXiv:2610.06899v1`

This module formalizes Lemma 3.3 (`lem:caterpillar-equality`), Lemma 3.5 (`lem:wrong-leaf`), and
the sufficiency direction of Theorem 1.4 (`thm:classification-intro`) from Jiaxin Guo, Tao Hu,
and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less than one"*
(`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Trees, diameters, and Lemma 3.3 (`lem:caterpillar-equality`)**:
   `isTree_attachPendants_pathGraph`, `diam_attachPendants_pathGraph`,
   `dominationNumber_attachPendants_pathGraph_eq_ceilDivThree`,
   `lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree`, and
   `lapCountLtOne_caterpillar_of_isMinDominatingSet`.
2. **Lemma 3.5 (`lem:wrong-leaf`)**: `lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos`, showing that
   attaching a pendant leaf at a vertex $v_p$ ($1 \le p \le d - 1$, $p \not\equiv 1 \pmod 3$) of a
   path of diameter $d \equiv 2 \pmod 3$ yields $m_T[0,1) = (d+1)/3 + 1$.
3. **Sufficiency of Theorem 1.4 for Class (i) and Class (ii)**:
   `dominationNumber_eq_ceilDivThree_of_isClassOneExtremalTree`,
   `isExtremalLapTree_of_isClassOneExtremalTree`, `isTree_classTwoStarTree`,
   `diam_classTwoStarTree`, `dominationNumber_classTwoStarTree`, `lapCountLtOne_classTwoStarTree`,
   `dominationNumber_eq_ceilDivThree_of_isClassTwoExtremalTree`,
   `isExtremalLapTree_of_isClassTwoExtremalTree`, and
   `isExtremalLapTree_of_isClassOne_or_isClassTwo`.
4. **Unconditional non-degenerate witnesses**: `witness_isClassOneExtremalTree` (a $6$-vertex
   non-path Class (i) tree of diameter $4$) and `witness_isClassTwoExtremalTree` (a $9$-vertex
   Class (ii) tree of diameter $6$).
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### Private Tree, Distance, and Diameter Helpers -/

private lemma isTree_attachPendants {W : Type*} [Finite W] {B : SimpleGraph W}
    (hB : B.IsTree) (count : W → ℕ) :
    (attachPendants B count).IsTree := by
  classical
  have := Fintype.ofFinite W
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨(connected_attachPendants_iff B count).mpr hB.connected, ?_⟩
  have hBcard : B.edgeFinset.card + 1 = Fintype.card W := by
    have h := hB.card_edgeFinset
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hB.connected.nonempty
    omega
  have hedge : (attachPendants B count).edgeFinset.card =
      B.edgeFinset.card + ∑ w : W, count w :=
    card_edgeFinset_attachPendants B count
  have hcard_e : Nat.card (attachPendants B count).edgeSet =
      (attachPendants B count).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  rw [hcard_e, Nat.card_eq_fintype_card, hedge]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  omega

private lemma walk_abs_sub_le_length {U : Type*} {G : SimpleGraph U} (f : U → ℤ)
    (hf : ∀ u v : U, G.Adj u v → |f u - f v| ≤ 1) {u v : U} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h1 : |f a - f b| ≤ 1 := hf a b hab
    have htri : |f a - f c| ≤ |f a - f b| + |f b - f c| := by
      have : f a - f c = (f a - f b) + (f b - f c) := by ring
      rw [this]
      exact abs_add_le _ _
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma abs_sub_le_dist_of_lipschitz {U : Type*} {G : SimpleGraph U} (f : U → ℤ)
    (hf : ∀ u v : U, G.Adj u v → |f u - f v| ≤ 1) {u v : U} (hreach : G.Reachable u v) :
    |f u - f v| ≤ (G.dist u v : ℤ) := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  exact walk_abs_sub_le_length f hf p

private lemma dist_triangle_of_connected {U : Type*} {G : SimpleGraph U} (hG : G.Connected)
    (u v w : U) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h1 := (hG u v).coe_dist_eq_edist
  have h2 := (hG v w).coe_dist_eq_edist
  have h3 := (hG u w).coe_dist_eq_edist
  have htri : G.edist u w ≤ G.edist u v + G.edist v w := G.edist_triangle
  rw [← h1, ← h2, ← h3, ← Nat.cast_add] at htri
  exact Nat.cast_le.mp htri

private lemma dist_le_one_of_adj {U : Type*} {G : SimpleGraph U} {u v : U} (h : G.Adj u v) :
    G.dist u v ≤ 1 := by
  simpa using SimpleGraph.dist_le (Walk.cons h .nil)

private lemma diam_eq_of_bounds {U : Type*} [Finite U] {G : SimpleGraph U}
    (hG : G.Connected) {d : ℕ} (hle : ∀ u v : U, G.dist u v ≤ d)
    {u₀ v₀ : U} (hge : d ≤ G.dist u₀ v₀) : G.diam = d := by
  have : Nonempty U := hG.nonempty
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  refine le_antisymm ?_ (hge.trans (SimpleGraph.dist_le_diam hed))
  rw [SimpleGraph.diam_def]
  have hsup : (⨆ p : U × U, G.edist p.1 p.2) ≤ (d : ℕ∞) := by
    refine iSup_le fun ⟨u, v⟩ ↦ ?_
    rw [← (hG u v).coe_dist_eq_edist]
    exact_mod_cast hle u v
  exact ENat.toNat_le_of_le_natCast hsup

private lemma pathGraph_dist_le_sub {n : ℕ} {i j : Fin n} (hij : i.val ≤ j.val) :
    (pathGraph n).dist i j ≤ j.val - i.val := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
  induction k generalizing i j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ k ih =>
    let i' : Fin n := ⟨i.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj i i' := by
      rw [pathGraph_adj]; left; rfl
    have hstep : (pathGraph n).dist i' j ≤ j.val - (i.val + 1) :=
      ih (by dsimp [i']; omega) (by dsimp [i']; omega)
    have hconn : (pathGraph n).Connected :=
      (isTree_pathGraph.mpr (by omega : n ≠ 0)).connected
    have htri := dist_triangle_of_connected hconn i i' j
    have h1 := dist_le_one_of_adj hadj
    omega

private lemma pathGraph_dist_le (n : ℕ) (i j : Fin n) :
    (pathGraph n).dist i j ≤ (i.val - j.val) + (j.val - i.val) := by
  rcases le_total i.val j.val with hij | hji
  · exact (pathGraph_dist_le_sub hij).trans (by omega)
  · rw [SimpleGraph.dist_comm]
    exact (pathGraph_dist_le_sub hji).trans (by omega)

private lemma attachPendants_dist_inl_inl_le {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (u v : W) (hreach : B.Reachable u v) :
    (attachPendants B count).dist (Sum.inl u) (Sum.inl v) ≤ B.dist u v := by
  let φ : B →g attachPendants B count :=
    { toFun := Sum.inl
      map_rel' := fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h }
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  rw [← hp]
  simpa [φ] using SimpleGraph.dist_le (p.map φ)

private lemma attachPendants_pathGraph_dist_le {d : ℕ} {mult : Fin (d + 1) → ℕ}
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ d)
    (u v : Fin (d + 1) ⊕ Σ i : Fin (d + 1), Fin (mult i)) :
    (attachPendants (pathGraph (d + 1)) mult).dist u v ≤ d := by
  have hPconn : (pathGraph (d + 1)).Connected :=
    (isTree_pathGraph.mpr (Nat.succ_ne_zero d)).connected
  have hconn : (attachPendants (pathGraph (d + 1)) mult).Connected :=
    (connected_attachPendants_iff _ _).mpr hPconn
  have hinl : ∀ i j : Fin (d + 1),
      (attachPendants (pathGraph (d + 1)) mult).dist (Sum.inl i) (Sum.inl j) ≤
        (i.val - j.val) + (j.val - i.val) := fun i j ↦
    (attachPendants_dist_inl_inl_le _ _ i j (hPconn i j)).trans (pathGraph_dist_le _ i j)
  have hpend : ∀ p : Σ i : Fin (d + 1), Fin (mult i),
      (attachPendants (pathGraph (d + 1)) mult).dist (Sum.inr p) (Sum.inl p.1) ≤ 1 := fun p ↦
    dist_le_one_of_adj (((attachPendants_adj_inl_inr _ _ p.1 p).mpr rfl).symm)
  have hpend_bd : ∀ p : Σ i : Fin (d + 1), Fin (mult i),
      1 ≤ p.1.val ∧ p.1.val + 1 ≤ d := fun p ↦
    hsupp p.1 (by have := p.2.isLt; omega)
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      have := hinl i j
      have hi := i.isLt; have hj := j.isLt
      omega
    | inr q =>
      have h1 := dist_triangle_of_connected hconn (Sum.inl i) (Sum.inl q.1) (Sum.inr q)
      have h2 := hinl i q.1
      have h3 := hpend q
      rw [SimpleGraph.dist_comm] at h3
      have hq := hpend_bd q
      have hi := i.isLt
      omega
  | inr p =>
    cases v with
    | inl j =>
      have h1 := dist_triangle_of_connected hconn (Sum.inr p) (Sum.inl p.1) (Sum.inl j)
      have h2 := hpend p
      have h3 := hinl p.1 j
      have hp := hpend_bd p
      have hj := j.isLt
      omega
    | inr q =>
      have h1 := dist_triangle_of_connected hconn (Sum.inr p) (Sum.inl p.1) (Sum.inr q)
      have h2 := dist_triangle_of_connected hconn (Sum.inl p.1) (Sum.inl q.1) (Sum.inr q)
      have h3 := hpend p
      have h4 := hinl p.1 q.1
      have h5 := hpend q
      rw [SimpleGraph.dist_comm] at h5
      have hp := hpend_bd p
      have hq := hpend_bd q
      omega

private lemma isDominatingSet_attachPendants_of_supp {W : Type*}
    (B : SimpleGraph W) (mult : W → ℕ) {D : Finset W}
    (hD : B.IsDominatingSet (D : Set W))
    (hsupp : ∀ i : W, mult i ≠ 0 → i ∈ D) :
    (attachPendants B mult).IsDominatingSet
      ((D.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (W ⊕ Σ w : W, Fin (mult w))) :
        Set (W ⊕ Σ w : W, Fin (mult w))) := by
  rw [isDominatingSet_iff]
  intro v hv
  cases v with
  | inl i =>
    have hi : i ∉ (D : Set W) := by
      intro hmem
      have hiD : i ∈ D := Finset.mem_coe.mp hmem
      exact hv (by simp [hiD])
    obtain ⟨j, hj, hij⟩ := (isDominatingSet_iff B (D : Set W)).mp hD i hi
    have hjD : j ∈ D := Finset.mem_coe.mp hj
    exact ⟨Sum.inl j, by simp [hjD], (attachPendants_adj_inl_inl B mult i j).mpr hij⟩
  | inr p =>
    have hne : mult p.1 ≠ 0 := by have := p.2.isLt; omega
    have hpD : p.1 ∈ D := hsupp p.1 hne
    exact ⟨Sum.inl p.1, by simp [hpD],
      ((attachPendants_adj_inl_inr B mult p.1 p).mpr rfl).symm⟩

/-! ### 1. Lemma 3.3 (`lem:caterpillar-equality`, lines 417–428 and 692–701) -/

/-- Attaching arbitrary pendant leaves to a path $P_{d+1}$ always produces a tree. -/
theorem isTree_attachPendants_pathGraph (d : ℕ) (mult : Fin (d + 1) → ℕ) :
    (attachPendants (pathGraph (d + 1)) mult).IsTree :=
  isTree_attachPendants (isTree_pathGraph.mpr (Nat.succ_ne_zero d)) mult

/-- If pendant leaves are attached only at internal vertices ($1 \le i \le d - 1$) of $P_{d+1}$,
then the resulting caterpillar has diameter exactly $d$ (Section 4, lines 693–695). -/
theorem diam_attachPendants_pathGraph {d : ℕ} {mult : Fin (d + 1) → ℕ}
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ d) :
    (attachPendants (pathGraph (d + 1)) mult).diam = d := by
  have hT := isTree_attachPendants_pathGraph d mult
  refine diam_eq_of_bounds hT.connected (attachPendants_pathGraph_dist_le hsupp)
    (u₀ := Sum.inl ⟨0, Nat.succ_pos d⟩) (v₀ := Sum.inl ⟨d, Nat.lt_succ_self d⟩) ?_
  let f : (Fin (d + 1) ⊕ Σ i : Fin (d + 1), Fin (mult i)) → ℤ :=
    Sum.elim (fun i ↦ (i.val : ℤ)) (fun p ↦ (p.1.val : ℤ))
  have hf : ∀ u v, (attachPendants (pathGraph (d + 1)) mult).Adj u v → |f u - f v| ≤ 1 := by
    intro u v huv
    rw [attachPendants_def] at huv
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        dsimp only at huv
        rw [pathGraph_adj] at huv
        dsimp [f]
        rcases huv with h | h <;> rw [abs_le] <;> omega
      | inr p =>
        dsimp only at huv
        subst huv
        simp [f]
    | inr p =>
      cases v with
      | inl j =>
        dsimp only at huv
        subst huv
        simp [f]
      | inr q => exact False.elim huv
  have hlow := abs_sub_le_dist_of_lipschitz f hf
    (hT.connected (Sum.inl ⟨0, Nat.succ_pos d⟩) (Sum.inl ⟨d, Nat.lt_succ_self d⟩))
  have hval : |f (Sum.inl ⟨0, Nat.succ_pos d⟩) - f (Sum.inl ⟨d, Nat.lt_succ_self d⟩)| =
    (d : ℤ) := by
    simp [f]
  omega

/-- **Lemma 3.3 (`lem:caterpillar-equality`, domination part, lines 425–427 and 697–699)**:
if `D` is a minimum dominating set of $P_{d+1}$ and pendant leaves are attached only at internal
vertices belonging to `D`, then the resulting caterpillar has domination number
$\lceil(d+1)/3\rceil$. -/
theorem dominationNumber_attachPendants_pathGraph_eq_ceilDivThree {d : ℕ}
    {D : Finset (Fin (d + 1))} {mult : Fin (d + 1) → ℕ}
    (hD : (pathGraph (d + 1)).IsMinDominatingSet D)
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ d) :
    (attachPendants (pathGraph (d + 1)) mult).dominationNumber = ceilDivThree d := by
  have hT := isTree_attachPendants_pathGraph d mult
  have hdiam := diam_attachPendants_pathGraph (fun i hi ↦ (hsupp i hi).2)
  have hlow : ceilDivThree d ≤ (attachPendants (pathGraph (d + 1)) mult).dominationNumber := by
    have h := ceilDivThree_diam_le_dominationNumber hT
    rwa [hdiam] at h
  obtain ⟨hDdom, hDcard⟩ := (SimpleGraph.isMinDominatingSet_iff _ _).mp hD
  have hdom := isDominatingSet_attachPendants_of_supp (pathGraph (d + 1)) mult hDdom
    (fun i hi ↦ (hsupp i hi).1)
  have hup : (attachPendants (pathGraph (d + 1)) mult).dominationNumber ≤ ceilDivThree d := by
    calc (attachPendants (pathGraph (d + 1)) mult).dominationNumber
        ≤ (D.map ⟨Sum.inl, Sum.inl_injective⟩).card :=
          SimpleGraph.dominationNumber_le_of_isDominatingSet hdom
      _ = D.card := Finset.card_map _
      _ = (pathGraph (d + 1)).dominationNumber := hDcard
      _ = ceilDivThree d := dominationNumber_pathGraph_eq_ceilDivThree d
  exact le_antisymm hup hlow

/-- **Lemma 3.3 (`lem:caterpillar-equality`, spectral part, lines 417–428)**:
if `D` is a minimum dominating set of $P_{d+1}$ and pendant leaves are attached only at internal
vertices belonging to `D`, then $m_T[0,1) = \lceil(d+1)/3\rceil$. -/
theorem lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree {d : ℕ}
    {D : Finset (Fin (d + 1))} {mult : Fin (d + 1) → ℕ}
    (hD : (pathGraph (d + 1)).IsMinDominatingSet D)
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ d) :
    lapCountLtOne (attachPendants (pathGraph (d + 1)) mult) = ceilDivThree d := by
  have hT := isTree_attachPendants_pathGraph d mult
  have hdiam := diam_attachPendants_pathGraph (fun i hi ↦ (hsupp i hi).2)
  have hlow : ceilDivThree d ≤ lapCountLtOne (attachPendants (pathGraph (d + 1)) mult) := by
    have h := ceilDivThree_diam_le_lapCountLtOne hT
    rwa [hdiam] at h
  have hup : lapCountLtOne (attachPendants (pathGraph (d + 1)) mult) ≤ ceilDivThree d := by
    calc lapCountLtOne (attachPendants (pathGraph (d + 1)) mult)
        ≤ (attachPendants (pathGraph (d + 1)) mult).dominationNumber :=
          lapCountLtOne_le_dominationNumber _
      _ = ceilDivThree d := dominationNumber_attachPendants_pathGraph_eq_ceilDivThree hD hsupp
  exact le_antisymm hup hlow

/-- **Lemma 3.3 (`lem:caterpillar-equality`, general isomorphic form, lines 417–428)**:
if `T` has diameter `d` and is isomorphic to `attachPendants (pathGraph (d + 1)) mult` with
`mult` supported in a minimum dominating set `D` of `pathGraph (d + 1)`, then
$\gamma(T) = m_T[0,1) = \lceil(d+1)/3\rceil$. -/
theorem lapCountLtOne_caterpillar_of_isMinDominatingSet {V : Type*} [Fintype V]
    {T : SimpleGraph V} {d : ℕ} {D : Finset (Fin (d + 1))} {mult : Fin (d + 1) → ℕ}
    (hdiam : T.diam = d) (hD : (pathGraph (d + 1)).IsMinDominatingSet D)
    (hsupp : ∀ i : Fin (d + 1), mult i ≠ 0 → i ∈ D)
    (hiso : Nonempty (T ≃g attachPendants (pathGraph (d + 1)) mult)) :
    T.dominationNumber = ceilDivThree d ∧ lapCountLtOne T = ceilDivThree d := by
  obtain ⟨e⟩ := hiso
  have hT : T.IsTree := e.isTree_iff.mpr (isTree_attachPendants_pathGraph d mult)
  obtain ⟨hDdom, hDcard⟩ := (SimpleGraph.isMinDominatingSet_iff _ _).mp hD
  have hdom := isDominatingSet_attachPendants_of_supp (pathGraph (d + 1)) mult hDdom hsupp
  have hdom_le : T.dominationNumber ≤ ceilDivThree d := by
    calc T.dominationNumber
        = (attachPendants (pathGraph (d + 1)) mult).dominationNumber := e.dominationNumber_eq
      _ ≤ (D.map ⟨Sum.inl, Sum.inl_injective⟩).card :=
          SimpleGraph.dominationNumber_le_of_isDominatingSet hdom
      _ = D.card := Finset.card_map _
      _ = (pathGraph (d + 1)).dominationNumber := hDcard
      _ = ceilDivThree d := dominationNumber_pathGraph_eq_ceilDivThree d
  have hspec_low : ceilDivThree d ≤ lapCountLtOne T := by
    have h := ceilDivThree_diam_le_lapCountLtOne hT
    rwa [hdiam] at h
  have hspec_le : lapCountLtOne T ≤ T.dominationNumber := lapCountLtOne_le_dominationNumber T
  exact ⟨by omega, by omega⟩

/-! ### 2. Lemma 3.5 (`lem:wrong-leaf`, lines 448–464) -/

private def adjoinLeafPathEquiv {d p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    Option (Fin (d + 1)) ≃ Fin p ⊕ Fin (d - p + 2) where
  toFun := fun
    | none => Sum.inr ⟨0, by omega⟩
    | some i =>
      if hi : i.val < p then Sum.inl ⟨i.val, hi⟩
      else Sum.inr ⟨i.val - p + 1, by omega⟩
  invFun := fun
    | Sum.inl j => some ⟨j.val, by omega⟩
    | Sum.inr j =>
      if hj : j.val = 0 then none
      else some ⟨p + j.val - 1, by omega⟩
  left_inv x := by
    cases x with
    | none => simp
    | some i =>
      by_cases hi : i.val < p
      · simp [hi]
      · have hne : i.val - p + 1 ≠ 0 := by omega
        simp only [hi, ↓reduceDIte, hne, Option.some.injEq, Fin.ext_iff]
        omega
  right_inv y := by
    cases y with
    | inl j =>
      have hj : j.val < p := j.isLt
      simp [hj]
    | inr j =>
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext hj.symm
      · have hge : ¬ p + j.val - 1 < p := by omega
        simp only [hj, ↓reduceDIte, hge, Sum.inr.injEq, Fin.ext_iff]
        omega

private def adjoinLeafPathIsoBridgeJoin {d p : ℕ} (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    (pathGraph (d + 1)).adjoinLeaf ⟨p, by omega⟩ ≃g
      bridgeJoin (pathGraph p) (pathGraph (d - p + 2))
        ⟨p - 1, by omega⟩ ⟨1, by omega⟩ where
  toEquiv := adjoinLeafPathEquiv hp1 hpd
  map_rel_iff' {u v} := by
    change (bridgeJoin (pathGraph p) (pathGraph (d - p + 2)) ⟨p - 1, by omega⟩ ⟨1, by omega⟩).Adj
      (adjoinLeafPathEquiv hp1 hpd u) (adjoinLeafPathEquiv hp1 hpd v) ↔
      ((pathGraph (d + 1)).adjoinLeaf ⟨p, by omega⟩).Adj u v
    cases u with
    | none =>
      cases v with
      | none => simp [adjoinLeafPathEquiv]
      | some j =>
        by_cases hj : j.val < p
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte,
            bridgeJoin_adj_inr_inl, SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]
          constructor
          · rintro ⟨h0, _⟩; omega
          · intro hjp; omega
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte,
            bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_none_some, pathGraph_adj,
            Fin.ext_iff]
          omega
    | some i =>
      cases v with
      | none =>
        by_cases hi : i.val < p
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte,
            bridgeJoin_adj_inl_inr, SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]
          constructor
          · rintro ⟨_, h0⟩; omega
          · intro hip; omega
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte,
            bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_none, pathGraph_adj,
            Fin.ext_iff]
          omega
      | some j =>
        by_cases hi : i.val < p <;> by_cases hj : j.val < p
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
            bridgeJoin_adj_inl_inl, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
            bridgeJoin_adj_inl_inr, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj,
            Fin.ext_iff]
          omega
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
            bridgeJoin_adj_inr_inl, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj,
            Fin.ext_iff]
          omega
        · simp only [adjoinLeafPathEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
            bridgeJoin_adj_inr_inr, SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]
          omega

private def adjoinLeafPathRevEquiv (d : ℕ) :
    Option (Fin (d + 1)) ≃ Option (Fin (d + 1)) where
  toFun := fun
    | none => none
    | some i => some ⟨d - i.val, by omega⟩
  invFun := fun
    | none => none
    | some i => some ⟨d - i.val, by omega⟩
  left_inv x := by
    cases x with
    | none => rfl
    | some i =>
      simp only [Option.some.injEq, Fin.ext_iff]
      have := i.isLt; omega
  right_inv x := by
    cases x with
    | none => rfl
    | some i =>
      simp only [Option.some.injEq, Fin.ext_iff]
      have := i.isLt; omega

private def adjoinLeafPathRevIso {d p : ℕ} (hpd : p ≤ d) :
    (pathGraph (d + 1)).adjoinLeaf ⟨p, by omega⟩ ≃g
      (pathGraph (d + 1)).adjoinLeaf ⟨d - p, by omega⟩ where
  toEquiv := adjoinLeafPathRevEquiv d
  map_rel_iff' {u v} := by
    change ((pathGraph (d + 1)).adjoinLeaf ⟨d - p, by omega⟩).Adj
      (adjoinLeafPathRevEquiv d u) (adjoinLeafPathRevEquiv d v) ↔
      ((pathGraph (d + 1)).adjoinLeaf ⟨p, by omega⟩).Adj u v
    cases u with
    | none =>
      cases v with
      | none => simp [adjoinLeafPathRevEquiv]
      | some j =>
        simp only [adjoinLeafPathRevEquiv, Equiv.coe_fn_mk,
          SimpleGraph.attachLeaf_adj_none_some, Fin.ext_iff]
        have := j.isLt
        constructor <;> intro h <;> omega
    | some i =>
      cases v with
      | none =>
        simp only [adjoinLeafPathRevEquiv, Equiv.coe_fn_mk,
          SimpleGraph.attachLeaf_adj_some_none, Fin.ext_iff]
        have := i.isLt
        constructor <;> intro h <;> omega
      | some j =>
        simp only [adjoinLeafPathRevEquiv, Equiv.coe_fn_mk,
          SimpleGraph.attachLeaf_adj_some_some, pathGraph_adj]
        have := i.isLt; have := j.isLt
        constructor <;> rintro (h | h) <;> omega

private lemma lapCountLtOne_adjoinLeaf_pathGraph_mod_zero {d p : ℕ} (hd : d % 3 = 2)
    (hp1 : 1 ≤ p) (hpd : p + 1 ≤ d) (hp0 : p % 3 = 0) :
    lapCountLtOne ((pathGraph (d + 1)).adjoinLeaf ⟨p, by omega⟩) = (d + 1) / 3 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 3 * k := ⟨p / 3, by omega⟩
  have hk : 1 ≤ k := by omega
  have hiso := adjoinLeafPathIsoBridgeJoin (d := d) (p := 3 * k) hp1 (by omega)
  rw [Iso.lapCountLtOne_eq hiso]
  have hnz : IsNonzeroEigenvalueOneVertex (pathGraph (3 * k)) ⟨3 * k - 1, by omega⟩ :=
    isNonzeroEigenvalueOneVertex_pathGraph_three_mul_last hk
  rw [lapCountLtOne_bridgeJoin_of_isNonzero (pathGraph (3 * k)) (pathGraph (d - 3 * k + 2))
    ⟨3 * k - 1, by omega⟩ ⟨1, by omega⟩ hnz,
    lapCountLtOne_pathGraph (3 * k), lapCountLtOne_pathGraph (d - 3 * k + 2)]
  omega

/-- **Lemma 3.5 (`lem:wrong-leaf`, lines 448–464)**: if $d \equiv 2 \pmod 3$ and $T$ is obtained
from $P_{d+1}$ by attaching one pendant vertex at $v_p$ with $1 \le p \le d - 1$ and
$p \not\equiv 1 \pmod 3$, then $m_T[0,1) = (d + 1)/3 + 1$. -/
theorem lapCountLtOne_adjoinLeaf_pathGraph_wrong_pos {d p : ℕ} (hd : d % 3 = 2)
    (hp1 : 1 ≤ p) (hpd : p + 1 ≤ d) (hpmod : p % 3 ≠ 1) :
    lapCountLtOne ((pathGraph (d + 1)).adjoinLeaf ⟨p, by omega⟩) = (d + 1) / 3 + 1 := by
  have hcases : p % 3 = 0 ∨ p % 3 = 2 := by omega
  rcases hcases with hp0 | hp2
  · exact lapCountLtOne_adjoinLeaf_pathGraph_mod_zero hd hp1 hpd hp0
  · rw [Iso.lapCountLtOne_eq (adjoinLeafPathRevIso (d := d) (p := p) (by omega))]
    exact lapCountLtOne_adjoinLeaf_pathGraph_mod_zero hd (by omega) (by omega) (by omega)

/-! ### 3. Sufficiency of Theorem 1.4 for Class (i) and Class (ii) (lines 689–726) -/

/-- Every tree in Class (i) (`IsClassOneExtremalTree`) has domination number equal to
$\lceil(d(T)+1)/3\rceil$ (Section 4, lines 692–699). -/
theorem dominationNumber_eq_ceilDivThree_of_isClassOneExtremalTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : IsClassOneExtremalTree T) :
    T.dominationNumber = ceilDivThree T.diam := by
  rw [isClassOneExtremalTree_def] at hT
  obtain ⟨D, mult, hD, hsupp, ⟨e⟩⟩ := hT
  rw [e.dominationNumber_eq]
  exact dominationNumber_attachPendants_pathGraph_eq_ceilDivThree hD hsupp

/-- **Theorem 1.4 Sufficiency, Class (i) (lines 692–701)**: every graph in Class (i)
(`IsClassOneExtremalTree`) is an extremal tree (`IsExtremalLapTree`), i.e., a tree with
$m_T[0,1) = \lceil(d(T)+1)/3\rceil$. -/
theorem isExtremalLapTree_of_isClassOneExtremalTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : IsClassOneExtremalTree T) :
    IsExtremalLapTree T := by
  rw [isClassOneExtremalTree_def] at hT
  obtain ⟨D, mult, hD, hsupp, ⟨e⟩⟩ := hT
  rw [isExtremalLapTree_iff]
  refine ⟨e.isTree_iff.mpr (isTree_attachPendants_pathGraph T.diam mult), ?_⟩
  rw [Iso.lapCountLtOne_eq e]
  exact lapCountLtOne_attachPendants_pathGraph_eq_ceilDivThree hD hsupp

/-- Every Class (ii) base graph `classTwoStarTree k r t hr mult` is a tree. -/
theorem isTree_classTwoStarTree {k r t : ℕ} (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ) :
    (classTwoStarTree k r t hr mult).IsTree :=
  bridgeJoin_isTree (isTree_attachPendants_pathGraph (3 * k) mult)
    (SimpleGraph.isTree_starGraph none) (Sum.inl ⟨3 * r, hr⟩) none

private lemma classTwoStarTree_adj_inl_inl {k r t : ℕ} (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (u v : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) :
    (classTwoStarTree k r t hr mult).Adj (Sum.inl u) (Sum.inl v) ↔
      (attachPendants (pathGraph (3 * k + 1)) mult).Adj u v :=
  bridgeJoin_adj_inl_inl _ _ _ _ u v

private lemma classTwoStarTree_adj_inl_inr {k r t : ℕ} (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (u : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) (w : Option (Fin t)) :
    (classTwoStarTree k r t hr mult).Adj (Sum.inl u) (Sum.inr w) ↔
      u = Sum.inl ⟨3 * r, hr⟩ ∧ w = none :=
  bridgeJoin_adj_inl_inr _ _ _ _ u w

private lemma classTwoStarTree_adj_inr_inl {k r t : ℕ} (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (w : Option (Fin t)) (u : Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) :
    (classTwoStarTree k r t hr mult).Adj (Sum.inr w) (Sum.inl u) ↔
      u = Sum.inl ⟨3 * r, hr⟩ ∧ w = none :=
  (bridgeJoin_adj_inr_inl _ _ _ _ w u).trans and_comm

private lemma classTwoStarTree_adj_inr_inr {k r t : ℕ} (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ) (w z : Option (Fin t)) :
    (classTwoStarTree k r t hr mult).Adj (Sum.inr w) (Sum.inr z) ↔
      (starGraph (none : Option (Fin t))).Adj w z :=
  bridgeJoin_adj_inr_inr _ _ _ _ w z

/-- **Class (ii) diameter computation (Section 4, lines 703–715)**: for $k \ge 2$,
$1 \le r \le k - 1$, and pendant multiplicities `mult` supported only on internal path vertices
($1 \le i \le 3k - 1$), `classTwoStarTree k r t _ mult` has diameter exactly $3k$. -/
theorem diam_classTwoStarTree {k r t : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k) :
    (classTwoStarTree k r t (by omega) mult).diam = 3 * k := by
  let P₀ := attachPendants (pathGraph (3 * k + 1)) mult
  let G := classTwoStarTree k r t (by omega) mult
  have hT : G.IsTree := isTree_classTwoStarTree (by omega) mult
  have hPconn : (pathGraph (3 * k + 1)).Connected :=
    (isTree_pathGraph.mpr (by omega)).connected
  have hP₀conn : P₀.Connected := (connected_attachPendants_iff _ _).mpr hPconn
  have hGconn : G.Connected := hT.connected
  have hinl_le : ∀ u v, G.dist (Sum.inl u) (Sum.inl v) ≤ P₀.dist u v := fun u v ↦ by
    let φ : P₀ →g G :=
      { toFun := Sum.inl
        map_rel' := fun h ↦ (classTwoStarTree_adj_inl_inl (by omega) mult _ _).mpr h }
    obtain ⟨p, hp⟩ := (hP₀conn u v).exists_walk_length_eq_dist
    rw [← hp]
    simpa [φ] using SimpleGraph.dist_le (p.map φ)
  have hstar_to_hub : ∀ w : Option (Fin t),
      G.dist (Sum.inr w) (Sum.inl (Sum.inl ⟨3 * r, by omega⟩)) ≤ 2 := by
    intro w
    have hbridge : G.dist (Sum.inr (none : Option (Fin t)))
        (Sum.inl (Sum.inl ⟨3 * r, by omega⟩)) ≤ 1 :=
      dist_le_one_of_adj ((classTwoStarTree_adj_inr_inl (by omega) mult _ _).mpr ⟨rfl, rfl⟩)
    cases w with
    | none => exact hbridge.trans (by omega)
    | some j =>
      have hj : G.dist (Sum.inr (some j)) (Sum.inr (none : Option (Fin t))) ≤ 1 := by
        refine dist_le_one_of_adj ((classTwoStarTree_adj_inr_inr (by omega) mult _ _).mpr ?_)
        simp [SimpleGraph.starGraph_adj]
      have htri := dist_triangle_of_connected hGconn (Sum.inr (some j))
        (Sum.inr none) (Sum.inl (Sum.inl ⟨3 * r, by omega⟩))
      omega
  have hhub_to_cat : ∀ u,
      P₀.dist u (Sum.inl ⟨3 * r, by omega⟩) ≤ 3 * k - 2 := by
    intro u
    cases u with
    | inl i =>
      have h1 : P₀.dist (Sum.inl i) (Sum.inl ⟨3 * r, by omega⟩) ≤
          (i.val - 3 * r) + (3 * r - i.val) :=
        (attachPendants_dist_inl_inl_le _ mult i ⟨3 * r, by omega⟩
          (hPconn i ⟨3 * r, by omega⟩)).trans (pathGraph_dist_le _ i ⟨3 * r, by omega⟩)
      have hi := i.isLt
      omega
    | inr p =>
      have h1 := dist_triangle_of_connected hP₀conn (Sum.inr p) (Sum.inl p.1)
        (Sum.inl ⟨3 * r, by omega⟩)
      have h2 : P₀.dist (Sum.inr p) (Sum.inl p.1) ≤ 1 :=
        dist_le_one_of_adj (((attachPendants_adj_inl_inr _ _ p.1 p).mpr rfl).symm)
      have h3 : P₀.dist (Sum.inl p.1) (Sum.inl ⟨3 * r, by omega⟩) ≤
          (p.1.val - 3 * r) + (3 * r - p.1.val) :=
        (attachPendants_dist_inl_inl_le _ mult p.1 ⟨3 * r, by omega⟩
          (hPconn p.1 ⟨3 * r, by omega⟩)).trans (pathGraph_dist_le _ p.1 ⟨3 * r, by omega⟩)
      have hp := hsupp p.1 (by have := p.2.isLt; omega)
      omega
  have hle : ∀ x y, G.dist x y ≤ 3 * k := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        exact (hinl_le u v).trans (attachPendants_pathGraph_dist_le hsupp u v)
      | inr w =>
        have htri := dist_triangle_of_connected hGconn (Sum.inl u)
          (Sum.inl (Sum.inl ⟨3 * r, by omega⟩)) (Sum.inr w)
        have h1 := (hinl_le u (Sum.inl ⟨3 * r, by omega⟩)).trans (hhub_to_cat u)
        have h2 := hstar_to_hub w
        rw [SimpleGraph.dist_comm] at h2
        omega
    | inr w =>
      cases y with
      | inl u =>
        rw [SimpleGraph.dist_comm]
        have htri := dist_triangle_of_connected hGconn (Sum.inl u)
          (Sum.inl (Sum.inl ⟨3 * r, by omega⟩)) (Sum.inr w)
        have h1 := (hinl_le u (Sum.inl ⟨3 * r, by omega⟩)).trans (hhub_to_cat u)
        have h2 := hstar_to_hub w
        rw [SimpleGraph.dist_comm] at h2
        omega
      | inr z =>
        have htri := dist_triangle_of_connected hGconn (Sum.inr w) (Sum.inr none) (Sum.inr z)
        have hw : G.dist (Sum.inr w) (Sum.inr (none : Option (Fin t))) ≤ 1 := by
          cases w with
          | none => simp
          | some j =>
            refine dist_le_one_of_adj ((classTwoStarTree_adj_inr_inr (by omega) mult _ _).mpr ?_)
            simp [SimpleGraph.starGraph_adj]
        have hz : G.dist (Sum.inr (none : Option (Fin t))) (Sum.inr z) ≤ 1 := by
          cases z with
          | none => simp
          | some j =>
            refine dist_le_one_of_adj ((classTwoStarTree_adj_inr_inr (by omega) mult _ _).mpr ?_)
            simp [SimpleGraph.starGraph_adj]
        omega
  refine diam_eq_of_bounds hGconn hle
    (u₀ := Sum.inl (Sum.inl ⟨0, by omega⟩)) (v₀ := Sum.inl (Sum.inl ⟨3 * k, by omega⟩)) ?_
  let f : ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) → ℤ :=
    Sum.elim (Sum.elim (fun i ↦ (i.val : ℤ)) (fun p ↦ (p.1.val : ℤ))) (fun _ ↦ (3 * r : ℤ))
  have hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1 := by
    intro x y hxy
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        rw [classTwoStarTree_adj_inl_inl] at hxy
        rw [attachPendants_def] at hxy
        cases u with
        | inl i =>
          cases v with
          | inl j =>
            dsimp only at hxy
            rw [pathGraph_adj] at hxy
            dsimp [f]
            rcases hxy with h | h <;> rw [abs_le] <;> omega
          | inr p =>
            dsimp only at hxy; subst hxy; simp [f]
        | inr p =>
          cases v with
          | inl j =>
            dsimp only at hxy; subst hxy; simp [f]
          | inr q => exact False.elim hxy
      | inr w =>
        rw [classTwoStarTree_adj_inl_inr] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        simp [f]
    | inr w =>
      cases y with
      | inl u =>
        rw [classTwoStarTree_adj_inr_inl] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        simp [f]
      | inr z =>
        simp [f]
  have hlow := abs_sub_le_dist_of_lipschitz f hf
    (hGconn (Sum.inl (Sum.inl ⟨0, by omega⟩)) (Sum.inl (Sum.inl ⟨3 * k, by omega⟩)))
  have hval : |f (Sum.inl (Sum.inl ⟨0, by omega⟩)) - f (Sum.inl (Sum.inl ⟨3 * k, by omega⟩))| =
      (3 * k : ℤ) := by
    simp [f]
  omega

/-- **Class (ii) domination number (Section 4, lines 717–724)**: for $k \ge 2$,
$1 \le r \le k - 1$, and `mult` supported on
$\{v_1, v_4, \ldots, v_{3r-2}\} \cup \{v_{3r+2}, v_{3r+5}, \ldots, v_{3k-1}\}$,
`classTwoStarTree k r t _ mult` has domination number exactly $k + 1 = \lceil(3k+1)/3\rceil$. -/
theorem dominationNumber_classTwoStarTree {k r t : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 →
      (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
        (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)) :
    (classTwoStarTree k r t (by omega) mult).dominationNumber = k + 1 := by
  classical
  let G := classTwoStarTree k r t (by omega) mult
  have hT : G.IsTree := isTree_classTwoStarTree (by omega) mult
  have hsupp_int : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k := by
    intro i hi
    rcases hsupp i hi with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have hdiam : G.diam = 3 * k := diam_classTwoStarTree hk hr1 hrk mult hsupp_int
  have hlow : k + 1 ≤ G.dominationNumber := by
    have h := ceilDivThree_diam_le_dominationNumber hT
    rw [hdiam, ceilDivThree_def] at h
    omega
  let leftEmb : Fin r ↪ Fin (3 * k + 1) :=
    ⟨fun j ↦ ⟨3 * j.val + 1, by omega⟩, fun a b hab ↦ Fin.ext <| by
      have hval := congrArg Fin.val hab
      dsimp only at hval
      omega⟩
  let rightEmb : Fin (k - r) ↪ Fin (3 * k + 1) :=
    ⟨fun j ↦ ⟨3 * r + 3 * j.val + 2, by omega⟩, fun a b hab ↦ Fin.ext <| by
      have hval := congrArg Fin.val hab
      dsimp only at hval
      omega⟩
  let Dleft : Finset (Fin (3 * k + 1)) := Finset.univ.map leftEmb
  let Dright : Finset (Fin (3 * k + 1)) := Finset.univ.map rightEmb
  have hdisj : Disjoint Dleft Dright := by
    rw [Finset.disjoint_left]
    intro i hiL hiR
    simp only [Dleft, Dright, Finset.mem_map, Finset.mem_univ, true_and, leftEmb, rightEmb]
      at hiL hiR
    obtain ⟨a, ha⟩ := hiL
    obtain ⟨b, hb⟩ := hiR
    have h1 : (3 * a.val + 1 : ℕ) = i.val := congrArg Fin.val ha
    have h2 : (3 * r + 3 * b.val + 2 : ℕ) = i.val := congrArg Fin.val hb
    have ha_lt : a.val < r := a.isLt
    omega
  let Dpath : Finset (Fin (3 * k + 1)) := Dleft ∪ Dright
  let toPathEmb : Fin (3 * k + 1) ↪
      ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) :=
    ⟨fun i ↦ Sum.inl (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩
  let D : Finset ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) :=
    insert (Sum.inr none) (Dpath.map toPathEmb)
  have hDcard : D.card = k + 1 := by
    have hnotmem : (Sum.inr none : _ ⊕ Option (Fin t)) ∉ Dpath.map toPathEmb := by
      simp [toPathEmb]
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map,
      Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hmem_Dleft : ∀ i : Fin (3 * k + 1),
      1 ≤ i.val → i.val ≤ 3 * r - 2 → i.val % 3 = 1 → i ∈ Dpath := fun i h1 h2 h3 ↦ by
    apply Finset.mem_union_left
    simp only [Dleft, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨⟨(i.val - 1) / 3, by omega⟩, ?_⟩
    apply Fin.ext
    change 3 * ((i.val - 1) / 3) + 1 = i.val
    omega
  have hmem_Dright : ∀ i : Fin (3 * k + 1),
      3 * r + 2 ≤ i.val → i.val ≤ 3 * k - 1 → i.val % 3 = 2 → i ∈ Dpath := fun i h1 h2 h3 ↦ by
    apply Finset.mem_union_right
    simp only [Dright, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨⟨(i.val - 3 * r - 2) / 3, by omega⟩, ?_⟩
    apply Fin.ext
    change 3 * r + 3 * ((i.val - 3 * r - 2) / 3) + 2 = i.val
    omega
  have hmem_D_path : ∀ i : Fin (3 * k + 1), i ∈ Dpath →
      (Sum.inl (Sum.inl i) :
        (Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) ∈ (D : Set _) :=
    fun i hi ↦ by
      simp only [D, Finset.mem_coe, Finset.mem_insert, Finset.mem_map, toPathEmb]
      right; exact ⟨i, hi, rfl⟩
  have hDdom : G.IsDominatingSet (D : Set _) := by
    rw [isDominatingSet_iff]
    intro v hv
    cases v with
    | inr w =>
      cases w with
      | none => exact False.elim (hv (by simp [D]))
      | some j =>
        refine ⟨Sum.inr none, by simp [D], ?_⟩
        rw [classTwoStarTree_adj_inr_inr]
        simp [SimpleGraph.starGraph_adj]
    | inl u =>
      cases u with
      | inr p =>
        have hne : mult p.1 ≠ 0 := by have := p.2.isLt; omega
        have hpD : p.1 ∈ Dpath := by
          rcases hsupp p.1 hne with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact hmem_Dleft p.1 h1 h2 h3
          · exact hmem_Dright p.1 h1 h2 h3
        refine ⟨Sum.inl (Sum.inl p.1), hmem_D_path p.1 hpD, ?_⟩
        rw [classTwoStarTree_adj_inl_inl]
        exact ((attachPendants_adj_inl_inr _ _ p.1 p).mpr rfl).symm
      | inl i =>
        by_cases hlt : i.val < 3 * r
        · have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
          rcases hmod with hm0 | hm1 | hm2
          · let j : Fin (3 * k + 1) := ⟨i.val + 1, by omega⟩
            have hjD : j ∈ Dpath := hmem_Dleft j (by dsimp [j]; omega) (by dsimp [j]; omega)
              (by dsimp [j]; omega)
            refine ⟨Sum.inl (Sum.inl j), hmem_D_path j hjD, ?_⟩
            rw [classTwoStarTree_adj_inl_inl, attachPendants_adj_inl_inl,
              pathGraph_adj]
            left; rfl
          · exact False.elim (hv (hmem_D_path i (hmem_Dleft i (by omega) (by omega) hm1)))
          · let j : Fin (3 * k + 1) := ⟨i.val - 1, by omega⟩
            have hjD : j ∈ Dpath := hmem_Dleft j (by dsimp [j]; omega) (by dsimp [j]; omega)
              (by dsimp [j]; omega)
            refine ⟨Sum.inl (Sum.inl j), hmem_D_path j hjD, ?_⟩
            rw [classTwoStarTree_adj_inl_inl, attachPendants_adj_inl_inl,
              pathGraph_adj]
            right; dsimp [j]; omega
        · by_cases heq : i.val = 3 * r
          · refine ⟨Sum.inr none, by simp [D], ?_⟩
            rw [classTwoStarTree_adj_inl_inr]
            exact ⟨congrArg Sum.inl (Fin.ext heq), rfl⟩
          · have hgt : 3 * r < i.val := by omega
            have hi_le : i.val ≤ 3 * k := by have := i.isLt; omega
            have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
            rcases hmod with hm0 | hm1 | hm2
            · let j : Fin (3 * k + 1) := ⟨i.val - 1, by omega⟩
              have hjD : j ∈ Dpath := hmem_Dright j (by dsimp [j]; omega) (by dsimp [j]; omega)
                (by dsimp [j]; omega)
              refine ⟨Sum.inl (Sum.inl j), hmem_D_path j hjD, ?_⟩
              rw [classTwoStarTree_adj_inl_inl, attachPendants_adj_inl_inl,
                pathGraph_adj]
              right; dsimp [j]; omega
            · let j : Fin (3 * k + 1) := ⟨i.val + 1, by omega⟩
              have hjD : j ∈ Dpath := hmem_Dright j (by dsimp [j]; omega) (by dsimp [j]; omega)
                (by dsimp [j]; omega)
              refine ⟨Sum.inl (Sum.inl j), hmem_D_path j hjD, ?_⟩
              rw [classTwoStarTree_adj_inl_inl, attachPendants_adj_inl_inl,
                pathGraph_adj]
              left; rfl
            · exact False.elim (hv (hmem_D_path i (hmem_Dright i (by omega) (by omega) hm2)))
  have hup : G.dominationNumber ≤ k + 1 :=
    (SimpleGraph.dominationNumber_le_of_isDominatingSet hDdom).trans_eq hDcard
  exact le_antisymm hup hlow

/-- **Class (ii) spectral count (Section 4, line 725)**: `classTwoStarTree k r t _ mult` satisfies
$m_T[0,1) = k + 1 = \lceil(3k+1)/3\rceil$. -/
theorem lapCountLtOne_classTwoStarTree {k r t : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1)
    (mult : Fin (3 * k + 1) → ℕ)
    (hsupp : ∀ i : Fin (3 * k + 1), mult i ≠ 0 →
      (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
        (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)) :
    lapCountLtOne (classTwoStarTree k r t (by omega) mult) = k + 1 := by
  have hT := isTree_classTwoStarTree (k := k) (r := r) (t := t) (by omega) mult
  have hsupp_int : ∀ i : Fin (3 * k + 1), mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 3 * k := by
    intro i hi; rcases hsupp i hi with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have hdiam := diam_classTwoStarTree (t := t) hk hr1 hrk mult hsupp_int
  have hlow : k + 1 ≤ lapCountLtOne (classTwoStarTree k r t (by omega) mult) := by
    have h := ceilDivThree_diam_le_lapCountLtOne hT
    rw [hdiam, ceilDivThree_def] at h
    omega
  have hup : lapCountLtOne (classTwoStarTree k r t (by omega) mult) ≤ k + 1 := by
    calc lapCountLtOne (classTwoStarTree k r t (by omega) mult)
        ≤ (classTwoStarTree k r t (by omega) mult).dominationNumber :=
          lapCountLtOne_le_dominationNumber _
      _ = k + 1 := dominationNumber_classTwoStarTree hk hr1 hrk mult hsupp
  exact le_antisymm hup hlow

/-- Every tree in Class (ii) (`IsClassTwoExtremalTree`) has domination number equal to
$\lceil(d(T)+1)/3\rceil$ (Section 4, lines 717–724). -/
theorem dominationNumber_eq_ceilDivThree_of_isClassTwoExtremalTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : IsClassTwoExtremalTree T) :
    T.dominationNumber = ceilDivThree T.diam := by
  rw [isClassTwoExtremalTree_def] at hT
  obtain ⟨k, r, t, hk, hrk, mult, hr1, _, hdiam, hsupp, ⟨e⟩⟩ := hT
  rw [e.dominationNumber_eq, dominationNumber_classTwoStarTree hk hr1 hrk mult hsupp,
    hdiam, ceilDivThree_def]
  omega

/-- **Theorem 1.4 Sufficiency, Class (ii) (lines 703–726)**: every graph in Class (ii)
(`IsClassTwoExtremalTree`) is an extremal tree (`IsExtremalLapTree`), i.e., a tree with
$m_T[0,1) = \lceil(d(T)+1)/3\rceil$. -/
theorem isExtremalLapTree_of_isClassTwoExtremalTree {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : IsClassTwoExtremalTree T) :
    IsExtremalLapTree T := by
  rw [isClassTwoExtremalTree_def] at hT
  obtain ⟨k, r, t, hk, hrk, mult, hr1, _, hdiam, hsupp, ⟨e⟩⟩ := hT
  rw [isExtremalLapTree_iff]
  refine ⟨e.isTree_iff.mpr (isTree_classTwoStarTree (by omega) mult), ?_⟩
  rw [Iso.lapCountLtOne_eq e, lapCountLtOne_classTwoStarTree hk hr1 hrk mult hsupp,
    hdiam, ceilDivThree_def]
  omega

/-- **Theorem 1.4 Sufficiency (combined, lines 690–726)**: every graph belonging to Class (i) or
Class (ii) is an extremal tree (`IsExtremalLapTree`). -/
theorem isExtremalLapTree_of_isClassOne_or_isClassTwo {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : IsClassOneExtremalTree T ∨ IsClassTwoExtremalTree T) :
    IsExtremalLapTree T := by
  rcases hT with h1 | h2
  · exact isExtremalLapTree_of_isClassOneExtremalTree h1
  · exact isExtremalLapTree_of_isClassTwoExtremalTree h2

/-! ### 4. Unconditional Non-Degenerate Joint Witnesses -/

/-- Unconditional non-degenerate Class (i) witness: attaching a pendant leaf at vertex `1` of
$P_5$ yields a $6$-vertex non-path tree of diameter $4$ in Class (i) that satisfies
`IsExtremalLapTree` with $\gamma(T) = m_T[0,1) = 2$. -/
theorem witness_isClassOneExtremalTree :
    let mult : Fin 5 → ℕ := fun i ↦ if i.val = 1 then 1 else 0
    let T := attachPendants (pathGraph 5) mult
    T.IsTree ∧ T.diam = 4 ∧ IsClassOneExtremalTree T ∧ IsExtremalLapTree T ∧
      T.dominationNumber = 2 ∧ lapCountLtOne T = 2 ∧
      Fintype.card (Fin 5 ⊕ Σ i : Fin 5, Fin (mult i)) = 6 := by
  intro mult T
  have htree : T.IsTree := isTree_attachPendants_pathGraph 4 mult
  have hsupp_int : ∀ i : Fin 5, mult i ≠ 0 → 1 ≤ i.val ∧ i.val + 1 ≤ 4 := by
    intro i hi
    have h1 : i.val = 1 := by
      by_contra hne
      exact hi (by simp [mult, hne])
    omega
  have hdiam : T.diam = 4 := diam_attachPendants_pathGraph hsupp_int
  have hD : (pathGraph 5).IsMinDominatingSet (admissibleSetD1 1 1) :=
    isMinDominatingSet_admissibleSetD1 (k := 1) (s := 1) le_rfl le_rfl
  have hclass1 : IsClassOneExtremalTree T := by
    rw [isClassOneExtremalTree_def]
    have h : ∀ (m : ℕ) (_hm : 4 = m),
        ∃ (D : Finset (Fin (m + 1))) (mult' : Fin (m + 1) → ℕ),
          (pathGraph (m + 1)).IsMinDominatingSet D ∧
            (∀ i : Fin (m + 1), mult' i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ m) ∧
            Nonempty (T ≃g attachPendants (pathGraph (m + 1)) mult') := by
      rintro _ rfl
      refine ⟨admissibleSetD1 1 1, mult, hD, ?_, ⟨SimpleGraph.Iso.refl⟩⟩
      intro i hi
      have h1 : i.val = 1 := by
        by_contra hne
        exact hi (by simp [mult, hne])
      refine ⟨?_, by omega, by omega⟩
      rw [mem_admissibleSetD1]
      omega
    exact h T.diam hdiam.symm
  have hext : IsExtremalLapTree T := isExtremalLapTree_of_isClassOneExtremalTree hclass1
  have hdom : T.dominationNumber = 2 := by
    rw [dominationNumber_eq_ceilDivThree_of_isClassOneExtremalTree hclass1, hdiam, ceilDivThree_def]
  have hlap : lapCountLtOne T = 2 := by
    rw [((isExtremalLapTree_iff T).mp hext).2, hdiam, ceilDivThree_def]
  have hcard : Fintype.card (Fin 5 ⊕ Σ i : Fin 5, Fin (mult i)) = 6 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, mult]
    decide
  exact ⟨htree, hdiam, hclass1, hext, hdom, hlap, hcard⟩

/-- Unconditional non-degenerate Class (ii) witness: `classTwoStarTree 2 1 1 _ (fun _ ↦ 0)` is a
$9$-vertex tree of diameter $6$ in Class (ii) that satisfies `IsExtremalLapTree` with
$\gamma(T) = m_T[0,1) = 3$. -/
theorem witness_isClassTwoExtremalTree :
    let T := classTwoStarTree 2 1 1 (by omega) (fun _ ↦ 0)
    T.IsTree ∧ T.diam = 6 ∧ IsClassTwoExtremalTree T ∧ IsExtremalLapTree T ∧
      T.dominationNumber = 3 ∧ lapCountLtOne T = 3 ∧
      Fintype.card ((Fin 7 ⊕ Σ _ : Fin 7, Fin 0) ⊕ Option (Fin 1)) = 9 := by
  intro T
  have htree : T.IsTree := isTree_classTwoStarTree (by omega) (fun _ ↦ 0)
  have hdiam : T.diam = 6 := diam_classTwoStarTree (k := 2) (r := 1) (t := 1)
    le_rfl le_rfl le_rfl (fun _ ↦ 0) (fun _ h ↦ False.elim (h rfl))
  have hclass2 : IsClassTwoExtremalTree T := by
    rw [isClassTwoExtremalTree_def]
    exact ⟨2, 1, 1, le_rfl, le_rfl, fun _ ↦ 0, le_rfl, le_rfl, hdiam,
      fun _ h ↦ False.elim (h rfl), ⟨SimpleGraph.Iso.refl⟩⟩
  have hext : IsExtremalLapTree T := isExtremalLapTree_of_isClassTwoExtremalTree hclass2
  have hdom : T.dominationNumber = 3 := by
    rw [dominationNumber_eq_ceilDivThree_of_isClassTwoExtremalTree hclass2, hdiam, ceilDivThree_def]
  have hlap : lapCountLtOne T = 3 := by
    rw [((isExtremalLapTree_iff T).mp hext).2, hdiam, ceilDivThree_def]
  have hcard : Fintype.card ((Fin 7 ⊕ Σ _ : Fin 7, Fin 0) ⊕ Option (Fin 1)) = 9 := by
    simp
  exact ⟨htree, hdiam, hclass2, hext, hdom, hlap, hcard⟩

end Papers.arxiv_2610_06899
