module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franklin Ashworth, Oliver Clarke, Jeffrey
   Giansiracusa, Jackson Jones, Julio Quijas-Aceves, Yue Ren, "The phylogenetic rank of a
   graph", arXiv:2609.19372v1, https://arxiv.org/abs/2609.19372. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19372.CycleAndBipartite
public import Papers.arxiv_2609_19372.LapCompatibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete High-Rank Graphs, Non-Hereditariness, Pachter–Sturmfels Disproof, and Density

Formalization of Sections 6 and 7 of `arXiv:2609.19372v1` under standard Lean axioms:
- **Example 6.1**: 8-vertex rank-5 graphs (`rankFiveGraphOneFig`, `rankFiveGraphTwo`) and the
  literal-text 14-edge erratum graph `rankFiveGraphOneText` (rank `4`).
- **Example 6.2**: `spokedSixCycleGraph` (`phylogeneticRank = 2`, 2-tree embedding
  `spokedSixCycleTreeEmbedding`) and its induced 6-cycle of rank `3`.
- **Conjecture 6.3 & Example 6.4**: `PachterSturmfelsProperty`, `pachterSturmfelsProperty_one`,
  `psCounterexampleGraph` (`phylogeneticRank = 3`), rank-2 proof on all 6-point subspaces, and
  disproof `not_forall_pachterSturmfelsProperty_two`.
- **Section 7**: `phylogeneticDensity`, bounds `[0, 1)`, and `PhylogeneticDensityConjecture`.
-/

public section

namespace Papers.arxiv_2609_19372

/-! ### 0. Reusable Finite-Graph and Caterpillar Metric-Tree Helpers -/

section Helpers

private lemma graph_connected_and_dist_of_dval {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (dval : Fin n → Fin n → ℕ) (h0 : ∀ a : Fin n, dval a a = 0)
    (hzero : ∀ a b : Fin n, dval a b = 0 → a = b)
    (hnext : ∀ a b : Fin n, a ≠ b → ∃ w : Fin n, G.Adj a w ∧ dval w b + 1 = dval a b)
    (hstep : ∀ x y z : Fin n, G.Adj x y → dval x z ≤ dval y z + 1) :
    G.Connected ∧ ∀ u v : Fin n, G.dist u v = dval u v := by
  have hex : ∀ (k : ℕ) (a b : Fin n), dval a b = k → ∃ p : G.Walk a b, p.length = k := by
    intro k; induction k with
    | zero => intro a b hk; obtain rfl := hzero a b hk; exact ⟨.nil, rfl⟩
    | succ k ih =>
      intro a b hk
      have hab : a ≠ b := fun h ↦ by subst h; rw [h0 a] at hk; exact Nat.zero_ne_add_one k hk
      obtain ⟨w, haw, hw⟩ := hnext a b hab; obtain ⟨p, hp⟩ := ih w b (by omega)
      exact ⟨.cons haw p, by simp [hp]⟩
  have hc : G.Connected :=
    { nonempty := ⟨⟨0, hn⟩⟩, preconnected := fun u v ↦ ⟨(hex _ u v rfl).choose⟩ }
  refine ⟨hc, fun u v ↦ ?_⟩; obtain ⟨p, hp⟩ := hex (dval u v) u v rfl
  suffices hw : ∀ {a b : Fin n} (q : G.Walk a b), dval a b ≤ q.length from le_antisymm
    ((SimpleGraph.dist_le p).trans_eq hp)
    ((hw (hc.geodesicWalk u v)).trans_eq (hc.geodesicWalk_length u v))
  intro a b q; induction q with
  | nil => simp [h0]
  | @cons x y z hxy _ _ => have := hstep x y z hxy; simp only [SimpleGraph.Walk.length_cons]; omega

private def graphDist2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then 1 else 2
private def graphDist3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then 1
  else if ∃ w : Fin n, G.Adj u w ∧ G.Adj w v then 2 else 3

private lemma le_phylogeneticRank_of_pathMaps {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (dval : Fin n → Fin n → ℕ) (hd : ∀ u v : Fin n, G.dist u v = dval u v)
    (bases : Fin r → Fin n) (hcov : ∀ u v : Fin n, u ≠ v → ∃ i : Fin r, dval u v ≤
      max (dval (bases i) u) (dval (bases i) v) - min (dval (bases i) u) (dval (bases i) v)) :
    phylogeneticRank G hG ≤ r := by
  refine phylogeneticRank_le_of_nonempty ⟨TreeEmbedding.ofCoordMaps G hG r
    (fun i ↦ pathMapTree G hG (bases i)) (fun i u ↦ pathMap G hG (bases i) u)
    (fun i u v ↦ dist_pathMap_le G hG (bases i) u v) fun u v huv ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov u v huv; refine ⟨i, ?_⟩
  rw [dist_pathMap, hd u v, hd (bases i) u, hd (bases i) v]
  rcases le_total (dval (bases i) u) (dval (bases i) v) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle)), neg_sub, ← Nat.cast_sub hle]
    exact_mod_cast hi
  · rw [max_eq_left hle, min_eq_right hle] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), ← Nat.cast_sub hle]
    exact_mod_cast hi

private def pairCompat {n : ℕ} (dval : Fin n → Fin n → ℕ) (p q : Fin n × Fin n) : Bool :=
  decide (dval p.1 p.2 + dval q.1 q.2 ≤
    max (dval p.1 q.1 + dval p.2 q.2) (dval p.1 q.2 + dval p.2 q.1))
private def bool6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5
private def bool7 (b0 b1 b2 b3 b4 b5 b6 : Bool) : Fin 7 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6

private lemma pairCompat_of_same_coord {n m r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (dval : Fin n → Fin n → ℕ) (hd : ∀ u v : Fin n, G.dist u v = dval u v)
    (ι : TreeEmbedding G hG (phylogeneticRank G hG)) (hle : phylogeneticRank G hG ≤ r)
    (pairs : Fin m → Fin n × Fin n) (hne : ∀ i : Fin m, (pairs i).1 ≠ (pairs i).2) {i j : Fin m}
    (heq : Fin.castLE hle (ι.exists_coord_dist_eq (Or.inl (hne i))).choose =
      Fin.castLE hle (ι.exists_coord_dist_eq (Or.inl (hne j))).choose) :
    pairCompat dval (pairs i) (pairs j) = true := by
  set idx := (ι.exists_coord_dist_eq (Or.inl (hne i))).choose
  have h1 := (ι.exists_coord_dist_eq (Or.inl (hne i))).choose_spec
  have h2 := (ι.exists_coord_dist_eq (Or.inl (hne j))).choose_spec
  rw [← Fin.castLE_injective hle heq] at h2
  have h4 := Metric.satisfiesFourPointCondition_iff.mp
    (Metric.IsRealTree.satisfiesFourPointCondition (ι.tree idx).Point)
    (ι (pairs i).1 idx) (ι (pairs i).2 idx) (ι (pairs j).1 idx) (ι (pairs j).2 idx)
  rw [h1, h2, dist_comm (ι (pairs j).1 idx) (ι (pairs i).2 idx)] at h4
  have h4' := h4.trans (max_le_max
    (add_le_add (ι.dist_coord_le idx (pairs i).1 (pairs j).1)
      (ι.dist_coord_le idx (pairs i).2 (pairs j).2))
    (add_le_add (ι.dist_coord_le idx (pairs i).1 (pairs j).2)
      (ι.dist_coord_le idx (pairs i).2 (pairs j).1)))
  change (G.dist (pairs i).1 (pairs i).2 : ℝ) + (G.dist (pairs j).1 (pairs j).2 : ℝ) ≤
    max ((G.dist (pairs i).1 (pairs j).1 : ℝ) + (G.dist (pairs i).2 (pairs j).2 : ℝ))
      ((G.dist (pairs i).1 (pairs j).2 : ℝ) + (G.dist (pairs i).2 (pairs j).1 : ℝ)) at h4'
  rw [hd, hd, hd, hd, hd, hd] at h4'; exact decide_eq_true (by exact_mod_cast h4')

private lemma five_le_rank_of_k4_and_two_choices {n m t : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (dval : Fin n → Fin n → ℕ) (hd : ∀ u v : Fin n, G.dist u v = dval u v)
    (laps : Fin m → Fin n × Fin n) (hlap : ∀ i : Fin m, (laps i).1 ≠ (laps i).2)
    (k4 : Fin 4 → Fin m)
    (hk4 : ∀ a b : Fin 4, a ≠ b → pairCompat dval (laps (k4 a)) (laps (k4 b)) = false)
    (rem : Fin t → Fin m) (opt : Fin t → Bool → Fin 4)
    (hopt : ∀ (s : Fin t) (x : Fin 4),
      pairCompat dval (laps (rem s)) (laps (k4 x)) = true → x = opt s false ∨ x = opt s true)
    (badPairs : List (Fin t × Fin t))
    (hbad : ∀ p ∈ badPairs, pairCompat dval (laps (rem p.1)) (laps (rem p.2)) = false)
    (hunsat : ∀ b : Fin t → Bool, ∃ p ∈ badPairs, opt p.1 (b p.1) = opt p.2 (b p.2)) :
    5 ≤ phylogeneticRank G hG := by
  by_contra! hlt; have hle : phylogeneticRank G hG ≤ 4 := by omega
  obtain ⟨ι⟩ := exists_treeEmbedding_rank G hG
  let c : Fin m → Fin 4 := fun i ↦ Fin.castLE hle (ι.exists_coord_dist_eq (Or.inl (hlap i))).choose
  have hc : ∀ i j : Fin m, c i = c j → pairCompat dval (laps i) (laps j) = true :=
    fun i j hij ↦ pairCompat_of_same_coord hG dval hd ι hle laps hlap hij
  have hinj : Function.Injective (fun a : Fin 4 ↦ c (k4 a)) := fun a b hab ↦ by
    by_contra hne; exact Bool.false_ne_true ((hk4 a b hne).symm.trans (hc (k4 a) (k4 b) hab))
  let e : Fin 4 ≃ Fin 4 :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  let c' : Fin m → Fin 4 := fun i ↦ e.symm (c i)
  have hc' : ∀ i j : Fin m, c' i = c' j → pairCompat dval (laps i) (laps j) = true :=
    fun i j hij ↦ hc i j (e.symm.injective hij)
  have hchoice : ∀ s : Fin t, ∃ b : Bool, c' (rem s) = opt s b := fun s ↦
    (hopt s (c' (rem s)) (hc' (rem s) (k4 (c' (rem s))) (e.symm_apply_apply _).symm)).elim
      (fun h0 ↦ ⟨false, h0⟩) (fun h1 ↦ ⟨true, h1⟩)
  choose b hb using hchoice; obtain ⟨p, hp, heq⟩ := hunsat b; rw [← hb p.1, ← hb p.2] at heq
  exact Bool.false_ne_true ((hbad p hp).symm.trans (hc' (rem p.1) (rem p.2) heq))

private def natCaterpillarDist {n : ℕ} (pos hair : Fin n → ℕ) (u v : Fin n) : ℕ :=
  if u = v then 0 else (max (pos u) (pos v) - min (pos u) (pos v)) + hair u + hair v

private noncomputable def caterpillarHalfTreeEmbedding {V : Type*} {n k : ℕ}
    [instV : PseudoMetricSpace V] [Finite V] (val : V → Fin n) (hval : Function.Injective val)
    (dval : Fin n → Fin n → ℕ) (hd : ∀ x y : V, dist x y = (dval (val x) (val y) : ℝ))
    (p h : Fin k → Fin n → ℕ) (hlip : ∀ (i : Fin k) (x y : V),
      natCaterpillarDist (p i) (h i) (val x) (val y) ≤ 2 * dval (val x) (val y))
    (hatt : ∀ x y : V, val x ≠ val y →
      ∃ i : Fin k, 2 * dval (val x) (val y) ≤ natCaterpillarDist (p i) (h i) (val x) (val y)) :
    MetricTreeEmbedding V k := by
  classical
  have hreal : ∀ i : Fin k, ∃ (T : FinMetricTree) (φ : V → T.Point), ∀ x y : V,
      dist (φ x) (φ y) = (natCaterpillarDist (p i) (h i) (val x) (val y) : ℝ) / 2 := by
    intro i; let dN := natCaterpillarDist (p i) (h i)
    have hcomm : ∀ a b : Fin n, dN a b = dN b a := fun a b ↦ by
      by_cases hab : a = b; · subst hab; rfl
      · simp only [dN, natCaterpillarDist, hab, Ne.symm hab, ↓reduceIte, max_comm, min_comm]; omega
    have htri : ∀ a b c : Fin n, dN a c ≤ dN a b + dN b c := fun a b c ↦ by
      by_cases hac : a = c; · subst hac; simp [dN, natCaterpillarDist]
      by_cases hab : a = b; · subst hab; simp [dN, natCaterpillarDist]
      by_cases hbc : b = c; · subst hbc; simp [dN, natCaterpillarDist]
      simp only [dN, natCaterpillarDist, hac, hab, hbc, ↓reduceIte]; omega
    have h4N : ∀ {a b c d : Fin n}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        dN a b + dN c d ≤ max (dN a c + dN b d) (dN a d + dN c b) := fun hab hac had hbc hbd hcd ↦
      by simp only [dN, natCaterpillarDist, hab, hcd, hac, hbd, had, hbc.symm, ↓reduceIte]; omega
    let instPM : PseudoMetricSpace V :=
      { dist := fun x y ↦ (dN (val x) (val y) : ℝ) / 2
        dist_self := fun x ↦ by simp [dN, natCaterpillarDist]
        dist_comm := fun x y ↦ by rw [hcomm]
        dist_triangle := fun x y z ↦ by linarith [show (dN (val x) (val z) : ℝ) ≤
          (dN (val x) (val y) : ℝ) + (dN (val y) (val z) : ℝ) by exact_mod_cast htri _ _ _] }
    have toH : ∀ {a b c d e f : ℕ}, a + b ≤ max (c + d) (e + f) → (a : ℝ) / 2 + (b : ℝ) / 2 ≤
        max ((c : ℝ) / 2 + (d : ℝ) / 2) ((e : ℝ) / 2 + (f : ℝ) / 2) := fun {a b c d e f} hle ↦
      (le_max_iff.mp hle).elim
        (fun h1 ↦ le_max_of_le_left (by linarith [show (a : ℝ) + b ≤ c + d by exact_mod_cast h1]))
        (fun h2 ↦ le_max_of_le_right (by linarith [show (a : ℝ) + b ≤ e + f by exact_mod_cast h2]))
    have h4 : @Metric.SatisfiesFourPointCondition V instPM := by
      rw [@Metric.satisfiesFourPointCondition_iff_distinct V instPM]
      intro s t u v hst hsu hsv htu htv huv
      have hc : ∀ x y : V, @Dist.dist V instPM.toDist x y = (dN (val x) (val y) : ℝ) / 2 :=
        fun _ _ ↦ rfl
      simp only [hc]; refine ⟨toH (h4N (hval.ne hst) (hval.ne hsu) (hval.ne hsv) (hval.ne htu)
        (hval.ne htv) (hval.ne huv)), ?_, ?_⟩
      · rw [hcomm (val u) (val t)]; exact toH (h4N (hval.ne hsu) (hval.ne hst) (hval.ne hsv)
          (hval.ne htu.symm) (hval.ne huv) (hval.ne htv))
      · rw [max_comm, hcomm (val t) (val v)]; exact toH (h4N (hval.ne hsv) (hval.ne hsu)
          (hval.ne hst) (hval.ne huv.symm) (hval.ne htv.symm) (hval.ne htu.symm))
    obtain ⟨_, _, Γ, hΓ, φ, hφ⟩ :=
      (@Metric.satisfiesFourPointCondition_iff_exists_isMetricTree_isometry V instPM ‹_›).mp h4
    have : Fact Γ.IsPreconnected := ⟨hΓ.isPreconnected⟩
    let e := FinMetricTree.ofIsMetricTreeIsometryEquiv Γ hΓ
    exact ⟨FinMetricTree.ofIsMetricTree Γ hΓ, fun x ↦ e.symm (φ x),
      fun x y ↦ (e.symm.isometry.dist_eq (φ x) (φ y)).trans (hφ.dist_eq x y)⟩
  choose T φ hφ using hreal
  refine @MetricTreeEmbedding.ofCoordMaps V instV k T φ (fun i x y ↦ ?_) (fun x y hne ↦ ?_)
  · rw [hφ i x y, hd x y]; linarith [show (natCaterpillarDist (p i) (h i) (val x) (val y) : ℝ) ≤
      2 * (dval (val x) (val y) : ℝ) by exact_mod_cast hlip i x y]
  · obtain ⟨i, hi⟩ := hatt x y (fun heq ↦ absurd (dist_self x) (hval heq ▸ hne))
    refine ⟨i, ?_⟩; rw [hφ i x y, hd x y]
    linarith [show 2 * (dval (val x) (val y) : ℝ) ≤
      (natCaterpillarDist (p i) (h i) (val x) (val y) : ℝ) by exact_mod_cast hi]

private lemma metricPhylogeneticRank_le_of_isometry {X Y : Type*}
    [instX : PseudoMetricSpace X] [instY : PseudoMetricSpace Y] [Finite X] [Finite Y]
    {f : X → Y} (hf : @Isometry X Y instX.toPseudoEMetricSpace instY.toPseudoEMetricSpace f) :
    @metricPhylogeneticRank X instX ‹Finite X› ≤ @metricPhylogeneticRank Y instY ‹Finite Y› := by
  obtain ⟨ι⟩ := @exists_metricTreeEmbedding_rank Y instY ‹Finite Y›
  exact @metricPhylogeneticRank_le_of_nonempty X instX ‹Finite X› _
    ⟨@MetricTreeEmbedding.mk X instX _ ι.trees (fun x i ↦ ι (f x) i)
      ((@MetricTreeEmbedding.isometry_toFun Y instY _ ι).comp hf)⟩

private lemma metricPhylogeneticRank_eq_of_isometryEquiv {X Y : Type*}
    [instX : PseudoMetricSpace X] [instY : PseudoMetricSpace Y] [Finite X] [Finite Y]
    (e : @IsometryEquiv X Y instX.toPseudoEMetricSpace instY.toPseudoEMetricSpace) :
    @metricPhylogeneticRank X instX ‹Finite X› = @metricPhylogeneticRank Y instY ‹Finite Y› :=
  le_antisymm (metricPhylogeneticRank_le_of_isometry e.isometry)
    (metricPhylogeneticRank_le_of_isometry e.symm.isometry)

end Helpers

/-! ### 1. Example 6.1: 8-Vertex Graphs of Rank 5 (`G1_fig`, `G2`) and Erratum (`G1_text`) -/

section HighRankEightVertexGraphs

/-- The 8-vertex graph $G_1^{\mathrm{fig}}$ of phylogenetic rank `5` (Figure 7 of
`arXiv:2609.19372v1`, 17 edges). -/
def rankFiveGraphOneFig : SimpleGraph (Fin 8) where
  Adj u v := (min u.1 v.1, max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),
    (0,2),(2,4),(4,6),(0,6),(1,7),(3,5),(0,4),(1,5),(3,7)] : List (ℕ × ℕ))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
/-- Definitional adjacency formula for `rankFiveGraphOneFig`. -/
theorem rankFiveGraphOneFig_def (u v : Fin 8) : rankFiveGraphOneFig.Adj u v =
    ((min u.1 v.1, max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),
      (0,2),(2,4),(4,6),(0,6),(1,7),(3,5),(0,4),(1,5),(3,7)] : List (ℕ × ℕ))) := by rfl
/-- Adjacency characterization for `rankFiveGraphOneFig`. -/
@[simp, grind =] theorem rankFiveGraphOneFig_adj_iff (u v : Fin 8) : rankFiveGraphOneFig.Adj u v ↔
    (min u.1 v.1, max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),
      (0,2),(2,4),(4,6),(0,6),(1,7),(3,5),(0,4),(1,5),(3,7)] : List (ℕ × ℕ)) := by rfl
/-- Decidability of adjacency in `rankFiveGraphOneFig`. -/
instance instDecidableRelRankFiveGraphOneFigAdj : DecidableRel rankFiveGraphOneFig.Adj :=
  fun u v ↦ decidable_of_iff _ (rankFiveGraphOneFig_adj_iff u v).symm
private lemma rankFiveGraphOneFig_conn_dist : rankFiveGraphOneFig.Connected ∧
    ∀ u v : Fin 8, rankFiveGraphOneFig.dist u v = graphDist2 rankFiveGraphOneFig u v :=
  graph_connected_and_dist_of_dval (by decide) rankFiveGraphOneFig
    (graphDist2 rankFiveGraphOneFig) (by decide) (by decide) (by decide) (by decide)
/-- `rankFiveGraphOneFig` is connected. -/
theorem rankFiveGraphOneFig_connected : rankFiveGraphOneFig.Connected :=
  rankFiveGraphOneFig_conn_dist.1
/-- Exact shortest-walk distance formula on `rankFiveGraphOneFig`. -/
theorem rankFiveGraphOneFig_dist_eq (u v : Fin 8) : rankFiveGraphOneFig.dist u v =
    if u = v then 0 else if rankFiveGraphOneFig.Adj u v then 1 else 2 :=
  rankFiveGraphOneFig_conn_dist.2 u v

/-- **Example 6.1 ($G_1^{\mathrm{fig}}$, Figure 7)**: `phylogeneticRank rankFiveGraphOneFig _ = 5`.
-/
theorem phylogeneticRank_rankFiveGraphOneFig :
    phylogeneticRank rankFiveGraphOneFig rankFiveGraphOneFig_connected = 5 := by
  have hd := rankFiveGraphOneFig_conn_dist.2
  have hup := le_phylogeneticRank_of_pathMaps rankFiveGraphOneFig_connected
    (graphDist2 rankFiveGraphOneFig) hd ![0, 1, 2, 3, 7] (by decide)
  let opt : Fin 7 → Bool → Fin 4 := ![fun b ↦ if b then 3 else 0, fun b ↦ if b then 1 else 0,
    fun b ↦ if b then 2 else 1, fun b ↦ if b then 3 else 2, fun b ↦ if b then 3 else 2,
    fun b ↦ if b then 2 else 0, fun b ↦ if b then 3 else 1]
  let bad : List (Fin 7 × Fin 7) := [(0,1),(0,2),(0,4),(0,5),(0,6),(1,3),(1,4),(1,6),(2,3),
    (2,4),(2,6),(3,5),(3,6),(4,5),(5,6)]
  have hb : ∀ b : Fin 7 → Bool, bool7 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) = b :=
    fun b ↦ funext fun i ↦ by fin_cases i <;> rfl
  have hlo := five_le_rank_of_k4_and_two_choices rankFiveGraphOneFig_connected
    (graphDist2 rankFiveGraphOneFig) hd
    ![(0,3),(0,5),(1,3),(1,4),(1,6),(2,5),(2,6),(2,7),(3,6),(4,7),(5,7)] (by decide)
    ![0, 3, 6, 10] (by decide) ![1, 2, 4, 5, 7, 8, 9] opt (by decide) bad (by decide) fun b ↦ by
      simpa only [hb b] using (by decide : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, ∃ p ∈ bad,
        opt p.1 (bool7 b0 b1 b2 b3 b4 b5 b6 p.1) = opt p.2 (bool7 b0 b1 b2 b3 b4 b5 b6 p.2))
        (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  omega

/-- The 8-vertex graph $G_2$ of phylogenetic rank `5` (Example 6.1 of `arXiv:2609.19372v1`,
18 edges). -/
def rankFiveGraphTwo : SimpleGraph (Fin 8) where
  Adj u v := (min u.1 v.1, max u.1 v.1) ∈ ([(0,2),(0,4),(0,5),(0,6),(1,3),(1,4),(1,6),(1,7),
    (2,4),(2,5),(2,7),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)] : List (ℕ × ℕ))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
/-- Definitional adjacency formula for `rankFiveGraphTwo`. -/
theorem rankFiveGraphTwo_def (u v : Fin 8) : rankFiveGraphTwo.Adj u v =
    ((min u.1 v.1, max u.1 v.1) ∈ ([(0,2),(0,4),(0,5),(0,6),(1,3),(1,4),(1,6),(1,7),(2,4),
      (2,5),(2,7),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)] : List (ℕ × ℕ))) := by rfl
/-- Adjacency characterization for `rankFiveGraphTwo`. -/
@[simp, grind =] theorem rankFiveGraphTwo_adj_iff (u v : Fin 8) : rankFiveGraphTwo.Adj u v ↔
    (min u.1 v.1, max u.1 v.1) ∈ ([(0,2),(0,4),(0,5),(0,6),(1,3),(1,4),(1,6),(1,7),(2,4),
      (2,5),(2,7),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)] : List (ℕ × ℕ)) := by rfl
/-- Decidability of adjacency in `rankFiveGraphTwo`. -/
instance instDecidableRelRankFiveGraphTwoAdj : DecidableRel rankFiveGraphTwo.Adj :=
  fun u v ↦ decidable_of_iff _ (rankFiveGraphTwo_adj_iff u v).symm
private lemma rankFiveGraphTwo_conn_dist : rankFiveGraphTwo.Connected ∧
    ∀ u v : Fin 8, rankFiveGraphTwo.dist u v = graphDist2 rankFiveGraphTwo u v :=
  graph_connected_and_dist_of_dval (by decide) rankFiveGraphTwo (graphDist2 rankFiveGraphTwo)
    (by decide) (by decide) (by decide) (by decide)
/-- `rankFiveGraphTwo` is connected. -/
theorem rankFiveGraphTwo_connected : rankFiveGraphTwo.Connected := rankFiveGraphTwo_conn_dist.1
/-- Exact shortest-walk distance formula on `rankFiveGraphTwo`. -/
theorem rankFiveGraphTwo_dist_eq (u v : Fin 8) : rankFiveGraphTwo.dist u v =
    if u = v then 0 else if rankFiveGraphTwo.Adj u v then 1 else 2 :=
  rankFiveGraphTwo_conn_dist.2 u v

/-- **Example 6.1 ($G_2$)**: `phylogeneticRank rankFiveGraphTwo _ = 5`. -/
theorem phylogeneticRank_rankFiveGraphTwo :
    phylogeneticRank rankFiveGraphTwo rankFiveGraphTwo_connected = 5 := by
  have hd := rankFiveGraphTwo_conn_dist.2
  have hup := le_phylogeneticRank_of_pathMaps rankFiveGraphTwo_connected
    (graphDist2 rankFiveGraphTwo) hd ![0, 1, 2, 4, 6] (by decide)
  let opt : Fin 6 → Bool → Fin 4 := ![fun b ↦ if b then 1 else 0, fun b ↦ if b then 3 else 0,
    fun b ↦ if b then 2 else 1, fun b ↦ if b then 3 else 2, fun b ↦ if b then 3 else 1,
    fun b ↦ if b then 2 else 0]
  let bad : List (Fin 6 × Fin 6) := [(0,4),(0,5),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]
  have hb : ∀ b : Fin 6 → Bool, bool6 (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) = b :=
    fun b ↦ funext fun i ↦ by fin_cases i <;> rfl
  have hlo := five_le_rank_of_k4_and_two_choices rankFiveGraphTwo_connected
    (graphDist2 rankFiveGraphTwo) hd
    ![(0,1),(0,3),(0,7),(1,2),(1,5),(2,3),(2,6),(3,4),(4,5),(6,7)] (by decide)
    ![2, 4, 6, 7] (by decide) ![0, 1, 3, 5, 8, 9] opt (by decide) bad (by decide) fun b ↦ by
      simpa only [hb b] using (by decide : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∃ p ∈ bad,
        opt p.1 (bool6 b0 b1 b2 b3 b4 b5 p.1) = opt p.2 (bool6 b0 b1 b2 b3 b4 b5 p.2))
        (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  omega

/-- The 14-edge graph $G_1^{\mathrm{text}}$ from the literal text list of Example 6.1 (rank `4`).
-/
def rankFiveGraphOneText : SimpleGraph (Fin 8) where
  Adj u v := (min u.1 v.1, max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),
    (0,2),(2,4),(4,6),(0,6),(1,7),(3,5)] : List (ℕ × ℕ))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
/-- Definitional adjacency formula for `rankFiveGraphOneText`. -/
theorem rankFiveGraphOneText_def (u v : Fin 8) : rankFiveGraphOneText.Adj u v =
    ((min u.1 v.1, max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),
      (0,2),(2,4),(4,6),(0,6),(1,7),(3,5)] : List (ℕ × ℕ))) := by rfl
/-- Adjacency characterization for `rankFiveGraphOneText`. -/
@[simp, grind =] theorem rankFiveGraphOneText_adj_iff (u v : Fin 8) :
    rankFiveGraphOneText.Adj u v ↔ (min u.1 v.1, max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),
      (4,5),(5,6),(6,7),(0,7),(0,2),(2,4),(4,6),(0,6),(1,7),(3,5)] : List (ℕ × ℕ)) := by rfl
/-- Decidability of adjacency in `rankFiveGraphOneText`. -/
instance instDecidableRelRankFiveGraphOneTextAdj : DecidableRel rankFiveGraphOneText.Adj :=
  fun u v ↦ decidable_of_iff _ (rankFiveGraphOneText_adj_iff u v).symm
private lemma rankFiveGraphOneText_conn_dist : rankFiveGraphOneText.Connected ∧
    ∀ u v : Fin 8, rankFiveGraphOneText.dist u v = graphDist3 rankFiveGraphOneText u v :=
  graph_connected_and_dist_of_dval (by decide) rankFiveGraphOneText
    (graphDist3 rankFiveGraphOneText) (by decide) (by decide) (by decide) (by decide)
/-- `rankFiveGraphOneText` is connected. -/
theorem rankFiveGraphOneText_connected : rankFiveGraphOneText.Connected :=
  rankFiveGraphOneText_conn_dist.1
/-- Exact shortest-walk distance formula on `rankFiveGraphOneText`. -/
theorem rankFiveGraphOneText_dist_eq (u v : Fin 8) : rankFiveGraphOneText.dist u v =
    if u = v then 0 else if rankFiveGraphOneText.Adj u v then 1
    else if ∃ w : Fin 8, rankFiveGraphOneText.Adj u w ∧ rankFiveGraphOneText.Adj w v then 2
    else 3 := rankFiveGraphOneText_conn_dist.2 u v

/-- **Erratum note on Example 6.1**: `rankFiveGraphOneText` has phylogenetic rank `4` (not `5`).
-/
theorem phylogeneticRank_rankFiveGraphOneText :
    phylogeneticRank rankFiveGraphOneText rankFiveGraphOneText_connected = 4 := by
  have hd := rankFiveGraphOneText_conn_dist.2
  have hup := le_phylogeneticRank_of_pathMaps rankFiveGraphOneText_connected
    (graphDist3 rankFiveGraphOneText) hd ![0, 1, 2, 3] (by decide)
  have hlo : 4 ≤ phylogeneticRank rankFiveGraphOneText rankFiveGraphOneText_connected := by
    simpa only [Fintype.card_fin] using le_phylogeneticRank_of_fourPoint_violation
      rankFiveGraphOneText_connected (fun s : Fin 4 ↦ (⟨s.1, by omega⟩ : Fin 8))
      (fun s : Fin 4 ↦ (⟨s.1 + 4, by omega⟩ : Fin 8)) (by decide)
      (fun s t hst ↦ by simp only [hd]; revert s t hst; decide)
  omega

/-- Connected 8-vertex graphs exist with phylogenetic rank strictly exceeding $\lceil 8/2 \rceil$.
-/
theorem exists_eight_vertex_graph_rank_gt_ceil_half :
    ∃ (G : SimpleGraph (Fin 8)) (hG : G.Connected), (8 + 1) / 2 < phylogeneticRank G hG :=
  ⟨rankFiveGraphOneFig, rankFiveGraphOneFig_connected,
    by rw [phylogeneticRank_rankFiveGraphOneFig]; decide⟩

end HighRankEightVertexGraphs

/-! ### 2. Example 6.2: Non-Hereditariness of Phylogenetic Rank at Most `2` -/

section NonHereditariness

/-- The 7-vertex graph of Example 6.2: a
6-cycle `0..5` with hub `6` joined to `{1, 2, 4, 5}`. -/
def spokedSixCycleGraph : SimpleGraph (Fin 7) where
  Adj u v := (min u.1 v.1, max u.1 v.1) ∈
    ([(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(1,6),(2,6),(4,6),(5,6)] : List (ℕ × ℕ))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
/-- Definitional adjacency formula for `spokedSixCycleGraph`. -/
theorem spokedSixCycleGraph_def (u v : Fin 7) : spokedSixCycleGraph.Adj u v = ((min u.1 v.1,
    max u.1 v.1) ∈ ([(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(1,6),(2,6),(4,6),(5,6)] :
      List (ℕ × ℕ))) := by rfl
/-- Adjacency characterization for `spokedSixCycleGraph`. -/
@[simp, grind =] theorem spokedSixCycleGraph_adj_iff (u v : Fin 7) : spokedSixCycleGraph.Adj u v ↔
    (min u.1 v.1, max u.1 v.1) ∈
      ([(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(1,6),(2,6),(4,6),(5,6)] : List (ℕ × ℕ)) := by rfl
/-- Decidability of adjacency in `spokedSixCycleGraph`. -/
instance instDecidableRelSpokedSixCycleGraphAdj : DecidableRel spokedSixCycleGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (spokedSixCycleGraph_adj_iff u v).symm
private lemma spokedSixCycleGraph_conn_dist : spokedSixCycleGraph.Connected ∧
    ∀ u v : Fin 7, spokedSixCycleGraph.dist u v = graphDist3 spokedSixCycleGraph u v :=
  graph_connected_and_dist_of_dval (by decide) spokedSixCycleGraph (graphDist3 spokedSixCycleGraph)
    (by decide) (by decide) (by decide) (by decide)
/-- `spokedSixCycleGraph` is connected. -/
theorem spokedSixCycleGraph_connected : spokedSixCycleGraph.Connected :=
  spokedSixCycleGraph_conn_dist.1
/-- Exact shortest-walk distance formula on `spokedSixCycleGraph`. -/
theorem spokedSixCycleGraph_dist_eq (u v : Fin 7) : spokedSixCycleGraph.dist u v =
    if u = v then 0 else if spokedSixCycleGraph.Adj u v then 1
    else if ∃ w : Fin 7, spokedSixCycleGraph.Adj u w ∧ spokedSixCycleGraph.Adj w v then 2
    else 3 := spokedSixCycleGraph_conn_dist.2 u v

/-- Explicit 2-tree embedding of `spokedSixCycleGraph` from Figure 8 of `arXiv:2609.19372v1`. -/
noncomputable def spokedSixCycleTreeEmbedding :
    TreeEmbedding spokedSixCycleGraph spokedSixCycleGraph_connected 2 :=
  @caterpillarHalfTreeEmbedding (Fin 7) 7 2
    spokedSixCycleGraph_connected.metricSpace.toPseudoMetricSpace _ id Function.injective_id
    (graphDist3 spokedSixCycleGraph)
    (fun x y ↦ congrArg Nat.cast (spokedSixCycleGraph_conn_dist.2 x y))
    ![![6, 4, 2, 0, 2, 4, 3], ![2, 4, 4, 2, 0, 0, 2]]
    ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0]]
    (fun i ↦ by fin_cases i <;> decide) (by decide)
/-- `spokedSixCycleTreeEmbedding` preserves all graph distances of `spokedSixCycleGraph`. -/
theorem spokedSixCycleTreeEmbedding_def (u v : Fin 7) :
    dist (spokedSixCycleTreeEmbedding u) (spokedSixCycleTreeEmbedding v) =
      (spokedSixCycleGraph.dist u v : ℝ) := spokedSixCycleTreeEmbedding.dist_toFun u v

/-- **Example 6.2**: `phylogeneticRank spokedSixCycleGraph _ = 2`. -/
theorem phylogeneticRank_spokedSixCycleGraph :
    phylogeneticRank spokedSixCycleGraph spokedSixCycleGraph_connected = 2 := by
  refine le_antisymm (phylogeneticRank_le_of_nonempty ⟨spokedSixCycleTreeEmbedding⟩) ?_
  refine two_le_phylogeneticRank_of_fourPoint_lt spokedSixCycleGraph_connected
    (s := 0) (t := 3) (u := 1) (v := 5) ?_
  simp only [spokedSixCycleGraph_conn_dist.2]; decide

private def cycle6ToInduceIso :
    SimpleGraph.cycleGraph 6 ≃g spokedSixCycleGraph.induce {x : Fin 7 | x ≠ 6} where
  toFun y := ⟨y.castSucc, Fin.ne_of_lt y.isLt⟩
  invFun x := ⟨x.1.1, by have := x.1.2; have := x.2; change x.1 ≠ 6 at this; omega⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := by
    intro a b
    change spokedSixCycleGraph.Adj a.castSucc b.castSucc ↔ (SimpleGraph.cycleGraph 6).Adj a b
    rw [spokedSixCycleGraph_adj_iff]; revert a b; decide
/-- Graph isomorphism identifying the induced subgraph of `spokedSixCycleGraph` on `{0..5}`
(`{x : Fin 7 | x ≠ 6}`) with `SimpleGraph.cycleGraph 6`. -/
def spokedSixCycleGraph_induce_ne_six_iso :
    (spokedSixCycleGraph.induce {x : Fin 7 | x ≠ 6}) ≃g SimpleGraph.cycleGraph 6 :=
  cycle6ToInduceIso.symm

/-- The induced subgraph of `spokedSixCycleGraph` on `{0..5}` is connected and has rank `3`. -/
theorem phylogeneticRank_spokedSixCycleGraph_induce_ne_six :
    ∃ hS : (spokedSixCycleGraph.induce {x : Fin 7 | x ≠ 6}).Connected,
      phylogeneticRank (spokedSixCycleGraph.induce {x : Fin 7 | x ≠ 6}) hS = 3 := by
  have hC6 := connected_cycleGraph (n := 6) (by decide)
  let e := spokedSixCycleGraph_induce_ne_six_iso
  have hS : (spokedSixCycleGraph.induce {x : Fin 7 | x ≠ 6}).Connected :=
    { nonempty := ⟨⟨0, by decide⟩⟩
      preconnected := fun u v ↦ let ⟨w⟩ := hC6.preconnected (e u) (e v);
        ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩ }
  exact ⟨hS, (phylogeneticRank_eq_of_iso hS hC6 e).trans
    (phylogeneticRank_cycleGraph (n := 6) (by decide))⟩

/-- **Example 6.2**: having phylogenetic rank at most `2` is not c-hereditary. -/
theorem not_cHereditary_phylogeneticRank_le_two :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (hG : G.Connected) (S : Set V)
      (hS : (G.induce S).Connected),
      phylogeneticRank G hG ≤ 2 ∧ 2 < phylogeneticRank (G.induce S) hS :=
  let ⟨hS, hr⟩ := phylogeneticRank_spokedSixCycleGraph_induce_ne_six
  ⟨Fin 7, inferInstance, spokedSixCycleGraph, spokedSixCycleGraph_connected, {x | x ≠ 6}, hS,
    phylogeneticRank_spokedSixCycleGraph.le, by omega⟩

end NonHereditariness

/-! ### 3. Conjecture 6.3 & Example 6.4: Pachter–Sturmfels Property and Counterexample -/

section PachterSturmfelsCounterexample

/-- The Pachter–Sturmfels `(2k + 2)`-point property (Conjecture 6.3 of `arXiv:2609.19372v1`). -/
def PachterSturmfelsProperty (X : Type*) [PseudoMetricSpace X] [Finite X] (k : ℕ) : Prop :=
  (∀ (S : Set X), Nat.card S = 2 * k + 2 → metricPhylogeneticRank S ≤ k) →
    metricPhylogeneticRank X ≤ k
/-- Definitional unfolding of `PachterSturmfelsProperty`. -/
theorem pachterSturmfelsProperty_def (X : Type*) [PseudoMetricSpace X] [Finite X] (k : ℕ) :
    PachterSturmfelsProperty X k = ((∀ (S : Set X), Nat.card S = 2 * k + 2 →
      metricPhylogeneticRank S ≤ k) → metricPhylogeneticRank X ≤ k) := by rfl
/-- Characterization of `PachterSturmfelsProperty`. -/
@[simp, grind =] theorem pachterSturmfelsProperty_iff (X : Type*) [PseudoMetricSpace X] [Finite X]
    (k : ℕ) : PachterSturmfelsProperty X k ↔ ((∀ (S : Set X), Nat.card S = 2 * k + 2 →
      metricPhylogeneticRank S ≤ k) → metricPhylogeneticRank X ≤ k) := by rfl

/-- **Conjecture 6.3 at `k = 1`**: `PachterSturmfelsProperty X 1` holds for every finite
pseudometric space `X` (recovering Buneman's four-point condition, Proposition 3.1). -/
theorem pachterSturmfelsProperty_one (X : Type*) [PseudoMetricSpace X] [Finite X] :
    PachterSturmfelsProperty X 1 := by
  intro h; rw [metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition,
    Metric.satisfiesFourPointCondition_iff_distinct]
  intro s t u v _ _ _ _ _ _
  let S : Set X := {s, t, u, v}
  have hs : s ∈ S := Or.inl rfl; have ht : t ∈ S := Or.inr (Or.inl rfl)
  have hu : u ∈ S := Or.inr (Or.inr (Or.inl rfl)); have hv : v ∈ S := Or.inr (Or.inr (Or.inr rfl))
  have hcard : Nat.card S = 4 := (Nat.card_eq_of_bijective
    (![⟨s, hs⟩, ⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩] : Fin 4 → S)
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun ⟨x, hx⟩ ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩).symm.trans (Nat.card_fin 4)
  have h4 := Metric.satisfiesFourPointCondition_iff.mp
    (metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition.mp (h S hcard))
  have h4a := h4 ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩ ⟨v, hv⟩
  have h4b := h4 ⟨s, hs⟩ ⟨u, hu⟩ ⟨t, ht⟩ ⟨v, hv⟩
  have h4c := h4 ⟨s, hs⟩ ⟨v, hv⟩ ⟨u, hu⟩ ⟨t, ht⟩
  simp only [Subtype.dist_eq] at h4a h4b h4c
  rw [_root_.dist_comm t u] at h4b; rw [_root_.dist_comm v t, max_comm] at h4c
  exact ⟨h4a, h4b, h4c⟩

/-- The 7-vertex Pachter–Sturmfels counterexample graph (Example 6.4 of `arXiv:2609.19372v1`).
-/
def psCounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v := (min u.1 v.1, max u.1 v.1) ∈
    ([(0,1),(0,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)] : List (ℕ × ℕ))
  symm := ⟨fun _ _ h ↦ by simpa only [min_comm, max_comm] using h⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
/-- Definitional adjacency formula for `psCounterexampleGraph`. -/
theorem psCounterexampleGraph_def (u v : Fin 7) : psCounterexampleGraph.Adj u v = ((min u.1 v.1,
    max u.1 v.1) ∈ ([(0,1),(0,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)] :
      List (ℕ × ℕ))) := by rfl
/-- Adjacency characterization for `psCounterexampleGraph`. -/
@[simp, grind =] theorem psCounterexampleGraph_adj_iff (u v : Fin 7) :
    psCounterexampleGraph.Adj u v ↔ (min u.1 v.1, max u.1 v.1) ∈
      ([(0,1),(0,2),(1,3),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5),(4,6),(5,6)] :
        List (ℕ × ℕ)) := by rfl
/-- Decidability of adjacency in `psCounterexampleGraph`. -/
instance instDecidableRelPsCounterexampleGraphAdj : DecidableRel psCounterexampleGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (psCounterexampleGraph_adj_iff u v).symm
private abbrev psD := graphDist3 psCounterexampleGraph
private lemma psCounterexampleGraph_conn_dist :
    psCounterexampleGraph.Connected ∧ ∀ u v : Fin 7, psCounterexampleGraph.dist u v = psD u v :=
  graph_connected_and_dist_of_dval (by decide) psCounterexampleGraph psD
    (by decide) (by decide) (by decide) (by decide)
/-- `psCounterexampleGraph` is connected. -/
theorem psCounterexampleGraph_connected : psCounterexampleGraph.Connected :=
  psCounterexampleGraph_conn_dist.1
/-- Exact shortest-walk distance formula on `psCounterexampleGraph`. -/
theorem psCounterexampleGraph_dist_eq (u v : Fin 7) : psCounterexampleGraph.dist u v =
    if u = v then 0 else if psCounterexampleGraph.Adj u v then 1
    else if ∃ w : Fin 7, psCounterexampleGraph.Adj u w ∧ psCounterexampleGraph.Adj w v then 2
    else 3 := psCounterexampleGraph_conn_dist.2 u v

/-- **Example 6.4**: `phylogeneticRank psCounterexampleGraph _ = 3`. -/
theorem phylogeneticRank_psCounterexampleGraph :
    phylogeneticRank psCounterexampleGraph psCounterexampleGraph_connected = 3 := by
  have hd := psCounterexampleGraph_conn_dist.2
  have hup := le_phylogeneticRank_of_pathMaps psCounterexampleGraph_connected psD hd
    ![0, 1, 4] (by decide)
  have hlo : 3 ≤ phylogeneticRank psCounterexampleGraph psCounterexampleGraph_connected := by
    by_contra! hlt
    have hle : phylogeneticRank psCounterexampleGraph psCounterexampleGraph_connected ≤ 2 :=
      by omega
    obtain ⟨ι⟩ := exists_treeEmbedding_rank psCounterexampleGraph psCounterexampleGraph_connected
    let c5 : Fin 5 → Fin 7 × Fin 7 := ![(0, 3), (1, 2), (0, 6), (4, 5), (1, 6)]
    have hne : ∀ k : Fin 5, (c5 k).1 ≠ (c5 k).2 := by decide
    let col : Fin 5 → Fin 2 :=
      fun k ↦ Fin.castLE hle (ι.exists_coord_dist_eq (Or.inl (hne k))).choose
    have hsame : ∀ k₁ k₂ : Fin 5, col k₁ = col k₂ → pairCompat psD (c5 k₁) (c5 k₂) = true :=
      fun _ _ heq ↦ pairCompat_of_same_coord psCounterexampleGraph_connected psD hd ι hle c5 hne heq
    have hbad : ∀ p ∈ ([(0,1),(1,2),(2,3),(3,4),(4,0)] : List (Fin 5 × Fin 5)),
        pairCompat psD (c5 p.1) (c5 p.2) = false := by decide
    rcases (by decide : ∀ a b c d e : Fin 2, a = b ∨ b = c ∨ c = d ∨ d = e ∨ e = a)
        (col 0) (col 1) (col 2) (col 3) (col 4) with h | h | h | h | h
    exacts [Bool.false_ne_true ((hbad (0, 1) (by decide)).symm.trans (hsame 0 1 h)),
      Bool.false_ne_true ((hbad (1, 2) (by decide)).symm.trans (hsame 1 2 h)),
      Bool.false_ne_true ((hbad (2, 3) (by decide)).symm.trans (hsame 2 3 h)),
      Bool.false_ne_true ((hbad (3, 4) (by decide)).symm.trans (hsame 3 4 h)),
      Bool.false_ne_true ((hbad (4, 0) (by decide)).symm.trans (hsame 4 0 h))]
  omega

private def psSymmFun : Fin 7 → Fin 7
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 6
/-- Reflection automorphism `(0 1)(2 3)(4 5)` of `psCounterexampleGraph` fixing vertex `6`. -/
def psCounterexampleSymm : psCounterexampleGraph ≃g psCounterexampleGraph where
  toFun := psSymmFun; invFun := psSymmFun
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b; simp only [Equiv.coe_fn_mk, psCounterexampleGraph_adj_iff]
    fin_cases a <;> fin_cases b <;> decide
/-- Explicit vertex action of `psCounterexampleSymm`. -/
theorem psCounterexampleSymm_def : psCounterexampleSymm 0 = 1 ∧ psCounterexampleSymm 1 = 0 ∧
    psCounterexampleSymm 2 = 3 ∧ psCounterexampleSymm 3 = 2 ∧ psCounterexampleSymm 4 = 5 ∧
    psCounterexampleSymm 5 = 4 ∧ psCounterexampleSymm 6 = 6 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma ps_erase_rank_eq_two (drop : Fin 7) (p₁ h₁ p₂ h₂ : Fin 7 → ℕ) (s t u v : Fin 7)
    (hcheck :
      (∀ a b : Fin 7, a ≠ drop → b ≠ drop →
        natCaterpillarDist p₁ h₁ a b ≤ 2 * psD a b ∧ natCaterpillarDist p₂ h₂ a b ≤ 2 * psD a b) ∧
      (∀ a b : Fin 7, a ≠ b → a ≠ drop → b ≠ drop →
        2 * psD a b ≤ max (natCaterpillarDist p₁ h₁ a b) (natCaterpillarDist p₂ h₂ a b)) ∧
      s ≠ drop ∧ t ≠ drop ∧ u ≠ drop ∧ v ≠ drop ∧
      max (psD s u + psD t v) (psD s v + psD u t) < psD s t + psD u v) :
    @metricPhylogeneticRank {x : Fin 7 // x ≠ drop}
      (@Subtype.pseudoMetricSpace (Fin 7)
        psCounterexampleGraph_connected.metricSpace.toPseudoMetricSpace _) _ = 2 := by
  rcases hcheck with ⟨hlip, hatt, hs, ht, hu, hv, hviol⟩
  let _ : MetricSpace (Fin 7) := psCounterexampleGraph_connected.metricSpace
  let instSub : PseudoMetricSpace {x : Fin 7 // x ≠ drop} :=
    @Subtype.pseudoMetricSpace (Fin 7)
      psCounterexampleGraph_connected.metricSpace.toPseudoMetricSpace _
  let emb : @MetricTreeEmbedding {x : Fin 7 // x ≠ drop} instSub 2 :=
    @caterpillarHalfTreeEmbedding {x : Fin 7 // x ≠ drop} 7 2 instSub _ Subtype.val
      Subtype.val_injective psD (fun x y ↦ congrArg Nat.cast
        (psCounterexampleGraph_conn_dist.2 x.1 y.1)) ![p₁, p₂] ![h₁, h₂]
      (fun i x y ↦ by fin_cases i; exacts [(hlip x.1 y.1 x.2 y.2).1, (hlip x.1 y.1 x.2 y.2).2])
      (fun x y hne ↦ (le_max_iff.mp (hatt x.1 y.1 hne x.2 y.2)).elim
        (fun ha ↦ ⟨0, ha⟩) (fun ha ↦ ⟨1, ha⟩))
  have hup := @metricPhylogeneticRank_le_of_nonempty {x : Fin 7 // x ≠ drop} instSub _ 2 ⟨emb⟩
  have hlo : 2 ≤ @metricPhylogeneticRank {x : Fin 7 // x ≠ drop} instSub _ := by
    by_contra! hlt
    have hineq := (@Metric.satisfiesFourPointCondition_iff {x : Fin 7 // x ≠ drop} instSub).mp
      ((@metricPhylogeneticRank_le_one_iff_satisfiesFourPointCondition
        {x : Fin 7 // x ≠ drop} instSub _).mp (by omega)) ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩ ⟨v, hv⟩
    change (psCounterexampleGraph.dist s t : ℝ) + (psCounterexampleGraph.dist u v : ℝ) ≤
      max ((psCounterexampleGraph.dist s u : ℝ) + (psCounterexampleGraph.dist t v : ℝ))
        ((psCounterexampleGraph.dist s v : ℝ) + (psCounterexampleGraph.dist u t : ℝ)) at hineq
    simp only [psCounterexampleGraph_conn_dist.2] at hineq
    have : psD s t + psD u v ≤ max (psD s u + psD t v) (psD s v + psD u t) := by
      exact_mod_cast hineq
    omega
  omega

/-- Every 6-point subspace `{x : Fin 7 // x ≠ i}` of `psCounterexampleGraph` has rank `2`. -/
theorem metricPhylogeneticRank_psCounterexample_erase_eq_two (i : Fin 7) :
    @metricPhylogeneticRank {x : Fin 7 // x ≠ i}
      (@Subtype.pseudoMetricSpace (Fin 7)
        psCounterexampleGraph_connected.metricSpace.toPseudoMetricSpace _) _ = 2 := by
  let _ : MetricSpace (Fin 7) := psCounterexampleGraph_connected.metricSpace
  have h1 : @metricPhylogeneticRank {x : Fin 7 // x ≠ (1 : Fin 7)} _ _ = 2 :=
    ps_erase_rank_eq_two 1 ![0, 0, 2, 3, 4, 4, 6] ![0, 0, 0, 1, 0, 0, 0]
      ![4, 4, 2, 2, 0, 2, 2] ![0, 0, 0, 0, 0, 0, 0] 0 6 4 5 (by decide)
  have h3 : @metricPhylogeneticRank {x : Fin 7 // x ≠ (3 : Fin 7)} _ _ = 2 :=
    ps_erase_rank_eq_two 3 ![6, 5, 4, 4, 2, 2, 0] ![0, 1, 0, 0, 0, 0, 0]
      ![2, 4, 0, 0, 0, 2, 2] ![0, 0, 0, 0, 0, 0, 0] 0 4 1 2 (by decide)
  have h5 : @metricPhylogeneticRank {x : Fin 7 // x ≠ (5 : Fin 7)} _ _ = 2 :=
    ps_erase_rank_eq_two 5 ![0, 2, 2, 4, 4, 4, 6] ![0, 0, 0, 0, 0, 0, 0]
      ![2, 0, 4, 2, 4, 4, 6] ![0, 0, 0, 0, 0, 0, 0] 0 3 1 2 (by decide)
  have h6 : @metricPhylogeneticRank {x : Fin 7 // x ≠ (6 : Fin 7)} _ _ = 2 :=
    ps_erase_rank_eq_two 6 ![0, 2, 2, 4, 3, 3, 3] ![0, 0, 0, 0, 1, 1, 1]
      ![2, 0, 4, 2, 3, 3, 3] ![0, 0, 0, 0, 1, 1, 1] 0 3 1 2 (by decide)
  have hsym : ∀ a b : Fin 7, psCounterexampleSymm a = b → @metricPhylogeneticRank
      {x : Fin 7 // x ≠ a} _ _ = @metricPhylogeneticRank {x : Fin 7 // x ≠ b} _ _ :=
    fun a b hab ↦ by
      subst hab; refine metricPhylogeneticRank_eq_of_isometryEquiv
        { toFun := fun x ↦
            ⟨psCounterexampleSymm x.1, fun h ↦ x.2 (psCounterexampleSymm.injective h)⟩
          invFun := fun y ↦ ⟨psCounterexampleSymm.symm y.1,
            fun h ↦ y.2 (psCounterexampleSymm.symm.injective (by simpa using h))⟩
          left_inv := fun x ↦ Subtype.ext (psCounterexampleSymm.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (psCounterexampleSymm.apply_symm_apply y.1)
          isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
            simp only [Subtype.dist_eq]
            exact congrArg Nat.cast (psCounterexampleSymm.dist_eq x.1 y.1) }
  fin_cases i
  exacts [(hsym 0 1 rfl).trans h1, h1, (hsym 2 3 rfl).trans h3, h3, (hsym 4 5 rfl).trans h5, h5, h6]

/-- Every 6-point subset `S` of `psCounterexampleGraph` has metric phylogenetic rank `2`. -/
theorem metricPhylogeneticRank_psCounterexample_subset_six (S : Set (Fin 7))
    (hS : Nat.card S = 6) :
    @metricPhylogeneticRank S
      (@Subtype.pseudoMetricSpace (Fin 7)
        psCounterexampleGraph_connected.metricSpace.toPseudoMetricSpace _) _ = 2 := by
  classical
  let _ : MetricSpace (Fin 7) := psCounterexampleGraph_connected.metricSpace
  have hne : ∃ i : Fin 7, i ∉ S := by
    by_contra! hall
    have h7 := (Nat.card_eq_of_bijective (fun x : Fin 7 ↦ (⟨x, hall x⟩ : S))
      ⟨fun _ _ h ↦ congrArg Subtype.val h, fun ⟨x, _⟩ ↦ ⟨x, rfl⟩⟩).trans hS
    rw [Nat.card_fin] at h7; omega
  obtain ⟨i, hi⟩ := hne
  let f : S → {x : Fin 7 // x ≠ i} := fun x ↦ ⟨x.1, fun heq ↦ hi (heq ▸ x.2)⟩
  have hce : Fintype.card {x : Fin 7 // x ≠ i} = 6 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e : S ≃ᵢ {x : Fin 7 // x ≠ i} :=
    { toEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {x : Fin 7 // x ≠ i} → Fin 7) h),
          by rw [← Nat.card_eq_fintype_card, hS, hce]⟩)
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  exact (metricPhylogeneticRank_eq_of_isometryEquiv e).trans
    (metricPhylogeneticRank_psCounterexample_erase_eq_two i)

/-- **Example 6.4**: `psCounterexampleGraph` fails `PachterSturmfelsProperty _ 2`. -/
theorem not_pachterSturmfelsProperty_psCounterexampleGraph :
    ¬ @PachterSturmfelsProperty (Fin 7)
      psCounterexampleGraph_connected.metricSpace.toPseudoMetricSpace _ 2 := by
  let _ : MetricSpace (Fin 7) := psCounterexampleGraph_connected.metricSpace
  rw [pachterSturmfelsProperty_iff]; intro hPS
  have h2 : phylogeneticRank psCounterexampleGraph psCounterexampleGraph_connected ≤ 2 :=
    (phylogeneticRank_def psCounterexampleGraph psCounterexampleGraph_connected).trans_le
      (hPS fun S hS ↦ (metricPhylogeneticRank_psCounterexample_subset_six S hS).le)
  rw [phylogeneticRank_psCounterexampleGraph] at h2; omega

/-- **Disproof of Conjecture 6.3 at `k = 2`**: `PachterSturmfelsProperty` fails at `k = 2`. -/
theorem not_forall_pachterSturmfelsProperty_two :
    ¬ ∀ (X : Type) [MetricSpace X] [Finite X], PachterSturmfelsProperty X 2 := fun h ↦
  not_pachterSturmfelsProperty_psCounterexampleGraph
    (@h (Fin 7) psCounterexampleGraph_connected.metricSpace _)

end PachterSturmfelsCounterexample

/-! ### 4. Section 7: Phylogenetic Density and Open Conjecture 7.1 -/

section PhylogeneticDensity

/-- The *phylogenetic density* $\mathrm{pd}(G) := \mathrm{prank}(G) / |V(G)|$ of a finite
connected simple graph `G` (Section 7 of `arXiv:2609.19372v1`). -/
noncomputable def phylogeneticDensity {V : Type*} [Finite V] (G : SimpleGraph V)
    (hG : G.Connected) : ℝ :=
  (phylogeneticRank G hG : ℝ) / (Nat.card V : ℝ)
/-- Definitional formula for `phylogeneticDensity`. -/
theorem phylogeneticDensity_def {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticDensity G hG = (phylogeneticRank G hG : ℝ) / (Nat.card V : ℝ) := by rfl
/-- Phylogenetic density is always non-negative: `0 ≤ phylogeneticDensity G hG`. -/
theorem phylogeneticDensity_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    0 ≤ phylogeneticDensity G hG := by rw [phylogeneticDensity_def]; positivity
/-- Phylogenetic density is strictly less than `1`: `phylogeneticDensity G hG < 1`
(Proposition 2.7 / Section 7 of `arXiv:2609.19372v1`). -/
theorem phylogeneticDensity_lt_one {V : Type*} [Finite V] (G : SimpleGraph V) (hG : G.Connected) :
    phylogeneticDensity G hG < 1 := by
  rw [phylogeneticDensity_def]
  have hpos : 0 < Nat.card V := @Nat.card_pos V hG.nonempty ‹Finite V›
  rw [div_lt_one (Nat.cast_pos.mpr hpos)]
  have hle : phylogeneticRank G hG ≤ Nat.card V - 1 := phylogeneticRank_le_natCard_sub_one G hG
  exact_mod_cast (by omega : phylogeneticRank G hG < Nat.card V)

/-- **Conjecture 7.1** (open conjecture from Section 7 of `arXiv:2609.19372v1`): the maximum
phylogenetic density over connected `n`-vertex
graphs tends to `1` as `n → ∞`. -/
def PhylogeneticDensityConjecture : Prop := Filter.Tendsto (fun n : ℕ ↦ sSup {ρ : ℝ |
  ∃ (G : SimpleGraph (Fin n)) (hG : G.Connected), ρ = phylogeneticDensity G hG})
  Filter.atTop (nhds 1)
/-- Definitional unfolding of `PhylogeneticDensityConjecture`. -/
theorem phylogeneticDensityConjecture_def : PhylogeneticDensityConjecture = Filter.Tendsto
    (fun n : ℕ ↦ sSup {ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (hG : G.Connected),
      ρ = phylogeneticDensity G hG}) Filter.atTop (nhds 1) := by rfl
/-- Characterization of `PhylogeneticDensityConjecture`. -/
@[simp, grind =] theorem phylogeneticDensityConjecture_iff : PhylogeneticDensityConjecture ↔
    Filter.Tendsto (fun n : ℕ ↦ sSup {ρ : ℝ | ∃ (G : SimpleGraph (Fin n)) (hG : G.Connected),
      ρ = phylogeneticDensity G hG}) Filter.atTop (nhds 1) := by rfl

end PhylogeneticDensity

end Papers.arxiv_2609_19372
