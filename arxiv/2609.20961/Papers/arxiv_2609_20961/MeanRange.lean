module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan X. Fang, Junwei Lu, Eran Nevo, Yuan
   Yao, Hailun Zheng, "Unimodality of Independence Polynomials for Sufficiently Large Forests",
   arXiv:2609.20961, https://arxiv.org/abs/2609.20961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20961.FourierBound
public import Papers.arxiv_2609_20961.RootMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Range of the Hard-Core Mean on Finite Forests

Formalization of the endpoint bounds on the expected independent-set size $\mu_F(\lambda)$ for a
nonempty finite forest $F$:

1. Upper bound at $\lambda = 1 / 4$: $\mathbb{E}_{1/4} X \le n / 5$.
2. Partition function and mean at $\lambda = 1$: splitting each connected component tree across a
   rooted edge gives $\mathbb{P}_1(v \in I) = r_v / (1 + r_v + s_v) \ge r_v / (2 + r_v)$, and
   monotonicity of $r \mapsto (2 + r) \log(1 + r) / r$ on $(0, 1]$ yields
   $\log Z_F(1) \le 3 \log 2 \cdot \mu_F(1)$, i.e. $Q(1) \le 3 \log 2$.
3. Growth of $Q(\lambda) = \log Z_F(\lambda) / \mu_F(\lambda)$ for $\lambda \ge 1$: combining the
   log-derivative identities with the bipartite variance lower bound gives
   $\frac{d}{d\lambda}(\sqrt{\lambda / (1 + \lambda)} Q(\lambda)) \le
   (\lambda (1 + \lambda))^{-1/2}$, and integrating from $1$ to $\lambda$ yields
   $Q(\lambda) \le qUpperBound(\lambda)$.
4. Evaluation at $\lambda = 12$: $Z_F(12) \ge 13^{\alpha(F)}$ and sharp bounds on `qUpperBound 12`
   and $\log 13$ yield $\mathbb{E}_{12} X > \frac{17}{25} \alpha(F)$.

## Main declarations

- `Papers.arxiv_2609_20961.meanRatioQ`: logarithmic partition-to-mean ratio
  $Q(\lambda) = \log Z_G(\lambda) / \mu_G(\lambda)$.
- `Papers.arxiv_2609_20961.qUpperBound`: explicit upper-bound function $Q^*(\lambda)$ on the
  ratio $Q(\lambda)$ for $\lambda \ge 1$.
- `Papers.arxiv_2609_20961.forest_log_partitionFun_one_le`: bound
  $\log Z_F(1) \le 3 \log 2 \cdot \mu_F(1)$.
- `Papers.arxiv_2609_20961.meanRatioQ_le_qUpperBound`: differential inequality and integral
  bound $Q(\lambda) \le Q^*(\lambda)$ for $\lambda \ge 1$.
- `Papers.arxiv_2609_20961.forest_hardCoreMean_quarter_le`: upper bound
  $\mathbb{E}_{1/4} X \le n / 5$.
- `Papers.arxiv_2609_20961.forest_hardCoreMean_twelve_gt`: lower bound
  $\mathbb{E}_{12} X > \frac{17}{25} \alpha(F)$.
- `Papers.arxiv_2609_20961.forest_hardCoreMean_range`: combined endpoint mean range on nonempty
  finite forests.

## Source correspondence

- `tree_unimodality_edited.tex` (`arXiv:2609.20961`), Section 7, Proposition 7.1, Equations ,
  , , and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_20961

open MeasureTheory SimpleGraph

/-! ### 1. Definitions and Upper Bound at Quarter Fugacity -/

section Defs

/-- Logarithmic partition-to-mean ratio $Q(\lambda) = \log Z_G(\lambda) / \mu_G(\lambda)$. -/
noncomputable def meanRatioQ {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  Real.log (partitionFun G lam) / hardCoreMean G lam

/-- Definitional unfolding of `meanRatioQ`. -/
lemma meanRatioQ_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    meanRatioQ G lam = Real.log (partitionFun G lam) / hardCoreMean G lam := by rfl

/-- Upper bound function $Q^*(\lambda)$ for the ratio $Q(\lambda)$ at fugacity $\lambda \ge 1$. -/
noncomputable def qUpperBound (lam : ℝ) : ℝ :=
  Real.sqrt ((1 + lam) / lam) *
    (3 * Real.log 2 / Real.sqrt 2 +
      2 * Real.log ((Real.sqrt lam + Real.sqrt (1 + lam)) / (1 + Real.sqrt 2)))

/-- Definitional unfolding of `qUpperBound`. -/
lemma qUpperBound_def (lam : ℝ) :
    qUpperBound lam =
      Real.sqrt ((1 + lam) / lam) *
        (3 * Real.log 2 / Real.sqrt 2 +
          2 * Real.log ((Real.sqrt lam + Real.sqrt (1 + lam)) / (1 + Real.sqrt 2))) := by
  rfl

/-- At fugacity $\lambda = 1 / 4$, the hard-core mean of any finite graph on $n$ vertices is at
most $n / 5$. -/
theorem forest_hardCoreMean_quarter_le {V : Type*} [Fintype V] (F : SimpleGraph V) :
    hardCoreMean F (1 / 4) ≤ (Fintype.card V : ℝ) / 5 := by
  rw [hardCoreMean_eq_sum_hardCoreOccProb]
  have hterm : ∀ v : V, hardCoreOccProb F (1 / 4) v ≤ 1 / 5 := fun v ↦ by
    have h := hardCoreOccProb_le F (by norm_num : (0 : ℝ) ≤ 1 / 4) v
    norm_num at h
    exact h
  calc
    ∑ v : V, hardCoreOccProb F (1 / 4) v ≤ ∑ _v : V, (1 / 5 : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (Fintype.card V : ℝ) / 5 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Defs

/-! ### 2. Log-Partition Bound at Unit Fugacity -/

section UnitFugacity

private noncomputable def induceSetIso {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Set V}
    (h : S₁ = S₂) : G.induce S₁ ≃g G.induce S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def deleteVertexIsoSet {V : Type*} [Fintype V] (T : SimpleGraph V)
    {S : Set V} (x : ↥(setToFinset S)) :
    deleteVertex (T.induce (setToFinset S : Set V)) x ≃g
      T.induce (setToFinset (S \ {x.1}) : Set V) where
  toFun y := ⟨y.1.1, mem_setToFinset.mpr ⟨mem_setToFinset.mp y.1.2, fun h ↦
    Set.mem_compl_singleton_iff.mp (mem_setToFinset.mp y.2) (Subtype.ext h)⟩⟩
  invFun z := ⟨⟨z.1, mem_setToFinset.mpr (mem_setToFinset.mp z.2).1⟩, mem_setToFinset.mpr (by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    exact (mem_setToFinset.mp z.2).2 (congrArg Subtype.val h))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def deleteClosedNhbdBridgeIso {V : Type*} [Fintype V] (T : SimpleGraph V)
    {v p : V} :
    let Tv := T.induce (setToFinset (T.bridgeReachSet v p) : Set V)
    let vv : ↥(setToFinset (T.bridgeReachSet v p)) :=
      ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v p)⟩
    deleteClosedNhbd Tv vv ≃g
      T.induce (setToFinset ((T.bridgeReachSet v p \ {v}) ∩ (T.closedNeighborSet v)ᶜ) : Set V) where
  toFun y := ⟨y.1.1, mem_setToFinset.mpr (by
    have hy1 : y.1.1 ∈ T.bridgeReachSet v p := mem_setToFinset.mp y.1.2
    have hy2 : y.1 ∉ (T.induce (setToFinset (T.bridgeReachSet v p) : Set V)).closedNeighborSet
        ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v p)⟩ := mem_setToFinset.mp y.2
    rw [mem_closedNeighborSet] at hy2
    refine ⟨⟨hy1, fun heq ↦ hy2 (Or.inl (Subtype.ext heq))⟩, fun hc ↦ ?_⟩
    rw [T.mem_closedNeighborSet] at hc
    rcases hc with heq | hadj
    · exact hy2 (Or.inl (Subtype.ext heq))
    · exact hy2 (Or.inr hadj))⟩
  invFun z := ⟨⟨z.1, mem_setToFinset.mpr (mem_setToFinset.mp z.2).1.1⟩, mem_setToFinset.mpr (by
    have hz := mem_setToFinset.mp z.2
    rw [Set.mem_compl_iff, mem_closedNeighborSet]
    rintro (heq | hadj)
    · exact hz.1.2 (congrArg Subtype.val heq)
    · exact hz.2 ((T.mem_closedNeighborSet v z.1).mpr (Or.inr hadj)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma hardCoreOccProb_tree_root_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (v : V) :
    let r := rootOdds T v 1
    r / (2 + r) ≤ hardCoreOccProb T 1 v := by
  intro r
  have hr_pos : 0 < r := rootOdds_pos T v zero_lt_one
  rw [hardCoreOccProb_eq_rootOdds_div T v zero_le_one]
  exact div_le_div_of_nonneg_left hr_pos.le (by linarith) (by linarith)

private lemma partitionFun_biUnion_two {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) (hdisj : Disjoint A B)
    (hnoadj : ∀ u ∈ A, ∀ w ∈ B, ¬ G.Adj u w) (lam : ℝ) :
    partitionFun (G.induce ((A ∪ B : Finset V) : Set V)) lam =
      partitionFun (G.induce (A : Set V)) lam * partitionFun (G.induce (B : Set V)) lam := by
  let U : Bool → Finset V := fun b ↦ if b then A else B
  have hset : ((A ∪ B : Finset V) : Set V) = ((Finset.univ.biUnion U : Finset V) : Set V) := by
    rw [Finset.coe_inj]
    ext x
    simp [U]
  have hdisjU : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint U := by
    intro a _ b _ hab
    cases a <;> cases b
    · exact False.elim (hab rfl)
    · exact hdisj.symm
    · exact hdisj
    · exact False.elim (hab rfl)
  have hnoadjU : ∀ a ∈ (Finset.univ : Finset Bool), ∀ b ∈ (Finset.univ : Finset Bool),
      a ≠ b → ∀ u ∈ U a, ∀ w ∈ U b, ¬ G.Adj u w := by
    intro a _ b _ hab u hu w hw hadj
    cases a <;> cases b
    · exact hab rfl
    · exact hnoadj w hw u hu hadj.symm
    · exact hnoadj u hu w hw hadj
    · exact hab rfl
  rw [partitionFun_iso (induceSetIso G hset) lam,
    partitionFun_biUnion_eq_prod G Finset.univ U hdisjU hnoadjU lam, Fintype.prod_bool]
  simp [U]

private lemma tree_partitionFun_edge_split {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v p : V} (hvp : T.Adj v p) :
    let Tv := T.induce (setToFinset (T.bridgeReachSet v p) : Set V)
    let Tp := T.induce (setToFinset (T.bridgeReachSet p v) : Set V)
    let vv : ↥(setToFinset (T.bridgeReachSet v p)) :=
      ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v p)⟩
    let pp : ↥(setToFinset (T.bridgeReachSet p v)) :=
      ⟨p, mem_setToFinset.mpr (T.self_mem_bridgeReachSet p v)⟩
    let rv := rootOdds Tv vv 1
    let sv := rootOdds Tp pp 1
    partitionFun (deleteClosedNhbd T v) 1 =
        rv * partitionFun (deleteVertex Tv vv) 1 * partitionFun (deleteVertex Tp pp) 1 ∧
      partitionFun (deleteVertex T v) 1 =
        (1 + sv) * partitionFun (deleteVertex Tv vv) 1 * partitionFun (deleteVertex Tp pp) 1 := by
  classical
  intro Tv Tp vv pp rv sv
  have hbr : T.IsBridge s(v, p) := hT.isBridge_of_adj hvp
  have hpv_notMem : v ∉ T.bridgeReachSet p v := hbr.notMem_bridgeReachSet_swap
  have hdisj_sides : Disjoint (T.bridgeReachSet v p) (T.bridgeReachSet p v) :=
    hbr.disjoint_bridgeReachSet
  have hcomp_sdiff : ({v}ᶜ : Set V) = (T.bridgeReachSet v p \ {v}) ∪ T.bridgeReachSet p v := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hxv
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap v p x with hx | hx
      · exact Or.inl ⟨hx, hxv⟩
      · exact Or.inr hx
    · rintro (⟨_, hxv⟩ | hx)
      · exact hxv
      · exact fun h ↦ hpv_notMem (h ▸ hx)
  have hnhbd_sdiff :
      (T.closedNeighborSet v)ᶜ =
        ((T.bridgeReachSet v p \ {v}) ∩ (T.closedNeighborSet v)ᶜ) ∪
          (T.bridgeReachSet p v \ {p}) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, T.mem_closedNeighborSet]
    constructor
    · intro hx
      push Not at hx
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap v p x with hxv | hxp
      · exact Or.inl ⟨⟨hxv, hx.1⟩, fun h ↦ h.elim hx.1 hx.2⟩
      · exact Or.inr ⟨hxp, fun h ↦ hx.2 (h ▸ hvp)⟩
    · rintro (⟨⟨_, _⟩, hnx⟩ | ⟨hxp, hnp⟩)
      · exact hnx
      · rintro (rfl | hvx)
        · exact hpv_notMem hxp
        · exact hnp (right_eq_of_mem_bridgeReachSet_of_notMem_of_adj
            (T.self_mem_bridgeReachSet v p) (fun h ↦ Set.disjoint_left.mp hdisj_sides h hxp) hvx)
  have hpart_delV :
      partitionFun (deleteVertex T v) 1 =
        partitionFun (deleteVertex Tv vv) 1 * partitionFun Tp 1 := by
    let A := setToFinset (T.bridgeReachSet v p \ {v})
    let B := setToFinset (T.bridgeReachSet p v)
    have hset_eq : (setToFinset ({v}ᶜ : Set V) : Set V) = ((A ∪ B : Finset V) : Set V) := by
      rw [coe_setToFinset, hcomp_sdiff]
      ext x
      simp [A, B]
    have hdisjAB : Disjoint A B := by
      rw [← Finset.disjoint_coe, coe_setToFinset, coe_setToFinset]
      exact hdisj_sides.mono Set.sdiff_subset Set.Subset.rfl
    have hnoadjAB : ∀ u ∈ A, ∀ w ∈ B, ¬ T.Adj u w := by
      intro u hu w hw hadj
      have hu' := mem_setToFinset.mp hu
      have hw' := mem_setToFinset.mp hw
      exact hu'.2 (hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hu'.1 hw' (Or.inl hadj)).1
    rw [partitionFun_iso (induceSetIso T hset_eq) 1,
      partitionFun_biUnion_two T A B hdisjAB hnoadjAB 1,
      partitionFun_iso (deleteVertexIsoSet T vv).symm 1]
  have hpart_delN :
      partitionFun (deleteClosedNhbd T v) 1 =
        partitionFun (deleteClosedNhbd Tv vv) 1 * partitionFun (deleteVertex Tp pp) 1 := by
    let A := setToFinset ((T.bridgeReachSet v p \ {v}) ∩ (T.closedNeighborSet v)ᶜ)
    let B := setToFinset (T.bridgeReachSet p v \ {p})
    have hset_eq : (setToFinset (T.closedNeighborSet v)ᶜ : Set V) =
        ((A ∪ B : Finset V) : Set V) := by
      rw [coe_setToFinset, hnhbd_sdiff]
      ext x
      simp [A, B]
    have hdisjAB : Disjoint A B := by
      rw [← Finset.disjoint_coe, coe_setToFinset, coe_setToFinset]
      exact hdisj_sides.mono (Set.inter_subset_left.trans Set.sdiff_subset) Set.sdiff_subset
    have hnoadjAB : ∀ u ∈ A, ∀ w ∈ B, ¬ T.Adj u w := by
      intro u hu w hw hadj
      have hu' := (mem_setToFinset.mp hu).1
      have hw' := (mem_setToFinset.mp hw).1
      exact hu'.2 (hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hu'.1 hw' (Or.inl hadj)).1
    rw [partitionFun_iso (induceSetIso T hset_eq) 1,
      partitionFun_biUnion_two T A B hdisjAB hnoadjAB 1,
      partitionFun_iso (deleteClosedNhbdBridgeIso T).symm 1,
      partitionFun_iso (deleteVertexIsoSet T pp).symm 1]
  have hrv :
      partitionFun (deleteClosedNhbd Tv vv) 1 = rv * partitionFun (deleteVertex Tv vv) 1 := by
    have hZ0 := (partitionFun_pos (deleteVertex Tv vv) zero_le_one).ne'
    change partitionFun (deleteClosedNhbd Tv vv) 1 =
      rootOdds Tv vv 1 * partitionFun (deleteVertex Tv vv) 1
    rw [rootOdds_def, one_mul, div_mul_cancel₀ _ hZ0]
  have hsv : partitionFun Tp 1 = (1 + sv) * partitionFun (deleteVertex Tp pp) 1 :=
    partitionFun_eq_one_add_rootOdds_mul Tp pp zero_le_one
  rw [hpart_delN, hpart_delV, hrv, hsv]
  constructor <;> ring

private lemma hardCoreOccProb_tree_nonroot_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v : V} (hvr : v ≠ r) :
    let p := hT.rootParent r v
    let Tv := T.induce (setToFinset (T.bridgeReachSet v p) : Set V)
    let vv : ↥(setToFinset (T.bridgeReachSet v p)) :=
      ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v p)⟩
    let rv := rootOdds Tv vv 1
    rv / (2 + rv) ≤ hardCoreOccProb T 1 v := by
  intro p Tv vv rv
  have hvp : T.Adj v p := hT.adj_rootParent_of_ne hvr
  let Tp := T.induce (setToFinset (T.bridgeReachSet p v) : Set V)
  let pp : ↥(setToFinset (T.bridgeReachSet p v)) :=
    ⟨p, mem_setToFinset.mpr (T.self_mem_bridgeReachSet p v)⟩
  let sv := rootOdds Tp pp 1
  have hTp_tree : Tp.IsTree := by
    change (T.induce (setToFinset (T.bridgeReachSet p v) : Set V)).IsTree
    rw [coe_setToFinset]
    exact hT.isTree_induce_bridgeReachSet p v
  have hrv_pos : 0 < rv := rootOdds_pos Tv vv zero_lt_one
  have hsv_pos : 0 < sv := rootOdds_pos Tp pp zero_lt_one
  have hsv_le : sv ≤ 1 := rootOdds_tree_le_lam hTp_tree pp zero_lt_one
  obtain ⟨hdelN, hdelV⟩ := tree_partitionFun_edge_split hT hvp
  have hZ : partitionFun T 1 =
      (1 + rv + sv) * partitionFun (deleteVertex Tv vv) 1 *
        partitionFun (deleteVertex Tp pp) 1 := by
    rw [partitionFun_eq_deleteVertex_add T v 1, hdelV, hdelN]
    change (1 + sv) * partitionFun (deleteVertex Tv vv) 1 * partitionFun (deleteVertex Tp pp) 1 +
      1 * (rv * partitionFun (deleteVertex Tv vv) 1 * partitionFun (deleteVertex Tp pp) 1) = _
    ring
  have hZv_pos := partitionFun_pos (deleteVertex Tv vv) zero_le_one
  have hZp_pos := partitionFun_pos (deleteVertex Tp pp) zero_le_one
  have hocc : hardCoreOccProb T 1 v = rv / (1 + rv + sv) := by
    rw [hardCoreOccProb_eq_div, one_mul, hdelN, hZ]
    change rv * partitionFun (deleteVertex Tv vv) 1 * partitionFun (deleteVertex Tp pp) 1 /
        ((1 + rv + sv) * partitionFun (deleteVertex Tv vv) 1 *
          partitionFun (deleteVertex Tp pp) 1) =
      rv / (1 + rv + sv)
    have hprod_ne : partitionFun (deleteVertex Tv vv) 1 *
        partitionFun (deleteVertex Tp pp) 1 ≠ 0 := (mul_pos hZv_pos hZp_pos).ne'
    have h1rs : 1 + rv + sv ≠ 0 := by linarith
    field_simp [hprod_ne, h1rs]
  rw [hocc]
  exact div_le_div_of_nonneg_left hrv_pos.le (by linarith) (by linarith)

private lemma x_sub_inv_sub_two_log_nonneg {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ x - x⁻¹ - 2 * Real.log x := by
  let f : ℝ → ℝ := fun t ↦ t - t⁻¹ - 2 * Real.log t
  have hcont : ContinuousOn f (Set.Icc 1 x) := by
    refine ((continuousOn_id.sub (continuousOn_id.inv₀ fun t ht ↦ ?_)).sub
      (continuousOn_const.mul (ContinuousOn.log continuousOn_id fun t ht ↦ ?_))) <;>
      exact (by linarith [ht.1] : t ≠ 0)
  have hderiv : ∀ t ∈ interior (Set.Icc 1 x),
      HasDerivWithinAt f ((1 - t⁻¹) ^ 2) (interior (Set.Icc 1 x)) t := by
    intro t ht
    rw [interior_Icc, Set.mem_Ioo] at ht
    have ht_pos : 0 < t := by linarith
    have hd := ((hasDerivAt_id' t).sub (hasDerivAt_inv ht_pos.ne')).sub
      ((Real.hasDerivAt_log ht_pos.ne').const_mul 2)
    have hval : 1 - -(t ^ 2)⁻¹ - 2 * t⁻¹ = (1 - t⁻¹) ^ 2 := by
      field_simp [ht_pos.ne']
      ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn f (Set.Icc 1 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 x) hcont hderiv
      fun t _ ↦ sq_nonneg (1 - t⁻¹)
  have hf1 : f 1 = 0 := by simp [f]
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rwa [hf1] at hle

private lemma log_one_add_mul_two_add_div_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.log (1 + r) ≤ 3 * Real.log 2 * (r / (2 + r)) := by
  let g : ℝ → ℝ := fun t ↦ (2 + t) * Real.log (1 + t) / t
  have hcont : ContinuousOn g (Set.Icc r 1) := by
    refine ContinuousOn.div
      ((continuousOn_const.add continuousOn_id).mul
        (ContinuousOn.log (continuousOn_const.add continuousOn_id)
          fun t ht ↦ by linarith [ht.1]))
      continuousOn_id
      fun t ht ↦ by linarith [ht.1]
  have hderiv : ∀ t ∈ interior (Set.Icc r 1),
      HasDerivWithinAt g (((1 + t) - (1 + t)⁻¹ - 2 * Real.log (1 + t)) / t ^ 2)
        (interior (Set.Icc r 1)) t := by
    intro t ht
    rw [interior_Icc, Set.mem_Ioo] at ht
    have ht0 : 0 < t := lt_trans hr0 ht.1
    have h1t : 0 < 1 + t := by linarith
    have hlog_d : HasDerivAt (fun s ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1t.ne'
      simpa using h
    have hlin_d : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_add (hasDerivAt_id' t)
    have hnum_d : HasDerivAt (fun s ↦ (2 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (2 + t) * (1 + t)⁻¹) t :=
      hlin_d.fun_mul hlog_d
    have hg_d := hnum_d.fun_div (hasDerivAt_id' t) ht0.ne'
    have hval : ((1 * Real.log (1 + t) + (2 + t) * (1 + t)⁻¹) * t -
        (2 + t) * Real.log (1 + t) * 1) / t ^ 2 =
        ((1 + t) - (1 + t)⁻¹ - 2 * Real.log (1 + t)) / t ^ 2 := by
      field_simp [ht0.ne', h1t.ne']
      ring
    rw [hval] at hg_d
    exact hg_d.hasDerivWithinAt
  have hmono : MonotoneOn g (Set.Icc r 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) hcont hderiv fun t ht ↦ ?_
    rw [interior_Icc, Set.mem_Ioo] at ht
    have h1t : (1 : ℝ) ≤ 1 + t := by linarith [lt_trans hr0 ht.1]
    exact div_nonneg (x_sub_inv_sub_two_log_nonneg h1t) (sq_nonneg t)
  have hle : g r ≤ g 1 := hmono (Set.left_mem_Icc.mpr hr1) (Set.right_mem_Icc.mpr hr1) hr1
  have hg1 : g 1 = 3 * Real.log 2 := by
    dsimp [g]
    norm_num
  rw [hg1] at hle
  have h2r_pos : 0 < 2 + r := by linarith
  calc
    Real.log (1 + r) = g r * (r / (2 + r)) := by
      dsimp [g]
      field_simp [hr0.ne', h2r_pos.ne']
    _ ≤ 3 * Real.log 2 * (r / (2 + r)) :=
      mul_le_mul_of_nonneg_right hle (div_nonneg hr0.le h2r_pos.le)

private lemma bridgeReachSet_induce_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {x y z : V} (hxy : T.Adj x y) (hxz : T.Adj x z) (hzy : z ≠ y) :
    let Tx := T.induce (setToFinset (T.bridgeReachSet x y) : Set V)
    let xx : ↥(setToFinset (T.bridgeReachSet x y)) :=
      ⟨x, mem_setToFinset.mpr (T.self_mem_bridgeReachSet x y)⟩
    let zz : ↥(setToFinset (T.bridgeReachSet x y)) :=
      ⟨z, mem_setToFinset.mpr (by
        rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
        exact Set.mem_insert_of_mem x (Set.mem_biUnion ⟨hxz, hzy⟩
          (T.self_mem_bridgeReachSet z x)))⟩
    Subtype.val '' Tx.bridgeReachSet zz xx = T.bridgeReachSet z x := by
  intro Tx xx zz
  have hbr_xy : T.IsBridge s(x, y) := hT.isBridge_of_adj hxy
  have hbr_zx : T.IsBridge s(z, x) := hT.isBridge_of_adj hxz.symm
  have hzx_sub : T.bridgeReachSet z x ⊆ T.bridgeReachSet x y := by
    rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
    intro w hw
    exact Set.mem_insert_of_mem x (Set.mem_biUnion ⟨hxz, hzy⟩ hw)
  have hmem_iff : ∀ a ∈ Tx.bridgeReachSet zz xx, a.1 ∈ T.bridgeReachSet z x := by
    intro a ha
    rcases mem_bridgeReachSet.mp ha with ⟨p⟩
    let f : Tx.deleteEdges {s(zz, xx)} →g T.deleteEdges {s(z, x)} :=
      ⟨Subtype.val, fun {u₁ u₂} hu ↦ by
        rw [deleteEdges_adj] at hu ⊢
        refine ⟨hu.1, fun hsym ↦ hu.2 ?_⟩
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)⟩
    exact mem_bridgeReachSet.mpr ⟨p.map f⟩
  ext w
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact hmem_iff a ha
  · intro hw
    have hw_xy : w ∈ T.bridgeReachSet x y := hzx_sub hw
    refine ⟨⟨w, mem_setToFinset.mpr hw_xy⟩, ?_, rfl⟩
    have hq_sub : ∀ u ∈ T.bridgeReachSet z x, u ∈ T.bridgeReachSet x y := fun _ hu ↦ hzx_sub hu
    rcases mem_bridgeReachSet.mp hw with ⟨q⟩
    have hwalk : ∀ {a b : V} (q : (T.deleteEdges {s(z, x)}).Walk a b),
        ∀ (ha : a ∈ T.bridgeReachSet z x) (hb : b ∈ T.bridgeReachSet z x),
        (Tx.deleteEdges {s(zz, xx)}).Reachable
          ⟨a, mem_setToFinset.mpr (hq_sub a ha)⟩
          ⟨b, mem_setToFinset.mpr (hq_sub b hb)⟩ := by
      intro a b q ha hb
      induction q with
      | nil => exact Reachable.refl _
      | @cons a b c hab qbc ih =>
        have hb' : b ∈ T.bridgeReachSet z x := by
          rcases mem_bridgeReachSet.mp ha with ⟨qa⟩
          exact mem_bridgeReachSet.mpr ⟨qa.concat hab⟩
        have hadj_Tx : (Tx.deleteEdges {s(zz, xx)}).Adj
            ⟨a, mem_setToFinset.mpr (hq_sub a ha)⟩
            ⟨b, mem_setToFinset.mpr (hq_sub b hb')⟩ := by
          rw [deleteEdges_adj] at hab ⊢
          refine ⟨hab.1, fun hsym ↦ hab.2 ?_⟩
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        exact hadj_Tx.reachable.trans (ih hb' hb)
    exact hwalk q (T.self_mem_bridgeReachSet z x) hw

private noncomputable def childSubtree_bridgeReachSet_iso {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {x y z : V} (hxy : T.Adj x y) (hxz : T.Adj x z)
    (hzy : z ≠ y) :
    let Tx := T.induce (setToFinset (T.bridgeReachSet x y) : Set V)
    let xx : ↥(setToFinset (T.bridgeReachSet x y)) :=
      ⟨x, mem_setToFinset.mpr (T.self_mem_bridgeReachSet x y)⟩
    let zz : ↥(setToFinset (T.bridgeReachSet x y)) :=
      ⟨z, mem_setToFinset.mpr (by
        rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
        exact Set.mem_insert_of_mem x (Set.mem_biUnion ⟨hxz, hzy⟩
          (T.self_mem_bridgeReachSet z x)))⟩
    childSubtree Tx xx zz ≃g T.induce (setToFinset (T.bridgeReachSet z x) : Set V) :=
  let Tx := T.induce (setToFinset (T.bridgeReachSet x y) : Set V)
  let xx : ↥(setToFinset (T.bridgeReachSet x y)) :=
    ⟨x, mem_setToFinset.mpr (T.self_mem_bridgeReachSet x y)⟩
  let zz : ↥(setToFinset (T.bridgeReachSet x y)) :=
    ⟨z, mem_setToFinset.mpr (by
      rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
      exact Set.mem_insert_of_mem x (Set.mem_biUnion ⟨hxz, hzy⟩
        (T.self_mem_bridgeReachSet z x)))⟩
  have hzx_sub : T.bridgeReachSet z x ⊆ T.bridgeReachSet x y := by
    rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
    intro w hw
    exact Set.mem_insert_of_mem x (Set.mem_biUnion ⟨hxz, hzy⟩ hw)
  have hreach_eq := bridgeReachSet_induce_eq hT hxy hxz hzy
  { toFun := fun a ↦ ⟨a.1.1, mem_setToFinset.mpr (hreach_eq ▸
      ⟨a.1, mem_setToFinset.mp a.2, rfl⟩)⟩
    invFun := fun b ↦ ⟨⟨b.1, mem_setToFinset.mpr (hzx_sub (mem_setToFinset.mp b.2))⟩,
      mem_setToFinset.mpr (by
        have hb : b.1 ∈ Subtype.val '' Tx.bridgeReachSet zz xx :=
          hreach_eq.symm ▸ mem_setToFinset.mp b.2
        rcases hb with ⟨a, ha, hba⟩
        have hsub : a = ⟨b.1, mem_setToFinset.mpr (hzx_sub (mem_setToFinset.mp b.2))⟩ :=
          Subtype.ext hba
        exact hsub ▸ ha)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

private lemma partitionFun_bridgeReachSet_eq_prod {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∀ x y : V, T.Adj x y → hT.rootParent r x = y →
      partitionFun (T.induce (setToFinset (T.bridgeReachSet x y) : Set V)) lam =
        ∏ v ∈ setToFinset (T.bridgeReachSet x y),
          (1 + rootOdds (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V))
            ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩ lam) := by
  classical
  have hrec : ∀ n : ℕ, ∀ x y : V, T.Adj x y → hT.rootParent r x = y →
      (setToFinset (T.bridgeReachSet x y)).card = n →
      partitionFun (T.induce (setToFinset (T.bridgeReachSet x y) : Set V)) lam =
        ∏ v ∈ setToFinset (T.bridgeReachSet x y),
          (1 + rootOdds (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V))
            ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩ lam) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y hxy hpx hcard
      let Tx := T.induce (setToFinset (T.bridgeReachSet x y) : Set V)
      let xx : ↥(setToFinset (T.bridgeReachSet x y)) :=
        ⟨x, mem_setToFinset.mpr (T.self_mem_bridgeReachSet x y)⟩
      have hTx : Tx.IsTree := by
        change (T.induce (setToFinset (T.bridgeReachSet x y) : Set V)).IsTree
        rw [coe_setToFinset]
        exact hT.isTree_induce_bridgeReachSet x y
      have hfac := partitionFun_tree_eq_one_add_rootOdds_mul_prod hTx xx hlam
      have hx_ne : x ≠ r := by
        intro hxr
        subst hxr
        rw [hT.rootParent_self] at hpx
        exact hxy.ne hpx
      have hbr_xy : T.IsBridge s(x, y) := hT.isBridge_of_adj hxy
      have hy_notMem : y ∉ T.bridgeReachSet x y := hbr_xy.notMem_bridgeReachSet
      let Nxy := setToFinset (T.neighborSet x \ {y})
      let emb : Nxy → ↥(setToFinset (T.bridgeReachSet x y)) :=
        fun z ↦ ⟨z.1, mem_setToFinset.mpr (by
          rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
          have hz := mem_setToFinset.mp z.2
          exact Set.mem_insert_of_mem x (Set.mem_biUnion hz (T.self_mem_bridgeReachSet z.1 x)))⟩
      let hN_equiv : ↥(setToFinset (Tx.neighborSet xx)) ≃ Nxy :=
        { toFun := fun i ↦ ⟨i.1.1, mem_setToFinset.mpr
            ⟨(mem_setToFinset.mp i.2 : Tx.Adj xx i.1), fun hiy ↦ by
              have hi_mem : i.1.1 ∈ T.bridgeReachSet x y := mem_setToFinset.mp i.1.2
              rw [hiy] at hi_mem
              exact hy_notMem hi_mem⟩⟩
          invFun := fun z ↦ ⟨emb z, mem_setToFinset.mpr (mem_setToFinset.mp z.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hprod_children :
          (∏ i ∈ setToFinset (Tx.neighborSet xx), partitionFun (childSubtree Tx xx i) lam) =
            ∏ z ∈ Nxy,
              partitionFun (T.induce (setToFinset (T.bridgeReachSet z x) : Set V)) lam := by
        rw [← Finset.prod_coe_sort (setToFinset (Tx.neighborSet xx)),
          ← Finset.prod_coe_sort Nxy]
        refine Fintype.prod_equiv hN_equiv _ _ fun i ↦ ?_
        have hiz := mem_setToFinset.mp (hN_equiv i).2
        have hiso := childSubtree_bridgeReachSet_iso hT hxy hiz.1 hiz.2
        exact partitionFun_iso hiso lam
      have hchild_parent : ∀ z ∈ Nxy, hT.rootParent r z = x := by
        intro z hz
        have hzx := mem_setToFinset.mp hz
        have hne_z : z ≠ r := by
          intro hzr
          subst hzr
          have hx_dist := hT.dist_rootParent_add_one hx_ne
          rw [hpx] at hx_dist
          have hxz_dist : T.dist x z = 1 := dist_eq_one_iff_adj.mpr hzx.1
          have hyz : T.dist y z = 0 := by omega
          exact hzx.2 (hT.connected.dist_eq_zero_iff.mp hyz).symm
        rw [hT.rootParent_eq_iff]
        refine Or.inr ⟨hne_z, hzx.1.symm, ?_⟩
        have hx_dist := hT.dist_rootParent_add_one hx_ne
        have hadj_or := (hT.adj_iff_rootParent r x z).mp hzx.1
        rcases hadj_or.2 with hpxz | hpzx
        · exact absurd (hpx.symm.trans hpxz).symm hzx.2
        · have hz_dist := hT.dist_rootParent_add_one hne_z
          rw [hpzx] at hz_dist
          omega
      have hchild_lt : ∀ z ∈ Nxy, (setToFinset (T.bridgeReachSet z x)).card < n := by
        intro z hz
        have hzx := mem_setToFinset.mp hz
        have hsub : setToFinset (T.bridgeReachSet z x) ⊂ setToFinset (T.bridgeReachSet x y) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, mem_setToFinset.mpr (T.self_mem_bridgeReachSet x y), ?_⟩
            simp only [mem_setToFinset]
            exact (hT.isBridge_of_adj hzx.1.symm).notMem_bridgeReachSet
          · intro w hw
            rw [mem_setToFinset] at hw ⊢
            rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
            exact Set.mem_insert_of_mem x (Set.mem_biUnion hzx hw)
        rw [← hcard]
        exact Finset.card_lt_card hsub
      have hchild_eq :
          (∏ z ∈ Nxy, partitionFun (T.induce (setToFinset (T.bridgeReachSet z x) : Set V)) lam) =
            ∏ z ∈ Nxy, ∏ v ∈ setToFinset (T.bridgeReachSet z x),
              (1 + rootOdds
                (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V))
                ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩
                lam) := by
        refine Finset.prod_congr rfl fun z hz ↦ ?_
        have hzx := mem_setToFinset.mp hz
        exact ih _ (hchild_lt z hz) z x hzx.1.symm (hchild_parent z hz) rfl
      have hbi_eq : setToFinset (T.bridgeReachSet x y) =
          insert x (Nxy.biUnion fun z ↦ setToFinset (T.bridgeReachSet z x)) := by
        ext w
        simp only [Finset.mem_insert, Finset.mem_biUnion, mem_setToFinset]
        rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy]
        simp [Nxy]
      have hx_notMem_bi : x ∉ Nxy.biUnion fun z ↦ setToFinset (T.bridgeReachSet z x) := by
        simp only [Finset.mem_biUnion, mem_setToFinset, not_exists, not_and]
        intro z hz
        exact (hT.isBridge_of_adj (mem_setToFinset.mp hz).1.symm).notMem_bridgeReachSet
      have hdisj_N : (Nxy : Set V).PairwiseDisjoint
          (fun z ↦ setToFinset (T.bridgeReachSet z x)) := by
        intro z₁ hz₁ z₂ hz₂ hne
        rw [Function.onFun, ← Finset.disjoint_coe, coe_setToFinset, coe_setToFinset]
        have h1 := (mem_setToFinset.mp hz₁).1
        have h2 := (mem_setToFinset.mp hz₂).1
        exact hT.pairwise_disjoint_bridgeReachSet_neighborSet x
          (i := ⟨z₁, h1⟩) (j := ⟨z₂, h2⟩) (fun h ↦ hne (congrArg Subtype.val h))
      have hx_root_odds : rootOdds Tx xx lam =
          rootOdds (T.induce (setToFinset (T.bridgeReachSet x (hT.rootParent r x)) : Set V))
            ⟨x, mem_setToFinset.mpr (T.self_mem_bridgeReachSet x (hT.rootParent r x))⟩ lam := by
        subst hpx
        rfl
      rw [hfac, hprod_children, hchild_eq, hx_root_odds, ← Finset.prod_biUnion hdisj_N]
      let f : V → ℝ := fun v ↦
        1 + rootOdds (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V))
          ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩ lam
      change f x * ∏ v ∈ Nxy.biUnion (fun z ↦ setToFinset (T.bridgeReachSet z x)), f v =
        ∏ v ∈ setToFinset (T.bridgeReachSet x y), f v
      rw [← Finset.prod_insert hx_notMem_bi, ← hbi_eq]
  intro x y hxy hpx
  exact hrec (setToFinset (T.bridgeReachSet x y)).card x y hxy hpx rfl

private lemma tree_log_partitionFun_one_le {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    Real.log (partitionFun T 1) ≤ 3 * Real.log 2 * hardCoreMean T 1 := by
  classical
  have hne : Nonempty V := hT.nonempty
  obtain ⟨r⟩ := hne
  let descOdds : V → ℝ := fun v ↦
    if _ : v = r then rootOdds T r 1
    else rootOdds (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V))
      ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩ 1
  have hterm_le : ∀ v : V, Real.log (1 + descOdds v) ≤ 3 * Real.log 2 * hardCoreOccProb T 1 v := by
    intro v
    by_cases hvr : v = r
    · subst hvr
      have hrv_def : descOdds v = rootOdds T v 1 := dite_eq_left rfl
      rw [hrv_def]
      have hpos : 0 < rootOdds T v 1 := rootOdds_pos T v zero_lt_one
      have hle1 : rootOdds T v 1 ≤ 1 := rootOdds_tree_le_lam hT v zero_lt_one
      exact (log_one_add_mul_two_add_div_le hpos hle1).trans
        (mul_le_mul_of_nonneg_left (hardCoreOccProb_tree_root_ge v)
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
    · have hrv_def : descOdds v =
          rootOdds (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V))
            ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩ 1 :=
        dite_eq_right hvr
      rw [hrv_def]
      let Tv := T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V)
      let vv : ↥(setToFinset (T.bridgeReachSet v (hT.rootParent r v))) :=
        ⟨v, mem_setToFinset.mpr (T.self_mem_bridgeReachSet v (hT.rootParent r v))⟩
      have hTv : Tv.IsTree := by
        change (T.induce (setToFinset (T.bridgeReachSet v (hT.rootParent r v)) : Set V)).IsTree
        rw [coe_setToFinset]
        exact hT.isTree_induce_bridgeReachSet v (hT.rootParent r v)
      have hpos : 0 < rootOdds Tv vv 1 := rootOdds_pos Tv vv zero_lt_one
      have hle1 : rootOdds Tv vv 1 ≤ 1 := rootOdds_tree_le_lam hTv vv zero_lt_one
      exact (log_one_add_mul_two_add_div_le hpos hle1).trans
        (mul_le_mul_of_nonneg_left (hardCoreOccProb_tree_nonroot_ge hT hvr)
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))))
  have hpart_prod : partitionFun T 1 = ∏ v : V, (1 + descOdds v) := by
    have hfac := partitionFun_tree_eq_one_add_rootOdds_mul_prod hT r zero_le_one
    have hchild_parent : ∀ i ∈ setToFinset (T.neighborSet r), hT.rootParent r i = r := by
      intro i hi
      have hri : T.Adj r i := mem_setToFinset.mp hi
      rw [hT.rootParent_eq_iff]
      refine Or.inr ⟨hri.ne.symm, hri.symm, ?_⟩
      rw [T.dist_self, dist_eq_one_iff_adj.mpr hri.symm]
      omega
    have hprod_eq : (∏ i ∈ setToFinset (T.neighborSet r), partitionFun (childSubtree T r i) 1) =
        ∏ i ∈ setToFinset (T.neighborSet r), ∏ v ∈ setToFinset (T.bridgeReachSet i r),
          (1 + descOdds v) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hri : T.Adj r i := mem_setToFinset.mp hi
      rw [partitionFun_bridgeReachSet_eq_prod hT r 1 zero_le_one i r hri.symm (hchild_parent i hi)]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvr : v ≠ r := fun h ↦ by
        rw [h] at hv
        exact (hT.isBridge_of_adj hri).notMem_bridgeReachSet_swap (mem_setToFinset.mp hv)
      simp only [descOdds, dite_eq_right hvr]
    have hbi : (Finset.univ : Finset V) =
        insert r ((setToFinset (T.neighborSet r)).biUnion
          fun i ↦ setToFinset (T.bridgeReachSet i r)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, mem_setToFinset, true_iff]
      by_cases hvr : v = r
      · exact Or.inl hvr
      · have hvc : v ∈ ({r}ᶜ : Set V) := hvr
        rw [← hT.biUnion_bridgeReachSet_neighborSet r] at hvc
        simp only [Set.mem_iUnion] at hvc
        obtain ⟨i, hi, hiv⟩ := hvc
        exact Or.inr ⟨i, hi, hiv⟩
    have hr_notMem : r ∉ (setToFinset (T.neighborSet r)).biUnion
        fun i ↦ setToFinset (T.bridgeReachSet i r) := by
      simp only [Finset.mem_biUnion, mem_setToFinset, not_exists, not_and]
      intro i hi
      exact (hT.isBridge_of_adj hi).notMem_bridgeReachSet_swap
    have hdisj : ((setToFinset (T.neighborSet r) : Finset V) : Set V).PairwiseDisjoint
        (fun i ↦ setToFinset (T.bridgeReachSet i r)) := by
      intro i hi j hj hij
      rw [Function.onFun, ← Finset.disjoint_coe, coe_setToFinset, coe_setToFinset]
      exact hT.pairwise_disjoint_bridgeReachSet_neighborSet r
        (i := ⟨i, mem_setToFinset.mp hi⟩) (j := ⟨j, mem_setToFinset.mp hj⟩)
        (fun h ↦ hij (congrArg Subtype.val h))
    have hroot : 1 + rootOdds T r 1 = 1 + descOdds r := by simp [descOdds]
    rw [hfac, hprod_eq, hroot, ← Finset.prod_biUnion hdisj]
    let f : V → ℝ := fun v ↦ 1 + descOdds v
    change f r * ∏ v ∈ (setToFinset (T.neighborSet r)).biUnion
        (fun i ↦ setToFinset (T.bridgeReachSet i r)), f v = ∏ v : V, f v
    rw [← Finset.prod_insert hr_notMem, ← hbi]
  have hlog_eq : Real.log (partitionFun T 1) = ∑ v : V, Real.log (1 + descOdds v) := by
    rw [hpart_prod, Real.log_prod]
    intro v _
    have hpos : 0 < descOdds v := by
      by_cases hvr : v = r
      · subst hvr
        simp only [descOdds, dite_eq_left rfl]
        exact rootOdds_pos T v zero_lt_one
      · simp only [descOdds, dite_eq_right hvr]
        exact rootOdds_pos _ _ zero_lt_one
    linarith
  rw [hlog_eq, hardCoreMean_eq_sum_hardCoreOccProb, Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ ↦ hterm_le v

private noncomputable def univInduceIso {V : Type*} (G : SimpleGraph V) :
    G ≃g G.induce (Set.univ : Set V) where
  toFun v := ⟨v, trivial⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def connectedComponentIsoInduce {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) :
    c.toSimpleGraph ≃g G.induce (setToFinset c.supp : Set V) where
  toFun u := ⟨u.1, mem_setToFinset.mpr ((c.mem_supp_iff u.1).mpr u.2)⟩
  invFun u := ⟨u.1, (c.mem_supp_iff u.1).mp (mem_setToFinset.mp u.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {u v} ↦ c.toSimpleGraph_adj u.2 v.2

/-- Log-partition bound $\log Z_F(1) \le 3 \log 2 \cdot \mu_F(1)$ for any finite forest $F$. -/
theorem forest_log_partitionFun_one_le {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    Real.log (partitionFun F 1) ≤ 3 * Real.log 2 * hardCoreMean F 1 := by
  classical
  let s : Finset F.ConnectedComponent := Finset.univ.image F.connectedComponentMk
  let U : F.ConnectedComponent → Finset V := fun c ↦ setToFinset c.supp
  have hbi : ((s.biUnion U : Finset V) : Set V) = Set.univ := by
    ext v
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, mem_setToFinset, Set.mem_univ, iff_true, U, s]
    exact ⟨F.connectedComponentMk v, ⟨v, rfl⟩,
      (ConnectedComponent.mem_supp_iff (F.connectedComponentMk v) v).mpr rfl⟩
  have hdisj : (s : Set F.ConnectedComponent).PairwiseDisjoint U := by
    intro c₁ _ c₂ _ hc
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 : F.connectedComponentMk v = c₁ :=
      (ConnectedComponent.mem_supp_iff c₁ v).mp (mem_setToFinset.mp hv₁)
    have h2 : F.connectedComponentMk v = c₂ :=
      (ConnectedComponent.mem_supp_iff c₂ v).mp (mem_setToFinset.mp hv₂)
    exact hc (h1.symm.trans h2)
  have hnoadj : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → ∀ u ∈ U c₁, ∀ w ∈ U c₂, ¬ F.Adj u w := by
    intro c₁ _ c₂ _ hc u hu w hw hadj
    have h1 : F.connectedComponentMk u = c₁ :=
      (ConnectedComponent.mem_supp_iff c₁ u).mp (mem_setToFinset.mp hu)
    have h2 : F.connectedComponentMk w = c₂ :=
      (ConnectedComponent.mem_supp_iff c₂ w).mp (mem_setToFinset.mp hw)
    exact hc (h1.symm.trans ((ConnectedComponent.sound hadj.reachable).trans h2))
  have hiso_univ := univInduceIso F
  have hpart_eq : partitionFun F 1 = ∏ c ∈ s, partitionFun c.toSimpleGraph 1 := by
    rw [partitionFun_iso hiso_univ 1, partitionFun_iso (induceSetIso F hbi.symm) 1,
      partitionFun_biUnion_eq_prod F s U hdisj hnoadj 1]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    exact (partitionFun_iso (connectedComponentIsoInduce F c) 1).symm
  have hmean_eq : hardCoreMean F 1 = ∑ c ∈ s, hardCoreMean c.toSimpleGraph 1 := by
    rw [hardCoreMean_iso hiso_univ zero_le_one,
      hardCoreMean_iso (induceSetIso F hbi.symm) zero_le_one,
      hardCoreMean_biUnion_eq_sum F s U hdisj hnoadj zero_le_one]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact (hardCoreMean_iso (connectedComponentIsoInduce F c) zero_le_one).symm
  have hlog_eq :
      Real.log (partitionFun F 1) = ∑ c ∈ s, Real.log (partitionFun c.toSimpleGraph 1) := by
    rw [hpart_eq, Real.log_prod]
    intro c _
    exact (partitionFun_pos c.toSimpleGraph zero_le_one).ne'
  rw [hlog_eq, hmean_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ tree_log_partitionFun_one_le (hF.isTree_connectedComponent c)

end UnitFugacity

/-! ### 3. Differential Inequality for `Q` and Endpoint Mean Bounds -/

section MeanBounds

private lemma one_add_le_partitionFun {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 + lam ≤ partitionFun G lam := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hα : 1 ≤ G.indepNum := by
    have hv : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [IsIndepSet]
    simpa using hv.card_le_indepNum
  calc
    1 + lam = (1 + lam) ^ 1 := (pow_one _).symm
    _ ≤ (1 + lam) ^ G.indepNum := pow_le_pow_right₀ (by linarith) hα
    _ ≤ partitionFun G lam := one_add_pow_indepNum_le_partitionFun G hlam

/-- Differential inequality bound $Q(\lambda) \le Q^*(\lambda)$ for $\lambda \ge 1$ on any nonempty
finite forest. -/
theorem meanRatioQ_le_qUpperBound {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) {lam : ℝ} (hlam : 1 ≤ lam) :
    meanRatioQ F lam ≤ qUpperBound lam := by
  let g : ℝ → ℝ := fun x ↦
    Real.sqrt (x / (1 + x)) * meanRatioQ F x -
      2 * Real.log ((Real.sqrt x + Real.sqrt (1 + x)) / (1 + Real.sqrt 2))
  have hQ_nn : ∀ {x : ℝ}, 0 < x → 0 ≤ meanRatioQ F x := fun {x} hx ↦ by
    rw [meanRatioQ_def]
    have hZ : 1 ≤ partitionFun F x := by linarith [one_add_le_partitionFun F hx.le]
    exact div_nonneg (Real.log_nonneg hZ) (hardCoreMean_pos F hx).le
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt g (-(Real.sqrt (x / (1 + x)) / x *
        (hardCoreVar F x / hardCoreMean F x - 1 / (2 * (1 + x))) * meanRatioQ F x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have hrat_pos : 0 < x / (1 + x) := div_pos hx h1x
    have hμ_pos : 0 < hardCoreMean F x := hardCoreMean_pos F hx
    have hsqrt_x : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x :=
      Real.hasDerivAt_sqrt hx.ne'
    have hsqrt_1x : HasDerivAt (fun t ↦ Real.sqrt (1 + t)) (1 / (2 * Real.sqrt (1 + x))) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).sqrt h1x.ne'
    have hrat_d : HasDerivAt (fun t ↦ t / (1 + t)) (1 / (1 + x) ^ 2) x := by
      have hd := (hasDerivAt_id' x).fun_div ((hasDerivAt_id' x).const_add 1) h1x.ne'
      convert hd using 1
      ring
    have hsqrt_rat : HasDerivAt (fun t ↦ Real.sqrt (t / (1 + t)))
        (Real.sqrt (x / (1 + x)) / (2 * x * (1 + x))) x := by
      have hd := hrat_d.sqrt hrat_pos.ne'
      convert hd using 1
      have hs0 : Real.sqrt (x / (1 + x)) ≠ 0 := (Real.sqrt_pos.mpr hrat_pos).ne'
      have hs2 : Real.sqrt (x / (1 + x)) ^ 2 = x / (1 + x) := Real.sq_sqrt hrat_pos.le
      field_simp [hs0, hx.ne', h1x.ne']
      rw [hs2]
      field_simp [h1x.ne']
    have hQ_d : HasDerivAt (meanRatioQ F)
        ((1 - hardCoreVar F x / hardCoreMean F x * meanRatioQ F x) / x) x := by
      have hfn : meanRatioQ F = fun t ↦ Real.log (partitionFun F t) / hardCoreMean F t :=
        funext (meanRatioQ_def F)
      have hd := (hasDerivAt_log_partitionFun F hx).fun_div (hasDerivAt_hardCoreMean F hx)
        hμ_pos.ne'
      rw [← hfn] at hd
      convert hd using 1
      rw [meanRatioQ_def]
      field_simp [hμ_pos.ne', hx.ne']
    have hprod_d := hsqrt_rat.fun_mul hQ_d
    have hc_pos : 0 < 1 + Real.sqrt 2 := by positivity
    have hsum_pos : 0 < Real.sqrt x + Real.sqrt (1 + x) :=
      add_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr h1x)
    have hlog_d : HasDerivAt
        (fun t ↦ 2 * Real.log ((Real.sqrt t + Real.sqrt (1 + t)) / (1 + Real.sqrt 2)))
        (1 / Real.sqrt (x * (1 + x))) x := by
      have hd := (((hsqrt_x.fun_add hsqrt_1x).div_const (1 + Real.sqrt 2)).log
        (div_pos hsum_pos hc_pos).ne').const_mul 2
      convert hd using 1
      have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hs1x : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
      rw [Real.sqrt_mul hx.le]
      field_simp [hsx, hs1x, hsum_pos.ne', hc_pos.ne']
      ring
    have hg_d := hprod_d.fun_sub hlog_d
    convert hg_d using 1
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hs1x : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    have hsx2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    rw [Real.sqrt_div hx.le, Real.sqrt_mul hx.le]
    field_simp [hx.ne', h1x.ne', hsx, hs1x, hμ_pos.ne']
    rw [hsx2]
    ring
  have hanti : AntitoneOn g (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun x hx ↦ (hderiv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hx0 : 0 < x := by linarith [Set.mem_Ici.mp (interior_subset hx)]
      exact (hderiv x hx0).differentiableAt.differentiableWithinAt
    · have hx0 : 0 < x := by linarith [Set.mem_Ici.mp (interior_subset hx)]
      rw [(hderiv x hx0).deriv, neg_nonpos]
      have hvar := bipartite_hardCoreVar_ge_mean_div hF.isBipartite hx0
      have hμ_pos : 0 < hardCoreMean F x := hardCoreMean_pos F hx0
      have hdiff_nn : 0 ≤ hardCoreVar F x / hardCoreMean F x - 1 / (2 * (1 + x)) := by
        rw [sub_nonneg, div_le_div_iff₀ (by linarith) hμ_pos, one_mul]
        rwa [div_le_iff₀ (by linarith)] at hvar
      exact mul_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hx0.le) hdiff_nn) (hQ_nn hx0)
  have hgle : g lam ≤ g 1 := hanti (Set.mem_Ici.mpr le_rfl) hlam hlam
  have hg1 : g 1 ≤ 3 * Real.log 2 / Real.sqrt 2 := by
    have harg1 : (Real.sqrt 1 + Real.sqrt (1 + 1)) / (1 + Real.sqrt 2) = 1 := by
      rw [Real.sqrt_one, one_add_one_eq_two, div_self (by positivity)]
    have hsqrt_half : Real.sqrt (1 / (1 + 1)) = (Real.sqrt 2)⁻¹ := by norm_num
    have hQ1 : meanRatioQ F 1 ≤ 3 * Real.log 2 := by
      rw [meanRatioQ_def, div_le_iff₀ (hardCoreMean_pos F zero_lt_one)]
      exact forest_log_partitionFun_one_le hF
    have hg1_eq : g 1 = meanRatioQ F 1 / Real.sqrt 2 := by
      dsimp [g]
      rw [harg1, Real.log_one, mul_zero, sub_zero, hsqrt_half, inv_mul_eq_div]
    rw [hg1_eq]
    exact div_le_div_of_nonneg_right hQ1 (Real.sqrt_nonneg 2)
  have hlam_pos : 0 < lam := by linarith
  have hmul_sqrt : Real.sqrt ((1 + lam) / lam) * Real.sqrt (lam / (1 + lam)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : (1 + lam) / lam * (lam / (1 + lam)) = 1 := by
      field_simp [hlam_pos.ne', (by linarith : 1 + lam ≠ 0)]
    rw [h1, Real.sqrt_one]
  have hcomb : Real.sqrt (lam / (1 + lam)) * meanRatioQ F lam ≤
      3 * Real.log 2 / Real.sqrt 2 +
        2 * Real.log ((Real.sqrt lam + Real.sqrt (1 + lam)) / (1 + Real.sqrt 2)) := by
    have hle := hgle.trans hg1
    dsimp [g] at hle
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg ((1 + lam) / lam))
  rw [← mul_assoc, hmul_sqrt, one_mul, ← qUpperBound_def] at hmul
  exact hmul

private lemma neg_log_one_sub_le_poly {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -Real.log (1 - u) ≤
      u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + u ^ 5 / 5 + u ^ 6 / (6 * (1 - u)) := by
  let f : ℝ → ℝ := fun t ↦
    Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 +
      t ^ 6 / (6 * (1 - u))
  have hcont : ContinuousOn f (Set.Icc 0 u) := by
    refine ((((((ContinuousOn.log (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ by simp; linarith [ht.2]).add continuousOn_id).add
      ((continuousOn_id.pow 2).div_const 2)).add
      ((continuousOn_id.pow 3).div_const 3)).add
      ((continuousOn_id.pow 4).div_const 4)).add
      ((continuousOn_id.pow 5).div_const 5)).add
      ((continuousOn_id.pow 6).div_const (6 * (1 - u)))
  have hderiv : ∀ t ∈ interior (Set.Icc 0 u),
      HasDerivAt f (t ^ 5 / (1 - u) - t ^ 5 / (1 - t)) t := by
    intro t ht
    rw [interior_Icc, Set.mem_Ioo] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h1u : 1 - u ≠ 0 := by linarith
    have hd_log : HasDerivAt (fun s ↦ Real.log (1 - s)) ((-1) / (1 - t)) t := by
      have hd := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log h1t
      convert hd using 1
      ring
    have hd_poly := (((((hd_log.fun_add (hasDerivAt_id' t)).fun_add
      ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 3 t).div_const 3)).fun_add
      ((hasDerivAt_pow 4 t).div_const 4)).fun_add
      ((hasDerivAt_pow 5 t).div_const 5)).fun_add
      ((hasDerivAt_pow 6 t).div_const (6 * (1 - u)))
    convert hd_poly using 1
    field_simp [h1t, h1u]
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv t ht).deriv, sub_nonneg]
    rw [interior_Icc, Set.mem_Ioo] at ht
    exact div_le_div_of_nonneg_left (pow_nonneg ht.1.le 5) (by linarith) (by linarith [ht.2])
  have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  dsimp [f] at hle
  linarith

private lemma qUpperBound_twelve_ineq :
    0 < qUpperBound 12 ∧ 17 * qUpperBound 12 < 25 * Real.log 13 := by
  have hsqrt2_lo : (1.41421 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt12_hi : Real.sqrt 12 < 3.46411 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt13_hi : Real.sqrt 13 < 3.60556 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt39_hi : Real.sqrt 39 < 6.245 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_rat_hi : Real.sqrt ((1 + 12) / 12) < 6.245 / 6 := by
    have heq : Real.sqrt ((1 + 12 : ℝ) / 12) = Real.sqrt 39 / 6 := by
      have h13 : (1 + 12 : ℝ) / 12 = 39 / 36 := by norm_num
      have h36 : Real.sqrt 36 = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h13, Real.sqrt_div (by norm_num), h36]
    rw [heq]
    linarith
  have hsqrt_rat_pos : 0 < Real.sqrt ((1 + 12 : ℝ) / 12) := Real.sqrt_pos.mpr (by norm_num)
  have harg_ge : 1 ≤ (Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h2 : Real.sqrt 2 < Real.sqrt 12 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h13 : (1 : ℝ) < Real.sqrt (1 + 12) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have harg_le : (Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2) ≤
      2 * Real.sqrt 2 * 1.0354 := by
    have hnum_le : Real.sqrt 12 + Real.sqrt (1 + 12) ≤ 3.46411 + 3.60556 := by
      rw [show (1 + 12 : ℝ) = 13 by norm_num]
      linarith
    have hden_ge : (2.41421 : ℝ) ≤ 1 + Real.sqrt 2 := by linarith
    have hdiv : (Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2) ≤
        (3.46411 + 3.60556) / 2.41421 :=
      div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    have hrat : (3.46411 + 3.60556 : ℝ) / 2.41421 ≤ 2 * 1.41421 * 1.0354 := by norm_num
    have hrhs : 2 * 1.41421 * 1.0354 ≤ 2 * Real.sqrt 2 * 1.0354 := by linarith
    exact hdiv.trans (hrat.trans hrhs)
  have hlog_sqrt2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := by
    have h2 : (2 : ℝ) * Real.log (Real.sqrt 2) = Real.log 2 := by
      rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hlog_arg_hi :
      Real.log ((Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2)) ≤
        3 / 2 * Real.log 2 + 0.0354 := by
    have harg_pos : 0 < (Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2) := by positivity
    have hle1 := Real.log_le_log harg_pos harg_le
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      hlog_sqrt2] at hle1
    have hlog10354 : Real.log 1.0354 ≤ 0.0354 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.0354)]
    linarith
  have hlog2_lo : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hq_pos : 0 < qUpperBound 12 := by
    rw [qUpperBound_def]
    refine mul_pos hsqrt_rat_pos ?_
    have h1 : 0 < 3 * Real.log 2 / Real.sqrt 2 :=
      div_pos (mul_pos (by norm_num) (by linarith)) (Real.sqrt_pos.mpr (by norm_num))
    have h2 : 0 ≤ 2 * Real.log ((Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg harg_ge)
    linarith
  have hlog13_lo : 4 * 0.6931471803 - 28304373 / 136314880 < Real.log 13 := by
    have h13_eq : (13 : ℝ) = 2 ^ 4 * (1 - 3 / 16) := by norm_num
    rw [h13_eq, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    have hpoly := neg_log_one_sub_le_poly (by norm_num : (0 : ℝ) ≤ 3 / 16) (by norm_num)
    have hpoly_val : (3 / 16 : ℝ) + (3 / 16) ^ 2 / 2 + (3 / 16) ^ 3 / 3 + (3 / 16) ^ 4 / 4 +
        (3 / 16) ^ 5 / 5 + (3 / 16) ^ 6 / (6 * (1 - 3 / 16)) = 28304373 / 136314880 := by
      norm_num
    rw [hpoly_val] at hpoly
    push_cast
    linarith
  have hq_hi : qUpperBound 12 <
      (6.245 / 6) * (3 * 0.6931471808 / 1.41421 + 2 * (3 / 2 * 0.6931471808 + 0.0354)) := by
    rw [qUpperBound_def]
    have hterm1 : 3 * Real.log 2 / Real.sqrt 2 < 3 * 0.6931471808 / 1.41421 :=
      calc 3 * Real.log 2 / Real.sqrt 2
          < 3 * 0.6931471808 / Real.sqrt 2 :=
            div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by norm_num))
        _ < 3 * 0.6931471808 / 1.41421 :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt2_lo
    have hinner : 3 * Real.log 2 / Real.sqrt 2 +
        2 * Real.log ((Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2)) <
        3 * 0.6931471808 / 1.41421 + 2 * (3 / 2 * 0.6931471808 + 0.0354) := by linarith
    have hinner_pos : 0 < 3 * Real.log 2 / Real.sqrt 2 +
        2 * Real.log ((Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2)) := by
      have h1 : 0 < 3 * Real.log 2 / Real.sqrt 2 :=
        div_pos (mul_pos (by norm_num) (by linarith)) (Real.sqrt_pos.mpr (by norm_num))
      have h2 : 0 ≤ 2 * Real.log ((Real.sqrt 12 + Real.sqrt (1 + 12)) / (1 + Real.sqrt 2)) :=
        mul_nonneg (by norm_num) (Real.log_nonneg harg_ge)
      linarith
    exact mul_lt_mul'' hsqrt_rat_hi hinner hsqrt_rat_pos.le hinner_pos.le
  refine ⟨hq_pos, ?_⟩
  linarith

/-- Lower bound $\mu_F(12) > \frac{17}{25} \alpha(F)$ on any nonempty finite forest $F$. -/
theorem forest_hardCoreMean_twelve_gt {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    17 * (F.indepNum : ℝ) / 25 < hardCoreMean F 12 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hα_pos : (0 : ℝ) < (F.indepNum : ℝ) := by
    have hv : F.IsIndepSet (({v} : Finset V) : Set V) := by simp [IsIndepSet]
    have h1 : 1 ≤ F.indepNum := by simpa using hv.card_le_indepNum
    exact_mod_cast h1
  have hZ12 : (13 : ℝ) ^ F.indepNum ≤ partitionFun F 12 := by
    have h := one_add_pow_indepNum_le_partitionFun F (by norm_num : (0 : ℝ) ≤ 12)
    norm_num at h
    exact h
  have hlogZ : (F.indepNum : ℝ) * Real.log 13 ≤ Real.log (partitionFun F 12) := by
    have hpow_pos : (0 : ℝ) < (13 : ℝ) ^ F.indepNum := by positivity
    simpa [Real.log_pow] using Real.log_le_log hpow_pos hZ12
  have hμ_pos : 0 < hardCoreMean F 12 := hardCoreMean_pos F (by norm_num)
  have hlog_eq : Real.log (partitionFun F 12) = meanRatioQ F 12 * hardCoreMean F 12 := by
    rw [meanRatioQ_def, div_mul_cancel₀ _ hμ_pos.ne']
  have hQ_le : meanRatioQ F 12 ≤ qUpperBound 12 :=
    meanRatioQ_le_qUpperBound hF (by norm_num : (1 : ℝ) ≤ 12)
  have hprod_le : (F.indepNum : ℝ) * Real.log 13 ≤ qUpperBound 12 * hardCoreMean F 12 := by
    calc
      (F.indepNum : ℝ) * Real.log 13 ≤ Real.log (partitionFun F 12) := hlogZ
      _ = meanRatioQ F 12 * hardCoreMean F 12 := hlog_eq
      _ ≤ qUpperBound 12 * hardCoreMean F 12 := mul_le_mul_of_nonneg_right hQ_le hμ_pos.le
  obtain ⟨hq_pos, hineq⟩ := qUpperBound_twelve_ineq
  have h1 : 17 * (F.indepNum : ℝ) * qUpperBound 12 < 25 * (F.indepNum : ℝ) * Real.log 13 := by
    have hmul := mul_lt_mul_of_pos_right hineq hα_pos
    linarith
  have h2 : 25 * (F.indepNum : ℝ) * Real.log 13 ≤ 25 * qUpperBound 12 * hardCoreMean F 12 := by
    nlinarith [hprod_le]
  have h3 :
      qUpperBound 12 * (17 * (F.indepNum : ℝ)) < qUpperBound 12 * (25 * hardCoreMean F 12) := by
    linarith
  have h4 := lt_of_mul_lt_mul_left h3 hq_pos.le
  linarith

/-- Endpoint bounds on the hard-core mean of any nonempty finite forest $F$ on $n$ vertices:
$\mu_F(1/4) \le n / 5$ and $\mu_F(12) > 17 \alpha(F) / 25$. -/
theorem forest_hardCoreMean_range {V : Type*} [Fintype V] [Nonempty V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    hardCoreMean F (1 / 4) ≤ (Fintype.card V : ℝ) / 5 ∧
      17 * (F.indepNum : ℝ) / 25 < hardCoreMean F 12 :=
  ⟨forest_hardCoreMean_quarter_le F, forest_hardCoreMean_twelve_gt hF⟩

end MeanBounds

end Papers.arxiv_2609_20961
