module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23428.Defs
public import Papers.arxiv_2604_23428.ExtremalGraphs
public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Intermediate Proof Steps (`arXiv:2604.23428`)

Counterexamples refuting intermediate proof steps in Theorem 1.2 (Step 4) and Theorem 2.7 of
*Associated primes of powers of closed neighborhood ideals and diameters of graphs*
(`arXiv:2604.23428`, Ha Thi Thu Hien and Thanh Vu). See `Papers/arxiv_2604_23428/README.md`.

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `not_thm_diam_step4_extremeUnitGraph`, `Step4Vertex`, `step4CounterexampleGraph`,
  `step4CounterexampleGraph_adj_iff`, `instDecidableRelStep4CounterexampleGraphAdj`,
  `not_thm_diam_step4_disjointC5`
- `not_thm_edgeIdeal_diam_closedNeighbor_le_add_one`, `not_thm_edgeIdeal_dist_le_sub_one`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`): Theorem 1.2 Step 4 (L522--532) and
  Theorem 2.7 proof (L552--554).

## Formalization notes

All items formalize concrete counterexamples to the localized discrepancies recorded in
`Papers/arxiv_2604_23428/README.md`.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

private lemma finset_sum_single_one_apply {α : Type*} [DecidableEq α] (U : Finset α) (v : α) :
    (U.sum fun z ↦ Finsupp.single z (1 : ℕ)) v = if v ∈ U then 1 else 0 := by
  rw [Finset.sum_apply']; split_ifs with hv
  · rw [Finset.sum_eq_single v (fun _ _ h ↦ Finsupp.single_eq_of_ne h.symm) (absurd hv),
      Finsupp.single_eq_same]
  · exact Finset.sum_eq_zero fun _ hz ↦ Finsupp.single_eq_of_ne (by rintro rfl; exact hv hz)
private lemma sum_finsupp_apply_le {ι V : Type*} [Fintype ι] {f : ι → V →₀ ℕ} {α : V →₀ ℕ}
    (hfle : ∑ j, f j ≤ α) (z : V) : ∑ j, f j z ≤ α z := by rw [← Finset.sum_apply']; exact hfle z
private lemma isSquarefreeMonomialIdeal_edgeIdeal {V : Type*} (R : Type*) [CommSemiring R]
    (G : SimpleGraph V) : MvPolynomial.IsSquarefreeMonomialIdeal (G.edgeIdeal R) :=
  SimpleGraph.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R G ▸
    MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _
private lemma idealOfVars_mem_assPrimes_pow {V : Type*} [Finite V] {J : Ideal (MvPolynomial V ℚ)}
    (hJ : MvPolynomial.IsSquarefreeMonomialIdeal J) {t : ℕ} (_ : 2 ≤ t) (U : Finset V)
    (hcol : (J ^ t).colon ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial V ℚ)) =
      MvPolynomial.idealOfVars V ℚ) :
    MvPolynomial.idealOfVars V ℚ ∈
      associatedPrimes (MvPolynomial V ℚ) (MvPolynomial V ℚ ⧸ J ^ t) := by
  classical
  rw [← MvPolynomial.coordVarIdeal_univ ℚ (ι := V),
    hJ.isAssociatedPrime_coordVarIdeal_pow_iff t Set.univ, MvPolynomial.coordVarIdeal_univ]
  exact ⟨U.sum fun v ↦ Finsupp.single v 1, fun v _ ↦ by
      rw [finset_sum_single_one_apply]; split_ifs <;> omega,
    by rwa [← MvPolynomial.squarefreeMonomial_eq_monomial]⟩
private lemma natCard_cc_eq_one {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    Nat.card G.ConnectedComponent = 1 := by
  have _ : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk hG.nonempty.some⟩
  have _ : Subsingleton G.ConnectedComponent := ⟨ConnectedComponent.ind fun x ↦
    ConnectedComponent.ind fun y ↦ ConnectedComponent.sound (hG x y)⟩; exact Nat.card_unique
private lemma fin3_prod_cc_data {k : ℕ} {G : SimpleGraph (Fin 3 × Fin k)}
    {W : Set (Fin 3 × Fin k)} (c₀ : Fin k) (hc₀ : ∀ i : Fin 3, (i, c₀) ∈ W)
    (hadj : ∀ x ∈ W, ∀ y, G.Adj x y → y.1 = x.1) (hreach : ∀ (i : Fin 3) (c : Fin k)
      (hc : (i, c) ∈ W), (G.induce W).Reachable ⟨(i, c₀), hc₀ i⟩ ⟨(i, c), hc⟩) :
    ∃ e : (G.induce W).ConnectedComponent ≃ Fin 3, Nat.card (G.induce W).ConnectedComponent = 3 ∧
      (∀ i : Fin 3, (i, c₀) ∈ Subtype.val '' (e.symm i).supp) ∧
      ∀ (i : Fin 3) {u : Fin 3 × Fin k},
        u ∈ Subtype.val '' (e.symm i).supp → u.1 = i ∧ u ∈ W := by
  have hwalk : ∀ {x y : ↥W}, (G.induce W).Walk x y → x.1.1 = y.1.1 := fun p ↦ by
    induction p with | nil => rfl | @cons a _ _ h _ ih => exact (hadj a.1 a.2 _ h).symm.trans ih
  let e : (G.induce W).ConnectedComponent ≃ Fin 3 :=
    ⟨ConnectedComponent.lift (fun x ↦ x.1.1) fun _ _ p _ ↦ hwalk p,
     fun i ↦ (G.induce W).connectedComponentMk ⟨(i, c₀), hc₀ i⟩,
     ConnectedComponent.ind fun ⟨⟨i, c⟩, hc⟩ ↦ ConnectedComponent.sound (hreach i c hc),
     fun _ ↦ rfl⟩
  refine ⟨e, by rw [Nat.card_congr e, Nat.card_fin], fun i ↦ ⟨⟨(i, c₀), hc₀ i⟩,
    (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩, ?_⟩
  rintro i u ⟨⟨w, hw⟩, hmem, rfl⟩; rw [ConnectedComponent.mem_supp_iff] at hmem
  dsimp only [e] at hmem; exact ⟨hwalk (ConnectedComponent.eq.mp hmem).some, hw⟩
private def extremeUnitCoreFinset : Finset (Fin 12) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
private def extremeUnitInnerFinset : Finset (Fin 12) := {2, 3, 4, 5, 6, 7, 8, 9}
private def euAdjB (x y : Fin 12) : Bool := match x.val with
  | 0 => y.val == 1 | 1 => y.val == 0 || y.val == 2 || y.val == 4
  | 2 => y.val == 1 || y.val == 3 || y.val == 7 | 3 => y.val == 2 || y.val == 5 || y.val == 9
  | 4 => y.val == 1 || y.val == 5 || y.val == 8 | 5 => y.val == 3 || y.val == 4 || y.val == 6
  | 6 => y.val == 5 || y.val == 7 || y.val == 10 | 7 => y.val == 2 || y.val == 6 || y.val == 8
  | 8 => y.val == 4 || y.val == 7 || y.val == 9 | 9 => y.val == 3 || y.val == 8 || y.val == 10
  | 10 => y.val == 6 || y.val == 9 || y.val == 11 | _ => y.val == 10
private def euCNB (x w : Fin 12) : Bool := w == x || euAdjB x w
private lemma extremeUnitGraph_adj_iff_euAdjB (x y : Fin 12) :
    extremeUnitGraph.Adj x y ↔ euAdjB x y = true :=
  (by intro a; fin_cases a <;> decide : ∀ a b : Fin 12,
    s(a, b) ∈ extremeUnitEdges ↔ euAdjB a b = true) x y
private lemma mem_closedNeighborSet_euCNB (x w : Fin 12) :
    w ∈ extremeUnitGraph.closedNeighborSet x ↔ euCNB x w = true := by
  rw [mem_closedNeighborSet, extremeUnitGraph_adj_iff_euAdjB]; simp [euCNB, beq_iff_eq]
private lemma extremeUnitGraph_closedNeighborSet_subset_core_iff (c : Fin 12) :
    extremeUnitGraph.closedNeighborSet c ⊆ (extremeUnitCoreFinset : Set (Fin 12)) ↔
      c ∈ extremeUnitInnerFinset := by
  simp_rw [Set.subset_def, Finset.mem_coe, mem_closedNeighborSet_euCNB]
  exact (by decide : ∀ x : Fin 12, (∀ w, euCNB x w = true → w ∈ extremeUnitCoreFinset) ↔
    x ∈ extremeUnitInnerFinset) c
private lemma extremeUnitGraph_inner_closedNeighbor_inter_nonempty {c₁ c₂ : Fin 12}
    (hc₁ : c₁ ∈ extremeUnitInnerFinset) (hc₂ : c₂ ∈ extremeUnitInnerFinset) :
    ∃ w : Fin 12, w ∈ extremeUnitGraph.closedNeighborSet c₁ ∧
      w ∈ extremeUnitGraph.closedNeighborSet c₂ := by
  simp_rw [mem_closedNeighborSet_euCNB]
  exact (by intro a; fin_cases a <;> decide : ∀ a ∈ extremeUnitInnerFinset, ∀ b ∈
    extremeUnitInnerFinset, ∃ w : Fin 12, euCNB a w = true ∧ euCNB b w = true) c₁ hc₁ c₂ hc₂
private def extremePair (c : Fin 12) : Fin 12 × Fin 12 := match c.val with
  | 0 => (1, 9) | 1 => (2, 4) | 2 => (3, 7) | 3 => (2, 9) | 4 => (5, 8) | 5 => (4, 6)
  | 6 => (5, 7) | 7 => (6, 8) | 8 => (4, 7) | 9 => (3, 8) | 10 => (6, 9) | _ => (2, 10)
private lemma extremePair_le : ∀ a b : Fin 12,
    (if euCNB (extremePair a).1 b = true then 1 else 0) +
      (if euCNB (extremePair a).2 b = true then 1 else 0) ≤
    (if a = b then 1 else 0) + if b ∈ extremeUnitCoreFinset then 1 else 0 :=
  fun a ↦ by fin_cases a <;> decide
private lemma extremeUnit_inner_two_step : ∀ u ∈ ({3, 5, 7} : Finset (Fin 12)),
    ∀ v ∈ extremeUnitInnerFinset, ∃ m ∈ extremeUnitInnerFinset,
      euCNB u m = true ∧ euCNB m v = true := fun u ↦ by fin_cases u <;> decide

/-! ### 1. Counterexamples to Closed-Neighborhood Step 4 Bounds -/
section ClosedNeighborhoodSteps

private lemma extremeUnitGraph_induce_inner_diam :
    let W : Set (Fin 12) := {u ∈ (extremeUnitCoreFinset : Set (Fin 12)) |
      extremeUnitGraph.closedNeighborSet u ⊆ (extremeUnitCoreFinset : Set (Fin 12))}
    let K := extremeUnitGraph.induce W
    K.Connected ∧ K.diam = 3 := by
  intro W K; have hsub : extremeUnitInnerFinset ⊆ extremeUnitCoreFinset := by decide
  have hW (u : Fin 12) : u ∈ W ↔ u ∈ extremeUnitInnerFinset := by
    rw [Set.mem_ofPred, Finset.mem_coe, extremeUnitGraph_closedNeighborSet_subset_core_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  let mkV (c) (hc : c ∈ extremeUnitInnerFinset) : ↥W := ⟨c, (hW c).mpr hc⟩
  have _ : Nonempty ↥W := ⟨mkV 3 (by decide)⟩
  have hcnb {a b} (ha : a ∈ extremeUnitInnerFinset) (hb : b ∈ extremeUnitInnerFinset)
      (h : euCNB a b = true) :
      K.Reachable (mkV a ha) (mkV b hb) ∧ K.dist (mkV a ha) (mkV b hb) ≤ 1 :=
    ((mem_closedNeighborSet _ _ _).mp ((mem_closedNeighborSet_euCNB a b).mpr h)).elim
      (fun e ↦ by subst e; simp)
      (fun hadj ↦ ⟨(show K.Adj (mkV a ha) (mkV b hb) from hadj).reachable,
        (dist_le (show K.Adj (mkV a ha) (mkV b hb) from hadj).toWalk).trans (by simp)⟩)
  have hconn : K.Connected := Connected.mk fun u v ↦ by
    have h3 (x : ↥W) : K.Reachable (mkV 3 (by decide)) x := by
      obtain ⟨m, hmI, h1, h2⟩ := extremeUnit_inner_two_step 3 (by decide) x.1 ((hW x.1).mp x.2)
      exact (hcnb (by decide) hmI h1).1.trans (hcnb hmI ((hW x.1).mp x.2) h2).1
    exact (h3 u).symm.trans (h3 v)
  have hdist_le_three (u v : ↥W) : K.dist u v ≤ 3 := by
    have huI := (hW u.1).mp u.2; have hvI := (hW v.1).mp v.2
    obtain ⟨a, ha357, haI, hua⟩ := (by intro x; fin_cases x <;> decide : ∀ x ∈
      extremeUnitInnerFinset, ∃ a ∈ ({3, 5, 7} : Finset (Fin 12)),
        a ∈ extremeUnitInnerFinset ∧ euCNB x a = true) u.1 huI
    obtain ⟨m, hmI, h1, h2⟩ := extremeUnit_inner_two_step a ha357 v.1 hvI
    exact hconn.dist_triangle.trans (Nat.add_le_add (hcnb huI haI hua).2
      (hconn.dist_triangle.trans (Nat.add_le_add (hcnb haI hmI h1).2 (hcnb hmI hvI h2).2)))
  have hdist_2_4 : K.dist (mkV 2 (by decide)) (mkV 4 (by decide)) = 3 := by
    refine le_antisymm (hdist_le_three _ _) ?_
    have hno_lt3 : ∀ {w : ↥W} (q : K.Walk (mkV 2 (by decide)) w), q.length < 3 → w.1 ≠ 4 := by
      intro w q hq; cases q with
      | nil => exact (by decide : (2 : Fin 12) ≠ 4)
      | @cons _ x _ h2x r => cases r with
        | nil => exact fun hx4 ↦ (by decide : ¬ extremeUnitGraph.Adj 2 4) (hx4 ▸ h2x)
        | @cons _ y _ hxy s => cases s with
          | nil =>
            exact fun hy4 ↦ (by intro z; fin_cases z <;> decide : ∀ z ∈ extremeUnitInnerFinset,
              ¬ (euAdjB 2 z = true ∧ euAdjB z 4 = true)) x.1 ((hW x.1).mp x.2)
              ⟨(extremeUnitGraph_adj_iff_euAdjB 2 x.1).mp h2x,
                (extremeUnitGraph_adj_iff_euAdjB x.1 4).mp (hy4 ▸ hxy)⟩
          | cons _ _ => simp only [Walk.length_cons] at hq; omega
    obtain ⟨p, hp⟩ := (hconn (mkV 2 (by decide)) (mkV 4 (by decide))).exists_walk_length_eq_dist
    rw [← hp]; by_contra! hlt; exact hno_lt3 p hlt rfl
  have hediam := connected_iff_ediam_ne_top.mp hconn
  exact ⟨hconn, le_antisymm (Nat.cast_le (α := ℕ∞).mp (by
    rw [natCast_diam_eq_ediam_iff.mpr hediam, ediam_le_iff]
    exact fun u v ↦ (hconn u v).coe_dist_eq_edist.symm ▸ Nat.cast_le.mpr (hdist_le_three u v)))
    (hdist_2_4 ▸ dist_le_diam hediam)⟩

/-- Counterexample on `extremeUnitGraph` (`t = 2`, `s = 1`) to the intrinsic subgraph-diameter
packing inequality: `K := extremeUnitGraph[W]` is connected with `K.diam = 3`. -/
theorem not_thm_diam_step4_extremeUnitGraph :
    let U : Finset (Fin 12) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10}
    let W : Set (Fin 12) :=
      {u ∈ (U : Set (Fin 12)) | extremeUnitGraph.closedNeighborSet u ⊆ (U : Set (Fin 12))}
    let K := extremeUnitGraph.induce W
    extremeUnitGraph.Connected ∧ (extremeUnitGraph.closedNeighborhoodIdeal ℚ ^ 2).colon
        ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 12) ℚ)) =
      MvPolynomial.idealOfVars (Fin 12) ℚ ∧
    MvPolynomial.idealOfVars (Fin 12) ℚ ∈
      associatedPrimes (MvPolynomial (Fin 12) ℚ)
        (MvPolynomial (Fin 12) ℚ ⧸ extremeUnitGraph.closedNeighborhoodIdeal ℚ ^ 2) ∧
    K.Connected ∧ Nat.card K.ConnectedComponent = 1 ∧ K.diam = 3 ∧
      ¬ (K.diam / 3 + 1 ≤ 2 - 1) := by
  intro U W K
  have hcol :
      (extremeUnitGraph.closedNeighborhoodIdeal ℚ ^ 2).colon
          ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 12) ℚ)) =
        MvPolynomial.idealOfVars (Fin 12) ℚ := by
    rw [MvPolynomial.squarefreeMonomial_eq_monomial, colon_singleton_monomial_eq_idealOfVars_iff
        ((extremeUnitGraph.isMonomialIdeal_closedNeighborhoodIdeal ℚ).pow 2)]
    refine ⟨?_, fun c ↦ ?_⟩
    · rw [← MvPolynomial.squarefreeMonomial_eq_monomial,
        squarefreeMonomial_mem_closedNeighborhoodIdeal_sq_iff]
      rintro ⟨u, v, hdisj, hsub⟩
      obtain ⟨w, hwu, hwv⟩ := extremeUnitGraph_inner_closedNeighbor_inter_nonempty
        ((extremeUnitGraph_closedNeighborSet_subset_core_iff u).mp fun _ hw ↦ hsub (.inl hw))
        ((extremeUnitGraph_closedNeighborSet_subset_core_iff v).mp fun _ hw ↦ hsub (.inr hw))
      exact Set.disjoint_left.mp hdisj hwu hwv
    · rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← MvPolynomial.mem_monomialUpperSet_iff,
        mem_monomialUpperSet_closedNeighborhoodIdeal_sq_iff]
      refine ⟨(extremePair c).1, (extremePair c).2, fun w ↦ ?_⟩
      rw [Finsupp.add_apply, Finsupp.single_apply, finset_sum_single_one_apply]
      change _ ≤ (if c = w then 1 else 0) + if w ∈ extremeUnitCoreFinset then 1 else 0
      simpa only [mem_closedNeighborSet_euCNB] using extremePair_le c w
  have hass := (extremeUnitGraph.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal
    ℚ).isAssociatedPrime_idealOfVars_sq_iff.mpr ⟨U, hcol⟩
  obtain ⟨hKconn, hKdiam⟩ := extremeUnitGraph_induce_inner_diam
  refine ⟨extremeUnitGraph_connected, hcol, hass, hKconn, natCard_cc_eq_one hKconn, hKdiam,
    by rw [show K.diam = 3 from hKdiam]; omega⟩

/-- Vertex type of the 21-vertex counterexample graph refuting the component-count bound: two
5-cycles (`Fin 5 ⊕ Fin 5`), a `3 × 3` bridge layer (`Fin 3 × Fin 3`), and external `Bool`. -/
abbrev Step4Vertex : Type := Fin 5 ⊕ Fin 5 ⊕ (Fin 3 × Fin 3) ⊕ Bool

private def step4Block (u : Fin 5) : Fin 3 := match u.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
private def step4Repr (r : Fin 3) : Fin 5 := match r.val with | 0 => 0 | 1 => 2 | _ => 4
private def step4IsU : Step4Vertex → Bool | .inr (.inr (.inr _)) => false | _ => true

/-- The 21-vertex simple graph uniting two `C₅` copies through a `3 × 3` grid of block-coupled
vertices `Z (r, s)` and two external vertices separating `r ≠ 2` from `r = 2`. -/
def step4CounterexampleGraph : SimpleGraph Step4Vertex where
  Adj x y := match x, y with
    | .inl u, .inl u' => u' = u + 1 ∨ u = u' + 1
    | .inr (.inl v), .inr (.inl v') => v' = v + 1 ∨ v = v' + 1
    | .inl u, .inr (.inr (.inl (r, _))) | .inr (.inr (.inl (r, _))), .inl u => step4Block u = r
    | .inr (.inl v), .inr (.inr (.inl (_, s))) | .inr (.inr (.inl (_, s))), .inr (.inl v) =>
        step4Block v = s
    | .inr (.inr (.inr false)), .inr (.inr (.inl (r, _)))
    | .inr (.inr (.inl (r, _))), .inr (.inr (.inr false)) => r ≠ 2
    | .inr (.inr (.inr true)), .inr (.inr (.inl (r, _)))
    | .inr (.inr (.inl (r, _))), .inr (.inr (.inr true)) => r = 2 | _, _ => False
  symm := ⟨fun x y h ↦ by rcases x with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;>
    rcases y with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by rcases x with u | v | ⟨_, _⟩ | ⟨_ | _⟩ <;>
    first | exact h | (fin_cases u <;> simp at h) | (fin_cases v <;> simp at h)⟩

/-- Definitional adjacency characterization for `step4CounterexampleGraph`. -/
@[simp, grind =]
theorem step4CounterexampleGraph_adj_iff (x y : Step4Vertex) :
    step4CounterexampleGraph.Adj x y ↔ match x, y with
      | .inl u, .inl u' => u' = u + 1 ∨ u = u' + 1
      | .inr (.inl v), .inr (.inl v') => v' = v + 1 ∨ v = v' + 1
      | .inl u, .inr (.inr (.inl (r, _))) | .inr (.inr (.inl (r, _))), .inl u =>
          (match u.val with | 0 | 1 => (0 : Fin 3) | 2 | 3 => 1 | _ => 2) = r
      | .inr (.inl v), .inr (.inr (.inl (_, s))) | .inr (.inr (.inl (_, s))), .inr (.inl v) =>
          (match v.val with | 0 | 1 => (0 : Fin 3) | 2 | 3 => 1 | _ => 2) = s
      | .inr (.inr (.inr false)), .inr (.inr (.inl (r, _)))
      | .inr (.inr (.inl (r, _))), .inr (.inr (.inr false)) => r ≠ 2
      | .inr (.inr (.inr true)), .inr (.inr (.inl (r, _)))
      | .inr (.inr (.inl (r, _))), .inr (.inr (.inr true)) => r = 2 | _, _ => False := Iff.rfl

/-- Decidable adjacency relation for `step4CounterexampleGraph`. -/
instance instDecidableRelStep4CounterexampleGraphAdj :
    DecidableRel step4CounterexampleGraph.Adj := fun x y ↦ by
  rcases x with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;> rcases y with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;>
    exact decidable_of_iff' _ (step4CounterexampleGraph_adj_iff _ _)

private lemma c5_fin5_reachable {α : Type*} {G : SimpleGraph α} (f : Fin 5 → α)
    (hstep : ∀ u : Fin 5, G.Adj (f u) (f (u + 1))) (u : Fin 5) : G.Reachable (f 0) (f u) := by
  fin_cases u <;> first
    | exact .rfl | exact (hstep 0).reachable
    | exact (hstep 0).reachable.trans (hstep 1).reachable | exact (hstep 4).symm.reachable
    | exact (hstep 4).symm.reachable.trans (hstep 3).symm.reachable

private lemma step4_connected : step4CounterexampleGraph.Connected := by
  have _ : Nonempty Step4Vertex := ⟨.inl 0⟩; let G := step4CounterexampleGraph
  have hinl := c5_fin5_reachable (G := G) Sum.inl fun _ ↦ Or.inl rfl
  have hinr := c5_fin5_reachable (G := G) (fun v ↦ .inr (.inl v)) fun _ ↦ Or.inl rfl
  have h00 : G.Adj (.inl 0) (.inr (.inr (.inl (0, 0)))) := rfl
  have h00' : G.Adj (.inr (.inr (.inl (0, 0)))) (.inr (.inl 0)) := rfl
  have h0 (w : Step4Vertex) : G.Reachable (.inl 0) w := by
    rcases w with u | v | ⟨r, s⟩ | ⟨_ | _⟩
    exacts [hinl u, (h00.reachable.trans h00'.reachable).trans (hinr v),
      (hinl (step4Repr r)).trans (show G.Adj _ (.inr (.inr (.inl (r, s)))) from by
        fin_cases r <;> rfl).reachable,
      h00.reachable.trans (show G.Adj _ (.inr (.inr (.inr false))) from by decide).reachable,
      (hinl 4).trans
        ((show G.Adj (.inl 4) (.inr (.inr (.inl (2, 0)))) from rfl).reachable.trans
          (show G.Adj (.inr (.inr (.inl (2, 0)))) (.inr (.inr (.inr true))) from
            rfl).reachable)]
  exact Connected.mk fun x y ↦ (h0 x).symm.trans (h0 y)

private lemma step4_inl_cnb (u : Fin 5) (w : Step4Vertex) :
    w ∈ step4CounterexampleGraph.closedNeighborSet (.inl u) ↔
      (∃ w', .inl w' = w ∧ (w' = u ∨ w' = u + 1 ∨ u = w' + 1)) ∨
      (∃ r s, .inr (.inr (.inl (r, s))) = w ∧ step4Block u = r) := by
  rw [mem_closedNeighborSet]
  rcases w with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;> simp [step4CounterexampleGraph_adj_iff, step4Block]
  rfl

private lemma step4_inrinl_cnb (v : Fin 5) (w : Step4Vertex) :
    w ∈ step4CounterexampleGraph.closedNeighborSet (.inr (.inl v)) ↔
      (∃ w', .inr (.inl w') = w ∧ (w' = v ∨ w' = v + 1 ∨ v = w' + 1)) ∨
      (∃ r s, .inr (.inr (.inl (r, s))) = w ∧ step4Block v = s) := by
  rw [mem_closedNeighborSet]
  rcases w with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;> simp [step4CounterexampleGraph_adj_iff, step4Block]
  rfl

private lemma step4_ext_cnb (b : Bool) (w : Step4Vertex) :
    w ∈ step4CounterexampleGraph.closedNeighborSet (.inr (.inr (.inr b))) ↔
      w = .inr (.inr (.inr b)) ∨
        ∃ r s, .inr (.inr (.inl (r, s))) = w ∧ (if b then r = 2 else r ≠ 2) := by
  rw [mem_closedNeighborSet]
  rcases w with _ | _ | ⟨_, _⟩ | ⟨_ | _⟩ <;> cases b <;> simp [step4CounterexampleGraph_adj_iff]

/-- Universal counterexample on `step4CounterexampleGraph` (`t = 2`, `s = 2`) refuting both
intrinsic and extrinsic packing bounds: `G[W]` has `2` components while `t - 1 = 1`. -/
theorem not_thm_diam_step4_disjointC5 :
    let U : Finset Step4Vertex := Finset.univ.filter fun x ↦
      (match x with | .inr (.inr (.inr _)) => false | _ => true) = true
    let W : Set Step4Vertex :=
      {u ∈ (U : Set Step4Vertex) |
        step4CounterexampleGraph.closedNeighborSet u ⊆ (U : Set Step4Vertex)}
    let K := step4CounterexampleGraph.induce W
    step4CounterexampleGraph.Connected ∧
    (step4CounterexampleGraph.closedNeighborhoodIdeal ℚ ^ 2).colon
        ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial Step4Vertex ℚ)) =
      MvPolynomial.idealOfVars Step4Vertex ℚ ∧
    MvPolynomial.idealOfVars Step4Vertex ℚ ∈
      associatedPrimes (MvPolynomial Step4Vertex ℚ)
        (MvPolynomial Step4Vertex ℚ ⧸ step4CounterexampleGraph.closedNeighborhoodIdeal ℚ ^ 2) ∧
    Nat.card K.ConnectedComponent = 2 ∧
    ∀ [Fintype K.ConnectedComponent],
      Fintype.card K.ConnectedComponent = 2 ∧
      ¬ (∑ c : K.ConnectedComponent,
          ((step4CounterexampleGraph.induce (Subtype.val '' c.supp)).diam / 3 + 1) ≤ 2 - 1) ∧
      ∀ d : K.ConnectedComponent → ℕ, ¬ (∑ c : K.ConnectedComponent, (d c / 3 + 1) ≤ 2 - 1) := by
  intro U W K
  have hmemU (x : Step4Vertex) : x ∈ U ↔ step4IsU x = true := by simp [U]; rfl
  have hsub_cycle {x w : Step4Vertex}
      (hx : (∃ u : Fin 5, x = .inl u) ∨ (∃ v : Fin 5, x = .inr (.inl v)))
      (hw : w ∈ step4CounterexampleGraph.closedNeighborSet x) : step4IsU w = true := by
    rcases hx with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · rw [step4_inl_cnb] at hw; rcases hw with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
    · rw [step4_inrinl_cnb] at hw; rcases hw with ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  have hW_iff (x : Step4Vertex) :
      x ∈ W ↔ (∃ u : Fin 5, x = .inl u) ∨ (∃ v : Fin 5, x = .inr (.inl v)) := by
    rw [Set.mem_ofPred, Finset.mem_coe, hmemU]; rcases x with u | v | ⟨r, s⟩ | b
    · exact ⟨fun _ ↦ .inl ⟨u, rfl⟩, fun h ↦ ⟨rfl, fun _ hw ↦ (hmemU _).mpr (hsub_cycle h hw)⟩⟩
    · exact ⟨fun _ ↦ .inr ⟨v, rfl⟩, fun h ↦ ⟨rfl, fun _ hw ↦ (hmemU _).mpr (hsub_cycle h hw)⟩⟩
    · refine ⟨fun ⟨_, hsub⟩ ↦ False.elim ?_, by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
      have hm := hsub ((step4CounterexampleGraph.mem_closedNeighborSet _ _).mpr (.inr
        (show step4CounterexampleGraph.Adj (.inr (.inr (.inl (r, s))))
          (.inr (.inr (.inr (decide (r = 2))))) from by
            by_cases hr : r = 2 <;> simp [step4CounterexampleGraph_adj_iff, hr])))
      rw [Finset.mem_coe, hmemU] at hm; cases hm
    · exact ⟨(fun ⟨h, _⟩ ↦ by cases h), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
  have hC5_inter : ∀ p : Fin 5 × Fin 5, ∃ w : Fin 5,
      (w = p.1 ∨ w = p.1 + 1 ∨ p.1 = w + 1) ∧ (w = p.2 ∨ w = p.2 + 1 ∨ p.2 = w + 1) := by decide
  have hC5_sub_add : ∀ p : Fin 5 × Fin 5, ((p.2 = p.1 - 1 ∨ p.2 = p.1 ∨ p.1 - 1 = p.2 + 1) ∧
      (p.2 = p.1 + 1 ∨ p.2 = p.1 + 1 + 1 ∨ p.1 = p.2)) ↔ p.2 = p.1 := by decide
  have hblk_ne (u : Fin 5) : step4Block (u - 1) ≠ step4Block (u + 1) := by fin_cases u <;> decide
  have hcol :
      (step4CounterexampleGraph.closedNeighborhoodIdeal ℚ ^ 2).colon
          ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial Step4Vertex ℚ)) =
        MvPolynomial.idealOfVars Step4Vertex ℚ := by
    rw [colon_singleton_squarefreeMonomial_eq_idealOfVars_iff]; refine ⟨?_, ?_, ?_⟩
    · intro x y hdisj hsub
      have hW {z} (hz : step4CounterexampleGraph.closedNeighborSet z ⊆ (U : Set Step4Vertex)) :
          z ∈ W := ⟨hz (step4CounterexampleGraph.self_mem_closedNeighborSet z), hz⟩
      rcases (hW_iff x).mp (hW fun _ hw ↦ hsub (.inl hw)) with ⟨u₁, rfl⟩ | ⟨v₁, rfl⟩ <;>
        rcases (hW_iff y).mp (hW fun _ hw ↦ hsub (.inr hw)) with ⟨u₂, rfl⟩ | ⟨v₂, rfl⟩
      · obtain ⟨w, h1, h2⟩ := hC5_inter (u₁, u₂)
        exact Set.disjoint_left.mp hdisj ((step4_inl_cnb _ _).mpr (.inl ⟨w, rfl, h1⟩))
          ((step4_inl_cnb _ _).mpr (.inl ⟨w, rfl, h2⟩))
      · exact Set.disjoint_left.mp hdisj (Or.inr rfl :
          (.inr (.inr (.inl (step4Block u₁, step4Block v₂))) : Step4Vertex) ∈ _) (Or.inr rfl)
      · exact Set.disjoint_left.mp hdisj (Or.inr rfl :
          (.inr (.inr (.inl (step4Block u₂, step4Block v₁))) : Step4Vertex) ∈ _) (Or.inr rfl)
      · obtain ⟨w, h1, h2⟩ := hC5_inter (v₁, v₂)
        exact Set.disjoint_left.mp hdisj ((step4_inrinl_cnb _ _).mpr (.inl ⟨w, rfl, h1⟩))
          ((step4_inrinl_cnb _ _).mpr (.inl ⟨w, rfl, h2⟩))
    · intro i hi; rw [hmemU] at hi; rcases i with u | v | ⟨r, s⟩ | b
      · refine ⟨.inl (u - 1), .inl (u + 1), Set.ext fun w ↦ ?_, fun w hw ↦ (hmemU w).mpr
            (hw.elim (hsub_cycle (.inl ⟨_, rfl⟩)) (hsub_cycle (.inl ⟨_, rfl⟩)))⟩
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, step4_inl_cnb]
        rcases w with w | _ | ⟨r, s⟩ | b <;> try (simp; done)
        · simpa [sub_add_cancel] using hC5_sub_add (u, w)
        · refine iff_of_false (fun ⟨h1, h2⟩ ↦ ?_) (by simp)
          rcases h1 with ⟨_, h, _⟩ | ⟨_, _, h, a⟩ <;> cases h
          rcases h2 with ⟨_, h, _⟩ | ⟨_, _, h, b⟩ <;> cases h; exact hblk_ne u (a.trans b.symm)
      · refine ⟨.inr (.inl (v - 1)), .inr (.inl (v + 1)), Set.ext fun w ↦ ?_, fun w hw ↦
            (hmemU w).mpr (hw.elim (hsub_cycle (.inr ⟨_, rfl⟩)) (hsub_cycle (.inr ⟨_, rfl⟩)))⟩
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, step4_inrinl_cnb]
        rcases w with _ | w | ⟨r, s⟩ | b <;> try (simp; done)
        · simpa [sub_add_cancel] using hC5_sub_add (v, w)
        · refine iff_of_false (fun ⟨h1, h2⟩ ↦ ?_) (by simp)
          rcases h1 with ⟨_, h, _⟩ | ⟨_, _, h, a⟩ <;> cases h
          rcases h2 with ⟨_, h, _⟩ | ⟨_, _, h, b⟩ <;> cases h; exact hblk_ne v (a.trans b.symm)
      · refine ⟨.inl (step4Repr r), .inr (.inl (step4Repr s)), Set.ext fun w ↦ ?_, fun w hw ↦
            (hmemU w).mpr (hw.elim (hsub_cycle (.inl ⟨_, rfl⟩)) (hsub_cycle (.inr ⟨_, rfl⟩)))⟩
        have hbr (k : Fin 3) : step4Block (step4Repr k) = k := by fin_cases k <;> rfl
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, step4_inl_cnb, step4_inrinl_cnb]
        rcases w with u' | v' | ⟨r', s'⟩ | ⟨_ | _⟩ <;> simp [hbr]; tauto
      · cases hi
    · intro j hj; rw [hmemU] at hj
      rcases j with _ | _ | ⟨_, _⟩ | b <;> try exact False.elim (hj rfl)
      refine ⟨.inr (.inr (.inr b)), .inl (if b then 0 else 4),
          Set.disjoint_left.mpr fun w h1 h2 ↦ ?_, fun w hw ↦ ?_⟩
      · rw [step4_ext_cnb] at h1; rw [step4_inl_cnb] at h2
        rcases h1 with rfl | ⟨_, _, rfl, hr⟩ <;> rcases h2 with ⟨_, h, _⟩ | ⟨_, _, h, hbl⟩ <;>
          cases h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, step4Block] at hr hbl
        exacts [hr hbl.symm, absurd (hbl.trans hr) (by decide)]
      · rw [Set.mem_insert_iff, Finset.mem_coe, hmemU]; rcases hw with hw | hw
        · rw [step4_ext_cnb] at hw; rcases hw with rfl | ⟨_, _, rfl, _⟩ <;> simp [step4IsU]
        · exact Or.inr (hsub_cycle (Or.inl ⟨_, rfl⟩) hw)
  have hass := (step4CounterexampleGraph.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal
    ℚ).isAssociatedPrime_idealOfVars_sq_iff.mpr ⟨U, hcol⟩
  let mkL (u : Fin 5) : ↥W := ⟨.inl u, (hW_iff _).mpr (Or.inl ⟨u, rfl⟩)⟩
  let mkR (v : Fin 5) : ↥W := ⟨.inr (.inl v), (hW_iff _).mpr (Or.inr ⟨v, rfl⟩)⟩
  let tag : ↥W → Bool := fun x ↦ match x.1 with | .inl _ => false | _ => true
  have hwalk_tag : ∀ {x y : ↥W} (p : K.Walk x y), tag x = tag y := fun p ↦ by
    induction p with | nil => rfl | @cons a b _ hab _ ih =>
      rcases (hW_iff a.1).mp a.2 with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
        rcases (hW_iff b.1).mp b.2 with ⟨_, hb⟩ | ⟨_, hb⟩
      exacts [by simpa [tag, ha, hb] using ih, by simp [K, ha, hb] at hab,
        by simp [K, ha, hb] at hab, by simpa [tag, ha, hb] using ih]
  let e : K.ConnectedComponent ≃ Bool := ⟨ConnectedComponent.lift tag fun _ _ p _ ↦ hwalk_tag p,
     fun | false => K.connectedComponentMk (mkL 0) | true => K.connectedComponentMk (mkR 0),
     ConnectedComponent.ind fun ⟨x, hxW⟩ ↦ by
       rcases (hW_iff x).mp hxW with ⟨u, rfl⟩ | ⟨v, rfl⟩
       exacts [ConnectedComponent.sound (c5_fin5_reachable mkL (fun _ ↦ show K.Adj _ _ from
         Or.inl rfl) u), ConnectedComponent.sound (c5_fin5_reachable mkR
         (fun _ ↦ show K.Adj _ _ from Or.inl rfl) v)], fun b ↦ by cases b <;> rfl⟩
  have hcard : Nat.card K.ConnectedComponent = 2 := (Nat.card_congr e).trans (by simp)
  refine ⟨step4_connected, hcol, hass, hcard, fun [Fintype K.ConnectedComponent] ↦ ?_⟩
  have hfcard := Nat.card_eq_fintype_card.symm.trans hcard
  have hge_two (d : K.ConnectedComponent → ℕ) : ¬ (∑ c, (d c / 3 + 1) ≤ 2 - 1) := by
    have : 2 ≤ ∑ c, (d c / 3 + 1) := (by simp [hfcard] : 2 = ∑ _ : K.ConnectedComponent,
      (1 : ℕ)).trans_le (Finset.sum_le_sum fun _ _ ↦ by omega)
    omega
  exact ⟨hfcard, hge_two _, hge_two⟩

end ClosedNeighborhoodSteps

/-! ### 2. Counterexamples to Edge-Ideal Diameter Proof Steps -/
section EdgeIdealSteps

private lemma exists_adj_one_le_of_mem_edgeIdeal {V : Type*} {G : SimpleGraph V} {g : V →₀ ℕ}
    (hg : g ∈ MvPolynomial.monomialUpperSet (G.edgeIdeal ℚ)) :
    ∃ u v : V, G.Adj u v ∧ 1 ≤ g u ∧ 1 ≤ g v := by
  have hnot := mem_edgeIdeal_iff.mp (MvPolynomial.mem_monomialUpperSet_iff.mp hg) g
    (by simp [MvPolynomial.support_monomial])
  rw [isIndepSet_iff, Set.Pairwise] at hnot; push Not at hnot
  obtain ⟨u, hu, v, hv, _, hadj⟩ := hnot
  exact ⟨u, v, hadj, Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu),
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)⟩

private lemma X_mul_tri_mem_edgeIdeal_sq {V : Type*} {G : SimpleGraph V} (f : Fin 5 → V)
    (hf : ∀ a b : Fin 5, edgeIdealExtremeUnitGraph.Adj a b → G.Adj (f a) (f b)) (c : Fin 5) :
    (MvPolynomial.X (f c) : MvPolynomial V ℚ) *
        (MvPolynomial.X (f 1) * MvPolynomial.X (f 2) * MvPolynomial.X (f 3)) ∈
      G.edgeIdeal ℚ ^ 2 := by
  have e (a b) (h : edgeIdealExtremeUnitGraph.Adj a b) := mul_X_mem_edgeIdeal_of_adj ℚ (hf a b h)
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with
    rfl | rfl | rfl | rfl | rfl <;> rw [pow_two]
  · convert Ideal.mul_mem_mul (e 0 1 (by decide)) (e 2 3 (by decide)) using 1; ring
  · convert Ideal.mul_mem_mul (e 1 2 (by decide)) (e 1 3 (by decide)) using 1; ring
  · convert Ideal.mul_mem_mul (e 1 2 (by decide)) (e 2 3 (by decide)) using 1; ring
  · convert Ideal.mul_mem_mul (e 1 3 (by decide)) (e 2 3 (by decide)) using 1; ring
  · convert Ideal.mul_mem_mul (e 1 2 (by decide)) (e 3 4 (by decide)) using 1; ring

/-- Counterexample on `edgeIdealExtremeUnitGraph` (`t = 2`, `U = {1, 2, 3}`): `K := H₁[U]` has
`K.diam = 1`, whereas `V₁ = N[U] = Set.univ` has `H₁.dist 0 4 = 3` and `(H₁.induce V₁).diam`
equals `3`. -/
theorem not_thm_edgeIdeal_diam_closedNeighbor_le_add_one :
    let H₁ := edgeIdealExtremeUnitGraph
    let U : Finset (Fin 5) := {1, 2, 3}
    let K := H₁.induce (U : Set (Fin 5))
    let V₁ := H₁.setClosedNeighborSet (U : Set (Fin 5))
    H₁.Connected ∧ (H₁.edgeIdeal ℚ ^ 2).colon
        ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 5) ℚ)) =
      MvPolynomial.idealOfVars (Fin 5) ℚ ∧
    MvPolynomial.idealOfVars (Fin 5) ℚ ∈
      associatedPrimes (MvPolynomial (Fin 5) ℚ) (MvPolynomial (Fin 5) ℚ ⧸ H₁.edgeIdeal ℚ ^ 2) ∧
    K.Connected ∧ Nat.card K.ConnectedComponent = 1 ∧ K.diam = 1 ∧
    V₁ = Set.univ ∧ (0 : Fin 5) ∈ V₁ ∧ (4 : Fin 5) ∈ V₁ ∧
    H₁.dist 0 4 = 3 ∧ (H₁.induce V₁).diam = 3 ∧
    ¬ H₁.dist 0 4 ≤ K.diam + 1 ∧ ¬ (H₁.induce V₁).diam ≤ K.diam + 1 := by
  classical
  intro H₁ U K V₁; let α : Fin 5 →₀ ℕ := U.sum fun v ↦ Finsupp.single v 1
  have hcol :
      (H₁.edgeIdeal ℚ ^ 2).colon
          ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 5) ℚ)) =
        MvPolynomial.idealOfVars (Fin 5) ℚ := by
    rw [MvPolynomial.squarefreeMonomial_eq_monomial ℚ U,
      colon_singleton_monomial_eq_idealOfVars_iff
        ((isSquarefreeMonomialIdeal_edgeIdeal ℚ H₁).isMonomialIdeal.pow 2)]
    refine ⟨?_, fun v ↦ ?_⟩
    · intro hmem; rw [← MvPolynomial.mem_monomialUpperSet_iff,
        (isSquarefreeMonomialIdeal_edgeIdeal ℚ H₁).isMonomialIdeal.mem_monomialUpperSet_pow_iff]
        at hmem
      obtain ⟨f, hf, hfle⟩ := hmem
      have hf_ge (j : Fin 2) : 2 ≤ ∑ w : Fin 5, f j w := by
        obtain ⟨u, v, hadj, hu, hv⟩ := exists_adj_one_le_of_mem_edgeIdeal (hf j)
        exact (Nat.add_le_add hu hv).trans ((Finset.sum_pair hadj.ne).symm.trans_le
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
      have hsum_α : ∑ w, α w = 3 := by dsimp [α]; simp_rw [finset_sum_single_one_apply]; decide
      have hsum_le : (∑ w : Fin 5, f 0 w) + (∑ w : Fin 5, f 1 w) ≤ ∑ w : Fin 5, α w := by
        rw [← Fin.sum_univ_two (fun j ↦ ∑ w : Fin 5, f j w), Finset.sum_comm]
        exact Finset.sum_le_sum fun w _ ↦ sum_finsupp_apply_le hfle w
      have := hf_ge 0; have := hf_ge 1; omega
    · rw [← MvPolynomial.squarefreeMonomial_eq_monomial,
        show MvPolynomial.squarefreeMonomial ℚ U = MvPolynomial.X 1 * MvPolynomial.X 2 *
          MvPolynomial.X 3 by simp [U, MvPolynomial.squarefreeMonomial_def, mul_assoc]]
      exact X_mul_tri_mem_edgeIdeal_sq id (fun _ _ h ↦ h) v
  have hass := (isSquarefreeMonomialIdeal_edgeIdeal
    ℚ H₁).isAssociatedPrime_idealOfVars_sq_iff.mpr ⟨U, hcol⟩
  have hK_top : K = ⊤ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; simp only [K, induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
    rcases (by simpa [U] using ha : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl <;>
      rcases (by simpa [U] using hb : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;> decide
  have _ : Nontrivial ↥(U : Set (Fin 5)) := ⟨⟨⟨1, by simp [U]⟩, ⟨2, by simp [U]⟩, by simp⟩⟩
  have hK_conn : K.Connected := hK_top ▸ connected_top
  have hK_diam : K.diam = 1 := hK_top ▸ diam_top
  have hV₁ : V₁ = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
    rw [H₁.mem_setClosedNeighborSet]
    rcases (by fin_cases v <;> simp [U] : v = 0 ∨ v ∈ U ∨ v = 4) with rfl | hv | rfl
    exacts [.inr ⟨1, by simp [U], by decide⟩, .inl hv, .inr ⟨3, by simp [U], by decide⟩]
  have hV₁_diam : (H₁.induce V₁).diam = 3 := by
    let e : H₁.induce V₁ ≃g H₁ :=
      ⟨⟨Subtype.val, fun x ↦ ⟨x, hV₁ ▸ Set.mem_univ x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact (congrArg ENat.toNat (le_antisymm (ediam_le_of_edist_le fun u v ↦ (e.edist_eq u v) ▸
      edist_le_ediam) (ediam_le_of_edist_le fun u v ↦ (e.symm.edist_eq u v) ▸
      edist_le_ediam))).trans edgeIdealExtremeUnitGraph_diam
  refine ⟨edgeIdealExtremeUnitGraph_connected, hcol, hass, hK_conn, natCard_cc_eq_one hK_conn,
    hK_diam, hV₁, hV₁ ▸ Set.mem_univ 0, hV₁ ▸ Set.mem_univ 4,
    edgeIdealExtremeUnitGraph_dist_zero_four, hV₁_diam,
    by rw [edgeIdealExtremeUnitGraph_dist_zero_four, hK_diam]; omega,
    by rw [hV₁_diam, hK_diam]; omega⟩

private def edgeIdealTriangleFinset : Finset (Fin 5) := {1, 2, 3}

private lemma edgeIdealExtremeGraph_closedNeighbor_of_tri {i : Fin 3} {c : Fin 5}
    (hc : c ∈ edgeIdealTriangleFinset) (w : Fin 3 × Fin 5) :
    (edgeIdealExtremeGraph 3).Adj (i, c) w → w.1 = i ∧ edgeIdealExtremeUnitGraph.Adj c w.2 := by
  have ⟨hc0, hc4⟩ := (by decide : ∀ x ∈ edgeIdealTriangleFinset, x ≠ 0 ∧ x ≠ 4) c hc
  intro hadj; rw [edgeIdealExtremeGraph_adj_iff] at hadj
  rcases hadj with ⟨h1, h2⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
  exacts [⟨h1.symm, h2⟩, absurd h2 hc4, absurd h3 hc0]

/-- Counterexample on `edgeIdealExtremeGraph 3` (`t = 4`, `s = 3`, `U = univ × {1, 2, 3}`): `V₀`
and `V₂` are nonempty yet satisfy `(5 : ℕ∞) ≤ (edgeIdealExtremeGraph 3).edistSets V₀ V₂` and
`5 ≤ (edgeIdealExtremeGraph 3).dist x y` for all `x ∈ V₀`, `y ∈ V₂`. -/
theorem not_thm_edgeIdeal_dist_le_sub_one :
    let H₃ := edgeIdealExtremeGraph 3
    let U : Finset (Fin 3 × Fin 5) := Finset.univ ×ˢ {1, 2, 3}
    let K := H₃.induce (U : Set (Fin 3 × Fin 5))
    H₃.Connected ∧ (H₃.edgeIdeal ℚ ^ 4).colon
        ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 3 × Fin 5) ℚ)) =
      MvPolynomial.idealOfVars (Fin 3 × Fin 5) ℚ ∧
    MvPolynomial.idealOfVars (Fin 3 × Fin 5) ℚ ∈
      associatedPrimes (MvPolynomial (Fin 3 × Fin 5) ℚ)
        (MvPolynomial (Fin 3 × Fin 5) ℚ ⧸ H₃.edgeIdeal ℚ ^ 4) ∧
    Nat.card K.ConnectedComponent = 3 ∧
    ∃ c₀ c₂ : K.ConnectedComponent,
      let V₀ := H₃.setClosedNeighborSet (Subtype.val '' c₀.supp)
      let V₂ := H₃.setClosedNeighborSet (Subtype.val '' c₂.supp)
      V₀.Nonempty ∧ V₂.Nonempty ∧
        (5 : ℕ∞) ≤ H₃.edistSets V₀ V₂ ∧
        ¬ H₃.edistSets V₀ V₂ ≤ ((Nat.card K.ConnectedComponent - 1 : ℕ) : ℕ∞) ∧
        ∀ x ∈ V₀, ∀ y ∈ V₂,
          5 ≤ H₃.dist x y ∧ ¬ H₃.dist x y ≤ Nat.card K.ConnectedComponent - 1 := by
  classical
  intro H₃ U K; let α : Fin 3 × Fin 5 →₀ ℕ := U.sum fun v ↦ Finsupp.single v 1
  have hcol :
      (H₃.edgeIdeal ℚ ^ 4).colon
          ({MvPolynomial.squarefreeMonomial ℚ U} : Set (MvPolynomial (Fin 3 × Fin 5) ℚ)) =
        MvPolynomial.idealOfVars (Fin 3 × Fin 5) ℚ := by
    rw [MvPolynomial.squarefreeMonomial_eq_monomial ℚ U,
      colon_singleton_monomial_eq_idealOfVars_iff
        ((isSquarefreeMonomialIdeal_edgeIdeal ℚ H₃).isMonomialIdeal.pow 4)]
    refine ⟨?_, ?_⟩
    · intro hmem; rw [← MvPolynomial.mem_monomialUpperSet_iff,
        (isSquarefreeMonomialIdeal_edgeIdeal ℚ H₃).isMonomialIdeal.mem_monomialUpperSet_pow_iff]
        at hmem
      obtain ⟨f, hf, hfle⟩ := hmem
      have h_in (j : Fin 4) {z : Fin 3 × Fin 5} (hz : 1 ≤ f j z) : z ∈ U := by
        have h1 := hz.trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans (sum_finsupp_apply_le hfle z))
        rw [finset_sum_single_one_apply] at h1; by_contra h; simp [h] at h1
      choose u v hadj hu hv using fun j ↦ exists_adj_one_le_of_mem_edgeIdeal (hf j)
      obtain ⟨j₁, j₂, hjne, hjeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin 4 ↦ (u j).1) (by simp)
      let C : Finset (Fin 3 × Fin 5) := {(u j₁).1} ×ˢ edgeIdealTriangleFinset
      have hC_ge (j : Fin 4) (hj : (u j).1 = (u j₁).1) : 2 ≤ ∑ z ∈ C, f j z := by
        have huU := Finset.mem_product.mp (h_in j (hu j))
        have hvU := Finset.mem_product.mp (h_in j (hv j))
        have hv1 := (edgeIdealExtremeGraph_closedNeighbor_of_tri huU.2 (v j) (hadj j)).1
        exact (Nat.add_le_add (hu j) (hv j)).trans ((Finset.sum_pair (hadj j).ne).symm.trans_le
          (Finset.sum_le_sum_of_subset (Finset.insert_subset (Finset.mem_product.mpr
            ⟨by simp [hj], huU.2⟩) (Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr
              ⟨by simp [hv1, hj], hvU.2⟩)))))
      have hsum_α : ∑ z ∈ C, α z = 3 := by
        rw [Finset.sum_congr rfl fun z hz ↦ by
          rw [finset_sum_single_one_apply, ite_eq_left (show z ∈ U from
            Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp hz).2⟩)],
          Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, Finset.card_singleton,
          one_mul]; decide
      have hsum_le : (∑ z ∈ C, f j₁ z) + ∑ z ∈ C, f j₂ z ≤ ∑ z ∈ C, α z := by
        rw [← Finset.sum_pair hjne (f := fun j ↦ ∑ z ∈ C, f j z), Finset.sum_comm]
        exact Finset.sum_le_sum fun z _ ↦ (Finset.sum_le_sum_of_subset
          (Finset.subset_univ {j₁, j₂})).trans (sum_finsupp_apply_le hfle z)
      have h1 := hC_ge j₁ rfl; have h2 := hC_ge j₂ hjeq.symm; omega
    · rintro ⟨i, c⟩; rw [← MvPolynomial.squarefreeMonomial_eq_monomial]
      let P (r : Fin 3) : MvPolynomial (Fin 3 × Fin 5) ℚ :=
        MvPolynomial.X (r, 1) * MvPolynomial.X (r, 2) * MvPolynomial.X (r, 3)
      have hP (k : Fin 2) : P (i.succAbove k) ∈ H₃.edgeIdeal ℚ :=
        (H₃.edgeIdeal ℚ).mul_mem_right _ (mul_X_mem_edgeIdeal_of_adj ℚ
          (Or.inl ⟨rfl, (by decide : edgeIdealExtremeUnitGraph.Adj 1 2)⟩))
      have hprod_U : MvPolynomial.squarefreeMonomial ℚ U = ∏ r : Fin 3, P r := by
        rw [MvPolynomial.squarefreeMonomial_def, Finset.prod_product]
        exact Finset.prod_congr rfl fun r _ ↦ by simp [P, mul_assoc]
      have hmul : MvPolynomial.X (i, c) * MvPolynomial.squarefreeMonomial ℚ U =
          (MvPolynomial.X (i, c) * P i) * (P (i.succAbove 0) * P (i.succAbove 1)) := by
        rw [hprod_U, Fin.prod_univ_succAbove P i, Fin.prod_univ_two]; ring
      rw [hmul, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
      exact Ideal.mul_mem_mul (X_mul_tri_mem_edgeIdeal_sq (fun x ↦ (i, x))
        (fun _ _ h ↦ Or.inl ⟨rfl, h⟩) c) (by rw [pow_two]; exact Ideal.mul_mem_mul (hP 0) (hP 1))
  have hass := idealOfVars_mem_assPrimes_pow (isSquarefreeMonomialIdeal_edgeIdeal ℚ H₃)
    (by decide : 2 ≤ 4) U hcol
  have hadj : ∀ x ∈ (U : Set (Fin 3 × Fin 5)), ∀ y, H₃.Adj x y → y.1 = x.1 := fun x hx y hxy ↦
    (edgeIdealExtremeGraph_closedNeighbor_of_tri (Finset.mem_product.mp hx).2 y hxy).1
  let hc₀ : ∀ i : Fin 3, (i, (1 : Fin 5)) ∈ (U : Set (Fin 3 × Fin 5)) := fun i ↦ by simp [U]
  let hr (i : Fin 3) (c : Fin 5) (hc : (i, c) ∈ (U : Set (Fin 3 × Fin 5))) :
      K.Reachable ⟨(i, 1), hc₀ i⟩ ⟨(i, c), hc⟩ := by
    rcases (by simpa [U] using hc : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
    exacts [.rfl, (show K.Adj ⟨(i, 1), hc₀ i⟩ ⟨(i, 2), hc⟩ from
      .inl ⟨rfl, (by decide : edgeIdealExtremeUnitGraph.Adj 1 2)⟩).reachable,
      (show K.Adj ⟨(i, 1), hc₀ i⟩ ⟨(i, 3), hc⟩ from
        .inl ⟨rfl, (by decide : edgeIdealExtremeUnitGraph.Adj 1 3)⟩).reachable]
  obtain ⟨e, hcard, hmem_supp, hsupp_fst⟩ := fin3_prod_cc_data 1 hc₀ hadj hr
  have hH₃conn : H₃.Connected := edgeIdealExtremeGraph_connected (by decide : 1 ≤ 3)
  refine ⟨hH₃conn, hcol, hass, hcard, e.symm 0, e.symm 2, ?_⟩; intro V₀ V₂
  have hpt (i : Fin 3) : (i, 0) ∈ H₃.setClosedNeighborSet (Subtype.val '' (e.symm i).supp) :=
    (H₃.mem_setClosedNeighborSet _ _).mpr (.inr ⟨(i, 1), hmem_supp i,
      .inl ⟨rfl, (by decide : edgeIdealExtremeUnitGraph.Adj 1 0)⟩⟩)
  have hfst_V (i : Fin 3) (x)
      (hx : x ∈ H₃.setClosedNeighborSet (Subtype.val '' (e.symm i).supp)) : x.1 = i := by
    rcases (H₃.mem_setClosedNeighborSet _ _).mp hx with hx | ⟨u, hu, hux⟩
    exacts [(hsupp_fst i hx).1, (hadj u (hsupp_fst i hu).2 x hux).trans (hsupp_fst i hu).1]
  have hpt_dist : ∀ x ∈ V₀, ∀ y ∈ V₂,
      5 ≤ H₃.dist x y ∧ ¬ H₃.dist x y ≤ Nat.card K.ConnectedComponent - 1 := by
    intro x hx y hy
    have hEq := chainGraph_dist_of_lt edgeIdealExtremeUnitGraph_connected 0 4
      (by decide : (0 : Fin 3) < 2) x.2 y.2
    change H₃.dist (0, x.2) (2, y.2) = _ at hEq
    rw [show x = (0, x.2) from Prod.ext (hfst_V 0 x hx) rfl, show y = (2, y.2) from
      Prod.ext (hfst_V 2 y hy) rfl, hEq, edgeIdealExtremeUnitGraph_dist_zero_four, hcard]; omega
  have hed : (5 : ℕ∞) ≤ H₃.edistSets V₀ V₂ :=
    SimpleGraph.le_edistSets_iff.mpr fun x hx y hy ↦ by
      rw [← (hH₃conn x y).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (hpt_dist x hx y hy).1
  refine ⟨⟨(0, 0), hpt 0⟩, ⟨(2, 0), hpt 2⟩, hed,
    fun hle ↦ absurd (hed.trans hle) (by rw [hcard]; decide), hpt_dist⟩

end EdgeIdealSteps

end Papers.arxiv_2604_23428
