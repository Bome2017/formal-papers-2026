module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2602_23801.PathForestSurgery

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rigidity of Maximal Path-Forests and the Colourful Path-Forest Theorem

Rigidity of color-maximal path-forests, the colourful path-forest
proposition, a sharpness counterexample for large `\delta`, and the
root-scale colourful spanning linear forest theorem from Sections 1.1
and 2.1 of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type
conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Decreasing reachable-color chains and list surgery**:
  `Papers.arxiv_2602_23801.PathForest.IsValidChain`,
  `Papers.arxiv_2602_23801.PathForest.exists_isValidChain_nodup`,
  `Papers.arxiv_2602_23801.PathForest.listSurgerySubgraph`.
- **Rigidity of color-maximal path-forests**:
  `Papers.arxiv_2602_23801.PathForest.predColor_ne_of_isColorMaximal`,
  `Papers.arxiv_2602_23801.PathForest.predColor_ne_of_isColorMaximal_of_lt`.
- **Colourful path-forest existence & sharpness**:
  `Papers.arxiv_2602_23801.exists_pathForest_colorCount_ge_of_three_le`,
  `Papers.arxiv_2602_23801.exists_pathForest_colorCount_ge`,
  `Papers.arxiv_2602_23801.exists_pathForest_colorCount_ge_of_delta_le_two`,
  `Papers.arxiv_2602_23801.prop_pathforest_large_delta_counterexample`,
  `Papers.arxiv_2602_23801.exists_pathForest_sqrt_colorCount_ge`,
  `Papers.arxiv_2602_23801.exists_isSpanningLinearForest_colorCount_ge`.

## Source correspondence

- Section 2.1: `PathForest.predColor_ne_of_isColorMaximal`,
  `PathForest.predColor_ne_of_isColorMaximal_of_lt`.
- Section 2.1: `exists_pathForest_colorCount_ge`,
  `exists_pathForest_colorCount_ge_of_delta_le_two`,
  `prop_pathforest_large_delta_counterexample`.
- Section 1.1: `exists_pathForest_sqrt_colorCount_ge`,
  `exists_isSpanningLinearForest_colorCount_ge`.

## Formalization Notes

- Statement discrepancy in `\label{prop:pathforest}` (`arXiv:2602.23801v1`, Section 2.1): the
  stated inequalities `2 * c < t * \delta < \delta ^ 2 * n / 2` omit an upper bound on the
  component count `t` (or on `\delta`; in the proof's Dirac step the text invokes `t <= n / 2`,
  which follows from `t < \delta * n / 2` when `\delta <= 1`). When `\delta > 2` (for example
  `c = 3 / 4`, `\delta = 4`, `t = n + 1` on `K_n` for `n >= 4`), the inequality holds while
  `t > n`, so no `t`-component spanning linear forest exists
  (`prop_pathforest_large_delta_counterexample`). Adding `t <= |V|` (or `\delta <= 2`) repairs the
  statement (`exists_pathForest_colorCount_ge`, `exists_pathForest_colorCount_ge_of_delta_le_two`),
  and downstream applications use `\delta = 4 * n ^ (-1 / 2) <= 2`.
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph

namespace PathForest

/-! ### 1. Decreasing Reachable-Color Chains and Rigidity of Color-Maximal Path-Forests -/

section Rigidity
variable {V α : Type*} {G : SimpleGraph V} {t : ℕ}

/-- Decreasing-index reachable-color chain `L = [(s₀, x₀), …, (sₘ, xₘ)]` starting from color
`c` and terminating in `P.reachableColors χ 0`. -/
def IsValidChain (P : PathForest G t) (χ : G.EdgeLabeling α) :
    α → List (Fin t × V) → Prop
  | c, [] => c ∈ P.reachableColors χ 0
  | c, (s, x) :: L =>
    ∃ (hx : x ∉ P.startSet) (hadj : G.Adj (P.startPt s) x),
      c = P.predColor χ x hx ∧
      x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s) ∧
      IsValidChain P χ (χ ⟨s(P.startPt s, x), hadj⟩) L

lemma isValidChain_def (P : PathForest G t) (χ : G.EdgeLabeling α) (c : α)
    (L : List (Fin t × V)) :
    P.IsValidChain χ c L = match L with
      | [] => c ∈ P.reachableColors χ 0
      | (s, x) :: L =>
        ∃ (hx : x ∉ P.startSet) (hadj : G.Adj (P.startPt s) x),
          c = P.predColor χ x hx ∧
          x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s) ∧
          P.IsValidChain χ (χ ⟨s(P.startPt s, x), hadj⟩) L := by
  cases L <;> rfl

@[simp] theorem isValidChain_nil_iff (P : PathForest G t) (χ : G.EdgeLabeling α) (c : α) :
    P.IsValidChain χ c [] ↔ c ∈ P.reachableColors χ 0 := Iff.rfl

@[simp] theorem isValidChain_cons_iff (P : PathForest G t) (χ : G.EdgeLabeling α) (c : α)
    (s : Fin t) (x : V) (L : List (Fin t × V)) :
    P.IsValidChain χ c ((s, x) :: L) ↔
      ∃ (hx : x ∉ P.startSet) (hadj : G.Adj (P.startPt s) x),
        c = P.predColor χ x hx ∧
        x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s) ∧
        P.IsValidChain χ (χ ⟨s(P.startPt s, x), hadj⟩) L := Iff.rfl

/-- Every pair `(s, x)` in a valid chain has `x ∉ P.startSet`, `G.Adj (P.startPt s) x`, and
`x ∈ coloredNeighbors G χ (P.reachableColors χ s.val) (P.startPt s)`. -/
theorem isValidChain_notStart_and_adj {P : PathForest G t} {χ : G.EdgeLabeling α} :
    ∀ {c : α} {L : List (Fin t × V)}, IsValidChain P χ c L →
      ∀ p ∈ L, p.2 ∉ P.startSet ∧ G.Adj (P.startPt p.1) p.2 ∧
        p.2 ∈ coloredNeighbors G χ (P.reachableColors χ p.1.val) (P.startPt p.1)
  | _, [], _, p, hp => by simp at hp
  | _, (s, x) :: L, ⟨hx, hadj, _, hmem, hRest⟩, p, hp => by
    rw [List.mem_cons] at hp
    exact hp.elim (fun h ↦ h ▸ ⟨hx, hadj, hmem⟩) (isValidChain_notStart_and_adj hRest p)

/-- Either a valid chain is empty with `c ∈ P.reachableColors χ 0`, or some pair in `L` introduces
a color in `P.reachableColors χ 0`. -/
theorem isValidChain_exists_c0 {P : PathForest G t} {χ : G.EdgeLabeling α} :
    ∀ {c : α} {L : List (Fin t × V)}, IsValidChain P χ c L →
      (L = [] ∧ c ∈ P.reachableColors χ 0) ∨
      ∃ p ∈ L, ∃ hadj : G.Adj (P.startPt p.1) p.2,
        χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ P.reachableColors χ 0
  | _, [], hc => .inl ⟨rfl, hc⟩
  | _, (s, x) :: L, ⟨_, hadj, _, _, hRest⟩ => by
    rcases isValidChain_exists_c0 hRest with ⟨rfl, hc0⟩ | ⟨p, hp, hadjP, hc0⟩
    · exact .inr ⟨(s, x), List.mem_cons_self, hadj, hc0⟩
    · exact .inr ⟨p, List.mem_cons_of_mem _ hp, hadjP, hc0⟩

/-- In a valid chain starting at `c`, every `P.predColor χ p.2` for `p ∈ L` equals either `c` or
an added start-edge color `χ ⟨s(P.startPt q.1, q.2), hadj⟩` for some `q ∈ L`. -/
theorem isValidChain_cover_predColor {P : PathForest G t} {χ : G.EdgeLabeling α} :
    ∀ {c : α} {L : List (Fin t × V)}, IsValidChain P χ c L →
      ∀ p ∈ L, ∀ hp : p.2 ∉ P.startSet,
        P.predColor χ p.2 hp = c ∨
          ∃ q ∈ L, ∃ hadj : G.Adj (P.startPt q.1) q.2,
            P.predColor χ p.2 hp = χ ⟨s(P.startPt q.1, q.2), hadj⟩
  | _, [], _, p, hpL, _ => by simp at hpL
  | _, (s, x) :: L, ⟨hx, hadj, hcEq, _, hRest⟩, p, hpL, hp => by
    rcases List.mem_cons.mp hpL with rfl | hpRest
    · exact .inl ((P.predColor_congr χ hp hx rfl).trans hcEq.symm)
    · exact (isValidChain_cover_predColor hRest p hpRest hp).elim
        (fun hHead ↦ .inr ⟨(s, x), List.mem_cons_self, hadj, hHead⟩)
        (fun ⟨q, hq, hadjQ, hEqQ⟩ ↦ .inr ⟨q, List.mem_cons_of_mem _ hq, hadjQ, hEqQ⟩)

private lemma suffix_of_mem_isValidChain {P : PathForest G t} {χ : G.EdgeLabeling α}
    {x₀ : V} (hx₀ : x₀ ∉ P.startSet) :
    ∀ {c' : α} {L : List (Fin t × V)}, IsValidChain P χ c' L → x₀ ∈ L.map Prod.snd →
      ∃ L' : List (Fin t × V), L' <:+ L ∧ IsValidChain P χ (P.predColor χ x₀ hx₀) L'
  | _, [], _, hIn => by simp at hIn
  | _, (s₁, x₁) :: L, ⟨hx₁, hadj₁, _, hmem₁, hRest⟩, hIn => by
    rw [List.map_cons, List.mem_cons] at hIn
    rcases hIn with rfl | hInRest
    · exact ⟨(s₁, x₀) :: L, List.suffix_refl _,
        hx₁, hadj₁, P.predColor_congr χ hx₀ hx₁ rfl, hmem₁, hRest⟩
    · obtain ⟨L', hSuf, hV⟩ := suffix_of_mem_isValidChain hx₀ hRest hInRest
      exact ⟨L', hSuf.trans (List.suffix_cons _ _), hV⟩

/-- Every color `c ∈ P.reachableColors χ k` (`k ≤ t`) is witnessed by a valid chain with
strictly decreasing path indices below `k` and pairwise distinct non-start vertices. -/
theorem exists_isValidChain_nodup (P : PathForest G t) (χ : G.EdgeLabeling α) :
    ∀ {k : ℕ} {c : α}, k ≤ t → c ∈ P.reachableColors χ k →
      ∃ L : List (Fin t × V), IsValidChain P χ c L ∧
        L.Pairwise (fun a b ↦ b.1 < a.1) ∧ (∀ p ∈ L, p.1.val < k) ∧ (L.map Prod.snd).Nodup
  | 0, c, _, hc => ⟨[], hc, List.Pairwise.nil, by simp, List.nodup_nil⟩
  | k + 1, c, hk, hc => by
    classical
    have hkt : k < t := Nat.lt_of_succ_le hk
    rw [P.reachableColors_succ_of_lt χ hkt] at hc
    rcases hc with hc_prev | ⟨x₀, hx₀, rfl⟩
    · obtain ⟨L, hV, hP, hLt, hN⟩ := exists_isValidChain_nodup P χ hkt.le hc_prev
      exact ⟨L, hV, hP, fun p hp ↦ (hLt p hp).trans (Nat.lt_succ_self k), hN⟩
    · obtain ⟨hadj₀, hc₀⟩ := mem_coloredNeighbors_iff.mp hx₀.1
      obtain ⟨L, hV, hP, hLt, hN⟩ := exists_isValidChain_nodup P χ hkt.le hc₀
      by_cases hIn : x₀ ∈ L.map Prod.snd
      · obtain ⟨L', hSuf, hV'⟩ := suffix_of_mem_isValidChain hx₀.2 hV hIn
        exact ⟨L', hV', hP.sublist hSuf.sublist,
          fun p hp ↦ (hLt p (hSuf.sublist.subset hp)).trans (Nat.lt_succ_self k),
          hN.sublist (hSuf.sublist.map _)⟩
      · refine ⟨(⟨k, hkt⟩, x₀) :: L, ⟨hx₀.2, hadj₀, rfl, hx₀.1, hV⟩,
          List.pairwise_cons.mpr ⟨fun p hp ↦ hLt p hp, hP⟩, fun p hp ↦ ?_,
          List.nodup_cons.mpr ⟨hIn, hN⟩⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ Nat.lt_succ_self k)
          (fun hp' ↦ (hLt p hp').trans (Nat.lt_succ_self k))

/-- Forest surgery subgraph induced by a list `L : List (Fin t × V)` of `(startIdx, vertex)`
replacements. -/
def listSurgerySubgraph (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) : G.Subgraph :=
  P.surgerySubgraph (fun ℓ ↦ (L.get ℓ).1) (fun ℓ ↦ (L.get ℓ).2) hAdj

lemma listSurgerySubgraph_def (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) :
    P.listSurgerySubgraph L hAdj =
      P.surgerySubgraph (fun ℓ ↦ (L.get ℓ).1) (fun ℓ ↦ (L.get ℓ).2) hAdj := (rfl)

@[simp] theorem listSurgerySubgraph_verts (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) :
    (P.listSurgerySubgraph L hAdj).verts = Set.univ :=
  P.surgerySubgraph_verts _ _ hAdj

@[simp, grind =] theorem listSurgerySubgraph_adj (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) (u v : V) :
    (P.listSurgerySubgraph L hAdj).Adj u v ↔
      (P.toSubgraph.Adj u v ∧ ∀ ℓ : Fin L.length, s(u, v) ≠ P.predEdge (L.get ℓ).2) ∨
        ∃ ℓ : Fin L.length, s(u, v) = s(P.startPt (L.get ℓ).1, (L.get ℓ).2) :=
  P.surgerySubgraph_adj _ _ hAdj u v

theorem mem_edgeSet_listSurgerySubgraph (P : PathForest G t) (L : List (Fin t × V))
    (hAdj : ∀ ℓ : Fin L.length, G.Adj (P.startPt (L.get ℓ).1) (L.get ℓ).2) (e : Sym2 V) :
    e ∈ (P.listSurgerySubgraph L hAdj).edgeSet ↔
      (e ∈ P.toSubgraph.edgeSet ∧ ∀ ℓ : Fin L.length, e ≠ P.predEdge (L.get ℓ).2) ∨
        ∃ ℓ : Fin L.length, e = s(P.startPt (L.get ℓ).1, (L.get ℓ).2) :=
  P.mem_edgeSet_surgerySubgraph _ _ hAdj e

/-- A chain satisfying `L.Pairwise (fun a b ↦ b.1 < a.1)` has strictly decreasing first
coordinates. -/
theorem strictAnti_get_fst {L : List (Fin t × V)}
    (hP : L.Pairwise (fun a b ↦ b.1 < a.1)) :
    StrictAnti (fun ℓ : Fin L.length ↦ (L.get ℓ).1) :=
  fun _ _ hab ↦ List.pairwise_iff_get.mp hP _ _ hab

/-- A chain with `(L.map Prod.snd).Nodup` has injective second coordinates. -/
theorem injective_get_snd {L : List (Fin t × V)} (hN : (L.map Prod.snd).Nodup) :
    Function.Injective (fun ℓ : Fin L.length ↦ (L.get ℓ).2) := fun a b hab ↦ by
  have hInj := List.nodup_iff_injective_get.mp hN
  have hEq : (L.map Prod.snd).get (a.cast (List.length_map _).symm) =
      (L.map Prod.snd).get (b.cast (List.length_map _).symm) := by simpa using hab
  have hval : a.val = b.val := by simpa using congrArg Fin.val (hInj hEq)
  exact Fin.ext hval

/-- **Rigidity of color-maximal path-forests**: if `P : PathForest G t` maximizes
`subgraphColorCount · χ` over all `t`-component spanning linear forests of `G` under an edge
labeling `χ`, then every reachable non-start neighbor
`x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet` has a
globally unique predecessor color `P.predColor χ x` among all non-start vertices of `P`. -/
theorem predColor_ne_of_isColorMaximal [Finite V] {χ : G.EdgeLabeling α}
    (P : PathForest G t)
    (hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F →
      Nat.card F.coe.ConnectedComponent = t →
      subgraphColorCount F χ ≤ subgraphColorCount P.toSubgraph χ)
    (i : Fin t) {x y : V}
    (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
    (hy : y ∉ P.startSet) (hne : y ≠ x) :
    P.predColor χ x hx.2 ≠ P.predColor χ y hy := by
  suffices ∀ (k : ℕ) (i : Fin t), i.val = k → ∀ {x y : V}
      (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
      (hy : y ∉ P.startSet), y ≠ x → P.predColor χ x hx.2 ≠ P.predColor χ y hy from
    this i.val i rfl hx hy hne
  intro k; induction k using Nat.strongRecOn with | ind k ih =>
  rintro i rfl x y hx hy hne hEq
  obtain ⟨hadj_x, hc_x⟩ := mem_coloredNeighbors_iff.mp hx.1
  obtain ⟨L, hV, hP, hLt, hN⟩ := P.exists_isValidChain_nodup χ i.isLt.le hc_x
  have hx_not_L : x ∉ L.map Prod.snd := fun hxL ↦ by
    obtain ⟨p, hpL, hpEq⟩ := List.mem_map.mp hxL
    obtain ⟨hpNS, _, hpMem⟩ := isValidChain_notStart_and_adj hV p hpL
    exact ih p.1.val (hLt p hpL) p.1 rfl ⟨hpMem, hpNS⟩ hy (fun h ↦ hne (h.trans hpEq))
      ((P.predColor_congr χ hpNS hx.2 hpEq).trans hEq)
  have hy_not_L : y ∉ L.map Prod.snd := fun hyL ↦ by
    obtain ⟨p, hpL, hpEq⟩ := List.mem_map.mp hyL
    obtain ⟨hpNS, _, hpMem⟩ := isValidChain_notStart_and_adj hV p hpL
    exact ih p.1.val (hLt p hpL) p.1 rfl ⟨hpMem, hpNS⟩ hx.2 (fun h ↦ hne (hpEq.symm.trans h.symm))
      ((P.predColor_congr χ hpNS hy hpEq).trans hEq.symm)
  let L' : List (Fin t × V) := (i, x) :: L
  have hV' : IsValidChain P χ (P.predColor χ x hx.2) L' := ⟨hx.2, hadj_x, rfl, hx.1, hV⟩
  have hP' : L'.Pairwise (fun a b ↦ b.1 < a.1) :=
    List.pairwise_cons.mpr ⟨fun p hp ↦ hLt p hp, hP⟩
  have hN' : (L'.map Prod.snd).Nodup := List.nodup_cons.mpr ⟨hx_not_L, hN⟩
  have hNS' : ∀ ℓ : Fin L'.length, (L'.get ℓ).2 ∉ P.startSet := fun ℓ ↦
    (isValidChain_notStart_and_adj hV' _ (L'.get_mem ℓ)).1
  have hAdj' : ∀ ℓ : Fin L'.length, G.Adj (P.startPt (L'.get ℓ).1) (L'.get ℓ).2 := fun ℓ ↦
    (isValidChain_notStart_and_adj hV' _ (L'.get_mem ℓ)).2.1
  let F₁ := P.listSurgerySubgraph L' hAdj'
  have hsInj := (strictAnti_get_fst hP').injective
  have hxInj := injective_get_snd hN'
  have hF₁_slf : IsSpanningLinearForest F₁ :=
    P.isSpanningLinearForest_surgerySubgraph hsInj hxInj hNS' hAdj'
  have hF₁_comp : Nat.card F₁.coe.ConnectedComponent = t :=
    P.card_connectedComponent_surgerySubgraph hsInj hxInj hNS' hAdj'
  have hAddMem : ∀ p ∈ L', ∀ hadj : G.Adj (P.startPt p.1) p.2,
      χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ subgraphColorSet F₁ χ := fun p hp hadj ↦ by
    obtain ⟨ℓ, rfl⟩ := List.get_of_mem hp
    exact mem_subgraphColorSet_iff.mpr ⟨⟨s(P.startPt (L'.get ℓ).1, (L'.get ℓ).2), hadj⟩,
      (P.mem_edgeSet_listSurgerySubgraph L' hAdj' _).mpr (.inr ⟨ℓ, rfl⟩), rfl⟩
  have hy_not_L' : ∀ ℓ : Fin L'.length, (L'.get ℓ).2 ≠ y := fun ℓ hEqY ↦
    (List.mem_cons.mp (hEqY ▸ List.mem_map_of_mem (L'.get_mem ℓ) : y ∈ L'.map Prod.snd)).elim
      hne hy_not_L
  have hSubColor : subgraphColorSet P.toSubgraph χ ⊆ subgraphColorSet F₁ χ := by
    classical
    intro c hc; obtain ⟨z, hz, rfl⟩ := (P.mem_subgraphColorSet_toSubgraph_iff χ).mp hc
    by_cases hzMem : z ∈ L'.map Prod.snd
    · obtain ⟨p, hpL', hpEq⟩ := List.mem_map.mp hzMem
      have hpNS : p.2 ∉ P.startSet := hpEq.symm ▸ hz
      rw [P.predColor_congr χ hz hpNS hpEq.symm]
      rcases isValidChain_cover_predColor hV' p hpL' hpNS with hHead | ⟨q, hq, hadjQ, hEqQ⟩
      · rw [hHead, hEq]
        exact mem_subgraphColorSet_iff.mpr ⟨⟨P.predEdge y, P.predEdge_mem_graph_edgeSet hy⟩,
          (P.mem_edgeSet_listSurgerySubgraph L' hAdj' _).mpr (.inl ⟨P.predEdge_mem_edgeSet hy,
            fun ℓ hpe ↦ hy_not_L' ℓ (P.predEdge_eq_imp (hNS' ℓ) hy hpe.symm)⟩),
          (P.predColor_def χ y hy).symm⟩
      · rw [hEqQ]; exact hAddMem q hq hadjQ
    · exact mem_subgraphColorSet_iff.mpr ⟨⟨P.predEdge z, P.predEdge_mem_graph_edgeSet hz⟩,
        (P.mem_edgeSet_listSurgerySubgraph L' hAdj' _).mpr (.inl ⟨P.predEdge_mem_edgeSet hz,
          fun ℓ hpe ↦ hzMem (P.predEdge_eq_imp (hNS' ℓ) hz hpe.symm ▸
            List.mem_map_of_mem (L'.get_mem ℓ))⟩),
        (P.predColor_def χ z hz).symm⟩
  obtain ⟨pLast, hpLast, hadjLast, hc0Last⟩ :
      ∃ p ∈ L', ∃ hadj : G.Adj (P.startPt p.1) p.2,
        χ ⟨s(P.startPt p.1, p.2), hadj⟩ ∈ P.reachableColors χ 0 :=
    (isValidChain_exists_c0 hV').elim (fun ⟨hNil, _⟩ ↦ absurd hNil (List.cons_ne_nil _ _)) id
  rw [P.reachableColors_zero] at hc0Last
  have hStrict : subgraphColorSet P.toSubgraph χ ⊂ subgraphColorSet F₁ χ :=
    lt_of_le_of_ne hSubColor fun hEqSet ↦ hc0Last.2 (hEqSet ▸ hAddMem pLast hpLast hadjLast)
  have hLtCol := subgraphColorCount_lt_of_ssubset χ hStrict
  have hLeCol := hmax F₁ hF₁_slf hF₁_comp; omega

/-- Specialization of `predColor_ne_of_isColorMaximal` under proper edge coloring and the
color-count upper-bound assumption `(subgraphColorCount P.toSubgraph χ : ℝ) < (c - δ) * |V|`. -/
theorem predColor_ne_of_isColorMaximal_of_lt [Fintype V] {χ : G.EdgeLabeling α}
    (P : PathForest G t)
    (hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F →
      Nat.card F.coe.ConnectedComponent = t →
      subgraphColorCount F χ ≤ subgraphColorCount P.toSubgraph χ)
    {c δ : ℝ} (i : Fin t) {x y : V}
    (hx : x ∈ coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i) \ P.startSet)
    (hy : y ∉ P.startSet) (hne : y ≠ x) :
    G.IsProperEdgeColoring χ →
      (subgraphColorCount P.toSubgraph χ : ℝ) < (c - δ) * (Fintype.card V : ℝ) →
      P.predColor χ x hx.2 ≠ P.predColor χ y hy :=
  fun _ _ ↦ P.predColor_ne_of_isColorMaximal hmax i hx hy hne

end Rigidity

end PathForest

/-! ### 2. Colourful Path-Forest Existence, Sharpness Counterexample, and Root-Scale Bound -/

section ColourfulPathForest

/-- Explicit-threshold colourful path-forest theorem (`3 ≤ Fintype.card V`): under Dirac degree
`c * n` (`1 / 2 < c`), `2 * c < t * δ < δ ^ 2 * n / 2`, and `t ≤ n`, every proper edge coloring
of `G` admits a `t`-path spanning forest with at least `(c - δ) * n` distinct colors. -/
theorem exists_pathForest_colorCount_ge_of_three_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {c : ℝ} (hc₁ : 1 / 2 < c)
    (hdeg : ∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {δ : ℝ} {t : ℕ} (htδ₁ : 2 * c < (t : ℝ) * δ)
    (htδ₂ : (t : ℝ) * δ < δ ^ 2 * (Fintype.card V : ℝ) / 2)
    (ht_le : t ≤ Fintype.card V)
    {α : Type*} (χ : G.EdgeLabeling α) (hχ : G.IsProperEdgeColoring χ) :
    ∃ P : PathForest G t,
      (c - δ) * (Fintype.card V : ℝ) ≤ (subgraphColorCount P.toSubgraph χ : ℝ) := by
  let n := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos_real : (0 : ℝ) < (t : ℝ) * δ := by linarith
  have ht1 : 1 ≤ t := by
    by_contra! ht0; have htEq : t = 0 := by omega
    rw [htEq, Nat.cast_zero, zero_mul] at ht_pos_real; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hδ_pos : 0 < δ := pos_of_mul_pos_right ht_pos_real ht_pos.le
  have ht_lt_half : (t : ℝ) < δ * (n : ℝ) / 2 := by nlinarith
  have hdirac : ∀ v : V, n ≤ 2 * G.degree v := fun v ↦ by
    have hv := hdeg v
    have hlt_r : (n : ℝ) < 2 * (G.degree v : ℝ) := by nlinarith
    have hlt_nat : n < 2 * G.degree v := by exact_mod_cast hlt_r
    omega
  obtain ⟨F_init, hF_init_slf, hF_init_comp⟩ :=
    exists_isSpanningLinearForest_of_dirac hn hdirac ht1 ht_le
  let S : Set ℕ := {k : ℕ | ∃ F : G.Subgraph,
    IsSpanningLinearForest F ∧ Nat.card F.coe.ConnectedComponent = t ∧
      subgraphColorCount F χ = k}
  have hS_ne : S.Nonempty := ⟨subgraphColorCount F_init χ, F_init, hF_init_slf, hF_init_comp, rfl⟩
  have hS_bdd : BddAbove S := ⟨(allColorSet G χ).ncard, fun _ ⟨F, _, _, hk⟩ ↦
    hk ▸ subgraphColorCount_le_allColorSet_ncard F χ⟩
  obtain ⟨F₀, hF₀_slf, hF₀_comp, hF₀_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨P, rfl⟩ := exists_pathForest_of_subgraph hF₀_slf hF₀_comp
  have hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F →
      Nat.card F.coe.ConnectedComponent = t →
      subgraphColorCount F χ ≤ subgraphColorCount P.toSubgraph χ :=
    fun F hF hcF ↦ hF₀_eq ▸ le_csSup hS_bdd ⟨F, hF, hcF, rfl⟩
  refine ⟨P, ?_⟩
  by_contra! hlt_col
  let m₀ := subgraphColorCount P.toSubgraph χ
  let d : ℕ → ℕ := fun k ↦ (P.reachableColors χ k \ P.reachableColors χ 0).ncard
  have hd0 : d 0 = 0 := by simp [d]
  have hstep : ∀ i : Fin t,
      G.degree (P.startPt i) + d i.val ≤ d (i.val + 1) + t + m₀ := fun i ↦ by
    let Ni := coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i)
    have h1 := ncard_neighborSet_add_sdiff_le hχ (finite_subgraphColorSet P.toSubgraph χ)
      (P.reachableColors_zero χ ▸ P.reachableColors_zero_subset χ i.val)
      (P.reachableColors_subset_allColorSet χ i.val) (P.startPt i)
    rw [G.ncard_neighborSet, ← P.reachableColors_zero χ, ← subgraphColorCount_def] at h1
    change G.degree (P.startPt i) + d i.val ≤ Ni.ncard + m₀ at h1
    have hNi_sub : Ni ⊆ (Ni \ P.startSet) ∪ P.startSet := fun u hu ↦
      by_cases (fun hS : u ∈ P.startSet ↦ .inr hS) (fun hS ↦ .inl ⟨hu, hS⟩)
    have h2 : Ni.ncard ≤ (Ni \ P.startSet).ncard + t := by
      have hle := (Set.ncard_le_ncard hNi_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rwa [P.ncard_startSet] at hle
    have h3 : (Ni \ P.startSet).ncard ≤ d (i.val + 1) :=
      P.ncard_sdiff_startSet_le_reachableColors_sdiff χ i fun _ _ hu₁ hu₂ hfeq ↦
        by_contra fun hne ↦ P.predColor_ne_of_isColorMaximal hmax i hu₁ hu₂.2 (Ne.symm hne) hfeq
    omega
  have hrec : ∀ k ≤ t, (k : ℝ) * (δ * (n : ℝ) - (t : ℝ)) ≤ (d k : ℝ) := by
    intro k; induction k with
    | zero => intro _; simp [hd0]
    | succ k ih =>
      intro hk; have hki : k < t := Nat.lt_of_succ_le hk
      have hih := ih hki.le
      have hst_r : (G.degree (P.startPt ⟨k, hki⟩) : ℝ) + (d k : ℝ) ≤
          (d (k + 1) : ℝ) + (t : ℝ) + (m₀ : ℝ) := by exact_mod_cast hstep ⟨k, hki⟩
      have hdeg_i := hdeg (P.startPt ⟨k, hki⟩)
      push_cast; linarith
  have hdt_ge : (t : ℝ) * (δ * (n : ℝ) - (t : ℝ)) ≤ (d t : ℝ) := hrec t le_rfl
  have hdt_le : (d t : ℝ) ≤ (m₀ : ℝ) := by
    dsimp [d, m₀]
    rw [subgraphColorCount_def]
    exact_mod_cast Set.ncard_le_ncard (P.reachableColors_sdiff_zero_subset_colorSet χ t)
      (finite_subgraphColorSet P.toSubgraph χ)
  have hprod : (t : ℝ) * (δ * (n : ℝ) / 2) < (t : ℝ) * (δ * (n : ℝ) - (t : ℝ)) :=
    mul_lt_mul_of_pos_left (by linarith) ht_pos
  have hc_lt : (c - δ) * (n : ℝ) < (t : ℝ) * (δ * (n : ℝ) / 2) := by nlinarith
  linarith

/-- Repaired colourful path-forest proposition (`t ≤ Fintype.card V`): for every `1 / 2 < c ≤ 1`,
there exists `n₀ : ℕ` such that every `n`-vertex graph `G` (`n ≥ n₀`) with minimum degree at least
`c * n` and every proper edge coloring `χ` contain a `t`-path spanning forest with at least
`(c - δ) * n` distinct colors whenever `2 * c < t * δ < δ ^ 2 * n / 2` and `t ≤ n`. -/
theorem exists_pathForest_colorCount_ge (c : ℝ) : 1 / 2 < c → c ≤ 1 →
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → (∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      ∀ {δ : ℝ} {t : ℕ}, 2 * c < (t : ℝ) * δ →
        (t : ℝ) * δ < δ ^ 2 * (Fintype.card V : ℝ) / 2 → t ≤ Fintype.card V →
      ∀ {α : Type*} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
        ∃ P : PathForest G t,
          (c - δ) * (Fintype.card V : ℝ) ≤ (subgraphColorCount P.toSubgraph χ : ℝ) := by
  intro hc₁ _; refine ⟨3, ?_⟩
  intro V _ G _ hn hdeg δ t htδ₁ htδ₂ ht_le α χ hχ
  exact exists_pathForest_colorCount_ge_of_three_le G hn hc₁ hdeg htδ₁ htδ₂ ht_le χ hχ

/-- Alternative repaired colourful path-forest proposition replacing `t ≤ Fintype.card V` with
the upper bound `δ ≤ 2` (which forces `t < Fintype.card V` from `t * δ < δ ^ 2 * n / 2`). -/
theorem exists_pathForest_colorCount_ge_of_delta_le_two (c : ℝ) : 1 / 2 < c → c ≤ 1 →
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → (∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      ∀ {δ : ℝ} {t : ℕ}, δ ≤ 2 → 2 * c < (t : ℝ) * δ →
        (t : ℝ) * δ < δ ^ 2 * (Fintype.card V : ℝ) / 2 →
      ∀ {α : Type*} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
        ∃ P : PathForest G t,
          (c - δ) * (Fintype.card V : ℝ) ≤ (subgraphColorCount P.toSubgraph χ : ℝ) := by
  intro hc₁ _; refine ⟨3, ?_⟩
  intro V _ G _ hn hdeg δ t hδ2 htδ₁ htδ₂ α χ hχ
  have ht_pos_real : (0 : ℝ) < (t : ℝ) * δ := by linarith
  have ht1 : 1 ≤ t := by
    by_contra! ht0; have htEq : t = 0 := by omega
    rw [htEq, Nat.cast_zero, zero_mul] at ht_pos_real; linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hδ_pos : 0 < δ := pos_of_mul_pos_right ht_pos_real ht_pos.le
  have ht_lt_n_r : (t : ℝ) < (Fintype.card V : ℝ) := by nlinarith
  have ht_lt_n : t < Fintype.card V := by exact_mod_cast ht_lt_n_r
  exact exists_pathForest_colorCount_ge_of_three_le G hn hc₁ hdeg htδ₁ htδ₂ ht_lt_n.le χ hχ

/-- Large-`δ` counterexample showing that without `t ≤ Fintype.card V` (or `δ ≤ 2`), the
inequalities `2 * c < t * δ < δ ^ 2 * n / 2` do not guarantee the existence of a `t`-component
spanning linear forest: for `c = 3 / 4` and every threshold `n₀`, taking `n = max n₀ 4`,
`G = ⊤` on `Fin n`, `δ = 4`, and `t = n + 1` satisfies all unguarded hypotheses while no
`t`-component spanning linear forest exists on `n` vertices. -/
theorem prop_pathforest_large_delta_counterexample :
    ∃ c : ℝ, 1 / 2 < c ∧ c ≤ 1 ∧ ∀ n₀ : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
        (χ : G.EdgeLabeling (Sym2 (Fin n))) (δ : ℝ) (t : ℕ),
        n₀ ≤ Fintype.card (Fin n) ∧
        (∀ v : Fin n, c * (Fintype.card (Fin n) : ℝ) ≤ (G.degree v : ℝ)) ∧
        G.IsProperEdgeColoring χ ∧
        2 * c < (t : ℝ) * δ ∧
        (t : ℝ) * δ < δ ^ 2 * (Fintype.card (Fin n) : ℝ) / 2 ∧
        IsEmpty (PathForest G t) ∧
        ¬ ∃ F : G.Subgraph,
          IsSpanningLinearForest F ∧ Nat.card F.coe.ConnectedComponent = t := by
  refine ⟨3 / 4, by norm_num, by norm_num, fun n₀ ↦ ?_⟩
  let n := max n₀ 4
  have hn₀ : n₀ ≤ n := le_max_left n₀ 4
  have hn4 : 4 ≤ n := le_max_right n₀ 4
  let G : SimpleGraph (Fin n) := ⊤
  let χ : G.EdgeLabeling (Sym2 (Fin n)) := fun e ↦ e.1
  refine ⟨n, G, inferInstance, χ, 4, n + 1, by simpa using hn₀, fun v ↦ ?_,
    fun _ _ hadj heq ↦ G.lineGraph.ne_of_adj hadj (Subtype.ext heq), ?_, ?_,
    ⟨fun P ↦ ?_⟩, fun ⟨F, _, hcomp⟩ ↦ ?_⟩
  · rw [Fintype.card_fin, show G.degree v = n - 1 by simp [G]]
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
    rw [hsub]; linarith
  · have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    push_cast; linarith
  · rw [Fintype.card_fin]
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    push_cast; linarith
  · have hle := P.le_card_of_fintype; rw [Fintype.card_fin] at hle; omega
  · have hle := card_subgraph_connectedComponent_le F; rw [Fintype.card_fin, hcomp] at hle; omega

/-- Explicit root-scale colourful path-forest theorem (`5 ≤ Fintype.card V`, uniform in `c`):
every `n`-vertex graph (`n ≥ 5`) with minimum degree `≥ c * n` (`1 / 2 < c ≤ 1`) and every proper
edge coloring `χ` admit a `t`-path spanning forest with `1 ≤ t ≤ √n` and at least `c * n - 4 * √n`
distinct colors. -/
theorem exists_pathForest_sqrt_colorCount_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 5 ≤ Fintype.card V)
    {c : ℝ} (hc₁ : 1 / 2 < c) (hc₂ : c ≤ 1)
    (hdeg : ∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {α : Type*} (χ : G.EdgeLabeling α) (hχ : G.IsProperEdgeColoring χ) :
    ∃ (t : ℕ) (P : PathForest G t),
      1 ≤ t ∧ (t : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) ∧
        c * (Fintype.card V : ℝ) - 4 * Real.sqrt (Fintype.card V : ℝ) ≤
          (subgraphColorCount P.toSubgraph χ : ℝ) := by
  let n := Fintype.card V
  let t := Nat.sqrt n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let δ : ℝ := 4 / Real.sqrt (n : ℝ)
  have ht2 : 2 ≤ t := Nat.le_sqrt.mpr (by omega)
  have ht_le_n : t ≤ n := Nat.sqrt_le_self n
  have ht_sq_le : (t : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hmul : (t : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
    linarith [sq (t : ℝ)]
  have ht_le_sqrt : (t : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le ht_sq_le
  have hsqrt_lt_2t : Real.sqrt (n : ℝ) < 2 * (t : ℝ) := by
    have hlt_4t : n < (2 * t) * (2 * t) := by have := Nat.lt_succ_sqrt n; nlinarith
    have hlt_r : (n : ℝ) < (2 * (t : ℝ)) ^ 2 := by
      have hcast : (n : ℝ) < ((2 * t) * (2 * t) : ℕ) := by exact_mod_cast hlt_4t
      push_cast at hcast; nlinarith
    exact (Real.sqrt_lt' (by positivity)).mpr hlt_r
  have htδ₁ : 2 * c < (t : ℝ) * δ := by
    have hdiv : 2 < (t : ℝ) * δ := by
      dsimp [δ]; rw [← mul_div_assoc, lt_div_iff₀ hsqrt_pos]; linarith
    linarith
  have htδ₂ : (t : ℝ) * δ < δ ^ 2 * (n : ℝ) / 2 := by
    have hle4 : (t : ℝ) * δ ≤ 4 := by
      dsimp [δ]; rw [← mul_div_assoc, div_le_iff₀ hsqrt_pos]; linarith
    have h8 : δ ^ 2 * (n : ℝ) / 2 = 8 := by
      dsimp [δ]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']; norm_num
    linarith
  obtain ⟨P, hP⟩ := exists_pathForest_colorCount_ge_of_three_le G (by omega) hc₁ hdeg
    htδ₁ htδ₂ ht_le_n χ hχ
  refine ⟨t, P, by omega, ht_le_sqrt, ?_⟩
  have hEq : (c - δ) * (n : ℝ) = c * (n : ℝ) - 4 * Real.sqrt (n : ℝ) := by
    dsimp [δ]
    have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt hn_pos.le).symm
    calc (c - 4 / Real.sqrt (n : ℝ)) * (n : ℝ)
      _ = c * (n : ℝ) -
            4 / Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [sub_mul, ← hsq]
      _ = c * (n : ℝ) - 4 * Real.sqrt (n : ℝ) := by congr 1; field_simp [hsqrt_pos.ne']
  linarith

/-- Colourful spanning linear forest theorem: for every `1 / 2 < c ≤ 1`, there exists `n₀ : ℕ`
such that every properly edge-colored `n`-vertex graph `G` (`n ≥ n₀`) with minimum degree at
least `c * n` contains a spanning linear forest with at most `√n` connected components and at
least `c * n - 4 * √n` distinct colors. -/
theorem exists_isSpanningLinearForest_colorCount_ge (c : ℝ) (hc₁ : 1 / 2 < c) (hc₂ : c ≤ 1) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀ ≤ Fintype.card V → (∀ v : V, c * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
      ∀ {α : Type*} (χ : G.EdgeLabeling α), G.IsProperEdgeColoring χ →
        ∃ F : G.Subgraph, IsSpanningLinearForest F ∧
          (Nat.card F.coe.ConnectedComponent : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) ∧
          c * (Fintype.card V : ℝ) - 4 * Real.sqrt (Fintype.card V : ℝ) ≤
            (subgraphColorCount F χ : ℝ) := by
  refine ⟨5, ?_⟩
  intro V _ G _ hn hdeg α χ hχ
  obtain ⟨t, P, _, ht_sqrt, hcol⟩ := exists_pathForest_sqrt_colorCount_ge G hn hc₁ hc₂ hdeg χ hχ
  exact ⟨P.toSubgraph, P.isSpanningLinearForest_toSubgraph,
    by rwa [P.card_connectedComponent_toSubgraph], hcol⟩

end ColourfulPathForest

end Papers.arxiv_2602_23801
