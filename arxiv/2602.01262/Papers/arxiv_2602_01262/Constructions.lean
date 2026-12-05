module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, "Trees with maximum
   $\sigma$-irregularity under a prescribed maximum degree 6", arXiv:2602.01262,
   https://arxiv.org/abs/2602.01262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01262.CoreSuppress
public import Papers.arxiv_2602_01262.ExtremalParams

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Reverse Characterizations of $TT^6$, $TT^5$, $TT^2$, $TT^4$, and $TT^3_{(i)}$

Lemmas 4.8–4.12 (`\label{lem:TT6opt-delta6}`–`\label{lem:TT3iopt-delta6}`), Subsection 4.2 of
Milan Bašić, *Trees with maximum $\sigma$-irregularity under a prescribed maximum degree 6*
(`arXiv:2602.01262`), proved under standard Lean axioms.
-/

public section

open scoped Finset Papers.arxiv_2602_01262
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Private Symmetry and Inversion Automorphisms -/

section Symmetries

private def isoOfEq {V : Type*} {G H : SimpleGraph V} (h : G = H) : G ≃g H :=
  ⟨Equiv.refl V, by subst h; simp⟩
private lemma inl_eq_tt1PathVert {k : ℕ} {x : Fin (2 * k + 1)} {m : ℕ}
    {hm : 1 ≤ m ∧ m ≤ 2 * k + 1} (hx : x.1 + 1 = m) : Sum.inl x = tt1PathVert k m hm := by
  rw [tt1PathVert_def]; exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
private lemma tt1PathVert_congr {k m m' : ℕ} {hm : 1 ≤ m ∧ m ≤ 2 * k + 1}
    {hm' : 1 ≤ m' ∧ m' ≤ 2 * k + 1} (h : m = m') :
    tt1PathVert k m hm = tt1PathVert k m' hm' := by subst h; rfl
private def subdivideEdge_symm {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.subdivideEdge s(u, v) ≃g G.subdivideEdge s(v, u) :=
  isoOfEq (congrArg G.subdivideEdge Sym2.eq_swap)
private def subdivideAndAttachFour_symm {V : Type*} (G : SimpleGraph V) (u v : V) :
    subdivideAndAttachFour G u v ≃g subdivideAndAttachFour G v u :=
  isoOfEq (by rw [subdivideAndAttachFour_def, subdivideAndAttachFour_def, Sym2.eq_swap])
private lemma sigma_fin_ext {α : Type*} {f : α → ℕ} {a b : α} (hab : a = b)
    {i : Fin (f a)} {j : Fin (f b)} (hij : i.1 = j.1) :
    (⟨a, i⟩ : Σ x, Fin (f x)) = ⟨b, j⟩ := by subst hab; exact congrArg (Sigma.mk a) (Fin.ext hij)
private lemma rev_inl_eq_tt1PathVert {k : ℕ} {x : Fin (2 * k + 1)} {m : ℕ}
    {hm : 1 ≤ m ∧ m ≤ 2 * k + 1} (hx : 2 * k + 1 - x.1 = m) :
    tt1OptReverseIso k (Sum.inl x) = tt1PathVert k m hm := by
  rw [inl_eq_tt1PathVert (hm := ⟨by omega, by omega⟩) rfl, tt1OptReverseIso_tt1PathVert]
  exact tt1PathVert_congr (by omega)
private lemma tt1OptSwapLeftLeafIso_mid {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) :
    tt1OptSwapLeftLeafIso hk j (tt1PathVert k 2 ⟨by omega, by omega⟩) =
      tt1PathVert k 2 ⟨by omega, by omega⟩ := by
  have hm : (tt1Opt k).Adj (Sum.inr ⟨⟨1, by omega⟩, j.cast (by simp)⟩)
      (tt1OptSwapLeftLeafIso hk j (tt1PathVert k 2 ⟨by omega, by omega⟩)) := by
    rw [← tt1OptSwapLeftLeafIso_left hk j, (tt1OptSwapLeftLeafIso hk j).map_adj_iff]
    exact adj_tt1Opt_tt1PathVert ⟨by omega, by omega⟩
  rcases h : tt1OptSwapLeftLeafIso hk j (tt1PathVert k 2 ⟨by omega, by omega⟩) with w | p
  · rw [h, tt1Opt_def, attachPendants_adj_inr_inl] at hm
    rw [tt1PathVert_def]
    exact congrArg Sum.inl (hm.trans (Fin.ext rfl))
  · rw [h, tt1Opt_def, attachPendants_adj_inr_inr] at hm; exact hm.elim
private def swapPredFun (k : ℕ) (hk : 2 ≤ k) :
    SubdivideAttachFourVert (Tt1Vert k) → SubdivideAttachFourVert (Tt1Vert k)
  | Sum.inl (Sum.inr ()) => Sum.inl (Sum.inl (Sum.inl ⟨2 * k - 1, by omega⟩))
  | Sum.inl (Sum.inl (Sum.inl x)) => if x.1 = 2 * k - 1 then Sum.inl (Sum.inr ())
      else Sum.inl (Sum.inl (Sum.inl x))
  | Sum.inl (Sum.inl (Sum.inr ⟨w, r⟩)) => if hw : w.1 = 2 * k - 1 then
      have h4 : tt1PendantCount k w = 4 := by
        rw [tt1PendantCount_apply, ite_eq_left_iff]; intro h; omega
      Sum.inr ⟨Sum.inr (), ⟨r.1, h4 ▸ r.2⟩⟩
    else Sum.inl (Sum.inl (Sum.inr ⟨w, r⟩))
  | Sum.inr ⟨Sum.inl _, j⟩ => j.elim0
  | Sum.inr ⟨Sum.inr (), j⟩ =>
      have h4 : tt1PendantCount k ⟨2 * k - 1, by omega⟩ = 4 := by
        rw [tt1PendantCount_apply, ite_eq_left_iff]; intro h; dsimp only at h; omega
      Sum.inl (Sum.inl (Sum.inr ⟨⟨2 * k - 1, by omega⟩, ⟨j.1, by rw [h4]; exact j.2⟩⟩))
private lemma swapPredFun_invol {k : ℕ} (hk : 2 ≤ k) (z : SubdivideAttachFourVert (Tt1Vert k)) :
    swapPredFun k hk (swapPredFun k hk z) = z := by
  rcases z with ((x | ⟨w, r⟩) | ⟨⟩) | ⟨w | val, j⟩ <;> dsimp only [swapPredFun]
  · split_ifs with hx <;> simp [Fin.ext_iff, hx]
  · split_ifs with hw
    · dsimp only
      exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (sigma_fin_ext (Fin.ext hw.symm) rfl)
    · simp [hw]
  · simp
  · exact j.elim0
  · cases val
    rw [dite_eq_left rfl]
private lemma swapPredFun_adj {k : ℕ} (hk : 2 ≤ k) {a b : Fin (2 * k + 1)}
    (ha : a.1 = 2 * k ∨ a.1 = 2 * k - 2) (hb : b.1 = 2 * k ∨ b.1 = 2 * k - 2) (hab : a.1 ≠ b.1)
    {u v : SubdivideAttachFourVert (Tt1Vert k)}
    (hadj : (subdivideAndAttachFour (tt1Opt k) (Sum.inl a)
      (Sum.inl ⟨2 * k - 1, by omega⟩)).Adj u v) : (subdivideAndAttachFour (tt1Opt k) (Sum.inl b)
      (Sum.inl ⟨2 * k - 1, by omega⟩)).Adj (swapPredFun k hk u) (swapPredFun k hk v) := by
  let rank : SubdivideAttachFourVert (Tt1Vert k) → ℕ
    | Sum.inl (Sum.inr ()) => 0 | Sum.inl (Sum.inl (Sum.inl _)) => 1
    | Sum.inl (Sum.inl (Sum.inr _)) => 2 | Sum.inr _ => 3
  suffices hle : ∀ {u v}, rank u ≤ rank v → (subdivideAndAttachFour (tt1Opt k) (Sum.inl a)
      (Sum.inl ⟨2 * k - 1, by omega⟩)).Adj u v → (subdivideAndAttachFour (tt1Opt k) (Sum.inl b)
      (Sum.inl ⟨2 * k - 1, by omega⟩)).Adj (swapPredFun k hk u) (swapPredFun k hk v) from
    if h : rank u ≤ rank v then hle h hadj else (hle (by omega) hadj.symm).symm
  intro u v hrank hadj; have hb_ne : b.1 ≠ 2 * k - 1 := by omega
  have hnb {x y : Fin (2 * k + 1)} (hx : x.1 = 2 * k - 1) (hp : (pathGraph (2 * k + 1)).Adj x y)
      (hn : s((Sum.inl x : Tt1Vert k), Sum.inl y) ≠ s(Sum.inl a, Sum.inl ⟨2 * k - 1, by omega⟩)) :
      y = b := Fin.ext (by
    rw [pathGraph_adj] at hp; have : y.1 ≠ a.1 := fun e ↦ hn (Sym2.eq_iff.mpr
      (Or.inr ⟨congrArg Sum.inl (Fin.ext hx), congrArg Sum.inl (Fin.ext e)⟩)); omega)
  rcases u with ((x | ⟨wx, rx⟩) | val_u) | ⟨pu | val_u, iu⟩ <;>
    rcases v with ((y | ⟨wy, ry⟩) | val_v) | ⟨pv | val_v, iv⟩
  all_goals try exact iu.elim0
  all_goals try exact iv.elim0
  all_goals try (dsimp only [rank] at hrank; omega)
  all_goals try (simp only [subdivideAndAttachFour_adj_inl_inl,
    subdivideAndAttachFour_adj_inl_inr, subdivideAndAttachFour_adj_inr_inr,
    SimpleGraph.subdivideEdge_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inr_inl,
    SimpleGraph.subdivideEdge_adj_inr_inr, Sym2.mem_iff, tt1Opt_def,
    attachPendants_adj_inr_inr, reduceCtorEq, false_and, or_self] at hadj; done)
  · simp only [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
      tt1Opt_def, attachPendants_adj_inl_inl] at hadj; dsimp only [swapPredFun]
    by_cases hx : x.1 = 2 * k - 1 <;> by_cases hy : y.1 = 2 * k - 1
    · rw [pathGraph_adj] at hadj; omega
    · obtain rfl := hnb hx hadj.1 hadj.2; simp [hx, hb_ne, Sym2.mem_iff]
    · obtain rfl := hnb hy hadj.1.symm (Sym2.eq_swap ▸ hadj.2); simp [hy, hb_ne, Sym2.mem_iff]
    · simp [hx, hy, tt1Opt_def, hadj.1, Fin.ext_iff]
  · simp only [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
      tt1Opt_def, attachPendants_adj_inl_inr] at hadj
    obtain rfl := hadj.1; dsimp only [swapPredFun]
    split_ifs <;> simp [tt1Opt_def]
  · simp only [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inr_inl,
      Sym2.mem_iff, Sum.inl.injEq] at hadj
    rcases hadj with rfl | rfl
    · dsimp only [swapPredFun]; split_ifs with h
      · omega
      · simp only [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
          tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj, ne_eq, Sym2.eq_iff,
          Sum.inl.injEq, Fin.ext_iff]
        omega
    · cases val_u; simp [swapPredFun, Sym2.mem_iff]
  · cases val_u; cases val_v
    simp [swapPredFun, tt1Opt_def]
private def iso_subdivideAndAttachFour_one_to_pred {k : ℕ} (hk : 2 ≤ k) :
    subdivideAndAttachFour (tt1Opt k) (tt1PathVert k 1 ⟨by omega, by omega⟩)
      (tt1PathVert k 2 ⟨by omega, by omega⟩) ≃g
    subdivideAndAttachFour (tt1Opt k) (tt1PathVert k (2 * k - 1) ⟨by omega, by omega⟩)
      (tt1PathVert k (2 * k) ⟨by omega, by omega⟩) :=
  let a0 : Fin _ := ⟨2 * k, by omega⟩; let b0 : Fin _ := ⟨2 * k - 2, by omega⟩
  let iso : subdivideAndAttachFour (tt1Opt k) (Sum.inl a0) (Sum.inl ⟨2 * k - 1, by omega⟩) ≃g
      subdivideAndAttachFour (tt1Opt k) (Sum.inl b0) (Sum.inl ⟨2 * k - 1, by omega⟩) :=
    { toEquiv :=
        ⟨swapPredFun k hk, swapPredFun k hk, swapPredFun_invol hk, swapPredFun_invol hk⟩
      map_rel_iff' := by
        intro u v
        refine ⟨fun h ↦ ?_, swapPredFun_adj hk (a := a0) (b := b0) (Or.inl rfl) (Or.inr rfl)
          (by dsimp [a0, b0]; omega)⟩
        simpa only [Equiv.coe_fn_mk, swapPredFun_invol] using
          swapPredFun_adj hk (a := b0) (b := a0) (Or.inr rfl) (Or.inl rfl)
            (by dsimp [a0, b0]; omega) h }
  ((subdivideAndAttachFourCongr (tt1OptReverseIso k) _ _).trans (isoOfEq (by
    rw [tt1OptReverseIso_tt1PathVert, tt1OptReverseIso_tt1PathVert]; exact congrArg₂ _
      (inl_eq_tt1PathVert (by dsimp [a0])).symm
      (inl_eq_tt1PathVert (by dsimp; omega)).symm))).trans (iso.trans (isoOfEq (congrArg₂ _
    (inl_eq_tt1PathVert (by dsimp [b0]; omega)) (inl_eq_tt1PathVert (by dsimp; omega)))))

end Symmetries

/-! ### 2. Leaf-Neighbor Preservation and Core-Six Suppression Step -/

section CoreSixStep

private lemma adj_deg_pair_mem_of_zero_except {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {a : ℕ × ℕ}
    (hz : ∀ p ∈ penaltyPairs, p ≠ a → G.edgeDegreeCount p.1 p.2 = 0) {x y : V}
    (hxy : G.Adj x y) : s(G.degree x, G.degree y) = s(1, 6) ∨
      s(G.degree x, G.degree y) = s(2, 6) ∨ s(G.degree x, G.degree y) = s(a.1, a.2) := by
  classical
  let i := min (G.degree x) (G.degree y); let j := max (G.degree x) (G.degree y)
  have hs : s(G.degree x, G.degree y) = s(i, j) := by
    rcases le_total (G.degree x) (G.degree y) with h | h <;> simp [i, j, h, Sym2.eq_swap]
  have hpos : 0 < G.edgeDegreeCount i j := SimpleGraph.edgeDegreeCount_def G i j ▸
    Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, hs⟩⟩
  rw [hs]; by_contra h; push Not at h; have hix := hG.degree_mem_Icc x
  have hiy := hG.degree_mem_Icc y
  exact hpos.ne' (hz (i, j) (mem_penaltyPairs.mpr ⟨le_min hix.1 hiy.1, min_le_max, max_le hix.2
    hiy.2, fun e ↦ h.1 (congrArg (fun p ↦ s(p.1, p.2)) e),
    fun e ↦ h.2.1 (congrArg (fun p ↦ s(p.1, p.2)) e)⟩) fun e ↦ h.2.2 (e ▸ rfl))
private lemma edge_of_edgeDegreeCount_diag_pos {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {d : ℕ} (h : 0 < T.edgeDegreeCount d d) :
    ∃ x y : V, T.Adj x y ∧ T.degree x = d ∧ T.degree y = d := by
  rw [SimpleGraph.edgeDegreeCount_def, Finset.card_pos] at h; obtain ⟨e₀, he₀⟩ := h
  rw [Finset.mem_filter, mem_edgeFinset] at he₀; induction e₀ using Sym2.ind with | _ x y =>
    rcases Sym2.eq_iff.mp he₀.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨x, y, he₀.1, h1, h2⟩
private lemma leaf_adj_six_of_zero_except {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) {a : ℕ × ℕ} (ha : a = (6, 6) ∨ a = (2, 2))
    (hz : ∀ p ∈ penaltyPairs, p ≠ a → G.edgeDegreeCount p.1 p.2 = 0)
    (x y : V) (hxy : G.Adj x y) (hx : G.degree x = 1) : G.degree y = 6 := by
  have hp := adj_deg_pair_mem_of_zero_except hG hz hxy
  rcases ha with rfl | rfl <;> simp only [Sym2.eq_iff, hx] at hp <;> omega
private lemma adj_deg_six_of_only_six_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMaxDegSixTree G)
    (hz : ∀ p ∈ penaltyPairs, p ≠ (6, 6) → G.edgeDegreeCount p.1 p.2 = 0)
    {x y : V} (hxy : G.Adj x y) : G.degree x = 6 ∨ G.degree y = 6 := by
  have hp := adj_deg_pair_mem_of_zero_except hG hz hxy; simp only [Sym2.eq_iff] at hp; tauto
private lemma hasAtLeastFourLeafNeighbors_of_tt1_embed {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (f : Tt1Vert k → V)
    (hf : Function.Injective f) (hadj : ∀ w r, G.Adj (f (Sum.inl w)) (f (Sum.inr ⟨w, r⟩)))
    (hdeg1 : ∀ w r, G.degree (f (Sum.inr ⟨w, r⟩)) = 1)
    (hdegW : ∀ w, G.degree (f (Sum.inl w)) = (tt1Opt k).degree (Sum.inl w))
    (hother : ∀ z : V, G.degree z = 6 → (∃ w, z = f (Sum.inl w)) ∨
      ∃ g : Fin 4 → V, Function.Injective g ∧ ∀ m, G.Adj z (g m) ∧ G.degree (g m) = 1) :
    HasAtLeastFourLeafNeighbors G := by
  classical
  rw [hasAtLeastFourLeafNeighbors_iff]; intro z hz
  have card4 (g : Fin 4 → V) (hg : Function.Injective g)
      (h : ∀ m, G.Adj z (g m) ∧ G.degree (g m) = 1) : 4 ≤ (G.leafNeighbors z).ncard := by
    rw [ncard_leafNeighbors_eq_card_filter, ← Finset.card_fin 4]
    exact Finset.card_le_card_of_injOn g
      (fun m _ ↦ Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z _).mpr (h m).1, (h m).2⟩)
      (fun _ _ _ _ e ↦ hg e)
  rcases hother z hz with ⟨w, rfl⟩ | ⟨g, hg, h⟩; swap; · exact card4 g hg h
  have hw1 : w.1 % 2 = 1 := by rw [hdegW, degree_tt1Opt_inl hk] at hz; split_ifs at hz <;> omega
  exact card4 (fun m : Fin 4 ↦ f (Sum.inr ⟨w, m.cast (by simp [hw1])⟩)) (fun _ _ h ↦ Fin.ext
    (by simpa [Fin.ext_iff] using eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj (hf h))).2))
    fun _ ↦ ⟨hadj w _, hdeg1 w _⟩
private lemma deg_ne_of_count_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.degreeCount d = 0) (w : V) : G.degree w ≠ d := by
  rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact h (Finset.mem_univ w)
private lemma suppressFourLeaves_lift.{u} {V : Type u} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsMaxDegSixTree T)
    {s u v : V} {L : Finset V} (hLc : #L = 4) (hLd : ∀ ℓ ∈ L, T.degree ℓ = 1)
    (huL : u ∉ L) (hvL : v ∉ L) (huv : u ≠ v) (hnb : T.neighborFinset s = insert u (insert v L))
    (hdeg : T.degree u = 6 ∨ T.degree v = 6)
    (Q : ∀ {W : Type u} [Fintype W], SimpleGraph W → Prop)
    (hQ : Fintype.card {x : V // x ≠ s ∧ x ∉ L} + 5 = Fintype.card V →
      IsMaxDegSixTree (suppressFourLeaves T s L u v) →
      penalty (suppressFourLeaves T s L u v) = penalty T - 10 →
      Q (suppressFourLeaves T s L u v)) :
    ∃ (W : Type u) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (u v : W),
      Q B ∧ B.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour B u v) := by
  have hsL : s ∉ L := fun h ↦ T.irrefl ((T.mem_neighborFinset s s).mp (hnb ▸ by simp [h]))
  have hsp := Fintype.card_subtype_compl (fun x : V ↦ x ≠ s ∧ x ∉ L)
  rw [Fintype.card_subtype, show Finset.univ.filter (fun x : V ↦ ¬(x ≠ s ∧ x ∉ L)) = insert s L
    by ext x; simp; tauto, Finset.card_insert_of_notMem hsL, hLc] at hsp
  have hu := (T.ne_of_adj ((T.mem_neighborFinset s u).mp (hnb ▸ by simp))).symm
  have hv := (T.ne_of_adj ((T.mem_neighborFinset s v).mp (hnb ▸ by simp))).symm
  exact ⟨_, _, _, inferInstance, ⟨u, hu, huL⟩, ⟨v, hv, hvL⟩,
    hQ (by omega) (isMaxDegSixTree_suppressFourLeaves_of_deg_six hT hLc hLd huL hvL huv hnb hdeg)
      (penalty_suppressFourLeaves_of_deg_six hT hLc hLd huL hvL huv hnb hdeg),
    suppressFourLeaves_adj_endpoints T s L huv _ _,
    iso_subdivideAndAttachFour_suppressFourLeaves hT.isTree hLc hLd huL hvL huv hnb⟩

/-- Single four-leaf suppression step via a leaf `s` of the induced degree-`6` forest whenever
$m_{6,6}(T) > 0$, $n_3 = n_4 = n_5 = 0$, and either `HasAtLeastFourLeafNeighbors T` or
$n_2(T) \le 1$. -/
theorem hasAtLeastFourLeafNeighbors_imp_isSuppressibleToFourLeaves_step {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsMaxDegSixTree T)
    (hm66 : 0 < T.edgeDegreeCount 6 6) (hn3 : T.degreeCount 3 = 0)
    (hn4 : T.degreeCount 4 = 0) (hn5 : T.degreeCount 5 = 0)
    (hcond : HasAtLeastFourLeafNeighbors T ∨ T.degreeCount 2 ≤ 1) :
    ∃ (s u v : V) (L : Finset V), #L = 4 ∧ (∀ ℓ ∈ L, T.degree ℓ = 1) ∧
      u ∉ L ∧ v ∉ L ∧ u ≠ v ∧ T.neighborFinset s = insert u (insert v L) ∧
      T.degree u = 6 ∧ T.degree s = 6 := by
  obtain ⟨a₀, b₀, ha₀b₀, ha₆, hb₆⟩ := edge_of_edgeDegreeCount_diag_pos hm66
  let C := (T.induce {v | T.degree v = 6}).connectedComponentMk ⟨a₀, ha₆⟩
  have hnt : Nontrivial C := ⟨⟨⟨a₀, ha₆⟩, rfl⟩, ⟨⟨b₀, hb₆⟩, C.mem_supp_of_adj_mem_supp rfl
    ha₀b₀⟩, fun h ↦ ha₀b₀.ne (congrArg (Subtype.val ∘ Subtype.val) h)⟩
  obtain ⟨p₁, u₁, hpu, huniq⟩ : ∃ p₁ u₁ : C,
      C.toSimpleGraph.Adj p₁ u₁ ∧ ∀ w : C, C.toSimpleGraph.Adj p₁ w → w = u₁ := by
    classical
    obtain ⟨p₁, _, _, hp₁, _⟩ := ((hT.isTree.isAcyclic.induce
      {v | T.degree v = 6}).isTree_connectedComponent C).exists_ne_and_degree_eq_one
    exact ⟨p₁, degree_eq_one_iff_existsUnique_adj.mp hp₁⟩
  let s := p₁.1.1; let u := u₁.1.1; have hs6 : T.degree s = 6 := p₁.1.2
  have hu6 : T.degree u = 6 := u₁.1.2
  let leafNb := (T.neighborFinset s).filter fun w ↦ T.degree w = 1
  have h4 : 4 ≤ #leafNb := by
    rcases hcond with hL | hn2
    · rw [← ncard_leafNeighbors_eq_card_filter]; exact hasAtLeastFourLeafNeighbors_iff.mp hL s hs6
    let nl := (T.neighborFinset s).filter fun w ↦ T.degree w ≠ 1
    have hpart : #leafNb + #nl = 6 := by
      rw [Finset.card_filter_add_card_filter_not, card_neighborFinset_eq_degree, hs6]
    have hsub : nl ⊆ insert u (Finset.univ.filter fun w : V ↦ T.degree w = 2) := by
      intro w hw; obtain ⟨hw, hw1⟩ := Finset.mem_filter.mp hw; rw [mem_neighborFinset] at hw
      have := hT.degree_mem_Icc w; have := deg_ne_of_count_zero hn3 w
      have := deg_ne_of_count_zero hn4 w; have := deg_ne_of_count_zero hn5 w
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (em (T.degree w = 2)).symm.imp (fun h2 ↦ congrArg (Subtype.val ∘ Subtype.val)
        (huniq ⟨⟨w, show T.degree w = 6 by omega⟩, C.mem_supp_of_adj_mem_supp p₁.2 hw⟩ hw)) id
    have : #nl ≤ 1 + T.degreeCount 2 := (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (by rw [SimpleGraph.degreeCount_def]; omega))
    omega
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq h4
  have hLd : ∀ ℓ ∈ L, T.degree ℓ = 1 := fun ℓ hℓ ↦ (Finset.mem_filter.mp (hLsub hℓ)).2
  have huL : u ∉ L := fun h ↦ by have := hLd u h; omega
  have hsub_uL : insert u L ⊆ T.neighborFinset s := Finset.insert_subset_iff.mpr
    ⟨(T.mem_neighborFinset s u).mpr hpu, fun ℓ hℓ ↦ (Finset.mem_filter.mp (hLsub hℓ)).1⟩
  obtain ⟨v, hvR⟩ := Finset.card_eq_one.mp (show #(T.neighborFinset s \ insert u L) = 1 by
    rw [Finset.card_sdiff_of_subset hsub_uL, card_neighborFinset_eq_degree, hs6,
      Finset.card_insert_of_notMem huL, hLcard])
  have hvn := (Finset.mem_sdiff.mp (hvR ▸ Finset.mem_singleton_self v)).2
  rw [Finset.mem_insert, not_or] at hvn
  exact ⟨s, u, v, L, hLcard, hLd, huL, hvn.2, Ne.symm hvn.1, by rw [←
    Finset.sdiff_union_of_subset hsub_uL, hvR, Finset.singleton_union, Finset.insert_comm],
    hu6, hs6⟩
private lemma suppressStep_lift.{u} {V : Type u} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hm66 : 0 < T.edgeDegreeCount 6 6)
    (hn3 : T.degreeCount 3 = 0) (hn4 : T.degreeCount 4 = 0) (hn5 : T.degreeCount 5 = 0)
    (hcond : HasAtLeastFourLeafNeighbors T ∨ T.degreeCount 2 ≤ 1)
    (Q : ∀ {W : Type u} [Fintype W], SimpleGraph W → Prop)
    (hQ : ∀ {W : Type u} [Fintype W] {B : SimpleGraph W} [DecidableRel B.Adj],
      Fintype.card W + 5 = Fintype.card V → IsMaxDegSixTree B → penalty B = penalty T - 10 →
      (HasAtLeastFourLeafNeighbors T → HasAtLeastFourLeafNeighbors B) → Q B) :
    ∃ (W : Type u) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (u v : W),
      Q B ∧ B.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour B u v) := by
  classical
  obtain ⟨s, u, v, L, hLc, hLd, huL, hvL, huv, hnb, hu6, _⟩ :=
    hasAtLeastFourLeafNeighbors_imp_isSuppressibleToFourLeaves_step hT hm66 hn3 hn4 hn5 hcond
  exact suppressFourLeaves_lift hT hLc hLd huL hvL huv hnb (Or.inl hu6) Q fun hc hTB hPB ↦
    hQ hc hTB hPB
      (hasAtLeastFourLeafNeighbors_suppressFourLeaves hT.isTree hLc hLd huL hvL huv hnb)

end CoreSixStep

/-! ### 3. Reverse Characterizations of $TT^6_{\mathrm{opt}}(k)$ and $TT^2_{\mathrm{opt}}(k)$ -/

section ReverseTT6AndTT2

private lemma inTT6OptExt_left_leaf {k : ℕ} (hk : 1 ≤ k) (j : Fin 4) :
    InTT6OptExt k (subdivideAndAttachFour (tt1Opt k)
      (Sum.inr ⟨⟨1, by omega⟩, j.cast (by simp)⟩) (tt1PathVert k 2 ⟨by omega, by omega⟩)) := by
  rw [inTT6OptExt_def]; exact ⟨1, ⟨by omega, by omega⟩, ⟨0, rfl⟩, ⟨(subdivideAndAttachFourCongr
    (tt1OptSwapLeftLeafIso hk j) _ _).trans (isoOfEq (congrArg₂ _
      (tt1OptSwapLeftLeafIso_pendant hk j) (tt1OptSwapLeftLeafIso_mid hk j)))⟩⟩
private lemma inTT6OptExt_of_subdivideAndAttachFour_tt1Opt {k : ℕ} (hk : 1 ≤ k)
    {a b : Tt1Vert k} (hadj : (tt1Opt k).Adj a b)
    (hL : HasAtLeastFourLeafNeighbors (subdivideAndAttachFour (tt1Opt k) a b)) :
    InTT6OptExt k (subdivideAndAttachFour (tt1Opt k) a b) := by
  suffices h : ∀ {a b : Tt1Vert k}, (tt1Opt k).Adj a b → (tt1Opt k).degree b = 6 →
      HasAtLeastFourLeafNeighbors (subdivideAndAttachFour (tt1Opt k) a b) →
      InTT6OptExt k (subdivideAndAttachFour (tt1Opt k) a b) from
    (adj_deg_six_tt1Opt hk hadj).elim (fun ha6 ↦ (Iso.inTT6OptExt_iff
      (subdivideAndAttachFour_symm _ a b)).mpr (h hadj.symm ha6
        ((Iso.hasAtLeastFourLeafNeighbors_iff (subdivideAndAttachFour_symm _ a b)).mp hL)))
      (h hadj · hL)
  intro a b hadj hb6 hL; rcases b with w | ⟨_, _⟩; swap; · rw [degree_tt1Opt_inr] at hb6; omega
  have hw1 : w.1 % 2 = 1 := by rw [degree_tt1Opt_inl hk] at hb6; split_ifs at hb6 <;> omega
  have hw2 := w.2; rcases a with y | ⟨wy, r⟩
  · rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at hadj
    rcases hadj with hyw | hwy
    · rw [inTT6OptExt_def, inl_eq_tt1PathVert (m := w.1) (hm := ⟨by omega, by omega⟩) hyw,
        inl_eq_tt1PathVert (m := w.1 + 1) (hm := ⟨by omega, by omega⟩) rfl]
      exact ⟨w.1, ⟨by omega, by omega⟩, Nat.odd_iff.mpr hw1, ⟨Iso.refl⟩⟩
    · have hy2 := y.2; refine (Iso.inTT6OptExt_iff
        (subdivideAndAttachFourCongr (tt1OptReverseIso k) _ _)).mpr ?_
      rw [rev_inl_eq_tt1PathVert (m := 2 * k - w.1) (hm := ⟨by omega, by omega⟩) (by omega),
        rev_inl_eq_tt1PathVert (m := 2 * k - w.1 + 1) (hm := ⟨by omega, by omega⟩) (by omega),
        inTT6OptExt_def]
      exact ⟨2 * k - w.1, ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega), ⟨Iso.refl⟩⟩
  · rw [tt1Opt_def, attachPendants_adj_inr_inl] at hadj; subst hadj
    by_cases hw_left : w.1 = 1
    · refine (Iso.inTT6OptExt_iff (isoOfEq ?_)).mpr
        (inTT6OptExt_left_leaf hk (r.cast (by simp [hw1])))
      exact congrArg₂ _ (congrArg Sum.inr (sigma_fin_ext (Fin.ext hw_left) rfl))
        (inl_eq_tt1PathVert (by omega))
    by_cases hw_right : w.1 = 2 * k - 1
    · refine (Iso.inTT6OptExt_iff ((subdivideAndAttachFourCongr (tt1OptReverseIso k) _ _).trans
        (isoOfEq ?_))).mpr (inTT6OptExt_left_leaf hk (r.cast (by simp [hw1])))
      rw [tt1OptReverseIso_inr, rev_inl_eq_tt1PathVert (m := 2) (hm := ⟨by omega, by omega⟩)
        (by omega)]; exact congrArg₂ _ (congrArg Sum.inr (sigma_fin_ext (Fin.ext (by
          rw [Fin.val_rev]; dsimp; omega)) rfl)) rfl
    have hadj' : (tt1Opt k).Adj (Sum.inr ⟨w, r⟩) (Sum.inl w) := by rw [tt1Opt_def]; simp
    have h4 := hasAtLeastFourLeafNeighbors_iff.mp hL (Sum.inl (Sum.inl (Sum.inl w)))
      (by rw [degree_subdivideAndAttachFour_inl_inl hadj', hb6])
    rw [ncard_leafNeighbors_eq_card_filter] at h4
    have hle := h4.trans ((Finset.card_le_card (t := (Finset.univ.erase r).image fun j ↦
      Sum.inl (Sum.inl (Sum.inr ⟨w, j⟩))) ?_).trans Finset.card_image_le)
    · rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin, tt1PendantCount_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hw1 h] at hle; omega
    · rintro (((x | ⟨wx, rx⟩) | ⟨⟩) | ⟨pu | ⟨⟩, j⟩) hz
      · rw [Finset.mem_filter, mem_neighborFinset] at hz; obtain ⟨h1, h2⟩ := hz
        rw [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
          tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at h1
        rw [degree_subdivideAndAttachFour_inl_inl hadj', degree_tt1Opt_inl hk x] at h2
        split_ifs at h2 <;> omega
      · rw [Finset.mem_filter, mem_neighborFinset] at hz
        simp only [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl,
          tt1Opt_def, attachPendants_adj_inl_inr] at hz
        rcases hz.1 with ⟨rfl, hne⟩; exact Finset.mem_image.mpr
          ⟨rx, Finset.mem_erase.mpr ⟨fun e ↦ hne (by subst e; simp [Sym2.eq_swap]),
            Finset.mem_univ _⟩, rfl⟩
      · rw [Finset.mem_filter, degree_subdivideAndAttachFour_inl_inr hadj'] at hz; omega
      · exact j.elim0
      · simp [subdivideAndAttachFour_adj_inl_inr] at hz

/-- Reverse characterization of $TT^{6,\mathrm{ext}}_{\mathrm{opt}}(k)$
(`\label{lem:TT6opt-delta6}`, $k \ge 1$). -/
theorem isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6OptExt {V : Type*} [Fintype V]
    {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 6 ∧ IsMaxDegSixTree T ∧ penalty T = 10 ∧
      HasAtLeastFourLeafNeighbors T) ↔ InTT6OptExt k T := by
  classical
  refine ⟨fun ⟨_, hT, hP, hL⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, hm66, _, _, _, _, _, _, hn3, hn4, hn5⟩ := hT.penalty_eq_ten_params hP
    obtain ⟨_, _, B, _, u, v, ⟨eB⟩, hadjB, ⟨eT⟩⟩ := suppressStep_lift hT (by omega) hn3 hn4 hn5
      (Or.inl hL) (fun B ↦ Nonempty (B ≃g tt1Opt k)) fun _ hTB _ hLB ↦
        (isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt hk).mp
          ⟨by omega, hTB, by linarith, hLB hL⟩
    let e := eT.trans (subdivideAndAttachFourCongr eB _ _)
    exact (Iso.inTT6OptExt_iff e).mpr (inTT6OptExt_of_subdivideAndAttachFour_tt1Opt hk
      (eB.map_adj_iff.mpr hadjB) ((Iso.hasAtLeastFourLeafNeighbors_iff e).mp hL))
  · obtain ⟨hc, hT, hP⟩ := h.forward hk; rw [inTT6OptExt_def] at h; rcases h with ⟨i, hi, _, ⟨e⟩⟩
    refine ⟨hc, hT, hP, (Iso.hasAtLeastFourLeafNeighbors_iff e).mpr ?_⟩
    have hadj := adj_tt1Opt_tt1PathVert (k := k) (i := i) ⟨hi.1, by omega⟩
    rw [tt1PathVert_def, tt1PathVert_def] at hadj ⊢
    refine hasAtLeastFourLeafNeighbors_of_tt1_embed hk (fun v ↦ Sum.inl (Sum.inl v))
      (Sum.inl_injective.comp Sum.inl_injective)
      (fun _ _ ↦ by simp [tt1Opt_def, attachPendants_adj_inl_inr])
      (fun _ _ ↦ by rw [degree_subdivideAndAttachFour_inl_inl hadj, degree_tt1Opt_inr])
      (fun w ↦ degree_subdivideAndAttachFour_inl_inl hadj (Sum.inl w)) ?_
    rintro (((w | ⟨_, _⟩) | ⟨⟩) | ⟨pu | ⟨⟩, j⟩) hz
    · exact Or.inl ⟨w, rfl⟩
    · rw [degree_subdivideAndAttachFour_inl_inl hadj, degree_tt1Opt_inr] at hz; omega
    · refine Or.inr ⟨fun m : Fin 4 ↦ Sum.inr ⟨Sum.inr (), ⟨m.1, m.2⟩⟩,
        fun a b h ↦ Fin.ext (by
          have h1 := Sigma.ext_iff.mp (Sum.inr.inj h)
          simpa [Fin.ext_iff] using eq_of_heq h1.2),
        fun m ↦ ⟨by simp, degree_subdivideAndAttachFour_inr _⟩⟩
    · exact j.elim0
    · rw [degree_subdivideAndAttachFour_inr] at hz; omega

/-- For $k \ge 2$, $TT^{6,\mathrm{ext}}_{\mathrm{opt}}(k)$ equals $TT^6_{\mathrm{opt}}(k)$. -/
theorem inTT6OptExt_iff_inTT6Opt_of_two_le {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    {T : SimpleGraph V} : InTT6OptExt k T ↔ InTT6Opt k T := by
  refine ⟨fun h ↦ ?_, InTT6Opt.to_inTT6OptExt⟩
  rw [inTT6OptExt_def] at h; rcases h with ⟨i, hi, ⟨r, rfl⟩, ⟨e⟩⟩; rw [inTT6Opt_def]
  by_cases h3 : 3 ≤ 2 * r + 1; · exact ⟨2 * r + 1, ⟨h3, hi.2⟩, ⟨r, rfl⟩, ⟨e⟩⟩
  obtain rfl : r = 0 := by omega
  exact ⟨2 * k - 1, ⟨by omega, le_rfl⟩, ⟨k - 1, by omega⟩, ⟨(e.trans (isoOfEq (congrArg₂ _
    rfl (tt1PathVert_congr rfl)))).trans ((iso_subdivideAndAttachFour_one_to_pred hk).trans
      (isoOfEq (congrArg₂ _ rfl (tt1PathVert_congr (by omega)))))⟩⟩

/-- Reverse characterization of $TT^6_{\mathrm{opt}}(k)$ (`\label{lem:TT6opt-delta6}`,
$k \ge 2$). -/
theorem isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6Opt {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 6 ∧ IsMaxDegSixTree T ∧ penalty T = 10 ∧
      HasAtLeastFourLeafNeighbors T) ↔ InTT6Opt k T :=
  (isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6OptExt (by omega)).trans
    (inTT6OptExt_iff_inTT6Opt_of_two_le hk)

/-- Unconditional characterization of $TT^{6,\mathrm{ext}}_{\mathrm{opt}}(1)$ ($n = 12$). -/
theorem isMaxDegSixTree_penalty_ten_iff_inTT6OptExt_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 12 ∧ IsMaxDegSixTree T ∧ penalty T = 10) ↔ InTT6OptExt 1 T :=
  ⟨fun ⟨hc, hT, hP⟩ ↦ let ⟨_, _, _, _, _, hz, _, _, hn6, _, _, _⟩ := hT.penalty_eq_ten_params hP
    (isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6OptExt le_rfl).mp ⟨hc, hT, hP,
      hasAtLeastFourLeafNeighbors_of_degSix_le_three hT (by omega)
        (leaf_adj_six_of_zero_except hT (Or.inl rfl) hz)⟩, fun h ↦ h.forward le_rfl⟩

/-- Unconditional characterization of $TT^6_{\mathrm{opt}}(2)$ ($n = 18$). -/
theorem isMaxDegSixTree_penalty_ten_iff_inTT6Opt_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 18 ∧ IsMaxDegSixTree T ∧ penalty T = 10) ↔ InTT6Opt 2 T :=
  ⟨fun ⟨hc, hT, hP⟩ ↦ let ⟨_, _, _, _, _, hz, _, _, hn6, _, _, _⟩ := hT.penalty_eq_ten_params hP
    (isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6Opt (by omega)).mp ⟨hc, hT, hP,
      hasAtLeastFourLeafNeighbors_of_degSix_le_three hT (by omega)
        (leaf_adj_six_of_zero_except hT (Or.inl rfl) hz)⟩, fun h ↦ h.forward (by omega)⟩

/-- Reverse characterization of $TT^2_{\mathrm{opt}}(k)$ (`\label{lem:TT2opt-delta6}`,
$k \ge 2$). -/
theorem isMaxDegSixTree_penalty_twentyTwo_and_four_leaves_iff_inTT2Opt {V : Type*} [Fintype V]
    {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 2 ∧ IsMaxDegSixTree T ∧ penalty T = 22 ∧
      HasAtLeastFourLeafNeighbors T) ↔ InTT2Opt k T := by
  classical
  refine ⟨fun ⟨hcard, hT, hP, hL⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, _, hm22, _, _, hz, _, _, _, _, _, _⟩ :=
      hT.penalty_eq_twentyTwo_params (by omega) hP
    obtain ⟨s, u, hsu, hs2, hu2⟩ :=
      edge_of_edgeDegreeCount_diag_pos (show 0 < T.edgeDegreeCount 2 2 by omega)
    obtain ⟨v, hvR⟩ := Finset.card_eq_one.mp (show #((T.neighborFinset s).erase u) = 1 by rw
      [Finset.card_erase_of_mem ((T.mem_neighborFinset s u).mpr hsu),
        card_neighborFinset_eq_degree, hs2])
    obtain ⟨hvu, hv_nb⟩ := Finset.mem_erase.mp (hvR ▸ Finset.mem_singleton_self v)
    have hsv : T.Adj s v := (T.mem_neighborFinset s v).mp hv_nb
    have hnb : T.neighborFinset s = {u, v} :=
      (Finset.insert_erase ((T.mem_neighborFinset s u).mpr hsu)).symm.trans (by rw [hvR])
    have hv6 : T.degree v = 6 := by
      have hp := adj_deg_pair_mem_of_zero_except hT hz hsv; simp only [Sym2.eq_iff] at hp
      by_contra hv_ne6; have hv2 : T.degree v = 2 := by omega
      exact absurd (SimpleGraph.edgeDegreeCount_def T 2 2 ▸ Finset.one_lt_card.mpr ⟨s(s, u),
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hsu, by simp [hs2, hu2]⟩, s(s, v),
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hsv, by simp [hs2, hv2]⟩,
        fun e ↦ (Sym2.eq_iff.mp e).elim (hvu ·.2.symm) (hsu.ne ·.2.symm)⟩) (by omega)
    obtain ⟨eB⟩ := (isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt (k := k)
      (by omega)).mp ⟨by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega,
        isMaxDegSixTree_suppressDegTwo hT hnb hvu.symm,
        by have := penalty_suppressDegTwo hT hnb hvu.symm (Or.inl ⟨hu2, hv6⟩); linarith,
        hasAtLeastFourLeafNeighbors_suppressDegTwo hT.isTree hnb hvu.symm hL⟩
    obtain ⟨eT⟩ := iso_subdivideEdge_suppressDegTwo hT.isTree hnb hvu.symm
    let u' : {x : V // x ≠ s} := ⟨u, (T.ne_of_adj hsu).symm⟩
    let v' : {x : V // x ≠ s} := ⟨v, (T.ne_of_adj hsv).symm⟩
    let e := eT.trans (subdivideEdgeCongr eB u' v')
    have hadj := eB.map_adj_iff.mpr (suppressDegTwo_adj_endpoints T s hvu.symm u'.2 v'.2)
    have hdeg (z) := (eB.degree_eq z).trans (degree_suppressDegTwo hT.isTree hnb hvu.symm z)
    have ha2 := (hdeg u').trans hu2; have hb6 := (hdeg v').trans hv6
    rcases hxa : eB u' with x | ⟨_, _⟩; swap; · rw [hxa, degree_tt1Opt_inr] at ha2; omega
    rcases hyb : eB v' with y | ⟨_, _⟩; swap; · rw [hyb, degree_tt1Opt_inr] at hb6; omega
    rw [hxa] at hadj ha2 e; rw [hyb] at hadj hb6 e
    have hx_even : x.1 % 2 = 0 ∧ 2 ≤ x.1 ∧ x.1 ≤ 2 * k - 2 := by
      rw [degree_tt1Opt_inl (by omega)] at ha2; split_ifs at ha2 <;> omega
    rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj] at hadj; rw [inTT2Opt_def]
    rcases hadj with hxy | hyx
    · exact ⟨x.1 + 1, ⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega), ⟨e.trans (isoOfEq
        (congrArg₂ (fun a b ↦ (tt1Opt k).subdivideEdge s(a, b))
          (inl_eq_tt1PathVert rfl) (inl_eq_tt1PathVert (by omega))))⟩⟩
    · have hx2 := x.2; refine ⟨2 * k + 1 - x.1, ⟨by omega, by omega⟩, Nat.odd_iff.mpr
        (by omega), ⟨e.trans ((subdivideEdgeCongr (tt1OptReverseIso k) _ _).trans (isoOfEq
          (congrArg₂ (fun a b ↦ (tt1Opt k).subdivideEdge s(a, b))
            (rev_inl_eq_tt1PathVert rfl) (rev_inl_eq_tt1PathVert (by omega)))))⟩⟩
  · obtain ⟨hc, hT, hP⟩ := h.forward hk; rw [inTT2Opt_def] at h; rcases h with ⟨i, hi, _, ⟨e⟩⟩
    refine ⟨hc, hT, hP, (Iso.hasAtLeastFourLeafNeighbors_iff e).mpr ?_⟩
    have hadj := adj_tt1Opt_tt1PathVert (k := k) (i := i) ⟨by omega, by omega⟩
    rw [tt1PathVert_def, tt1PathVert_def] at hadj ⊢
    refine hasAtLeastFourLeafNeighbors_of_tt1_embed (by omega) Sum.inl Sum.inl_injective
      (fun _ _ ↦ by simp [tt1Opt_def, attachPendants_adj_inl_inr])
      (fun _ _ ↦ by rw [degree_subdivideEdge_inl hadj, degree_tt1Opt_inr])
      (fun w ↦ degree_subdivideEdge_inl hadj (Sum.inl w)) ?_
    rintro ((w | ⟨_, _⟩) | ⟨⟩) hz
    · exact Or.inl ⟨w, rfl⟩
    · rw [degree_subdivideEdge_inl hadj, degree_tt1Opt_inr] at hz; omega
    · rw [degree_subdivideEdge_inr hadj] at hz; omega

/-- Unconditional characterization of $TT^2_{\mathrm{opt}}(k)$ for $2 \le k \le 3$
($n \in \{14, 20\}$). -/
theorem isMaxDegSixTree_penalty_twentyTwo_iff_inTT2Opt_of_le_three {V : Type*} [Fintype V]
    {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 2 ∧ IsMaxDegSixTree T ∧ penalty T = 22) ↔ InTT2Opt k T :=
  ⟨fun ⟨hc, hT, hP⟩ ↦ let ⟨_, _, _, _, _, hz, _, _, hn6, _, _, _⟩ :=
      hT.penalty_eq_twentyTwo_params (by omega) hP
    (isMaxDegSixTree_penalty_twentyTwo_and_four_leaves_iff_inTT2Opt hk2).mp ⟨hc, hT, hP,
      hasAtLeastFourLeafNeighbors_of_degSix_le_three hT (by omega)
        (leaf_adj_six_of_zero_except hT (Or.inr rfl) hz)⟩, fun h ↦ h.forward hk2⟩

end ReverseTT6AndTT2

/-! ### 4. Iterative Four-Leaf Suppression (`IsSuppressibleToFourLeaves`) -/

section Suppressible

/-- `G` reduces to a graph satisfying `HasAtLeastFourLeafNeighbors` after `r` four-leaf
suppressions at degree-`6` vertices adjacent to at least one degree-`6` neighbor. -/
def IsSuppressibleToFourLeaves :
    (r : ℕ) → {V : Type*} → [Fintype V] → (G : SimpleGraph V) → [DecidableRel G.Adj] → Prop
  | 0, _, _, G, _ => HasAtLeastFourLeafNeighbors G
  | r + 1, V, _, G, _ => let _ := Classical.decEq V
      ∃ (s u v : V) (L : Finset V), #L = 4 ∧ (∀ ℓ ∈ L, G.degree ℓ = 1) ∧ u ∉ L ∧ v ∉ L ∧
        u ≠ v ∧ G.neighborFinset s = insert u (insert v L) ∧ (G.degree u = 6 ∨ G.degree v = 6) ∧
        IsSuppressibleToFourLeaves r (suppressFourLeaves G s L u v)

/-- Zero-step four-leaf suppressibility is `HasAtLeastFourLeafNeighbors`. -/
@[simp] theorem isSuppressibleToFourLeaves_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : IsSuppressibleToFourLeaves 0 G ↔ HasAtLeastFourLeafNeighbors G :=
  Iff.rfl

/-- Unfolding lemma for `(r + 1)`-step four-leaf suppressibility. -/
theorem isSuppressibleToFourLeaves_succ (r : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : IsSuppressibleToFourLeaves (r + 1) G ↔
      ∃ (s u v : V) (L : Finset V), #L = 4 ∧ (∀ ℓ ∈ L, G.degree ℓ = 1) ∧ u ∉ L ∧ v ∉ L ∧
        u ≠ v ∧ G.neighborFinset s = insert u (insert v L) ∧ (G.degree u = 6 ∨ G.degree v = 6) ∧
        IsSuppressibleToFourLeaves r (suppressFourLeaves G s L u v) := by
  dsimp only [IsSuppressibleToFourLeaves]; convert Iff.rfl

private def suppressFourLeaves_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s u v : V) (L : Finset V) : suppressFourLeaves G s L u v ≃g
      suppressFourLeaves H (e s) (L.map e.toEquiv.toEmbedding) (e u) (e v) :=
  ⟨⟨fun x ↦ ⟨e x.1, fun h ↦ x.2.1 (e.injective h),
      fun h ↦ x.2.2 (by obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h; exact e.injective hyx ▸ hy)⟩,
    fun y ↦ ⟨e.symm y.1, fun h ↦ y.2.1 (e.symm_apply_eq.mp h),
      fun h ↦ y.2.2 (Finset.mem_map.mpr ⟨_, h, e.apply_symm_apply _⟩)⟩,
    fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩,
    by simp [e.map_adj_iff, e.injective.eq_iff]⟩
private lemma isSuppressibleToFourLeaves_of_iso.{u, v} (r : ℕ) : ∀ {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj], (G ≃g H) → IsSuppressibleToFourLeaves r G →
    IsSuppressibleToFourLeaves r H := by
  classical
  induction r with
  | zero => exact fun e hG ↦ (Iso.hasAtLeastFourLeafNeighbors_iff e).mp hG
  | succ r ih =>
    intro V W _ _ G H _ _ e hG; rw [isSuppressibleToFourLeaves_succ] at hG ⊢
    rcases hG with ⟨s, u, v, L, hLc, hLd, huL, hvL, huv, hnb, hdeg, hrec⟩
    have hm (x) : e x ∈ L.map e.toEquiv.toEmbedding ↔ x ∈ L :=
      Finset.mem_map.trans ⟨fun ⟨y, hy, h⟩ ↦ e.injective h ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
    refine ⟨e s, e u, e v, L.map e.toEquiv.toEmbedding, (Finset.card_map _).trans hLc,
      fun ℓ' hℓ' ↦ by obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_map.mp hℓ'; exact
        (e.degree_eq ℓ).symm ▸ hLd ℓ hℓ, (hm u).not.mpr huL, (hm v).not.mpr hvL,
      e.injective.ne huv, ?_, by rwa [e.degree_eq u, e.degree_eq v],
      ih (suppressFourLeaves_congr e s u v L) hrec⟩
    ext w; obtain ⟨x, rfl⟩ := e.surjective w; simp only [mem_neighborFinset, Finset.mem_insert,
      e.map_adj_iff, e.injective.eq_iff, hm, ← G.mem_neighborFinset, hnb]

/-- Graph isomorphisms preserve `IsSuppressibleToFourLeaves`. -/
theorem Iso.isSuppressibleToFourLeaves_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (r : ℕ) : IsSuppressibleToFourLeaves r G ↔ IsSuppressibleToFourLeaves r H :=
  ⟨isSuppressibleToFourLeaves_of_iso r e, isSuppressibleToFourLeaves_of_iso r e.symm⟩

/-- Suppressing the four newly attached leaves and degree-`6` hub of
`subdivideAndAttachFour B u v` recovers a graph isomorphic to `B`. -/
theorem suppressFourLeaves_subdivideAndAttachFour_iso {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] {u v : V} (hadj : B.Adj u v) :
    let G := subdivideAndAttachFour B u v; let s := Sum.inl (Sum.inr ());
    let L : Finset (SubdivideAttachFourVert V) :=
      Finset.univ.image fun j : Fin 4 ↦ Sum.inr ⟨Sum.inr (), ⟨j.1, j.2⟩⟩;
    let u' : SubdivideAttachFourVert V := Sum.inl (Sum.inl u);
    let v' : SubdivideAttachFourVert V := Sum.inl (Sum.inl v);
    #L = 4 ∧ (∀ ℓ ∈ L, G.degree ℓ = 1) ∧ u' ∉ L ∧ v' ∉ L ∧ u' ≠ v' ∧
      G.neighborFinset s = insert u' (insert v' L) ∧
      Nonempty (suppressFourLeaves G s L u' v' ≃g B) := by
  intro G s L u' v'
  refine ⟨by dsimp only [L]; rw [Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (by
      simpa [Fin.ext_iff] using eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2), Finset.card_fin],
    fun _ hℓ ↦
      (Finset.mem_image.mp hℓ).elim fun _ hi ↦ hi.2 ▸ degree_subdivideAndAttachFour_inr _,
    by simp [L, u'], by simp [L, v'], by simp [u', v', hadj.ne], by
      ext (((a | ⟨⟩) | ⟨pa | val, j⟩))
      · simp [G, s, L, u', v', mem_neighborFinset, Sym2.mem_iff]
      · simp [G, s, L, u', v', mem_neighborFinset]
      · exact j.elim0
      · cases val; simp only [G, s, L, u', v', mem_neighborFinset,
          subdivideAndAttachFour_adj_inl_inr, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and, reduceCtorEq, false_or, Sum.inr.injEq]
        exact ⟨fun _ ↦ ⟨⟨j.1, j.2⟩, rfl⟩, fun _ ↦ trivial⟩,
    ⟨RelIso.symm
      { toFun := fun a ↦ ⟨Sum.inl (Sum.inl a), by simp [s], by simp [L]⟩
        invFun := fun x ↦
          match hx : x.1 with
          | Sum.inl (Sum.inl a) => a
          | Sum.inl (Sum.inr ()) => (x.2.1 hx).elim
          | Sum.inr ⟨Sum.inl _, j⟩ => j.elim0
          | Sum.inr ⟨Sum.inr (), j⟩ =>
              (x.2.2 (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hs, hi⟩ ↦ by
          rcases x with ((a | ⟨⟩) | ⟨p | val, j⟩)
          · rfl
          · exact (hs rfl).elim
          · exact j.elim0
          · cases val
            exact (hi (Finset.mem_image_of_mem _ (Finset.mem_univ j))).elim
        map_rel_iff' := fun {a b} ↦ by
          simp only [G, Equiv.coe_fn_mk, suppressFourLeaves_adj, subdivideAndAttachFour_adj_inl_inl,
            SimpleGraph.subdivideEdge_adj_inl_inl, u', v', Sum.inl.injEq, ne_eq, not_false_eq_true,
            hadj.ne, true_and]
          exact ⟨fun h ↦ h.elim And.left (·.elim (fun ⟨rfl, rfl⟩ ↦ hadj) fun ⟨rfl, rfl⟩ ↦
            hadj.symm), fun h ↦ if h' : s(a, b) = s(u, v) then Or.inr (Sym2.eq_iff.mp h')
              else Or.inl ⟨h, h'⟩⟩ }⟩⟩

private lemma isSuppressibleToFourLeaves_succ_of_only_six_six {V W : Type*} [Fintype V]
    [Fintype W] {T : SimpleGraph V} {B : SimpleGraph W} [DecidableRel T.Adj]
    [DecidableRel B.Adj] {u v : W} (hB : IsMaxDegSixTree B)
    (hz : ∀ p ∈ penaltyPairs, p ≠ (6, 6) → B.edgeDegreeCount p.1 p.2 = 0) (hadj : B.Adj u v)
    (e : T ≃g subdivideAndAttachFour B u v) {r : ℕ} (hr : IsSuppressibleToFourLeaves r B) :
    IsSuppressibleToFourLeaves (r + 1) T := by
  classical
  obtain ⟨hLc, hLd, huL, hvL, huv, hnb, ⟨eB⟩⟩ := suppressFourLeaves_subdivideAndAttachFour_iso hadj
  refine (Iso.isSuppressibleToFourLeaves_iff e (r + 1)).mpr ((isSuppressibleToFourLeaves_succ _
    _).mpr ⟨_, _, _, _, hLc, hLd, huL, hvL, huv, hnb, ?_, (Iso.isSuppressibleToFourLeaves_iff eB
      r).mpr hr⟩)
  rw [degree_subdivideAndAttachFour_inl_inl hadj, degree_subdivideAndAttachFour_inl_inl hadj]
  exact adj_deg_six_of_only_six_six hB hz hadj

/-- Every member of $TT^5_{\mathrm{opt}}(k)$ ($k \ge 3$) is $1$-step four-leaf suppressible. -/
theorem InTT5Opt.isSuppressibleToFourLeaves {V : Type*} [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InTT5Opt k T) :
    IsSuppressibleToFourLeaves 1 T := by
  rw [inTT5Opt_def] at h; rcases h with ⟨T₆, _, u, v, h6, hadj, ⟨e⟩⟩
  let ⟨_, hT6, hP6⟩ := h6.forward (by omega)
  exact isSuppressibleToFourLeaves_succ_of_only_six_six hT6 (hT6.penalty_eq_ten_params
    hP6).2.2.2.2.2.1 hadj e ((isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6Opt
      (by omega)).mpr h6).2.2.2

/-- Every member of $TT^4_{\mathrm{opt}}(k)$ ($k \ge 4$) is $2$-step four-leaf suppressible. -/
theorem InTT4Opt.isSuppressibleToFourLeaves {V : Type*} [Fintype V] {k : ℕ} (hk : 4 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InTT4Opt k T) :
    IsSuppressibleToFourLeaves 2 T := by
  rw [inTT4Opt_def] at h; rcases h with ⟨T₅, _, u, v, h5, hadj, ⟨e⟩⟩
  let ⟨_, hT5, hP5⟩ := h5.forward (by omega)
  exact isSuppressibleToFourLeaves_succ_of_only_six_six hT5 (hT5.penalty_eq_twenty_params
    hP5).2.2.2.2.2.1 hadj e (h5.isSuppressibleToFourLeaves (by omega))

/-- Every member of $TT^3_{(i)}(k)$ ($k \ge 5$) is $3$-step four-leaf suppressible. -/
theorem InTT3iOpt.isSuppressibleToFourLeaves {V : Type*} [Fintype V] {k : ℕ} (hk : 5 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (h : InTT3iOpt k T) :
    IsSuppressibleToFourLeaves 3 T := by
  rw [inTT3iOpt_def] at h; rcases h with ⟨T₄, _, u, v, h4, hadj, ⟨e⟩⟩
  let ⟨hc4, hT4, hP4⟩ := h4.forward (by omega)
  exact isSuppressibleToFourLeaves_succ_of_only_six_six hT4
    (hT4.penalty_eq_thirty_params_of_mod_four (by rw [Fintype.card_fin] at hc4 ⊢; omega)
      hP4).2.2.2.2.1
    hadj e (h4.isSuppressibleToFourLeaves (by omega))

end Suppressible

/-! ### 5. Reverse Characterizations of $TT^5$, $TT^4$, and $TT^3_{(i)}$ -/

section ReverseTT5TT4TT3i

private lemma suppressSucc_lift.{u} {V : Type u} [Fintype V] {r : ℕ} {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hS : IsSuppressibleToFourLeaves (r + 1) T)
    (Q : ∀ {W : Type u} [Fintype W], SimpleGraph W → Prop)
    (hQ : ∀ {W : Type u} [Fintype W] {B : SimpleGraph W} [DecidableRel B.Adj],
      Fintype.card W + 5 = Fintype.card V → IsMaxDegSixTree B → penalty B = penalty T - 10 →
      IsSuppressibleToFourLeaves r B → Q B) :
    ∃ (W : Type u) (_ : Fintype W) (B : SimpleGraph W) (_ : DecidableRel B.Adj) (u v : W),
      Q B ∧ B.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour B u v) := by
  classical
  obtain ⟨s, u, v, L, hLc, hLd, huL, hvL, huv, hnb, hdeg, hSB⟩ :=
    (isSuppressibleToFourLeaves_succ r T).mp hS
  exact suppressFourLeaves_lift hT hLc hLd huL hvL huv hnb hdeg Q fun hc hTB hPB ↦
    hQ hc hTB hPB hSB

/-- Reverse characterization of $TT^5_{\mathrm{opt}}(k)$. -/
theorem isMaxDegSixTree_penalty_twenty_and_suppressible_iff_inTT5Opt.{u} {V : Type u} [Fintype V]
    {k : ℕ} (hk : 3 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 5 ∧ IsMaxDegSixTree T ∧ penalty T = 20 ∧
      IsSuppressibleToFourLeaves 1 T) ↔ InTT5Opt k T :=
  ⟨fun ⟨_, hT, _, hS⟩ ↦ (inTT5Opt_iff.{u} (by omega)).mpr (suppressSucc_lift hT hS _ fun _ hTB _
    hSB ↦ (isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6Opt (k := k - 1) (by omega)).mp
      ⟨by omega, hTB, by linarith, hSB⟩), fun h ↦ let ⟨hc, hT, hP⟩ := h.forward (by omega)
    ⟨hc, hT, hP, h.isSuppressibleToFourLeaves hk⟩⟩

/-- `HasAtLeastFourLeafNeighbors` suffices for $TT^5_{\mathrm{opt}}(k)$ ($k \ge 3$). -/
theorem inTT5Opt_of_penalty_twenty_and_four_leaves.{u} {V : Type u} [Fintype V] {k : ℕ}
    (hk : 3 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] (hcard : Fintype.card V = 6 * k + 5)
    (hT : IsMaxDegSixTree T) (hP : penalty T = 20) (hL : HasAtLeastFourLeafNeighbors T) :
    InTT5Opt k T :=
  let ⟨_, _, hm66, _, _, _, _, _, _, hn3, hn4, hn5⟩ := hT.penalty_eq_twenty_params hP
  (inTT5Opt_iff.{u} (by omega)).mpr (suppressStep_lift hT (by omega) hn3 hn4 hn5 (Or.inl hL) _
    fun _ hTB _ hLB ↦ (isMaxDegSixTree_penalty_ten_and_four_leaves_iff_inTT6Opt (k := k - 1)
      (by omega)).mp ⟨by omega, hTB, by linarith, hLB hL⟩)

/-- Unconditional characterization of $TT^5_{\mathrm{opt}}(3)$ ($n = 23$). -/
theorem isMaxDegSixTree_penalty_twenty_iff_inTT5Opt_three.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 23 ∧ IsMaxDegSixTree T ∧ penalty T = 20) ↔ InTT5Opt 3 T :=
  ⟨fun ⟨hc, hT, hP⟩ ↦ let ⟨_, _, hm66, _, _, _, _, hn2, _, hn3, hn4, hn5⟩ :=
      hT.penalty_eq_twenty_params hP
    (inTT5Opt_iff.{u} (by omega)).mpr (suppressStep_lift hT (by omega) hn3 hn4 hn5
      (Or.inr (by omega)) _ fun _ hTB _ _ ↦ isMaxDegSixTree_penalty_ten_iff_inTT6Opt_two.mp
        ⟨by omega, hTB, by linarith⟩), fun h ↦ h.forward (by omega)⟩

/-- Reverse characterization of $TT^4_{\mathrm{opt}}(k)$. -/
theorem isMaxDegSixTree_penalty_thirty_and_suppressible_iff_inTT4Opt.{u} {V : Type u} [Fintype V]
    {k : ℕ} (hk : 4 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 4 ∧ IsMaxDegSixTree T ∧ penalty T = 30 ∧
      IsSuppressibleToFourLeaves 2 T) ↔ InTT4Opt k T :=
  ⟨fun ⟨_, hT, _, hS⟩ ↦ (inTT4Opt_iff.{u} (by omega)).mpr (suppressSucc_lift hT hS _ fun _ hTB _
    hSB ↦ (isMaxDegSixTree_penalty_twenty_and_suppressible_iff_inTT5Opt (k := k - 1) (by omega)).mp
      ⟨by omega, hTB, by linarith, hSB⟩), fun h ↦ let ⟨hc, hT, hP⟩ := h.forward hk
    ⟨hc, hT, hP, h.isSuppressibleToFourLeaves hk⟩⟩

/-- `HasAtLeastFourLeafNeighbors` suffices for $TT^4_{\mathrm{opt}}(k)$ ($k \ge 4$). -/
theorem inTT4Opt_of_penalty_thirty_and_four_leaves.{u} {V : Type u} [Fintype V] {k : ℕ}
    (hk : 4 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] (hcard : Fintype.card V = 6 * k + 4)
    (hT : IsMaxDegSixTree T) (hP : penalty T = 30) (hL : HasAtLeastFourLeafNeighbors T) :
    InTT4Opt k T :=
  let ⟨_, hm66, _, _, _, _, _, _, hn3, hn4, hn5⟩ := hT.penalty_eq_thirty_params_of_mod_four
    (by omega) hP
  (inTT4Opt_iff.{u} (by omega)).mpr (suppressStep_lift hT (by omega) hn3 hn4 hn5 (Or.inl hL) _
    fun _ hTB _ hLB ↦ inTT5Opt_of_penalty_twenty_and_four_leaves (by omega) (by omega) hTB
      (by linarith) (hLB hL))

/-- Unconditional characterization of $TT^4_{\mathrm{opt}}(4)$ ($n = 28$). -/
theorem isMaxDegSixTree_penalty_thirty_iff_inTT4Opt_four.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 28 ∧ IsMaxDegSixTree T ∧ penalty T = 30) ↔ InTT4Opt 4 T :=
  ⟨fun ⟨hc, hT, hP⟩ ↦ let ⟨_, hm66, _, _, _, _, hn2, _, hn3, hn4, hn5⟩ :=
      hT.penalty_eq_thirty_params_of_mod_four (by omega) hP
    (inTT4Opt_iff.{u} (by omega)).mpr (suppressStep_lift hT (by omega) hn3 hn4 hn5
      (Or.inr (by omega)) _ fun _ hTB _ _ ↦ isMaxDegSixTree_penalty_twenty_iff_inTT5Opt_three.mp
        ⟨by omega, hTB, by linarith⟩), fun h ↦ h.forward (by omega)⟩

/-- Empty-index boundary for $TT^4_{\mathrm{opt}}(3)$ at
$k = 3, n = 22$. -/
theorem lem_TT4_k3_empty : (¬ ∃ (T : SimpleGraph (Fin 22)), InTT4Opt 3 T) ∧
    (∃ (T : SimpleGraph (Fin 22)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = 30) :=
  ⟨fun ⟨T, h⟩ ↦ by have := (exists_inTT4Opt_fin_iff (k := 3)).mp ⟨T, Classical.decRel _, h⟩; omega,
    exists_tree_penalty_thirty (n := 22) (by omega) (by decide)⟩

/-- Reverse characterization of $TT^3_{(i)}(k)$. -/
theorem isMaxDegSixTree_family40i_and_suppressible_iff_inTT3iOpt.{u} {V : Type u} [Fintype V]
    {k : ℕ} (hk : 5 ≤ k) {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ IsFamily40i T ∧
      IsSuppressibleToFourLeaves 3 T) ↔ InTT3iOpt k T :=
  ⟨fun ⟨_, hT, hF, hS⟩ ↦ let ⟨_, hP, _⟩ := isFamily40i_iff.mp hF
    (inTT3iOpt_iff.{u} (by omega)).mpr (suppressSucc_lift hT hS _ fun _ hTB _ hSB ↦
      (isMaxDegSixTree_penalty_thirty_and_suppressible_iff_inTT4Opt (k := k - 1) (by omega)).mp
        ⟨by omega, hTB, by linarith, hSB⟩), fun h ↦ let ⟨hc, hT, hP, hn3⟩ := h.forward hk
    ⟨hc, hT, isFamily40i_iff.mpr ⟨by omega, hP, hn3⟩, h.isSuppressibleToFourLeaves hk⟩⟩

/-- `HasAtLeastFourLeafNeighbors` suffices for $TT^3_{(i)}(k)$ ($k \ge 5$). -/
theorem inTT3iOpt_of_family40i_and_four_leaves.{u} {V : Type u} [Fintype V] {k : ℕ} (hk : 5 ≤ k)
    {T : SimpleGraph V} [DecidableRel T.Adj] (hcard : Fintype.card V = 6 * k + 3)
    (hT : IsMaxDegSixTree T) (hF : IsFamily40i T) (hL : HasAtLeastFourLeafNeighbors T) :
    InTT3iOpt k T :=
  let ⟨hn3, hn4, hn5, _, hm66, _, _, _, _, _, _⟩ := hF.params hT
  (inTT3iOpt_iff.{u} (by omega)).mpr (suppressStep_lift hT (by omega) hn3 hn4 hn5 (Or.inl hL) _
    fun _ hTB _ hLB ↦ inTT4Opt_of_penalty_thirty_and_four_leaves (by omega) (by omega) hTB
      (by have := (isFamily40i_iff.mp hF).2.1; linarith) (hLB hL))

/-- Unconditional characterization of $TT^3_{(i)}(5)$ ($n = 33$). -/
theorem isMaxDegSixTree_family40i_iff_inTT3iOpt_five.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 33 ∧ IsMaxDegSixTree T ∧ IsFamily40i T) ↔ InTT3iOpt 5 T :=
  ⟨fun ⟨hc, hT, hF⟩ ↦ let ⟨hn3, hn4, hn5, _, hm66, _, _, _, _, hn2, _⟩ := hF.params hT
    (inTT3iOpt_iff.{u} (by omega)).mpr (suppressStep_lift hT (by omega) hn3 hn4 hn5
      (Or.inr (by omega)) _ fun _ hTB _ _ ↦ isMaxDegSixTree_penalty_thirty_iff_inTT4Opt_four.mp
        ⟨by omega, hTB, by have := (isFamily40i_iff.mp hF).2.1; linarith⟩),
   fun h ↦ let ⟨hc, hT, hP, hn3⟩ := h.forward (by omega)
    ⟨hc, hT, isFamily40i_iff.mpr ⟨by omega, hP, hn3⟩⟩⟩

/-- Empty-index boundary for $TT^3_{(i)}(4)$ at
$k = 4, n = 27$. -/
theorem lem_TT3i_k4_empty : (¬ ∃ (T : SimpleGraph (Fin 27)), InTT3iOpt 4 T) ∧
    (∃ (T : SimpleGraph (Fin 27)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ IsFamily40i T) :=
  ⟨fun ⟨T, h⟩ ↦ by have := (exists_inTT3iOpt_fin_iff (k := 4)).mp ⟨T, Classical.decRel _, h⟩; omega,
    exists_family40i_iff.mpr ⟨by decide, by omega⟩⟩

end ReverseTT5TT4TT3i

end Papers.arxiv_2602_01262
