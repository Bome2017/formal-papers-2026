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
# Reverse Characterization of $TT^3_{(ii)}(k)$ (`lem:TT3iiopt-delta6`)

Formalizes Lemma 4.13 (`\label{lem:TT3iiopt-delta6}`, lines 2668–2767 of `arXiv:2602.01262v1`) of
Milan Bašić, *Trees with maximum $\sigma$-irregularity under a prescribed maximum degree 6*
(`arXiv:2602.01262`), proved under standard Lean axioms.
-/

public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 1. Forward Four-Leaf Soundness for $TT^3_{(ii)}(k)$ -/

section ForwardTT3ii
variable {V : Type*}

/-- Every degree-$6$ vertex of `tt3iiGraph k i j h` has at least $4$ leaf neighbors. -/
theorem hasAtLeastFourLeafNeighbors_tt3iiGraph {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1)
    (hi : Odd i) (hj : Odd j) : HasAtLeastFourLeafNeighbors (tt3iiGraph k i j h) := by classical
  have hk1 : 1 ≤ k := by rcases hi with ⟨_, rfl⟩; rcases hj with ⟨_, rfl⟩; omega
  rw [hasAtLeastFourLeafNeighbors_iff]; rintro ((v | p) | _ | _) hz
  · rw [degree_tt3iiGraph_inl h hi hj] at hz; have hv : v.1 % 2 = 1 := by
      rw [degree_tt1Opt_inl hk1 v] at hz; split_ifs at hz <;> omega
    rw [ncard_leafNeighbors_eq_card_filter]
    let f : Fin (tt1PendantCount k v) →
        ((tt3iiGraph k i j h).neighborFinset (.inl (.inl v))).filter
          fun w ↦ (tt3iiGraph k i j h).degree w = 1 :=
      fun r ↦ ⟨.inl (.inr ⟨v, r⟩), Finset.mem_filter.mpr
        ⟨((tt3iiGraph k i j h).mem_neighborFinset _ _).mpr (by
          rw [tt3iiGraph_adj]; exact ⟨by rw [tt1Opt_def, attachPendants_adj_inl_inr],
            by simp [tt1PathVert_def], by simp [tt1PathVert_def]⟩),
         by rw [degree_tt3iiGraph_inl h hi hj, degree_tt1Opt_inr]⟩⟩
    simpa only [Fintype.card_fin, tt1PendantCount_apply, ite_eq_left_iff.mpr (absurd hv),
      Fintype.card_coe] using Fintype.card_le_of_injective f fun _ _ heq ↦ by
        injection congrArg Subtype.val heq with h'; injection h' with h''
        exact eq_of_heq (Sigma.ext_iff.mp h'').2
  all_goals first
    | (rw [degree_tt3iiGraph_inl h hi hj, degree_tt1Opt_inr] at hz; omega)
    | (rw [degree_tt3iiGraph_inr_false h] at hz; omega)
    | (rw [degree_tt3iiGraph_inr_true h] at hz; omega)

/-- Every tree in $TT^3_{(ii)}(k)$ satisfies $k \ge 3$, $|V| = 6k + 3$, `IsMaxDegSixTree`,
`IsExceptionalPatternE1`, and `HasAtLeastFourLeafNeighbors`. -/
theorem InTT3iiOpt.forward_exceptionalPatternE1 [Fintype V] {k : ℕ} {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT3iiOpt k T) :
    3 ≤ k ∧ Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ IsExceptionalPatternE1 T ∧
      HasAtLeastFourLeafNeighbors T := by
  have hf := h.forward; rw [inTT3iiOpt_def] at h; rcases h with ⟨i, j, hij, hi, hj, ⟨e⟩⟩
  exact ⟨hf.1, hf.2.1, hf.2.2.1, (hf.2.2.1.degreeCount_three_eq_zero_or_exceptionalPatternE1
    hf.2.2.2.1.le (Or.inl (by omega))).elim (fun _ ↦ by have := hf.2.2.2.2.1; omega) (·.2),
    (Iso.hasAtLeastFourLeafNeighbors_iff e).mpr (hasAtLeastFourLeafNeighbors_tt3iiGraph hij hi hj)⟩

end ForwardTT3ii

/-! ### 2. Orientation Automorphisms of $TT^1_{\mathrm{opt}}(k)$ -/

section OrientTT1
variable {V : Type*}

private def swapLeafIso [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u a b : V) (ha : G.Adj u a) (hb : G.Adj u b) (hda : G.degree a = 1)
    (hdb : G.degree b = 1) : G ≃g G :=
  have hnb : ∀ {w}, G.degree w = 1 → G.Adj u w → ∀ z, G.Adj w z → z = u := fun hw hu z hz ↦
    let h := (degree_eq_one_iff_existsUnique_adj.mp hw).choose_spec
    (h.2 z hz).trans (h.2 u hu.symm).symm
  have hL : ∀ {x y : V}, G.Adj x y → x = a ∨ x = b →
      G.Adj (Equiv.swap a b x) (Equiv.swap a b y) := fun hxy ↦ by
    rintro (rfl | rfl) <;> [rw [hnb hda ha _ hxy, Equiv.swap_apply_left];
      rw [hnb hdb hb _ hxy, Equiv.swap_apply_right]] <;>
      rw [Equiv.swap_apply_of_ne_of_ne ha.ne hb.ne] <;> [exact hb.symm; exact ha.symm]
  have hd : ∀ {x y : V}, G.Adj x y → G.Adj (Equiv.swap a b x) (Equiv.swap a b y) := fun hxy ↦
    if hx : _ then hL hxy hx else if hy : _ then (hL hxy.symm hy).symm else by
      rw [not_or] at hx hy; rwa [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2,
        Equiv.swap_apply_of_ne_of_ne hy.1 hy.2]
  ⟨Equiv.swap a b, fun {x y} ↦ ⟨fun h ↦ by simpa only [Equiv.swap_apply_self] using hd h, hd⟩⟩

private lemma tt1Opt_five_leafNeighbors_end {k : ℕ} (hk : 1 ≤ k) {v : Tt1Vert k}
    (hv6 : (tt1Opt k).degree v = 6) (h5 : 5 ≤ ((tt1Opt k).leafNeighbors v).ncard) :
    v = tt1PathVert k 2 ⟨by omega, by omega⟩ ∨
      v = tt1PathVert k (2 * k) ⟨by omega, by omega⟩ := by classical
  rcases v with m | p; swap; · rw [degree_tt1Opt_inr] at hv6; omega
  have hm1 : m.1 % 2 = 1 := by rw [degree_tt1Opt_inl hk m] at hv6; split_ifs at hv6 <;> omega
  by_cases h1 : m.1 = 1; · exact Or.inl (by simp [tt1PathVert_def, Fin.ext_iff, h1])
  by_cases h2 : m.1 = 2 * k - 1; · exact Or.inr (by simp [tt1PathVert_def, Fin.ext_iff]; omega)
  exfalso; have := m.2
  let mL : Fin (2 * k + 1) := ⟨m.1 - 1, by omega⟩; let mR : Fin (2 * k + 1) := ⟨m.1 + 1, by omega⟩
  have hm : ∀ j : Fin (2 * k + 1), (m.1 + 1 = j.1 ∨ j.1 + 1 = m.1) → 0 < j.1 ∧ j.1 < 2 * k →
      .inl j ∈ (tt1Opt k).neighborFinset (.inl m) ∧ (tt1Opt k).degree (.inl j) ≠ 1 :=
    fun j hj _ ↦ ⟨(mem_neighborFinset _ _ _).mpr
      (by rw [tt1Opt_def, attachPendants_adj_inl_inl, pathGraph_adj]; exact hj),
      by rw [degree_tt1Opt_inl hk j]; split_ifs <;> omega⟩
  obtain ⟨hLm, hLd⟩ := hm mL (Or.inr (by dsimp [mL]; omega)) (by dsimp [mL]; omega)
  obtain ⟨hRm, hRd⟩ := hm mR (Or.inl rfl) (by dsimp [mR]; omega)
  have hne : (.inl mL : Tt1Vert k) ≠ .inl mR := fun h ↦ by
    injection h with h'; exact absurd (congrArg Fin.val h') (by dsimp [mL, mR]; omega)
  rw [ncard_leafNeighbors_eq_card_filter] at h5
  have hc := Finset.card_le_card (show
      ((tt1Opt k).neighborFinset (.inl m)).filter (fun z ↦ (tt1Opt k).degree z = 1) ⊆
      (((tt1Opt k).neighborFinset (.inl m)).erase (.inl mL)).erase (.inl mR) from fun z hz ↦
    let ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz; Finset.mem_erase.mpr ⟨fun h ↦ hRd (h ▸ hz2),
      Finset.mem_erase.mpr ⟨fun h ↦ hLd (h ▸ hz2), hz1⟩⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hRm⟩),
    Finset.card_erase_of_mem hLm, card_neighborFinset_eq_degree, hv6] at hc; omega

private lemma exists_iso_tt1Opt_oriented [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (hcard : Fintype.card V = 6 * k + 1) (hG : IsMaxDegSixTree G)
    (hP : penalty G = 0) (hL : HasAtLeastFourLeafNeighbors G) {w u : V} (hw1 : G.degree w = 1)
    (hu6 : G.degree u = 6) (hwu : G.Adj w u) (h5 : 5 ≤ (G.leafNeighbors u).ncard) :
    ∃ e : G ≃g tt1Opt k, e w = tt1PathVert k 1 ⟨by omega, by omega⟩ ∧
      e u = tt1PathVert k 2 ⟨by omega, by omega⟩ := by classical
  obtain ⟨e₀⟩ := (isMaxDegSixTree_penalty_zero_and_four_leaves_iff_iso_tt1Opt hk).mp
    ⟨hcard, hG, hP, hL⟩
  let e₁ : G ≃g tt1Opt k :=
    if e₀ u = tt1PathVert k 2 ⟨by omega, by omega⟩ then e₀ else e₀.trans (tt1OptReverseIso k)
  have he₁u : e₁ u = tt1PathVert k 2 ⟨by omega, by omega⟩ := by
    dsimp only [e₁]; split_ifs with h; · exact h
    rcases tt1Opt_five_leafNeighbors_end hk (by rw [e₀.degree_eq]; exact hu6)
        (by rw [← Iso.ncard_leafNeighbors_eq e₀]; exact h5) with h' | h' <;>
      [exact (h h').elim;
       (simp only [RelIso.trans_apply, h', tt1OptReverseIso_tt1PathVert, tt1PathVert_inj]; omega)]
  let φ := swapLeafIso (tt1Opt k) (tt1PathVert k 2 ⟨by omega, by omega⟩) (e₁ w)
    (tt1PathVert k 1 ⟨by omega, by omega⟩) (by rw [← he₁u, e₁.map_adj_iff]; exact hwu.symm)
    (adj_tt1Opt_tt1PathVert ⟨by omega, by omega⟩).symm (by rw [e₁.degree_eq]; exact hw1)
    (degree_tt1PathVert_endpoint hk _ (Or.inl rfl))
  exact ⟨e₁.trans φ, by simp [φ, swapLeafIso], (Equiv.swap_apply_of_ne_of_ne
    (e₁.map_adj_iff.mpr hwu.symm).ne (by rw [he₁u]; simp [tt1PathVert_inj])).trans he₁u⟩

end OrientTT1

/-! ### 3. Branch Partition and Gluing into `tt3iiGraph` -/

section BranchDecomp

private def inBranch {V : Type*} (T : SimpleGraph V) (r y x : V) : Prop :=
  (T.deleteEdges {s(r, y)}).Reachable y x
private lemma not_inBranch_root {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r y : V}
    (hry : T.Adj r y) : ¬inBranch T r y r :=
  fun hr ↦ (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hry) hr.symm
private lemma adj_deleteEdges_of_ne {V : Type*} {T : SimpleGraph V} {r y a b : V}
    (ha : a ≠ r) (hb : b ≠ r) (hab : T.Adj a b) : (T.deleteEdges {s(r, y)}).Adj a b :=
  deleteEdges_adj.mpr ⟨hab, fun hs ↦ by rw [Set.mem_singleton_iff, Sym2.eq_iff] at hs; tauto⟩
private lemma inBranch_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r y a b : V}
    (hry : T.Adj r y) (ha : inBranch T r y a) (hb : b ≠ r) (hab : T.Adj a b) :
    inBranch T r y b := ha.trans (Adj.reachable (adj_deleteEdges_of_ne
  (fun h ↦ not_inBranch_root hT hry (h ▸ ha)) hb hab))
private lemma reachable_deleteEdges_of_not_mem_support {V : Type*} {T : SimpleGraph V} {r w : V} :
    ∀ {a b : V} (q : T.Walk a b), r ∉ q.support → (T.deleteEdges {s(r, w)}).Reachable a b
  | _, _, .nil, _ => Reachable.refl _
  | _, _, .cons h q, hm => by
    simp only [Walk.support_cons, List.mem_cons, not_or] at hm; exact (Adj.reachable
      (adj_deleteEdges_of_ne (Ne.symm hm.1) (fun hb ↦ hm.2 (hb ▸ q.start_mem_support)) h)).trans
      (reachable_deleteEdges_of_not_mem_support q hm.2)
private lemma inBranch_unique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r y₁ y₂ x : V}
    (hy₁ : T.Adj r y₁) (hy₂ : T.Adj r y₂) (h₁ : inBranch T r y₁ x) (h₂ : inBranch T r y₂ x) :
    y₁ = y₂ := by classical
  have mkP : ∀ {y}, T.Adj r y → inBranch T r y x → ∃ p : T.Path r x, p.1.snd = y := fun hry hr ↦
    let ⟨q, hq⟩ := hr.exists_isPath
    ⟨⟨Walk.cons hry (q.map (Hom.ofLE (deleteEdges_le _))), (Walk.cons_isPath_iff _ _).mpr
      ⟨hq.map (fun _ _ h ↦ h), by simpa [Walk.support_map] using
        fun hvr ↦ not_inBranch_root hT hry ⟨q.takeUntil r hvr⟩⟩⟩, Walk.snd_cons _ _⟩
  obtain ⟨p₁, hp₁⟩ := mkP hy₁ h₁; obtain ⟨p₂, hp₂⟩ := mkP hy₂ h₂
  rw [← hp₁, ← hp₂, (hT.existsUnique_path r x).unique p₁.2 p₂.2]
private lemma inBranch_exists {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r x : V}
    (hx : x ≠ r) : ∃ y : V, T.Adj r y ∧ inBranch T r y x := by
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath r x; cases p with
  | nil => exact (hx rfl).elim
  | cons hry q => exact ⟨_, hry,
      reachable_deleteEdges_of_not_mem_support q ((Walk.cons_isPath_iff _ _).mp hp).2⟩
private lemma inBranch_not_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {r y₁ y₂ x₁ x₂ : V}
    (hy₁ : T.Adj r y₁) (hy₂ : T.Adj r y₂) (hne : y₁ ≠ y₂) (h₁ : inBranch T r y₁ x₁)
    (h₂ : inBranch T r y₂ x₂) : ¬T.Adj x₁ x₂ := fun hadj ↦ hne (inBranch_unique hT hy₁ hy₂
  (inBranch_of_adj hT hy₁ h₁ (fun h ↦ not_inBranch_root hT hy₂ (by rwa [h] at h₂)) hadj) h₂)
private lemma isTree_induce_inBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r y : V) :
    (T.induce {x | inBranch T r y x}).IsTree := by
  let B := {x : V | inBranch T r y x}; have : Nonempty B := ⟨⟨y, Reachable.refl _⟩⟩
  have hr : ∀ {v u : V} (q : (T.deleteEdges {s(r, y)}).Walk v u) (hv : v ∈ B),
      (T.induce B).Reachable ⟨v, hv⟩ ⟨u, hv.trans q.reachable⟩ := by
    intro v u q; induction q with
    | nil => intro _; rfl
    | @cons _ _ _ h _ ih => intro ha; exact (Adj.reachable (G := T.induce B) (u := ⟨_, ha⟩)
        (v := ⟨_, ha.trans h.reachable⟩) h.1).trans (ih (ha.trans h.reachable))
  exact ⟨⟨fun a b ↦ (hr a.2.some (Reachable.refl _)).symm.trans
    (hr b.2.some (Reachable.refl _))⟩, hT.isAcyclic.induce B⟩
private lemma degree_induce_inBranch {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {r y : V} (hry : T.Adj r y)
    [Fintype {x : V // inBranch T r y x}] [DecidableRel (T.induce {x | inBranch T r y x}).Adj]
    (a : {x : V // inBranch T r y x}) : (T.induce {x | inBranch T r y x}).degree a =
      if a.1 = y then T.degree y - 1 else T.degree a.1 := by classical
  let H := T.induce {x | inBranch T r y x}; rw [← card_neighborFinset_eq_degree,
    show #(H.neighborFinset a) = #((T.neighborFinset a.1).erase r) from Finset.card_bij
    (fun b _ ↦ b.1) (fun b hb ↦ Finset.mem_erase.mpr ⟨fun h ↦ not_inBranch_root hT hry
      (by have hb' : inBranch T r y b.1 := b.2; rwa [h] at hb'),
      (T.mem_neighborFinset a.1 b.1).mpr ((H.mem_neighborFinset a b).mp hb)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦
      let ⟨hzr, hza⟩ := Finset.mem_erase.mp hz; let hza' := (T.mem_neighborFinset a.1 z).mp hza
      ⟨⟨z, inBranch_of_adj hT hry a.2 hzr hza'⟩, (H.mem_neighborFinset a _).mpr hza', rfl⟩]
  split_ifs with hay
  · rw [hay, Finset.card_erase_of_mem ((T.mem_neighborFinset y r).mpr hry.symm),
      card_neighborFinset_eq_degree]
  · rw [Finset.erase_eq_of_notMem fun hr ↦ hay (inBranch_unique hT
      ((T.mem_neighborFinset a.1 r).mp hr).symm hry (Reachable.refl _) (by exact a.2)),
      card_neighborFinset_eq_degree]
private def isoOfTreeMapAdj {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.IsTree)
    (hH : H.IsTree) (eqv : V ≃ W) (hmap : ∀ u v, G.Adj u v → H.Adj (eqv u) (eqv v)) : G ≃g H :=
  ⟨eqv, fun {u v} ↦ ⟨fun hadj ↦ by classical
    have hinj : Function.Injective (Sym2.map eqv) := fun a b h ↦ by
      induction a using Sym2.ind; induction b using Sym2.ind
      simpa [Sym2.eq, Sym2.rel_iff', eqv.apply_eq_iff_eq] using h
    have himg : G.edgeFinset.image (Sym2.map eqv) = H.edgeFinset :=
      Finset.eq_of_subset_of_card_le (fun _ he ↦ by
          obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
          induction e' using Sym2.ind with | _ x y =>
          exact mem_edgeFinset.mpr (H.mem_edgeSet.mpr (hmap x y (mem_edgeFinset.mp he'))))
        (by rw [Finset.card_image_of_injective _ hinj]; have := hG.card_edgeFinset
            have := hH.card_edgeFinset; have := Fintype.card_congr eqv; omega)
    obtain ⟨e', he', hme⟩ := Finset.mem_image.mp
      (himg.symm ▸ mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj))
    exact mem_edgeFinset.mp (hinj (hme.trans (Sym2.map_mk eqv u v).symm) ▸ he'), hmap u v⟩⟩
private abbrev tt1Top (m : ℕ) : Tt1Vert m := Sum.inl ⟨2 * m, Nat.lt_succ_self (2 * m)⟩
private abbrev ThreePiece (k₀ k₁ k₂ : ℕ) :=
  {z : Tt1Vert k₀ // z ≠ tt1Top k₀} ⊕ Unit ⊕ Tt1Vert k₁ ⊕ Tt1Vert k₂
private lemma card_threePiece (k₀ k₁ k₂ : ℕ) :
    Fintype.card (ThreePiece k₀ k₁ k₂) = 6 * (k₀ + k₁ + k₂) + 3 := by classical
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_subtype_compl (fun z ↦ z = tt1Top k₀), Fintype.card_subtype_eq,
    card_tt1Vert, card_tt1Vert, card_tt1Vert]; omega
private def tt1SpineIdx {m : ℕ} : Tt1Vert m → ℕ | .inl v => v.1 | .inr ⟨v, _⟩ => v.1
private lemma tt1Opt_pendant_val_lt {m : ℕ} {v : Fin (2 * m + 1)}
    (r : Fin (tt1PendantCount m v)) : v.1 < 2 * m := by
  have hpos := (Fin.pos r).ne'; have := v.2; rw [tt1PendantCount_apply] at hpos
  split_ifs at hpos with h <;> [omega; exact (hpos rfl).elim]
private lemma tt1SpineIdx_lt_of_ne {m : ℕ} {a : Tt1Vert m} (ha : a ≠ tt1Top m) :
    tt1SpineIdx a < 2 * m := by
  rcases a with v | ⟨v, r⟩
  · have : v.1 ≠ 2 * m := fun h ↦ ha (congrArg Sum.inl (Fin.ext h))
    have := v.2; dsimp [tt1SpineIdx]; omega
  · exact tt1Opt_pendant_val_lt r
private lemma tt1Opt_adj_iff_spine {m : ℕ} (x y : Tt1Vert m) :
    (tt1Opt m).Adj x y ↔ match x, y with
      | .inl a, .inl b => a.1 + 1 = b.1 ∨ b.1 + 1 = a.1
      | .inl a, .inr ⟨v, _⟩ => a.1 = v.1 | .inr ⟨v, _⟩, .inl b => b.1 = v.1
      | .inr _, .inr _ => False := by
  rcases x with a | ⟨v, r⟩ <;> rcases y with b | ⟨w, s⟩ <;> simp [tt1Opt_def,
    attachPendants_adj_inl_inl, attachPendants_adj_inl_inr, attachPendants_adj_inr_inl,
    attachPendants_adj_inr_inr, pathGraph_adj, Fin.ext_iff]
private def tpShift (m k d : ℕ) (hd : d % 2 = 0) (hle : 2 * m + d ≤ 2 * k) : Tt1Vert m → Tt1Vert k
  | .inl v => .inl ⟨v.1 + d, by have := v.2; omega⟩
  | .inr ⟨v, r⟩ => .inr ⟨⟨v.1 + d, by have := v.2; omega⟩, Fin.cast (by
      rw [tt1PendantCount_apply, tt1PendantCount_apply, (by omega : (v.1 + d) % 2 = v.1 % 2)]) r⟩
private lemma tpShift_inj {m k d : ℕ} {hd hle} : Function.Injective (tpShift m k d hd hle) := by
  rintro (va | ⟨va, ra⟩) (vb | ⟨vb, rb⟩) h <;> simp only [tpShift] at h <;> try cases h
  · exact congrArg Sum.inl (Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega))
  · have h' := Sum.inr.inj h
    have h1 : va = vb := Fin.ext (by have := congrArg (fun s ↦ s.1.1) h'; dsimp at this; omega)
    subst h1; exact congrArg (Sum.inr ∘ Sigma.mk _) (Fin.ext (by
      simpa [Fin.val_cast] using congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h').2)))
private lemma tpShift_adj {m k d : ℕ} {hd hle} (a b : Tt1Vert m) :
    (tt1Opt k).Adj (tpShift m k d hd hle a) (tpShift m k d hd hle b) ↔ (tt1Opt m).Adj a b := by
  rcases a with va | ⟨va, ra⟩ <;> rcases b with vb | ⟨vb, rb⟩ <;>
    simp only [tpShift, tt1Opt_adj_iff_spine] <;> exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
private lemma tt1SpineIdx_tpShift {m k d : ℕ} {hd hle} (a : Tt1Vert m) :
    tt1SpineIdx (tpShift m k d hd hle a) = tt1SpineIdx a + d := by cases a <;> rfl
private def tpToTt3ii {k₀ k₁ k₂ k : ℕ} (hk : k₀ + k₁ + k₂ = k) :
    ThreePiece k₀ k₁ k₂ → Tt1Vert k ⊕ Bool
  | .inl a => .inl (tpShift k₀ k 0 (by decide) (by omega) a.1)
  | .inr (.inl _) => .inr false
  | .inr (.inr (.inl b)) => if b = tt1Top k₁ then .inr true else
      .inl (tpShift k₁ k (2 * k₀) (by omega) (by omega) b)
  | .inr (.inr (.inr c)) => .inl (tpShift k₂ k (2 * (k₀ + k₁)) (by omega) (by omega) c)
private lemma tpToTt3ii_inj {k₀ k₁ k₂ k : ℕ} (hk : k₀ + k₁ + k₂ = k) :
    Function.Injective (tpToTt3ii (k₂ := k₂) hk) := by
  have hi : ∀ {m₁ m₂ d₁ d₂ hd₁ hd₂ hle₁ hle₂ a b}, d₁ + 2 * m₁ ≤ d₂ → tt1SpineIdx a < 2 * m₁ →
      (Sum.inl (tpShift m₁ k d₁ hd₁ hle₁ a) : Tt1Vert k ⊕ Bool) ≠
        .inl (tpShift m₂ k d₂ hd₂ hle₂ b) := fun hle ha h ↦ by
    have := congrArg tt1SpineIdx (Sum.inl.inj h); simp only [tt1SpineIdx_tpShift] at this; omega
  rintro (a | ⟨⟩ | a | a) (b | ⟨⟩ | b | b) h <;> dsimp only [tpToTt3ii] at h <;> try split_ifs at h
  all_goals first
    | rfl | (cases h; done)
    | exact absurd h (hi (by omega) (tt1SpineIdx_lt_of_ne a.2))
    | exact absurd h.symm (hi (by omega) (tt1SpineIdx_lt_of_ne b.2))
    | exact absurd h (hi (by omega) (tt1SpineIdx_lt_of_ne ‹_›))
    | exact absurd h.symm (hi (by omega) (tt1SpineIdx_lt_of_ne ‹_›))
    | exact congrArg Sum.inl (Subtype.ext (tpShift_inj (Sum.inl.inj h)))
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (‹a = tt1Top k₁›.trans ‹b = tt1Top k₁›.symm)
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (tpShift_inj (Sum.inl.inj h))
    | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (tpShift_inj (Sum.inl.inj h))
private lemma tt3iiAdj_of_same_range {k₀ k₁ k : ℕ}
    (hij : 3 ≤ 2 * k₀ + 1 ∧ 2 * k₀ + 1 < 2 * (k₀ + k₁) + 1 ∧ 2 * (k₀ + k₁) + 1 ≤ 2 * k - 1)
    {u v : Tt1Vert k} (hadj : (tt1Opt k).Adj u v)
    (h : (tt1SpineIdx u < 2 * k₀ ∧ tt1SpineIdx v < 2 * k₀) ∨
      (2 * k₀ ≤ tt1SpineIdx u ∧ tt1SpineIdx u < 2 * (k₀ + k₁) ∧ 2 * k₀ ≤ tt1SpineIdx v ∧
        tt1SpineIdx v < 2 * (k₀ + k₁)) ∨
      (2 * (k₀ + k₁) ≤ tt1SpineIdx u ∧ 2 * (k₀ + k₁) ≤ tt1SpineIdx v)) :
    (tt3iiGraph k (2 * k₀ + 1) (2 * (k₀ + k₁) + 1) hij).Adj (.inl u) (.inl v) := by
  rw [tt3iiGraph_adj]; refine ⟨hadj, ?_, ?_⟩ <;>
  · intro hs; rw [Sym2.eq_iff] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [tt1SpineIdx, tt1PathVert_def] at h <;> omega
private lemma tp_adj_p11_map {k₀ k₁ k₂ k : ℕ} (hk : k₀ + k₁ + k₂ = k)
    (hij : 3 ≤ 2 * k₀ + 1 ∧ 2 * k₀ + 1 < 2 * (k₀ + k₁) + 1 ∧ 2 * (k₀ + k₁) + 1 ≤ 2 * k - 1)
    {a b : Tt1Vert k₁} (hab : (tt1Opt k₁).Adj a b) : (tt3iiGraph k (2 * k₀ + 1)
      (2 * (k₀ + k₁) + 1) hij).Adj (tpToTt3ii (k₂ := k₂) hk (.inr (.inr (.inl a))))
      (tpToTt3ii (k₂ := k₂) hk (.inr (.inr (.inl b)))) := by
  have htop : ∀ z : Tt1Vert k₁, (tt1Opt k₁).Adj (tt1Top k₁) z →
      (tt3iiGraph k (2 * k₀ + 1) (2 * (k₀ + k₁) + 1) hij).Adj (.inr true)
        (.inl (tpShift k₁ k (2 * k₀) (by omega) (by omega) z)) := fun z hz ↦ by
    rcases z with vz | ⟨vz, rz⟩ <;> rw [tt1Opt_adj_iff_spine] at hz <;> dsimp only [tt1Top] at hz
    · have := vz.2; rw [SimpleGraph.adj_comm, tt3iiGraph_adj]
      suffices h' : tpShift k₁ k (2 * k₀) (by omega) (by omega) (.inl vz) =
          tt1PathVert k (2 * (k₀ + k₁) + 1 - 1) ⟨by omega, by omega⟩ from h'
      rw [tt1PathVert_def]; simp only [tpShift, Sum.inl.injEq, Fin.ext_iff]; omega
    · have := tt1Opt_pendant_val_lt rz; omega
  dsimp only [tpToTt3ii]
  by_cases ha : a = tt1Top k₁ <;> by_cases hb : b = tt1Top k₁ <;> simp only [ha, hb, ↓reduceIte]
  · exact absurd hab (ha ▸ hb ▸ (tt1Opt k₁).loopless.irrefl _)
  · exact htop b (ha ▸ hab)
  · exact (htop a (hb ▸ hab.symm)).symm
  · have := tt1SpineIdx_lt_of_ne ha; have := tt1SpineIdx_lt_of_ne hb
    exact tt3iiAdj_of_same_range hij ((tpShift_adj a b).mpr hab)
      (Or.inr (Or.inl (by simp only [tt1SpineIdx_tpShift]; omega)))
private lemma iso_tt3iiGraph_of_three_pieces {V : Type*} [Fintype V] {T : SimpleGraph V}
    {k k₀ k₁ k₂ : ℕ} (hk3 : 3 ≤ k) (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hcard : Fintype.card V = 6 * k + 3) (hT : T.IsTree) {s u₀ w₁ w₂ : V} (hsu : T.Adj s u₀)
    (hsw₁ : T.Adj s w₁) (hsw₂ : T.Adj s w₂) (huw₁ : u₀ ≠ w₁) (huw₂ : u₀ ≠ w₂) (hwne : w₁ ≠ w₂)
    (hs_nbr : ∀ x, T.Adj s x ↔ x = u₀ ∨ x = w₁ ∨ x = w₂)
    (e₀ : T.induce {x | x = s ∨ inBranch T s u₀ x} ≃g tt1Opt k₀)
    (he₀_s : e₀ ⟨s, Or.inl rfl⟩ = tt1PathVert k₀ (2 * k₀ + 1) ⟨by omega, by omega⟩)
    (he₀_u₀ : e₀ ⟨u₀, Or.inr (Reachable.refl _)⟩ = tt1PathVert k₀ (2 * k₀) ⟨by omega, by omega⟩)
    (e₁ : T.induce {x | inBranch T s w₁ x} ≃g tt1Opt k₁)
    (he₁_w₁ : e₁ ⟨w₁, Reachable.refl _⟩ = tt1PathVert k₁ 1 ⟨by omega, by omega⟩)
    (e₂ : T.induce {x | inBranch T s w₂ x} ≃g tt1Opt k₂)
    (he₂_w₂ : e₂ ⟨w₂, Reachable.refl _⟩ = tt1PathVert k₂ 1 ⟨by omega, by omega⟩) :
    InTT3iiOpt k T := by classical
  have he₀_br : ∀ a : {z : Tt1Vert k₀ // z ≠ tt1Top k₀},
      (e₀.symm a.1).1 ≠ s ∧ inBranch T s u₀ (e₀.symm a.1).1 := fun a ↦
    have h1 : (e₀.symm a.1).1 ≠ s := fun h ↦ a.2 (by
      have he : e₀.symm a.1 = ⟨s, Or.inl rfl⟩ := Subtype.ext h
      simpa [he₀_s, tt1Top, tt1PathVert_def] using congrArg e₀ he)
    ⟨h1, (e₀.symm a.1).2.resolve_left h1⟩
  let ofThree : ThreePiece k₀ k₁ k₂ → V
    | .inl a => (e₀.symm a.1).1 | .inr (.inl _) => s
    | .inr (.inr (.inl b)) => (e₁.symm b).1 | .inr (.inr (.inr c)) => (e₂.symm c).1
  have hofThree_inj : Function.Injective ofThree := by
    have hns₁ : ∀ b, (e₁.symm b).1 ≠ s := fun b h ↦ by
      have := (e₁.symm b).2; exact not_inBranch_root hT hsw₁ (by rwa [h] at this)
    have hns₂ : ∀ c, (e₂.symm c).1 ≠ s := fun c h ↦ by
      have := (e₂.symm c).2; exact not_inBranch_root hT hsw₂ (by rwa [h] at this)
    rintro (a | ⟨⟩ | a | a) (b | ⟨⟩ | b | b) h <;> dsimp only [ofThree] at h
    all_goals first
      | rfl | exact absurd h (he₀_br _).1 | exact absurd h.symm (he₀_br _).1
      | exact absurd h (hns₁ _) | exact absurd h.symm (hns₁ _) | exact absurd h (hns₂ _)
      | exact absurd h.symm (hns₂ _)
      | exact congrArg Sum.inl (Subtype.ext (e₀.symm.injective (Subtype.ext h)))
      | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (e₁.symm.injective (Subtype.ext h))
      | exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (e₂.symm.injective (Subtype.ext h))
      | exact absurd (inBranch_unique hT hsu hsw₁ (h ▸ (he₀_br _).2) (e₁.symm _).2) huw₁
      | exact absurd (inBranch_unique hT hsu hsw₂ (h ▸ (he₀_br _).2) (e₂.symm _).2) huw₂
      | exact absurd (inBranch_unique hT hsw₁ hsw₂ (h ▸ (e₁.symm _).2) (e₂.symm _).2) hwne
  have hofThree_surj : Function.Surjective ofThree := fun x ↦ by
    by_cases hxs : x = s; · exact ⟨.inr (.inl ()), hxs.symm⟩
    obtain ⟨y, hsy, hyx⟩ := inBranch_exists hT hxs; rcases (hs_nbr y).mp hsy with rfl | rfl | rfl
    · exact ⟨.inl ⟨e₀ ⟨x, Or.inr hyx⟩, fun h ↦ hxs (congrArg Subtype.val
        (e₀.injective (h.trans (by rw [he₀_s, tt1PathVert_def]; rfl))))⟩, by simp [ofThree]⟩
    · exact ⟨.inr (.inr (.inl (e₁ ⟨x, hyx⟩))), by simp [ofThree]⟩
    · exact ⟨.inr (.inr (.inr (e₂ ⟨x, hyx⟩))), by simp [ofThree]⟩
  let eqvT : ThreePiece k₀ k₁ k₂ ≃ V := Equiv.ofBijective ofThree ⟨hofThree_inj, hofThree_surj⟩
  have hk : k₀ + k₁ + k₂ = k := by
    have h1 := (Fintype.card_congr eqvT).trans hcard; rw [card_threePiece] at h1; omega
  have hij : 3 ≤ 2 * k₀ + 1 ∧ 2 * k₀ + 1 < 2 * (k₀ + k₁) + 1 ∧ 2 * (k₀ + k₁) + 1 ≤ 2 * k - 1 :=
    ⟨by omega, by omega, by omega⟩
  let G' := tt3iiGraph k (2 * k₀ + 1) (2 * (k₀ + k₁) + 1) hij
  let eqvG : ThreePiece k₀ k₁ k₂ ≃ Tt1Vert k ⊕ Bool := Equiv.ofBijective (tpToTt3ii hk)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨tpToTt3ii_inj hk, by
      rw [card_threePiece, Fintype.card_sum, card_tt1Vert, Fintype.card_bool]; omega⟩)
  have hcenter_map : ∀ y, T.Adj s (ofThree y) → G'.Adj (.inr false) (tpToTt3ii hk y) := by
    intro y hsy; rcases (hs_nbr (ofThree y)).mp hsy with hy | hy | hy
    · have hne : tt1PathVert k₀ (2 * k₀) ⟨by omega, by omega⟩ ≠ tt1Top k₀ := by
        simp [tt1Top, tt1PathVert_def, Fin.ext_iff]; omega
      rw [show y = .inl ⟨_, hne⟩ from hofThree_inj (hy.trans (by simp [ofThree, ← he₀_u₀])),
        SimpleGraph.adj_comm, tt3iiGraph_adj]; exact Or.inl (by simp [tpShift, tt1PathVert_def])
    · rw [show y = .inr (.inr (.inl (tt1PathVert k₁ 1 ⟨by omega, by omega⟩))) from
        hofThree_inj (hy.trans (by simp [ofThree, ← he₁_w₁])), SimpleGraph.adj_comm]
      dsimp only [G', tpToTt3ii]; rw [ite_eq_right_iff.mpr fun h ↦ by
        simp [tt1PathVert_def] at h; omega, tt3iiGraph_adj]
      exact Or.inr (Or.inl (by simp [tpShift, tt1PathVert_def]))
    · rw [show y = .inr (.inr (.inr (tt1PathVert k₂ 1 ⟨by omega, by omega⟩))) from hofThree_inj
        (hy.trans (by simp [ofThree, ← he₂_w₂])), SimpleGraph.adj_comm, tt3iiGraph_adj]
      exact Or.inr (Or.inr (by simp [tpShift, tt1PathVert_def]))
  have hmap_adj : ∀ x y : ThreePiece k₀ k₁ k₂,
      T.Adj (ofThree x) (ofThree y) → G'.Adj (tpToTt3ii hk x) (tpToTt3ii hk y) := by
    rintro (a | ⟨⟩ | a | a) (b | ⟨⟩ | b | b) h <;> try
      first
        | exact hcenter_map _ h | exact (hcenter_map (.inl a) h.symm).symm
        | exact (hcenter_map (.inr (.inr (.inl a))) h.symm).symm
        | exact (hcenter_map (.inr (.inr (.inr a))) h.symm).symm
        | exact absurd h (inBranch_not_adj hT hsu hsw₁ huw₁ (he₀_br _).2 (e₁.symm _).2)
        | exact absurd h (inBranch_not_adj hT hsu hsw₂ huw₂ (he₀_br _).2 (e₂.symm _).2)
        | exact absurd h (inBranch_not_adj hT hsw₁ hsu huw₁.symm (e₁.symm _).2 (he₀_br _).2)
        | exact absurd h (inBranch_not_adj hT hsw₁ hsw₂ hwne (e₁.symm _).2 (e₂.symm _).2)
        | exact absurd h (inBranch_not_adj hT hsw₂ hsu huw₂.symm (e₂.symm _).2 (he₀_br _).2)
        | exact absurd h (inBranch_not_adj hT hsw₂ hsw₁ hwne.symm (e₂.symm _).2 (e₁.symm _).2)
    · have := tt1SpineIdx_lt_of_ne a.2; have := tt1SpineIdx_lt_of_ne b.2
      exact tt3iiAdj_of_same_range hij ((tpShift_adj a.1 b.1).mpr (e₀.symm.map_adj_iff.mp h))
        (Or.inl (by simp only [tt1SpineIdx_tpShift]; omega))
    · exact tp_adj_p11_map hk hij (e₁.symm.map_adj_iff.mp h)
    · exact tt3iiAdj_of_same_range hij ((tpShift_adj a b).mpr (e₂.symm.map_adj_iff.mp h))
        (Or.inr (Or.inr (by simp only [tt1SpineIdx_tpShift]; omega)))
  rw [inTT3iiOpt_def]; refine ⟨2 * k₀ + 1, 2 * (k₀ + k₁) + 1, hij, ⟨k₀, by omega⟩, ⟨k₀ + k₁,
    by omega⟩, ⟨isoOfTreeMapAdj hT (isMaxDegSixTree_tt3iiGraph hij ⟨k₀, by omega⟩
      ⟨k₀ + k₁, by omega⟩).isTree (eqvT.symm.trans eqvG) fun u v huv ↦ hmap_adj _ _
      (by rwa [show ofThree (eqvT.symm u) = u from eqvT.apply_symm_apply u,
        show ofThree (eqvT.symm v) = v from eqvT.apply_symm_apply v])⟩⟩

private abbrev Deg16Or26 (da db : ℕ) : Prop :=
  (da = 1 ∧ db = 6) ∨ (da = 6 ∧ db = 1) ∨ (da = 2 ∧ db = 6) ∨ (da = 6 ∧ db = 2)
private lemma edgeDegreeCount_unique_degThree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {s : V} (hc : ∀ v, T.degree v = 3 ↔ v = s) (d : ℕ) :
    T.edgeDegreeCount d 3 = #((T.neighborFinset s).filter fun y ↦ T.degree y = d) := by classical
  have hinj : Function.Injective (fun y : V ↦ s(s, y)) := fun y₁ y₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; exact h2.trans h1]
  rw [SimpleGraph.edgeDegreeCount_def, ← Finset.card_image_of_injective _ hinj]; congr 1; ext e
  simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_image, mem_neighborFinset]
  refine ⟨fun ⟨he, hm⟩ ↦ ?_, fun ⟨y, ⟨hadj, hy⟩, heq⟩ ↦
    ⟨heq ▸ hadj, by subst heq; simp [(hc s).mpr rfl, hy, Sym2.eq_swap]⟩⟩
  induction e using Sym2.ind with | _ x y =>
  rcases Sym2.eq_iff.mp (hm : s(T.degree x, T.degree y) = s(d, 3)) with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hys := (hc y).mp hy; exact ⟨x, ⟨hys ▸ he.symm, hx⟩, by rw [hys, Sym2.eq_swap]⟩
  · have hxs := (hc x).mp hx; exact ⟨y, ⟨hxs ▸ he, hy⟩, by rw [hxs]⟩
private lemma extract_e1_center {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : IsMaxDegSixTree T) (hE : IsExceptionalPatternE1 T) :
    ∃ s u₀ w₁ w₂ : V, (∀ x, T.degree x = 3 ↔ x = s) ∧
      (∀ a b, a ≠ s → b ≠ s → T.Adj a b → Deg16Or26 (T.degree a) (T.degree b)) ∧
      T.Adj s u₀ ∧ T.degree u₀ = 6 ∧ T.Adj s w₁ ∧ T.degree w₁ = 2 ∧ T.Adj s w₂ ∧
      T.degree w₂ = 2 ∧ u₀ ≠ w₁ ∧ u₀ ≠ w₂ ∧ w₁ ≠ w₂ ∧
      (∀ x, T.Adj s x ↔ x = u₀ ∨ x = w₁ ∨ x = w₂) := by classical
  have hn3 := hE.degreeCount_three_eq hT
  obtain ⟨_, hm23, hm36, _, _, hzero⟩ := isExceptionalPatternE1_iff.mp hE
  rw [SimpleGraph.degreeCount_def, Finset.card_eq_one] at hn3; obtain ⟨s, hs⟩ := hn3
  have hs_iff : ∀ x, T.degree x = 3 ↔ x = s := fun x ↦ by
    simpa [Finset.mem_filter, Finset.mem_singleton] using Finset.ext_iff.mp hs x
  have hadj_ne : ∀ a b, a ≠ s → b ≠ s → T.Adj a b → Deg16Or26 (T.degree a) (T.degree b) := by
    intro a b ha hb hab; wlog hle : T.degree a ≤ T.degree b generalizing a b
    · rcases this b a hb ha hab.symm (le_of_not_ge hle) with h | h | h | h <;> tauto
    have hpos : 0 < T.edgeDegreeCount (T.degree a) (T.degree b) := by
      rw [SimpleGraph.edgeDegreeCount_def, Finset.card_pos]
      exact ⟨s(a, b), Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, rfl⟩⟩
    by_contra hdeg; have := hzero (T.degree a, T.degree b) (mem_penaltyPairs.mpr
      ⟨(hT.degree_mem_Icc a).1, hle, (hT.degree_mem_Icc b).2, fun h ↦ hdeg
        (Or.inl (Prod.ext_iff.mp h)), fun h ↦ hdeg (.inr (.inr (.inl (Prod.ext_iff.mp h))))⟩)
      (fun h ↦ hb ((hs_iff b).mp (Prod.ext_iff.mp h).2))
      (fun h ↦ ha ((hs_iff a).mp (Prod.ext_iff.mp h).1)); dsimp only at this; omega
  rw [edgeDegreeCount_unique_degThree hs_iff 2, Finset.card_eq_two] at hm23
  obtain ⟨w₁, w₂, hwne, hset2⟩ := hm23
  have hw₁ := Finset.mem_filter.mp (hset2 ▸ Finset.mem_insert_self w₁ {w₂})
  have hw₂ := Finset.mem_filter.mp (hset2 ▸ (by simp : w₂ ∈ ({w₁, w₂} : Finset V)))
  rw [T.edgeDegreeCount_comm, edgeDegreeCount_unique_degThree hs_iff 6, Finset.card_eq_one]
    at hm36; obtain ⟨u₀, hset6⟩ := hm36
  have hu₀ := Finset.mem_filter.mp (hset6 ▸ (by simp : u₀ ∈ ({u₀} : Finset V)))
  rw [mem_neighborFinset] at hw₁ hw₂ hu₀
  have huw₁ : u₀ ≠ w₁ := fun h ↦ by rw [h, hw₁.2] at hu₀; omega
  have huw₂ : u₀ ≠ w₂ := fun h ↦ by rw [h, hw₂.2] at hu₀; omega
  have hnb : {u₀, w₁, w₂} = T.neighborFinset s := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, mem_neighborFinset, hu₀.1, hw₁.1, hw₂.1])
    (by rw [card_neighborFinset_eq_degree, (hs_iff s).mpr rfl,
      Finset.card_insert_of_notMem (by simp [huw₁, huw₂]), Finset.card_pair hwne])
  exact ⟨s, u₀, w₁, w₂, hs_iff, hadj_ne, hu₀.1, hu₀.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2, huw₁,
    huw₂, hwne, fun x ↦ by rw [← T.mem_neighborFinset, ← hnb]; simp⟩
private lemma penalty_zero_of_adj_16_26 {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (h : ∀ a b : W, H.Adj a b → Deg16Or26 (H.degree a) (H.degree b)) :
    penalty H = 0 := by classical
  rw [penalty_eq_zero_iff]; rintro ⟨i, j⟩ hp; obtain ⟨_, _, _, h16, h26⟩ := mem_penaltyPairs.mp hp
  rw [SimpleGraph.edgeDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hm; induction e using Sym2.ind with | _ a b =>
  rcases h a b (mem_edgeFinset.mp he) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have hm' : s(H.degree a, H.degree b) = s(i, j) := hm; rw [h1, h2] at hm'
    rcases Sym2.eq_iff.mp hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact h16 rfl | exact h26 rfl | omega
private lemma oriented_iso_of_leaf_branch {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hL : HasAtLeastFourLeafNeighbors T) (B : Set V)
    [Fintype B] [DecidableRel (T.induce B).Adj] (hHtree : (T.induce B).IsTree) {w u : B}
    (hw1 : (T.induce B).degree w = 1) (hwu : (T.induce B).Adj w u) (hu6 : T.degree u.1 = 6)
    (hwT : T.degree w.1 ≠ 1) (hdeg : ∀ a : B, a ≠ w → (T.induce B).degree a = T.degree a.1)
    (hadj_ne : ∀ a b : B, (T.induce B).Adj a b → a ≠ w → b ≠ w →
      Deg16Or26 (T.degree a.1) (T.degree b.1))
    (hleaf_lift : ∀ a : B, a ≠ w → ∀ ℓ : V, ℓ ∈ T.leafNeighbors a.1 → ℓ ∈ B) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (e : T.induce B ≃g tt1Opt m),
      e w = tt1PathVert m 1 ⟨by omega, by omega⟩ ∧ e u = tt1PathVert m 2 ⟨by omega, by omega⟩ := by
  let H := T.induce B; obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hw1
  have huw : u ≠ w := hwu.ne.symm; have hHu6 : H.degree u = 6 := (hdeg u huw).trans hu6
  have hH6 : IsMaxDegSixTree H := isMaxDegSixTree_mk hHtree (fun a ↦ by classical
    exact if haw : a = w then by rw [haw, hw1]; omega
    else by rw [hdeg a haw]; exact (hT.degree_mem_Icc a.1).2) ⟨u, hHu6⟩
  have hw_eq : ∀ {b}, H.Adj w b → b = u := fun h ↦ (huniq _ h).trans (huniq u hwu).symm
  have hP : penalty H = 0 := penalty_zero_of_adj_16_26 fun a b hab ↦ by
    by_cases haw : a = w; · subst haw; rw [hw_eq hab]; exact Or.inl ⟨hw1, hHu6⟩
    by_cases hbw : b = w; · subst hbw; rw [hw_eq hab.symm]; exact Or.inr (Or.inl ⟨hHu6, hw1⟩)
    rw [hdeg a haw, hdeg b hbw]; exact hadj_ne a b hab haw hbw
  let liftFn : ∀ (a : B), a ≠ w →
      ((T.neighborFinset a.1).filter fun z ↦ T.degree z = 1) →
      ((H.neighborFinset a).filter fun z ↦ H.degree z = 1) := fun a haw ⟨ℓ, hℓ⟩ ↦ by
    have hℓ' := Finset.mem_filter.mp hℓ
    have haℓ : T.Adj a.1 ℓ := (T.mem_neighborFinset a.1 ℓ).mp hℓ'.1
    have hℓB : ℓ ∈ B := hleaf_lift a haw ℓ
      (SimpleGraph.mem_leafNeighbors_iff.mpr ⟨haℓ, SimpleGraph.isLeaf_iff_degree_eq_one.mpr hℓ'.2⟩)
    have hℓw : (⟨ℓ, hℓB⟩ : B) ≠ w := fun h ↦ hwT (congrArg Subtype.val h ▸ hℓ'.2)
    exact ⟨⟨ℓ, hℓB⟩, Finset.mem_filter.mpr
      ⟨(H.mem_neighborFinset a ⟨ℓ, hℓB⟩).mpr haℓ, (hdeg _ hℓw).trans hℓ'.2⟩⟩
  have hHL : HasAtLeastFourLeafNeighbors H := hasAtLeastFourLeafNeighbors_iff.mpr fun a ha ↦ by
    have haw : a ≠ w := fun h ↦ by rw [h, hw1] at ha; omega
    rw [ncard_leafNeighbors_eq_card_filter]
    have hc := Fintype.card_le_of_injective (liftFn a haw)
      fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) h)
    rw [Fintype.card_coe, Fintype.card_coe] at hc
    have := hasAtLeastFourLeafNeighbors_iff.mp hL a.1 ((hdeg a haw).symm.trans ha)
    rw [ncard_leafNeighbors_eq_card_filter] at this
    exact this.trans hc
  have h5 : 5 ≤ (H.leafNeighbors u).ncard := by
    rw [ncard_leafNeighbors_eq_card_filter]
    have hnw : ∀ ℓ : (T.neighborFinset u.1).filter (fun z ↦ T.degree z = 1),
        (liftFn u huw ℓ).1 ≠ w := fun ℓ h ↦
      hwT (congrArg Subtype.val h ▸ (Finset.mem_filter.mp ℓ.2).2)
    have hc := Fintype.card_le_of_injective ((fun
      | none => ⟨w, Finset.mem_filter.mpr ⟨(H.mem_neighborFinset u w).mpr hwu.symm, hw1⟩⟩
      | some ℓ => liftFn u huw ℓ) :
        Option ((T.neighborFinset u.1).filter (fun z ↦ T.degree z = 1)) →
        (H.neighborFinset u).filter (fun z ↦ H.degree z = 1))
      (fun | none, none, _ => rfl | some _, some _, h => congrArg some
             (Subtype.ext (congrArg (fun x ↦ x.1.1) h))
           | none, some ℓ, h => absurd (congrArg Subtype.val h).symm (hnw ℓ)
           | some ℓ, none, h => absurd (congrArg Subtype.val h) (hnw ℓ))
    have := hasAtLeastFourLeafNeighbors_iff.mp hL u.1 hu6
    rw [ncard_leafNeighbors_eq_card_filter] at this
    rw [Fintype.card_option, Fintype.card_coe, Fintype.card_coe] at hc; omega
  obtain ⟨_, h7, _⟩ := hH6.penalty_eq_zero_params hP
  obtain ⟨e, hew, heu⟩ := exists_iso_tt1Opt_oriented (show 1 ≤ (Fintype.card B - 1) / 6 by omega)
    (by omega) hH6 hP hHL hw1 hHu6 hwu h5; exact ⟨_, by omega, e, hew, heu⟩
private lemma branch_degTwo_iso_tt1Opt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hL : HasAtLeastFourLeafNeighbors T) {s w : V}
    (hs : ∀ x, T.degree x = 3 ↔ x = s) (hadj_ne : ∀ a b, a ≠ s → b ≠ s → T.Adj a b →
      Deg16Or26 (T.degree a) (T.degree b)) (hsw : T.Adj s w) (hw2 : T.degree w = 2) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (e : T.induce {x | inBranch T s w x} ≃g tt1Opt m),
      e ⟨w, Reachable.refl _⟩ = tt1PathVert m 1 ⟨by omega, by omega⟩ := by classical
  let B := {x : V | inBranch T s w x}; let w' : B := ⟨w, Reachable.refl _⟩
  have hw1 : (T.induce B).degree w' = 1 := by
    rw [degree_induce_inBranch hT.isTree hsw]; simp [w', hw2]
  obtain ⟨u, hwu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hw1
  have hns : ∀ z : B, z.1 ≠ s := fun z h ↦
    not_inBranch_root hT.isTree hsw (by have hz : inBranch T s w z.1 := z.2; rwa [h] at hz)
  have hu6 : T.degree u.1 = 6 := by
    rcases hadj_ne w u.1 hsw.ne.symm (hns u) hwu with h | h | h | h <;> first | exact h.2 | omega
  obtain ⟨m, hm, e, hew, _⟩ := oriented_iso_of_leaf_branch hT hL B
    (isTree_induce_inBranch hT.isTree s w) hw1 hwu hu6 (by rw [hw2]; omega)
    (fun a ha ↦ (degree_induce_inBranch hT.isTree hsw a).trans
      (ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) ha))
    (fun a b hab _ _ ↦ hadj_ne a.1 b.1 (hns a) (hns b) hab)
    (fun a _ ℓ hℓ ↦ by
      have hm := SimpleGraph.mem_leafNeighbors_iff.mp hℓ
      rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hm
      exact inBranch_of_adj hT.isTree hsw a.2
        (fun h ↦ by have := hm.2; rw [h, (hs s).mpr rfl] at this; omega) hm.1)
  exact ⟨m, hm, e, hew⟩
private lemma branch_degSix_iso_tt1Opt {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T) (hL : HasAtLeastFourLeafNeighbors T)
    {s u₀ w₁ w₂ : V} (hs : ∀ x, T.degree x = 3 ↔ x = s) (hadj_ne : ∀ a b, a ≠ s → b ≠ s →
      T.Adj a b → Deg16Or26 (T.degree a) (T.degree b)) (hsu : T.Adj s u₀) (hu6 : T.degree u₀ = 6)
    (hsw₁ : T.Adj s w₁) (hsw₂ : T.Adj s w₂) (huw₁ : u₀ ≠ w₁) (huw₂ : u₀ ≠ w₂)
    (hs_nbr : ∀ x, T.Adj s x ↔ x = u₀ ∨ x = w₁ ∨ x = w₂) :
    ∃ (k₀ : ℕ) (_ : 1 ≤ k₀) (e : T.induce {x | x = s ∨ inBranch T s u₀ x} ≃g tt1Opt k₀),
      e ⟨s, Or.inl rfl⟩ = tt1PathVert k₀ (2 * k₀ + 1) ⟨by omega, by omega⟩ ∧
      e ⟨u₀, Or.inr (.refl _)⟩ = tt1PathVert k₀ (2 * k₀) ⟨by omega, by omega⟩ := by classical
  let B0p := {x : V | x = s ∨ inBranch T s u₀ x}; let G := T.induce B0p
  let s' : B0p := ⟨s, Or.inl rfl⟩; let u₀' : B0p := ⟨u₀, Or.inr (Reachable.refl _)⟩
  have : Nonempty B0p := ⟨s'⟩; have hGtree : G.IsTree := ⟨⟨fun a b ↦ by
    suffices h0 : ∀ z : B0p, G.Reachable u₀' z from (h0 a).symm.trans (h0 b)
    rintro ⟨z, rfl | hz⟩
    · exact Adj.reachable (G := G) (u := u₀') (v := ⟨z, Or.inl rfl⟩) hsu.symm
    · exact reach_map (fun p : {x | inBranch T s u₀ x} ↦ ⟨p.1, Or.inr p.2⟩) (fun h ↦
        Adj.reachable (G := G) h) ((isTree_induce_inBranch hT.isTree s u₀).connected
          ⟨u₀, Reachable.refl _⟩ ⟨z, hz⟩).some⟩, hT.isTree.isAcyclic.induce B0p⟩
  have hs1 : G.degree s' = 1 := by
    rw [← card_neighborFinset_eq_degree, show G.neighborFinset s' = {u₀'} from by
      ext ⟨z, hz⟩; simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hsu⟩
      rcases hz with rfl | hz; · exact absurd h (T.loopless.irrefl _)
      rcases (hs_nbr z).mp h with rfl | rfl | rfl <;>
        [rfl; exact absurd (inBranch_unique hT.isTree hsu hsw₁ hz (Reachable.refl _)) huw₁;
         exact absurd (inBranch_unique hT.isTree hsu hsw₂ hz (Reachable.refl _)) huw₂],
      Finset.card_singleton]
  have hdeg : ∀ a : B0p, a ≠ s' → G.degree a = T.degree a.1 := fun a ha ↦ by
    have ha' := a.2.resolve_left fun h ↦ ha (Subtype.ext h)
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun b _ ↦ b.1) (fun _ hb ↦ (T.mem_neighborFinset a.1 _).mpr
      ((G.mem_neighborFinset a _).mp hb)) (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦
        let hza := (T.mem_neighborFinset a.1 z).mp hz
        ⟨⟨z, if hzs : z = s then Or.inl hzs else Or.inr (inBranch_of_adj hT.isTree hsu ha' hzs
          hza)⟩, (G.mem_neighborFinset a _).mpr hza, rfl⟩
  obtain ⟨k₀, hk₀, e, hes, heu⟩ := oriented_iso_of_leaf_branch hT hL B0p hGtree hs1
    (show G.Adj s' u₀' from hsu) hu6 (by rw [(hs s).mpr rfl]; omega) hdeg
    (fun a b hab has hbs ↦ hadj_ne a.1 b.1 (fun h ↦ has (Subtype.ext h))
      (fun h ↦ hbs (Subtype.ext h)) hab)
    (fun a has ℓ hℓ ↦ by
      have hm := SimpleGraph.mem_leafNeighbors_iff.mp hℓ
      rw [SimpleGraph.isLeaf_iff_degree_eq_one] at hm
      exact Or.inr (inBranch_of_adj hT.isTree hsu (a.2.resolve_left fun h ↦ has (Subtype.ext h))
        (fun h ↦ by have := hm.2; rw [h, (hs s).mpr rfl] at this; omega) hm.1))
  exact ⟨k₀, hk₀, e.trans (tt1OptReverseIso k₀),
    by rw [RelIso.trans_apply, hes, tt1OptReverseIso_tt1PathVert, tt1PathVert_inj]; omega,
    by rw [RelIso.trans_apply, heu, tt1OptReverseIso_tt1PathVert, tt1PathVert_inj]; omega⟩

/-- Sharp reverse characterization of $TT^3_{(ii)}(k)$ for all
$k \ge 3$. -/
theorem isMaxDegSixTree_exceptionalPatternE1_and_four_leaves_iff_inTT3iiOpt {k : ℕ} (hk : 3 ≤ k)
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ IsExceptionalPatternE1 T ∧
      HasAtLeastFourLeafNeighbors T) ↔ InTT3iiOpt k T := by
  refine ⟨?_, fun h ↦ h.forward_exceptionalPatternE1.2⟩; rintro ⟨hcard, hT, hE, hL⟩
  obtain ⟨s, u₀, w₁, w₂, hs_iff, hadj_ne, hsu, hu6, hsw₁, hw₁, hsw₂, hw₂, huw₁, huw₂, hwne,
    hs_nbr⟩ := extract_e1_center hT hE
  obtain ⟨k₀, hk₀, e₀, he₀_s, he₀_u₀⟩ :=
    branch_degSix_iso_tt1Opt hT hL hs_iff hadj_ne hsu hu6 hsw₁ hsw₂ huw₁ huw₂ hs_nbr
  obtain ⟨k₁, hk₁, e₁, he₁_w₁⟩ := branch_degTwo_iso_tt1Opt hT hL hs_iff hadj_ne hsw₁ hw₁
  obtain ⟨k₂, hk₂, e₂, he₂_w₂⟩ := branch_degTwo_iso_tt1Opt hT hL hs_iff hadj_ne hsw₂ hw₂
  exact iso_tt3iiGraph_of_three_pieces hk hk₀ hk₁ hk₂ hcard hT.isTree hsu hsw₁ hsw₂ huw₁ huw₂ hwne
    hs_nbr e₀ he₀_s he₀_u₀ e₁ he₁_w₁ e₂ he₂_w₂

/-- Variant of `isMaxDegSixTree_exceptionalPatternE1_and_four_leaves_iff_inTT3iiOpt` phrased with
`IsFamily40ii T`. -/
theorem isMaxDegSixTree_isFamily40ii_and_four_leaves_iff_inTT3iiOpt {k : ℕ} (hk : 3 ≤ k)
    {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ IsFamily40ii T ∧
      HasAtLeastFourLeafNeighbors T) ↔ InTT3iiOpt k T :=
  ⟨fun ⟨hc, hT, hF, hL⟩ ↦
      (isMaxDegSixTree_exceptionalPatternE1_and_four_leaves_iff_inTT3iiOpt hk).mp
        ⟨hc, hT, (isFamily40ii_iff.mp hF).2, hL⟩,
    fun h ↦ let ⟨_, hc, hT, hE, hL⟩ := h.forward_exceptionalPatternE1
      ⟨hc, hT, isFamily40ii_iff.mpr ⟨hE.card_mod_six_eq hT, hE⟩, hL⟩⟩

end BranchDecomp

/-! ### 4. Unconditional Characterization for $3 \le k \le 4$ ($n \in \{21, 27\}$) -/

section LeFour

private lemma exists_degSix_in_inBranch {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : IsMaxDegSixTree T)
    (hleaf : ∀ x y : V, T.Adj x y → T.degree x = 1 → T.degree y = 6) {r y : V} (hry : T.Adj r y)
    (hy1 : T.degree y ≠ 1) : ∃ u : V, u ≠ r ∧ T.degree u = 6 ∧ inBranch T r y u := by classical
  let B := {x : V | inBranch T r y x}; let y' : B := ⟨y, Reachable.refl _⟩
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < #((T.induce B).neighborFinset y') by
    rw [card_neighborFinset_eq_degree, degree_induce_inBranch hT.isTree hry,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; have := (hT.degree_mem_Icc y).1; omega)
  have : Nontrivial B := ⟨y', z, (((T.induce B).mem_neighborFinset y' z).mp hz).ne⟩
  obtain ⟨a, b, hab, ha, hb⟩ := (isTree_induce_inBranch hT.isTree r y).exists_ne_and_degree_eq_one
  obtain ⟨ℓ, hℓy, hℓ1⟩ : ∃ ℓ : B, ℓ ≠ y' ∧ (T.induce B).degree ℓ = 1 :=
    if hay : a = y' then ⟨b, fun hby ↦ hab (hay.trans hby.symm), hb⟩ else ⟨a, hay, ha⟩
  obtain ⟨u, hℓu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ1
  exact ⟨u.1, fun h ↦ not_inBranch_root hT.isTree hry
    (by have hu : inBranch T r y u.1 := u.2; rwa [h] at hu), hleaf ℓ.1 u.1 hℓu
    (by rw [← hℓ1, degree_induce_inBranch hT.isTree hry ℓ,
      ite_eq_right_iff.mpr fun h' ↦ absurd (Subtype.ext h') hℓy]), u.2⟩
private lemma inBranch_trans_of_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v r₀ s a d : V} (hvr : T.Adj v r₀) (hsa : T.Adj s a) (hs_in : inBranch T v r₀ s)
    (hnv : ¬inBranch T s a v) (had : inBranch T s a d) : inBranch T v r₀ d := by classical
  obtain ⟨q, _⟩ := had.exists_isPath; exact hs_in.trans ((Adj.reachable (adj_deleteEdges_of_ne
    (fun (h : s = v) ↦ not_inBranch_root hT hvr (h ▸ hs_in))
    (fun (h : a = v) ↦ hnv (h ▸ Reachable.refl _)) hsa)).trans
    (reachable_deleteEdges_of_not_mem_support (w := r₀) (q.map (Hom.ofLE (deleteEdges_le _)))
      (by simpa [Walk.support_map] using fun hvq ↦ hnv ⟨q.takeUntil v hvq⟩)))

/-- For any tree $T \in \mathcal{T}_n^{(6)}$ satisfying `(E1)` and $n_6(T) \le 4$, every
degree-$6$ vertex has at least $4$ leaf neighbors. -/
theorem hasAtLeastFourLeafNeighbors_of_exceptionalPatternE1_degSix_le_four {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : IsMaxDegSixTree T)
    (hE : IsExceptionalPatternE1 T) (hn6 : T.degreeCount 6 ≤ 4) :
    HasAtLeastFourLeafNeighbors T := by classical
  obtain ⟨s, _, _, _, hs_iff, hadj_ne, _, _, _, _, _, _, _, _, _, hs_nbr⟩ :=
    extract_e1_center hT hE
  have hleaf : ∀ x y : V, T.Adj x y → T.degree x = 1 → T.degree y = 6 := fun x y hxy hx ↦ by
    rcases hadj_ne x y (fun h ↦ by rw [h, (hs_iff s).mpr rfl] at hx; omega)
      (fun h ↦ by rcases (hs_nbr x).mp (h ▸ hxy.symm) with rfl | rfl | rfl <;> omega) hxy
      with h | h | h | h <;> first | exact h.2 | omega
  rw [hasAtLeastFourLeafNeighbors_iff]; intro v hv
  let nonLeaf : Finset V := (T.neighborFinset v).filter fun w ↦ T.degree w ≠ 1
  suffices hle : #nonLeaf ≤ 2 by
    have hpart : (T.leafNeighbors v).ncard + #nonLeaf = 6 := by
      rw [ncard_leafNeighbors_eq_card_filter, Finset.card_filter_add_card_filter_not,
        card_neighborFinset_eq_degree, hv]
    omega
  have hvs : v ≠ s := fun h ↦ by rw [h, (hs_iff s).mpr rfl] at hv; omega
  obtain ⟨r₀, hvr₀, hr₀s⟩ := inBranch_exists hT.isTree hvs.symm
  obtain ⟨a₀, hsa₀, ha₀v⟩ := inBranch_exists hT.isTree hvs
  obtain ⟨a₁, a₂, ha₁₂, hset_s⟩ := Finset.card_eq_two.mp
    (show #((T.neighborFinset s).erase a₀) = 2 by rw [Finset.card_erase_of_mem (
      (T.mem_neighborFinset s a₀).mpr hsa₀), card_neighborFinset_eq_degree, (hs_iff s).mpr rfl])
  have hm : ∀ {a}, a ∈ ({a₁, a₂} : Finset V) → T.Adj s a ∧ a ≠ a₀ := fun ha ↦
    let h := Finset.mem_erase.mp (hset_s ▸ ha); ⟨(T.mem_neighborFinset s _).mp h.2, h.1⟩
  obtain ⟨hsa₁, ha₁₀⟩ := hm (a := a₁) (by simp); obtain ⟨hsa₂, ha₂₀⟩ := hm (a := a₂) (by simp)
  have hbr_s : ∀ {a}, T.Adj s a → a ≠ a₀ →
      ∃ d, T.degree d = 6 ∧ inBranch T s a d ∧ inBranch T v r₀ d := fun hsa ha0 ↦ by
    obtain ⟨d, _, hd6, hd_br⟩ := exists_degSix_in_inBranch hT hleaf hsa fun h ↦ by
      have := hleaf _ s hsa.symm h; rw [(hs_iff s).mpr rfl] at this; omega
    exact ⟨d, hd6, hd_br, inBranch_trans_of_ne hT.isTree hvr₀ hsa hr₀s
      (fun h ↦ ha0 (inBranch_unique hT.isTree hsa hsa₀ h ha₀v)) hd_br⟩
  obtain ⟨d₁, hd₁6, hd₁_s, hd₁_r₀⟩ := hbr_s hsa₁ ha₁₀
  obtain ⟨d₂, hd₂6, hd₂_s, hd₂_r₀⟩ := hbr_s hsa₂ ha₂₀
  have hd₁₂ : d₁ ≠ d₂ := fun h ↦ ha₁₂ (inBranch_unique hT.isTree hsa₁ hsa₂ hd₁_s (h ▸ hd₂_s))
  have hwr : ∀ w : nonLeaf.erase r₀, T.Adj v w.1 ∧ w.1 ≠ r₀ := fun w ↦
    ⟨(T.mem_neighborFinset v w.1).mp (Finset.mem_filter.mp (Finset.mem_erase.mp w.2).2).1,
      (Finset.mem_erase.mp w.2).1⟩
  have hex : ∀ w : nonLeaf.erase r₀, ∃ u : V, T.degree u = 6 ∧ inBranch T v w.1 u := fun w ↦ by
    obtain ⟨u, _, hu6, hwu⟩ := exists_degSix_in_inBranch hT hleaf (hwr w).1
      (Finset.mem_filter.mp (Finset.mem_erase.mp w.2).2).2; exact ⟨u, hu6, hwu⟩
  choose f hf6 hf_br using hex
  let emb : (Unit ⊕ Unit ⊕ Unit) ⊕ nonLeaf.erase r₀ → {u : V // T.degree u = 6}
    | .inl (.inl ()) => ⟨v, hv⟩ | .inl (.inr (.inl ())) => ⟨d₁, hd₁6⟩
    | .inl (.inr (.inr ())) => ⟨d₂, hd₂6⟩ | .inr w => ⟨f w, hf6 w⟩
  have hemb_inj : Function.Injective emb := by
    have hv0 : ∀ {y u}, T.Adj v y → inBranch T v y u → u ≠ v := fun hvy hyu h ↦
      not_inBranch_root hT.isTree hvy (h ▸ hyu)
    have hr0 : ∀ (w : nonLeaf.erase r₀) {d}, inBranch T v r₀ d → d ≠ f w := fun w {d} hd heq ↦
      (hwr w).2 (inBranch_unique hT.isTree (hwr w).1 hvr₀ (heq ▸ hf_br w) hd)
    rintro ((⟨⟩ | ⟨⟩ | ⟨⟩) | w₁) ((⟨⟩ | ⟨⟩ | ⟨⟩) | w₂) h <;>
      simp only [emb, Subtype.mk.injEq] at h
    all_goals first
      | rfl | exact absurd h hd₁₂ | exact absurd h hd₁₂.symm
      | exact absurd h (hv0 hvr₀ hd₁_r₀) | exact absurd h.symm (hv0 hvr₀ hd₁_r₀)
      | exact absurd h (hv0 hvr₀ hd₂_r₀) | exact absurd h.symm (hv0 hvr₀ hd₂_r₀)
      | exact absurd h (hr0 _ hd₁_r₀) | exact absurd h.symm (hr0 _ hd₁_r₀)
      | exact absurd h (hr0 _ hd₂_r₀) | exact absurd h.symm (hr0 _ hd₂_r₀)
      | exact absurd h (hv0 (hwr _).1 (hf_br _)) | exact absurd h.symm (hv0 (hwr _).1 (hf_br _))
      | exact congrArg Sum.inr (Subtype.ext (inBranch_unique hT.isTree
          (hwr _).1 (hwr _).1 (hf_br _) (h ▸ hf_br _)))
  have hc := Fintype.card_le_of_injective emb hemb_inj
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_coe, Fintype.card_subtype, ← SimpleGraph.degreeCount_def] at hc
  have := Finset.pred_card_le_card_erase (s := nonLeaf) (a := r₀); omega

/-- Unconditional reverse characterization of $TT^3_{(ii)}(k)$ for $3 \le k \le 4$
($n \in \{21, 27\}$). -/
theorem isMaxDegSixTree_exceptionalPatternE1_iff_inTT3iiOpt_of_le_four {k : ℕ} (hk3 : 3 ≤ k)
    (hk4 : k ≤ 4) {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ IsExceptionalPatternE1 T) ↔ InTT3iiOpt k T :=
  ⟨fun ⟨hc, hT, hE⟩ ↦ (isMaxDegSixTree_exceptionalPatternE1_and_four_leaves_iff_inTT3iiOpt hk3).mp
      ⟨hc, hT, hE, hasAtLeastFourLeafNeighbors_of_exceptionalPatternE1_degSix_le_four hT hE
        (by have h := (hE.degreeCount_one_two_six_eq hT).2.2; rw [hc] at h; omega)⟩,
    fun h ↦ let hf := h.forward_exceptionalPatternE1; ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1⟩⟩

/-- Variant of `isMaxDegSixTree_exceptionalPatternE1_iff_inTT3iiOpt_of_le_four` phrased with
`IsFamily40ii T`. -/
theorem isMaxDegSixTree_isFamily40ii_iff_inTT3iiOpt_of_le_four {k : ℕ} (hk3 : 3 ≤ k)
    (hk4 : k ≤ 4) {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj] :
    (Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ IsFamily40ii T) ↔ InTT3iiOpt k T :=
  ⟨fun ⟨hc, hT, hF⟩ ↦ (isMaxDegSixTree_exceptionalPatternE1_iff_inTT3iiOpt_of_le_four hk3 hk4).mp
      ⟨hc, hT, (isFamily40ii_iff.mp hF).2⟩,
    fun h ↦ let ⟨_, hc, hT, hE, _⟩ := h.forward_exceptionalPatternE1
      ⟨hc, hT, isFamily40ii_iff.mpr ⟨hE.card_mod_six_eq hT, hE⟩⟩⟩

end LeFour

end Papers.arxiv_2602_01262
