module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungSpec
import Mathlib.Tactic.Linarith

/-!
# Exact Weak Superbubble Correspondence for Compact Sung DAGs

Proves the unconditional soundness (`isWeakSuperbubble_of_sungDAG`) and conditional completeness
(`sungDAG_isWeakSuperbubble_of`) of the `(k + 3)`-vertex Sung DAG `D` for any strongly connected
component `C` and root `rLoc : Fin C.length`. In particular, weak superbubbles of `D` correspond
1:1 with intra-`C` weak superbubbles of `G` whenever `C[rLoc]` is not a strict interior vertex of
any intra-`C` weak superbubble (including every boundary vertex of a non-isolated SCC and every
witness vertex of an isolated SCC).

## Main results

* `Papers.«arxiv-2605.13074».isWeakSuperbubbleAB_of_sungDAG`: unconditional AB soundness of `D`.
* `Papers.«arxiv-2605.13074».sungDAG_isWeakSuperbubbleAB_of`: conditional AB completeness of `D`.
* `Papers.«arxiv-2605.13074».isWeakSuperbubble_of_sungDAG`: unconditional weak-superbubble
  soundness of `D`.
* `Papers.«arxiv-2605.13074».sungDAG_isWeakSuperbubble_of`,
  `Papers.«arxiv-2605.13074».isWeakSuperbubble_sungDAG_iff_of_not_interior`,
  `Papers.«arxiv-2605.13074».isWeakSuperbubble_sungDAG_iff`: exact 1:1 weak superbubble
  correspondence for witness-rooted and boundary-rooted Sung DAGs.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS
open scoped List

private theorem nodup_getElem_inj' {α : Type*} {l : List α} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j :=
  congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-- **Unconditional AB soundness of the Sung DAG:** for any SCC `C` and any root
`rLoc : Fin C.length`, every AB weak superbubble `(s, sungExit t)` in `D` projects to an AB weak
superbubble `(C[s], C[t])` in `G` for which `C[rLoc]` is not a strict interior vertex. -/
theorem isWeakSuperbubbleAB_of_sungDAG {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (habD : IsWeakSuperbubbleSimplifiedAB (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)) :
    IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t] ∧
    (C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
      rLoc = s ∨ rLoc = t) := by
  have hn := hD.n_eq
  have hpos := posC_props hC_nd hC_scc rLoc hind
  let s' : Fin D.n := ⟨s.val, by omega⟩
  let t' : Fin D.n := sungExit hD.n_eq rLoc t
  let BD := weakSuperbubbleComponent (toDigraph D) s' t'
  let BG := weakSuperbubbleComponent (toDigraph G) C[s] C[t]
  have hneG : C[s] ≠ C[t] := fun h => hne (List.nodup_iff_injective_getElem.mp hC_nd h)
  have ht'_val : (t = rLoc → t'.val = C.length) ∧ (t ≠ rLoc → t'.val = t.val) :=
    ⟨fun h => by simp [t', sungExit_eq, h], fun h => by simp [t', sungExit_eq, h]⟩
  obtain ⟨p₀, hp₀⟩ := habD.2.1
  have hq₀ := (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp₀).2.2
  have hBD_dom : ∀ u ∈ BD.verts, u.val < C.length ∨ (t = rLoc ∧ u.val = C.length) := by
    rintro u (rfl | rfl | ⟨p, hp, hup⟩)
    · exact Or.inl s.isLt
    · by_cases htr : t = rLoc
      · exact Or.inr ⟨htr, ht'_val.1 htr⟩
      · exact Or.inl (by rw [ht'_val.2 htr]; exact t.isLt)
    · exact (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).1 u hup
  have hr_not_BD : t = rLoc → (⟨rLoc.val, by omega⟩ : Fin D.n) ∉ BD.verts := by
    intro htr hr
    rcases hr with h | h | ⟨p, hp, hrp⟩
    · exact hne ((Fin.ext (congrArg (Fin.val (n := D.n)) h) : rLoc = s).symm.trans htr.symm)
    · have hv := congrArg (Fin.val (n := D.n)) h; rw [ht'_val.1 htr] at hv; dsimp only at hv; omega
    · exact (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).2.1 htr hrp
  have hr_bd_BD : (⟨rLoc.val, by omega⟩ : Fin D.n) ∈ BD.verts → rLoc = s := by
    intro hr
    have hphi_s : sungPhi rLoc adjC s' = (dfs adjC C.length [rLoc]).finished.idxOf s + 1 := by
      simp [sungPhi_eq, s', s.isLt]
    have hphi_r : sungPhi rLoc adjC (⟨rLoc.val, by omega⟩ : Fin D.n) = 1 := by
      simp [sungPhi_eq, rLoc.isLt, hpos.2.2.2.2.2]
    rcases hr with h | h | ⟨p, hp, hrp⟩
    · exact Fin.ext (congrArg (Fin.val (n := D.n)) h)
    · exfalso
      by_cases htr : t = rLoc
      · have hv := congrArg (Fin.val (n := D.n)) h
        rw [ht'_val.1 htr] at hv; dsimp only at hv; omega
      · have hv := (congrArg (Fin.val (n := D.n)) h).trans (ht'_val.2 htr)
        exact htr (Fin.ext hv.symm)
    · obtain ⟨p1, _, hp1, _, _⟩ := split_isDiwalk_at_mem hp.2 hrp
      have hle := sungPhi_mono hC_nd hC_scc rLoc hind hD (reflTransGen_of_isDiwalk hp1)
      rw [hphi_s, hphi_r] at hle
      exact (hpos.2.2.2.2.1 s rLoc (by have := hpos.2.2.2.2.2; omega)).symm
  -- Map any vertex `a : Fin C.length` to its unique slot in `BD`.
  let enc : Fin C.length → Fin D.n := fun a =>
    if t = rLoc ∧ a = rLoc then ⟨C.length, by omega⟩ else ⟨a.val, by omega⟩
  have henc_s : enc s = s' := by
    have hns : ¬(t = rLoc ∧ s = rLoc) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    simp only [enc, s', hns, ↓reduceIte]
  have henc_t : enc t = t' := by
    simp only [enc, t', sungExit_eq]; by_cases htr : t = rLoc <;> simp [htr]
  have hdec_enc : ∀ a : Fin C.length, sungDecode rLoc (enc a) = a := by
    intro a; simp only [enc, sungDecode_eq]; split_ifs with h1 h2 h3
    · dsimp only at h2; omega
    · exact h1.2.symm
    · rfl
    · dsimp only at h3; omega
  -- Every simple `C[s]`–`C[t]` dipath `q` in `G` maps into `BD.Adj` via `enc`.
  have hGpath_BD : ∀ q, (toDigraph G).IsDipath C[s] C[t] q →
      (∀ x ∈ q, x ∈ C) ∧
      ∀ i (hi : i + 1 < q.length),
        ∀ (ha : Fin C.length) (hb : Fin C.length),
          C[ha] = q[i]'(by omega) → C[hb] = q[i + 1]'hi → BD.Adj (enc ha) (enc hb) := by
    intro q hq
    have hgo : ∀ (k : ℕ) (hk : k < q.length) (a : Fin C.length), C[a] = q[k]'hk →
        enc a ∈ BD.verts → ∀ hk1 : k + 1 < q.length,
        ∃ b : Fin C.length, C[b] = q[k + 1]'hk1 ∧ BD.Adj (enc a) (enc b) := by
      intro k hk a ha haBD hk1
      have hne_at : a ≠ t := by
        intro hat; subst hat
        have hneq : q ≠ [] := by intro h; simp [h] at hk
        have hgl := hq.2.2.1
        rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
        have := nodup_getElem_inj' hq.1 hk (by omega)
          (ha.symm.trans (Option.some.inj hgl).symm)
        omega
      have hne_enc : enc a ≠ t' := fun h =>
        hne_at (by rw [← hdec_enc a, h, ← henc_t, hdec_enc])
      have ha_lt : (enc a).val = a.val := by
        have hna : ¬(t = rLoc ∧ a = rLoc) := by rintro ⟨rfl, rfl⟩; exact hne_at rfl
        simp only [enc, hna, ↓reduceIte]
      have hstepG : Edge G.adj C[a] (q[k + 1]'hk1) := by
        rw [ha]; exact List.isChain_iff_getElem.mp hq.2.2.2 k hk1
      by_cases hbC : q[k + 1]'hk1 ∈ C
      · obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hbC
        let b : Fin C.length := ⟨j, hj⟩
        have hstepC : Edge adjC a b := (hind a b).mpr (by simpa [b, hjb] using hstepG)
        by_cases hlt : (dfs adjC C.length [rLoc]).finished.idxOf a <
            (dfs adjC C.length [rLoc]).finished.idxOf b
        · have hbr : b ≠ rLoc := fun h => by
            have := hpos.2.2.2.2.2; rw [h, this] at hlt; omega
          have hbe : (enc b).val = b.val := by
            have hnb : ¬(t = rLoc ∧ b = rLoc) := by rintro ⟨_, h⟩; exact hbr h
            simp only [enc, hnb, ↓reduceIte]
          have hD_ab : Edge D.adj (enc a) (enc b) :=
            (hD.adj_iff _ _).mpr (Or.inl ⟨a, b, hstepC, hlt, ha_lt, hbe⟩)
          refine ⟨b, hjb, ?_⟩
          by_contra hnot
          exact hne_enc ((habD.2.2.1 _ _ hD_ab hnot).1 haBD)
        · by_cases hbr : b = rLoc
          · have hstepR : Edge adjC a rLoc := hbr ▸ hstepC
            have hD_ar2 : Edge D.adj (enc a) ⟨C.length, by omega⟩ :=
              (hD.adj_iff _ _).mpr (Or.inr (Or.inl ⟨a, hstepR, ha_lt, rfl⟩))
            have hBD_ar2 : BD.Adj (enc a) ⟨C.length, by omega⟩ := by
              by_contra hnot
              exact hne_enc ((habD.2.2.1 _ _ hD_ar2 hnot).1 haBD)
            have hr2_in : (⟨C.length, by omega⟩ : Fin D.n) ∈ BD.verts := BD.right_mem hBD_ar2
            have htr : t = rLoc := by
              rcases hBD_dom _ hr2_in with h | ⟨h, _⟩
              · dsimp only at h; omega
              · exact h
            have henc_r : enc rLoc = ⟨C.length, by omega⟩ := by
              simp only [enc, htr, and_self, ↓reduceIte]
            exact ⟨rLoc, hbr ▸ hjb, henc_r.symm ▸ hBD_ar2⟩
          · exfalso
            have hD_aext : Edge D.adj (enc a) ⟨C.length + 2, by omega⟩ :=
              (hD.adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl
                ⟨a, b, hstepC, by dsimp only; omega, hbr, Or.inl ⟨ha_lt, rfl⟩⟩)))
            have hnot : ¬BD.Adj (enc a) ⟨C.length + 2, by omega⟩ := fun hB => by
              rcases hBD_dom _ (BD.right_mem hB) with h | ⟨_, h⟩ <;>
                (dsimp only at h; omega)
            exact hne_enc ((habD.2.2.1 _ _ hD_aext hnot).1 haBD)
      · exfalso
        have hD_aext : Edge D.adj (enc a) ⟨C.length + 2, by omega⟩ :=
          (hD.adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨a, ⟨q[k + 1]'hk1, hbC, hstepG⟩, rfl, Or.inl ha_lt⟩))))
        have hnot : ¬BD.Adj (enc a) ⟨C.length + 2, by omega⟩ := fun hB => by
          rcases hBD_dom _ (BD.right_mem hB) with h | ⟨_, h⟩ <;>
            (dsimp only at h; omega)
        exact hne_enc ((habD.2.2.1 _ _ hD_aext hnot).1 haBD)
    have hstep_all : ∀ k (hk : k < q.length),
        (∃ a : Fin C.length, C[a] = q[k]'hk ∧ enc a ∈ BD.verts) ∧
        ∀ hk1 : k + 1 < q.length,
          ∃ a b : Fin C.length, C[a] = q[k]'hk ∧ C[b] = q[k + 1]'hk1 ∧
            BD.Adj (enc a) (enc b) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hq0 : C[s] = q[0]'hk := by
          cases q with
          | nil => simp at hk
          | cons x _ => exact (Option.some.inj hq.2.1).symm
        have hsBD : enc s ∈ BD.verts := henc_s ▸ Or.inl rfl
        refine ⟨⟨s, hq0, hsBD⟩, fun hk1 => ?_⟩
        obtain ⟨b, hb, hB⟩ := hgo 0 hk s hq0 hsBD hk1
        exact ⟨s, b, hq0, hb, hB⟩
      | succ k ih =>
        intro hk
        obtain ⟨a, b, _, hb, hB⟩ := (ih (by omega)).2 hk
        have hbBD : enc b ∈ BD.verts := BD.right_mem hB
        refine ⟨⟨b, hb, hbBD⟩, fun hk1 => ?_⟩
        obtain ⟨c, hc, hBc⟩ := hgo (k + 1) hk b hb hbBD hk1
        exact ⟨b, c, hb, hc, hBc⟩
    refine ⟨fun x hx => ?_, fun i hi ha hb hha hhb => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨a, ha, _⟩ := (hstep_all k hk).1
      rw [← ha]; exact List.getElem_mem a.isLt
    · obtain ⟨a', b', ha', hb', hB⟩ := (hstep_all i (by omega)).2 hi
      have ha_eq : ha = a' := List.nodup_iff_injective_getElem.mp hC_nd (hha.trans ha'.symm)
      have hb_eq : hb = b' := List.nodup_iff_injective_getElem.mp hC_nd (hhb.trans hb'.symm)
      subst ha_eq; subst hb_eq; exact hB
  have hverts_iff : ∀ x : Fin G.n,
      x ∈ BG.verts ↔ ∃ a : Fin C.length, C[a] = x ∧ enc a ∈ BD.verts := by
    intro x
    constructor
    · rintro (rfl | rfl | ⟨q, hq, hxq⟩)
      · exact ⟨s, rfl, henc_s ▸ Or.inl rfl⟩
      · exact ⟨t, rfl, henc_t ▸ Or.inr (Or.inl rfl)⟩
      · have hqC := (hGpath_BD q hq).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxq
        obtain ⟨j, hj, hji⟩ := List.getElem_of_mem (hqC _ (List.getElem_mem hi))
        let a : Fin C.length := ⟨j, hj⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hq0 : q[0]'hi = C[s] := by
            cases q with
            | nil => simp at hi
            | cons y _ => exact Option.some.inj hq.2.1
          exact ⟨s, hq0.symm, henc_s ▸ Or.inl rfl⟩
        · obtain ⟨j0, hj0, hji0⟩ :=
            List.getElem_of_mem (hqC _ (List.getElem_mem (by omega : i - 1 < q.length)))
          have hB := (hGpath_BD q hq).2 (i - 1) (by omega) ⟨j0, hj0⟩ a hji0
            (by simpa [show i - 1 + 1 = i by omega] using hji)
          exact ⟨a, hji, BD.right_mem hB⟩
    · rintro ⟨a, rfl, haBD⟩
      rcases haBD with h | h | ⟨p, hp, hap⟩
      · have heq : a = s := by rw [← hdec_enc a, h, ← henc_s, hdec_enc]
        subst a; exact Or.inl rfl
      · have heq : a = t := by rw [← hdec_enc a, h, ← henc_t, hdec_enc]
        subst a; exact Or.inr (Or.inl rfl)
      · have hq := (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).2.2
        exact Or.inr (Or.inr ⟨_, hq,
          List.mem_map.mpr ⟨enc a, hap, congrArg (fun j : Fin C.length => C[j]) (hdec_enc a)⟩⟩)
  have hadj_iff : ∀ a b : Fin C.length, BG.Adj C[a] C[b] ↔ BD.Adj (enc a) (enc b) := by
    intro a b
    constructor
    · rintro ⟨_, q, hq, hmem⟩
      obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
      exact (hGpath_BD q hq).2 i hi a b h1.symm h2.symm
    · rintro ⟨_, p, hp, hmem⟩
      have hq := (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).2.2
      obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
      have hmem_q : (C[a], C[b]) ∈
          (p.map fun u => C[sungDecode rLoc u]).zip
            (p.map fun u => C[sungDecode rLoc u]).tail := by
        refine mem_zip_tail_iff_exists_getElem.mpr ⟨i, by simp [hi], ?_, ?_⟩
        · simp only [List.getElem_map, h1, hdec_enc]
        · simp only [List.getElem_map, h2, hdec_enc]
      exact ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) _ hmem_q, _, hq, hmem_q⟩
  have hr_bd_G : C[rLoc] ∈ BG.verts → rLoc = s ∨ rLoc = t := by
    intro hrG
    obtain ⟨a, ha, haBD⟩ := (hverts_iff C[rLoc]).mp hrG
    have har : a = rLoc := List.nodup_iff_injective_getElem.mp hC_nd ha
    rw [har] at haBD
    by_cases htr : t = rLoc
    · exact Or.inr htr.symm
    · have henc_r : enc rLoc = ⟨rLoc.val, by omega⟩ := by
        simp only [enc, htr, false_and, ↓reduceIte]
      exact Or.inl (hr_bd_BD (henc_r ▸ haBD))
  refine ⟨⟨hneG, ⟨_, hq₀⟩, ?_, ?_⟩, hr_bd_G⟩
  · -- Separability in `G`
    intro x y hxy hnotB
    constructor
    · intro hxB
      obtain ⟨a, rfl, haBD⟩ := (hverts_iff x).mp hxB
      by_cases ha_eq_t : a = t
      · rw [ha_eq_t]
      · exfalso
        have hne_enc : enc a ≠ t' := fun h =>
          ha_eq_t (by rw [← hdec_enc a, h, ← henc_t, hdec_enc])
        have ha_lt : (enc a).val = a.val := by
          have hna : ¬(t = rLoc ∧ a = rLoc) := by rintro ⟨rfl, rfl⟩; exact ha_eq_t rfl
          simp only [enc, hna, ↓reduceIte]
        by_cases hyC : y ∈ C
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyC
          let b : Fin C.length := ⟨j, hj⟩
          have hstepC : Edge adjC a b := (hind a b).mpr hxy
          have hnotBD : ¬BD.Adj (enc a) (enc b) := fun h => hnotB ((hadj_iff a b).mpr h)
          by_cases hlt : (dfs adjC C.length [rLoc]).finished.idxOf a <
              (dfs adjC C.length [rLoc]).finished.idxOf b
          · have hbr : b ≠ rLoc := fun h => by
              have := hpos.2.2.2.2.2; rw [h, this] at hlt; omega
            have hbe : (enc b).val = b.val := by
              have hnb : ¬(t = rLoc ∧ b = rLoc) := by rintro ⟨_, h⟩; exact hbr h
              simp only [enc, hnb, ↓reduceIte]
            have hD_ab : Edge D.adj (enc a) (enc b) :=
              (hD.adj_iff _ _).mpr (Or.inl ⟨a, b, hstepC, hlt, ha_lt, hbe⟩)
            exact hne_enc ((habD.2.2.1 _ _ hD_ab hnotBD).1 haBD)
          · by_cases hbr : b = rLoc
            · have hstepR : Edge adjC a rLoc := hbr ▸ hstepC
              have hnotBD_r : ¬BD.Adj (enc a) (enc rLoc) := by rwa [← hbr]
              have hD_ar2 : Edge D.adj (enc a) ⟨C.length, by omega⟩ :=
                (hD.adj_iff _ _).mpr (Or.inr (Or.inl ⟨a, hstepR, ha_lt, rfl⟩))
              by_cases htr : t = rLoc
              · have henc_r : enc rLoc = ⟨C.length, by omega⟩ := by
                  simp only [enc, htr, and_self, ↓reduceIte]
                exact hne_enc ((habD.2.2.1 _ _ hD_ar2 (henc_r ▸ hnotBD_r)).1 haBD)
              · have hnotR : ¬BD.Adj (enc a) ⟨C.length, by omega⟩ := fun hB => by
                  rcases hBD_dom _ (BD.right_mem hB) with h | ⟨h, _⟩
                  · dsimp only at h; omega
                  · exact htr h
                exact hne_enc ((habD.2.2.1 _ _ hD_ar2 hnotR).1 haBD)
            · have hD_aext : Edge D.adj (enc a) ⟨C.length + 2, by omega⟩ :=
                (hD.adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl
                  ⟨a, b, hstepC, by dsimp only; omega, hbr, Or.inl ⟨ha_lt, rfl⟩⟩)))
              have hnotE : ¬BD.Adj (enc a) ⟨C.length + 2, by omega⟩ := fun hB => by
                rcases hBD_dom _ (BD.right_mem hB) with h | ⟨_, h⟩ <;>
                  (dsimp only at h; omega)
              exact hne_enc ((habD.2.2.1 _ _ hD_aext hnotE).1 haBD)
        · have hD_aext : Edge D.adj (enc a) ⟨C.length + 2, by omega⟩ :=
            (hD.adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨a, ⟨y, hyC, hxy⟩, rfl, Or.inl ha_lt⟩))))
          have hnotE : ¬BD.Adj (enc a) ⟨C.length + 2, by omega⟩ := fun hB => by
            rcases hBD_dom _ (BD.right_mem hB) with h | ⟨_, h⟩ <;>
              (dsimp only at h; omega)
          exact hne_enc ((habD.2.2.1 _ _ hD_aext hnotE).1 haBD)
    · intro hyB
      obtain ⟨b, rfl, hbBD⟩ := (hverts_iff y).mp hyB
      by_cases hb_eq_s : b = s
      · rw [hb_eq_s]
      · exfalso
        have hne_enc : enc b ≠ s' := fun h =>
          hb_eq_s (by rw [← hdec_enc b, h, ← henc_s, hdec_enc])
        by_cases hxC : x ∈ C
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxC
          let a : Fin C.length := ⟨i, hi⟩
          have hstepC : Edge adjC a b := (hind a b).mpr hxy
          have hnotBD : ¬BD.Adj (enc a) (enc b) := fun h => hnotB ((hadj_iff a b).mpr h)
          by_cases hlt : (dfs adjC C.length [rLoc]).finished.idxOf a <
              (dfs adjC C.length [rLoc]).finished.idxOf b
          · have hbr : b ≠ rLoc := fun h => by
              have := hpos.2.2.2.2.2; rw [h, this] at hlt; omega
            have hbe : (enc b).val = b.val := by
              have hnb : ¬(t = rLoc ∧ b = rLoc) := by rintro ⟨_, h⟩; exact hbr h
              simp only [enc, hnb, ↓reduceIte]
            by_cases hta : t = rLoc ∧ a = rLoc
            · have ha_eq_r : (⟨a.val, by omega⟩ : Fin D.n) = ⟨rLoc.val, by omega⟩ :=
                Fin.ext (congrArg (Fin.val (n := C.length)) hta.2)
              have hD_ab : Edge D.adj ⟨a.val, by omega⟩ (enc b) :=
                (hD.adj_iff _ _).mpr (Or.inl ⟨a, b, hstepC, hlt, rfl, hbe⟩)
              have hnotR : ¬BD.Adj ⟨a.val, by omega⟩ (enc b) := fun hB =>
                hr_not_BD hta.1 (ha_eq_r ▸ BD.left_mem hB)
              exact hne_enc ((habD.2.2.1 _ _ hD_ab hnotR).2 hbBD)
            · have hae : (enc a).val = a.val := by simp only [enc, hta, ↓reduceIte]
              have hD_ab : Edge D.adj (enc a) (enc b) :=
                (hD.adj_iff _ _).mpr (Or.inl ⟨a, b, hstepC, hlt, hae, hbe⟩)
              exact hne_enc ((habD.2.2.1 _ _ hD_ab hnotBD).2 hbBD)
          · by_cases hbr : b = rLoc
            · have hbBD_r : enc rLoc ∈ BD.verts := by rwa [← hbr]
              have hnotBD_r : ¬BD.Adj (enc a) (enc rLoc) := by rwa [← hbr]
              have hne_enc_r : enc rLoc ≠ s' := by rwa [← hbr]
              have htr : t = rLoc := by
                by_contra htr
                have hbe : enc rLoc = ⟨rLoc.val, by omega⟩ := by
                  simp only [enc, htr, false_and, ↓reduceIte]
                exact hb_eq_s (hbr.trans (hr_bd_BD (hbe ▸ hbBD_r)))
              have henc_r : enc rLoc = ⟨C.length, by omega⟩ := by
                simp only [enc, htr, and_self, ↓reduceIte]
              have hstepR : Edge adjC a rLoc := hbr ▸ hstepC
              have hD_ar2 : Edge D.adj ⟨a.val, by omega⟩ (enc rLoc) :=
                (hD.adj_iff _ _).mpr (Or.inr (Or.inl ⟨a, hstepR, rfl, by rw [henc_r]⟩))
              by_cases har : a = rLoc
              · have ha_eq_r : (⟨a.val, by omega⟩ : Fin D.n) = ⟨rLoc.val, by omega⟩ :=
                  Fin.ext (congrArg (Fin.val (n := C.length)) har)
                have hnotR : ¬BD.Adj ⟨a.val, by omega⟩ (enc rLoc) := fun hB =>
                  hr_not_BD htr (ha_eq_r ▸ BD.left_mem hB)
                exact hne_enc_r ((habD.2.2.1 _ _ hD_ar2 hnotR).2 hbBD_r)
              · have hae : enc a = ⟨a.val, by omega⟩ := by
                  have hna : ¬(t = rLoc ∧ a = rLoc) := by rintro ⟨_, h⟩; exact har h
                  simp only [enc, hna, ↓reduceIte]
                exact hne_enc_r ((habD.2.2.1 _ _ hD_ar2 (hae ▸ hnotBD_r)).2 hbBD_r)
            · have hbe : (enc b).val = b.val := by
                have hnb : ¬(t = rLoc ∧ b = rLoc) := by rintro ⟨_, h⟩; exact hbr h
                simp only [enc, hnb, ↓reduceIte]
              have hD_extb : Edge D.adj ⟨C.length + 1, by omega⟩ (enc b) :=
                (hD.adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl
                  ⟨a, b, hstepC, by dsimp only; omega, hbr, Or.inr ⟨rfl, hbe⟩⟩)))
              have hnotE : ¬BD.Adj ⟨C.length + 1, by omega⟩ (enc b) := fun hB => by
                rcases hBD_dom _ (BD.left_mem hB) with h | ⟨_, h⟩ <;>
                  (dsimp only at h; omega)
              exact hne_enc ((habD.2.2.1 _ _ hD_extb hnotE).2 hbBD)
        · have hD_extb : Edge D.adj ⟨C.length + 1, by omega⟩ (enc b) := by
            refine (hD.adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨b, ⟨x, hxC, hxy⟩, rfl, ?_⟩))))
            dsimp only [enc]; split_ifs with h1
            · exact Or.inr ⟨h1.2, rfl⟩
            · exact Or.inl rfl
          have hnotE : ¬BD.Adj ⟨C.length + 1, by omega⟩ (enc b) := fun hB => by
            rcases hBD_dom _ (BD.left_mem hB) with h | ⟨_, h⟩ <;>
              (dsimp only at h; omega)
          exact hne_enc ((habD.2.2.1 _ _ hD_extb hnotE).2 hbBD)
  · -- Acyclicity of `BG`
    intro v c ⟨hc_w, hc_len⟩
    have hv_in : ∀ x ∈ c, x ∈ BG.verts := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      by_cases hi1 : i + 1 < c.length
      · exact BG.left_mem (List.isChain_iff_getElem.mp hc_w.2.2 i hi1)
      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨j, rfl⟩
        exact BG.right_mem (List.isChain_iff_getElem.mp hc_w.2.2 j hi)
    have hcC : ∀ x ∈ c, x ∈ C := fun x hx => by
      obtain ⟨a, rfl, _⟩ := (hverts_iff x).mp (hv_in x hx); exact List.getElem_mem a.isLt
    let mapC : Fin G.n → Fin D.n := fun x =>
      if h : C.idxOf x < C.length then enc ⟨C.idxOf x, h⟩ else ⟨0, by omega⟩
    have hmap_eq : ∀ a : Fin C.length, mapC C[a] = enc a := fun a => by
      have hi : C.idxOf C[a] = a.val := List.Nodup.idxOf_getElem hC_nd a.val a.isLt
      have hlt : C.idxOf C[a] < C.length := by omega
      simp only [mapC, hlt, ↓reduceDIte]
      congr 1; exact Fin.ext hi
    have hchainD : (c.map mapC).IsChain BD.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      obtain ⟨j1, hj1, h1⟩ :=
        List.getElem_of_mem (hcC _ (List.getElem_mem (by omega : i < c.length)))
      obtain ⟨j2, hj2, h2⟩ := List.getElem_of_mem (hcC _ (List.getElem_mem hi))
      let a1 : Fin C.length := ⟨j1, hj1⟩
      let a2 : Fin C.length := ⟨j2, hj2⟩
      have h1' : C[a1] = c[i]'(by omega) := h1
      have h2' : C[a2] = c[i + 1]'hi := h2
      rw [← h1', ← h2', hmap_eq a1, hmap_eq a2]
      exact (hadj_iff a1 a2).mp (by
        have hst : BG.Adj (c[i]'(by omega)) (c[i + 1]'hi) :=
          List.isChain_iff_getElem.mp hc_w.2.2 i hi
        rwa [← h1', ← h2'] at hst)
    exact habD.2.2.2 (mapC v) (c.map mapC)
      ⟨⟨by rw [List.head?_map, hc_w.1]; rfl, by rw [List.getLast?_map, hc_w.2.1]; rfl,
        hchainD⟩, by simp only [List.length_map]; exact hc_len⟩

/-- Helper: outgoing-arc separability in the Sung DAG `D`. -/
private theorem sungDAG_ab_sep_out {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (habG : IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t])
    (hB_in_C : ∀ x ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts, x ∈ C)
    (hno_back : ∀ a b : Fin C.length,
      (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).Adj C[a] C[b] →
      (dfs adjC C.length [rLoc]).finished.idxOf b ≤ (dfs adjC C.length [rLoc]).finished.idxOf a →
      b = rLoc ∧ t = rLoc)
    (enc : Fin C.length → Fin D.n)
    (henc_def : ∀ a, enc a = if t = rLoc ∧ a = rLoc then ⟨C.length, by have := hD.n_eq; omega⟩
      else ⟨a.val, by have := hD.n_eq; omega⟩)
    (hverts_iff : ∀ u : Fin D.n,
      u ∈ (weakSuperbubbleComponent (toDigraph D)
        ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).verts ↔
      ∃ a : Fin C.length, enc a = u ∧
        C[a] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts)
    (hadj_of_BG : ∀ a b : Fin C.length,
      (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).Adj C[a] C[b] →
      (weakSuperbubbleComponent (toDigraph D)
        ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).Adj (enc a) (enc b))
    {u v : Fin D.n} (huv : Edge D.adj u v)
    (hnotBD : ¬(weakSuperbubbleComponent (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).Adj u v)
    (huBD : u ∈ (weakSuperbubbleComponent (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).verts) :
    u = sungExit hD.n_eq rLoc t := by
  have hn := hD.n_eq
  have hpos := posC_props hC_nd hC_scc rLoc hind
  let BG := weakSuperbubbleComponent (toDigraph G) C[s] C[t]
  have henc_val : ∀ a : Fin C.length,
      enc a = ⟨a.val, by omega⟩ ∨ (t = rLoc ∧ a = rLoc ∧ enc a = ⟨C.length, by omega⟩) := by
    intro a; rw [henc_def a]; split_ifs with h
    · exact Or.inr ⟨h.1, h.2, rfl⟩
    · exact Or.inl rfl
  have henc_t_eq : enc t = sungExit hD.n_eq rLoc t := by
    rw [henc_def t]; simp only [sungExit_eq]; by_cases htr : t = rLoc <;> simp [htr]
  have hval_eq : ∀ {a0 a1 : Fin C.length} {u0 : Fin D.n},
      enc a0 = u0 → u0.val = a1.val → a0 = a1 := by
    intro a0 a1 u0 heq hv
    rcases henc_val a0 with h | ⟨_, _, h⟩
    · rw [← heq, h] at hv; exact Fin.ext hv
    · rw [← heq, h] at hv; dsimp only at hv; omega
  obtain ⟨a, ha_enc, haBG⟩ := (hverts_iff u).mp huBD
  have hnot_u_exts : u.val ≠ C.length + 1 := by
    rcases henc_val a with h | ⟨_, _, h⟩ <;> rw [← ha_enc, h] <;> (dsimp only; omega)
  rcases (hD.adj_iff u v).mp huv with
    ⟨a0, b0, hab0, hlt, hu0, hv0⟩ | ⟨a0, har0, hu0, hv0⟩ |
    ⟨a0, b0, hab0, hle, hbr0, ⟨hu0, _⟩ | ⟨hu0, _⟩⟩ |
    ⟨_, _, hu0, _⟩ | ⟨a0, ⟨yext, hyext, hay⟩, _, hu0 | ⟨har0, hu0⟩⟩
  · have ha_eq := hval_eq ha_enc hu0; subst ha_eq
    have hbr0 : b0 ≠ rLoc := fun h => by
      dsimp only at hlt; have := hpos.2.2.2.2.2; rw [h, this] at hlt; omega
    have hb_enc : enc b0 = v := by
      have hnb : ¬(t = rLoc ∧ b0 = rLoc) := by rintro ⟨_, h⟩; exact hbr0 h
      rw [henc_def b0]; simp only [hnb, ↓reduceIte]; exact Fin.ext hv0.symm
    have hnotBG : ¬BG.Adj C[a] C[b0] := fun h =>
      hnotBD (ha_enc ▸ hb_enc ▸ hadj_of_BG a b0 h)
    have ha_t : a = t := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 C[a] C[b0] ((hind a b0).mp hab0) hnotBG).1 haBG)
    rw [← ha_enc, ha_t, henc_t_eq]
  · have ha_eq := hval_eq ha_enc hu0; subst ha_eq
    have hnotBG : ¬BG.Adj C[a] C[rLoc] := fun hB => by
      have htr : t = rLoc :=
        (hno_back a rLoc hB (by rw [hpos.2.2.2.2.2]; exact Nat.zero_le _)).2
      have hr_enc : enc rLoc = v := by
        rw [henc_def rLoc]; simp only [htr, and_self, ↓reduceIte]; exact Fin.ext hv0.symm
      exact hnotBD (ha_enc ▸ hr_enc ▸ hadj_of_BG a rLoc hB)
    have ha_t : a = t := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 C[a] C[rLoc] ((hind a rLoc).mp har0) hnotBG).1 haBG)
    rw [← ha_enc, ha_t, henc_t_eq]
  · have ha_eq := hval_eq ha_enc hu0; subst ha_eq
    dsimp only at hle
    have hnotBG : ¬BG.Adj C[a] C[b0] := fun hB => hbr0 (hno_back a b0 hB hle).1
    have ha_t : a = t := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 C[a] C[b0] ((hind a b0).mp hab0) hnotBG).1 haBG)
    rw [← ha_enc, ha_t, henc_t_eq]
  · exact absurd hu0 hnot_u_exts
  · exact absurd hu0 hnot_u_exts
  · have ha_eq := hval_eq ha_enc hu0; subst ha_eq
    have hnotBG : ¬BG.Adj C[a] yext := fun hB => hyext (hB_in_C yext (BG.right_mem hB))
    have ha_t : a = t := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 C[a] yext hay hnotBG).1 haBG)
    rw [← ha_enc, ha_t, henc_t_eq]
  · rcases henc_val a with h | ⟨htr, har, _⟩
    · rw [← ha_enc, h] at hu0; dsimp only at hu0; omega
    · rw [← ha_enc, har.trans htr.symm, henc_t_eq]

/-- Helper: incoming-arc separability in the Sung DAG `D`. -/
private theorem sungDAG_ab_sep_in {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (habG : IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t])
    (hB_in_C : ∀ x ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts, x ∈ C)
    (hno_back : ∀ a b : Fin C.length,
      (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).Adj C[a] C[b] →
      (dfs adjC C.length [rLoc]).finished.idxOf b ≤ (dfs adjC C.length [rLoc]).finished.idxOf a →
      b = rLoc ∧ t = rLoc)
    (enc : Fin C.length → Fin D.n)
    (henc_def : ∀ a, enc a = if t = rLoc ∧ a = rLoc then ⟨C.length, by have := hD.n_eq; omega⟩
      else ⟨a.val, by have := hD.n_eq; omega⟩)
    (hverts_iff : ∀ u : Fin D.n,
      u ∈ (weakSuperbubbleComponent (toDigraph D)
        ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).verts ↔
      ∃ a : Fin C.length, enc a = u ∧
        C[a] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts)
    (hadj_of_BG : ∀ a b : Fin C.length,
      (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).Adj C[a] C[b] →
      (weakSuperbubbleComponent (toDigraph D)
        ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).Adj (enc a) (enc b))
    {u v : Fin D.n} (huv : Edge D.adj u v)
    (hnotBD : ¬(weakSuperbubbleComponent (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).Adj u v)
    (hvBD : v ∈ (weakSuperbubbleComponent (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).verts) :
    v = ⟨s.val, by have := hD.n_eq; omega⟩ := by
  have hn := hD.n_eq
  let BG := weakSuperbubbleComponent (toDigraph G) C[s] C[t]
  have henc_val : ∀ a : Fin C.length,
      enc a = ⟨a.val, by omega⟩ ∨ (t = rLoc ∧ a = rLoc ∧ enc a = ⟨C.length, by omega⟩) := by
    intro a; rw [henc_def a]; split_ifs with h
    · exact Or.inr ⟨h.1, h.2, rfl⟩
    · exact Or.inl rfl
  have henc_s_eq : enc s = ⟨s.val, by omega⟩ := by
    have hns : ¬(t = rLoc ∧ s = rLoc) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    rw [henc_def s]; simp only [hns, ↓reduceIte]
  have hval_eq : ∀ {a0 a1 : Fin C.length} {u0 : Fin D.n},
      enc a0 = u0 → u0.val = a1.val → a0 = a1 := by
    intro a0 a1 u0 heq hv
    rcases henc_val a0 with h | ⟨_, _, h⟩
    · rw [← heq, h] at hv; exact Fin.ext hv
    · rw [← heq, h] at hv; dsimp only at hv; omega
  obtain ⟨b, hb_enc, hbBG⟩ := (hverts_iff v).mp hvBD
  have hnot_v_extt : v.val ≠ C.length + 2 := by
    rcases henc_val b with h | ⟨_, _, h⟩ <;> rw [← hb_enc, h] <;> (dsimp only; omega)
  rcases (hD.adj_iff u v).mp huv with
    ⟨a0, b0, hab0, hlt, hu0, hv0⟩ | ⟨a0, har0, hu0, hv0⟩ |
    ⟨a0, b0, hab0, hle, hbr0, ⟨_, hv0⟩ | ⟨_, hv0⟩⟩ |
    ⟨b0, ⟨xext, hxext, hxb⟩, _, hv0 | ⟨hbr0, hv0⟩⟩ | ⟨_, _, hv0, _⟩
  · have hb_eq := hval_eq hb_enc hv0; subst hb_eq
    have hnotBG : ¬BG.Adj C[a0] C[b] := fun hB => by
      by_cases hta : t = rLoc ∧ a0 = rLoc
      · obtain ⟨_, q, hq, hm⟩ := hB
        obtain ⟨i, hi, h1, _⟩ := mem_zip_tail_iff_exists_getElem.mp hm
        have hneq : q ≠ [] := by intro h; simp [h] at hi
        have hgl := hq.2.2.1
        rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
        have hqt : q[i]'(by omega) = q[q.length - 1]'(by omega) :=
          h1.trans ((congrArg (fun j => C[j]) (hta.2.trans hta.1.symm)).trans
            (Option.some.inj hgl).symm)
        have := nodup_getElem_inj' hq.1 (by omega) (by omega) hqt
        omega
      · have ha_enc : enc a0 = u := by
          rw [henc_def a0]; simp only [hta, ↓reduceIte]; exact Fin.ext hu0.symm
        exact hnotBD (ha_enc ▸ hb_enc ▸ hadj_of_BG a0 b hB)
    have hb_s : b = s := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 C[a0] C[b] ((hind a0 b).mp hab0) hnotBG).2 hbBG)
    rw [← hb_enc, hb_s, henc_s_eq]
  · rcases henc_val b with h | ⟨htr, hbr, _⟩
    · rw [← hb_enc, h] at hv0; dsimp only at hv0; omega
    · have hbBG' : C[rLoc] ∈ BG.verts := hbr ▸ hbBG
      have hb_enc' : enc rLoc = v := hbr ▸ hb_enc
      have hnotBG : ¬BG.Adj C[a0] C[rLoc] := fun hB => by
        by_cases har0' : a0 = rLoc
        · exact not_mem_weakSuperbubbleComponent_of_selfLoop habG hbBG'
            ((hind rLoc rLoc).mp (har0' ▸ har0))
        · have ha_enc : enc a0 = u := by
            have hna : ¬(t = rLoc ∧ a0 = rLoc) := by rintro ⟨_, h⟩; exact har0' h
            rw [henc_def a0]; simp only [hna, ↓reduceIte]; exact Fin.ext hu0.symm
          exact hnotBD (ha_enc ▸ hb_enc' ▸ hadj_of_BG a0 rLoc hB)
      have hbs : C[rLoc] = C[s] :=
        (habG.2.2.1 C[a0] C[rLoc] ((hind a0 rLoc).mp har0) hnotBG).2 hbBG'
      exact absurd (List.nodup_iff_injective_getElem.mp hC_nd hbs)
        (by rw [← htr]; exact hne.symm)
  · exact absurd hv0 hnot_v_extt
  · have hb_eq := hval_eq hb_enc hv0; subst hb_eq
    dsimp only at hle
    have hnotBG : ¬BG.Adj C[a0] C[b] := fun hB => hbr0 (hno_back a0 b hB hle).1
    have hb_s : b = s := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 C[a0] C[b] ((hind a0 b).mp hab0) hnotBG).2 hbBG)
    rw [← hb_enc, hb_s, henc_s_eq]
  · have hb_eq := hval_eq hb_enc hv0; subst hb_eq
    have hnotBG : ¬BG.Adj xext C[b] := fun hB => hxext (hB_in_C xext (BG.left_mem hB))
    have hb_s : b = s := List.nodup_iff_injective_getElem.mp hC_nd
      ((habG.2.2.1 xext C[b] hxb hnotBG).2 hbBG)
    rw [← hb_enc, hb_s, henc_s_eq]
  · rcases henc_val b with h | ⟨htr, hbr, _⟩
    · rw [← hb_enc, h] at hv0; dsimp only at hv0; omega
    · have hbBG' : C[rLoc] ∈ BG.verts := hbr ▸ hbBG
      have hxb' : Edge G.adj xext C[rLoc] := hbr0 ▸ hxb
      have hnotBG : ¬BG.Adj xext C[rLoc] := fun hB => hxext (hB_in_C xext (BG.left_mem hB))
      have hbs : C[rLoc] = C[s] := (habG.2.2.1 xext C[rLoc] hxb' hnotBG).2 hbBG'
      exact absurd (List.nodup_iff_injective_getElem.mp hC_nd hbs)
        (by rw [← htr]; exact hne.symm)
  · exact absurd hv0 hnot_v_extt

/-- **Conditional AB completeness of the Sung DAG:** if `C[rLoc]` is not a strict interior vertex
of `(C[s], C[t])`, then `AB_G(C[s], C[t])` lifts to `AB_D(s, sungExit t)`. -/
theorem sungDAG_isWeakSuperbubbleAB_of {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (habG : IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t])
    (hr_bd : C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
      rLoc = s ∨ rLoc = t) :
    IsWeakSuperbubbleSimplifiedAB (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t) := by
  have hn := hD.n_eq
  have hpos := posC_props hC_nd hC_scc rLoc hind
  let s' : Fin D.n := ⟨s.val, by omega⟩
  let t' : Fin D.n := sungExit hD.n_eq rLoc t
  let BD := weakSuperbubbleComponent (toDigraph D) s' t'
  let BG := weakSuperbubbleComponent (toDigraph G) C[s] C[t]
  have hneD : s' ≠ t' := by
    intro h
    have hv := congrArg (Fin.val (n := D.n)) h
    simp only [s', t', sungExit_eq] at hv
    split_ifs at hv
    · dsimp only at hv; omega
    · exact hne (Fin.ext hv)
  obtain ⟨hB_in_C, hno_back⟩ := sung_internal_backArc_eq_root hC_nd hC_scc rLoc hind habG hr_bd
  obtain ⟨q₀, hq₀⟩ := habG.2.1
  have hlift_q : ∀ q (hq : (toDigraph G).IsDipath C[s] C[t] q),
      ∃ p, (toDigraph D).IsDipath s' t' p ∧ ∃ hlen : p.length = q.length,
        ∀ i (hi : i < q.length),
          p[i]'(by omega) =
            if t = rLoc ∧ q[i]'hi = C[rLoc] then ⟨C.length, by omega⟩
            else ⟨C.idxOf (q[i]'hi), by
              have := List.idxOf_lt_length_of_mem
                (hB_in_C _ (Or.inr (Or.inr ⟨q, hq, List.getElem_mem hi⟩)))
              omega⟩ := by
    intro q hq
    obtain ⟨p, hp, hlen, hget⟩ := lift_dipath_sung hC_nd rLoc hind hD hne hq
      (fun x hx => hB_in_C x (Or.inr (Or.inr ⟨q, hq, hx⟩)))
      (fun a b hmem hle => hno_back a b
        ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) _ hmem, q, hq, hmem⟩ hle)
    exact ⟨p, hp, hlen, fun i hi => (hget i hi).2⟩
  obtain ⟨p₀, hp₀, _, _⟩ := hlift_q q₀ hq₀
  let enc : Fin C.length → Fin D.n := fun a =>
    if t = rLoc ∧ a = rLoc then ⟨C.length, by omega⟩ else ⟨a.val, by omega⟩
  have hverts_iff : ∀ u : Fin D.n,
      u ∈ BD.verts ↔ ∃ a : Fin C.length, enc a = u ∧ C[a] ∈ BG.verts := by
    intro u
    constructor
    · rintro (rfl | rfl | ⟨p, hp, hup⟩)
      · refine ⟨s, ?_, Or.inl rfl⟩
        have hns : ¬(t = rLoc ∧ s = rLoc) := by rintro ⟨rfl, rfl⟩; exact hne rfl
        simp only [enc, s', hns, ↓reduceIte]
      · refine ⟨t, ?_, Or.inr (Or.inl rfl)⟩
        simp only [enc, t', sungExit_eq]; by_cases htr : t = rLoc <;> simp [htr]
      · obtain ⟨hdom, hrnot, hq⟩ := project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp
        refine ⟨sungDecode rLoc u, ?_, Or.inr (Or.inr ⟨_, hq, List.mem_map.mpr ⟨u, hup, rfl⟩⟩)⟩
        rcases hdom u hup with hlt | ⟨htr, heqk⟩
        · simp only [sungDecode_eq, enc]
          simp only [hlt, ↓reduceDIte]
          by_cases h1 : t = rLoc ∧ (⟨u.val, hlt⟩ : Fin C.length) = rLoc
          · exfalso
            have hu_eq : u = ⟨rLoc.val, by omega⟩ :=
              Fin.ext (congrArg (Fin.val (n := C.length)) h1.2)
            exact hrnot h1.1 (hu_eq ▸ hup)
          · simp only [h1, ↓reduceIte]
        · simp only [sungDecode_eq, enc]
          have hnotlt : ¬u.val < C.length := by omega
          simp only [hnotlt, ↓reduceDIte, htr, and_self, ↓reduceIte]
          exact Fin.ext heqk.symm
    · rintro ⟨a, rfl, haB⟩
      rcases haB with hs | ht | ⟨q, hq, haq⟩
      · have heq : a = s := List.nodup_iff_injective_getElem.mp hC_nd hs
        subst a
        have hns : ¬(t = rLoc ∧ s = rLoc) := by rintro ⟨rfl, rfl⟩; exact hne rfl
        have : enc s = s' := by simp only [enc, s', hns, ↓reduceIte]
        exact Or.inl this
      · have heq : a = t := List.nodup_iff_injective_getElem.mp hC_nd ht
        subst a
        have : enc t = t' := by
          simp only [enc, t', sungExit_eq]; by_cases htr : t = rLoc <;> simp [htr]
        exact Or.inr (Or.inl this)
      · obtain ⟨p, hp, hlen, hget⟩ := hlift_q q hq
        obtain ⟨i, hi, hia⟩ := List.getElem_of_mem haq
        have hpi : p[i]'(by omega) = enc a := by
          simp only [hget i hi, hia]
          dsimp only [enc]
          have hidx := List.Nodup.idxOf_getElem hC_nd a.val a.isLt
          by_cases h1 : t = rLoc ∧ a = rLoc
          · have h1' : t = rLoc ∧ C[a] = C[rLoc] := ⟨h1.1, congrArg (fun j => C[j]) h1.2⟩
            simp only [eq_true h1, eq_true h1', ↓reduceIte]
          · have h2 : ¬(t = rLoc ∧ C[a] = C[rLoc]) := by
              rintro ⟨h1a, h1b⟩
              exact h1 ⟨h1a, List.nodup_iff_injective_getElem.mp hC_nd h1b⟩
            simp only [h1, h2, ↓reduceIte]; exact Fin.ext hidx
        exact Or.inr (Or.inr ⟨p, hp, hpi ▸ List.getElem_mem (by omega)⟩)
  have hadj_of_BG : ∀ a b : Fin C.length, BG.Adj C[a] C[b] → BD.Adj (enc a) (enc b) := by
    intro a b ⟨_, q, hq, hmem⟩
    obtain ⟨p, hp, hlen, hget⟩ := hlift_q q hq
    obtain ⟨i, hi, h1, h2⟩ := mem_zip_tail_iff_exists_getElem.mp hmem
    have hidx_a := List.Nodup.idxOf_getElem hC_nd a.val a.isLt
    have hidx_b := List.Nodup.idxOf_getElem hC_nd b.val b.isLt
    have hp1 : p[i]'(by omega) = enc a := by
      simp only [hget i (by omega), h1]; dsimp only [enc]
      by_cases h : t = rLoc ∧ a = rLoc
      · have h' : t = rLoc ∧ C[a] = C[rLoc] := ⟨h.1, congrArg (fun j => C[j]) h.2⟩
        simp only [eq_true h, eq_true h', ↓reduceIte]
      · have h' : ¬(t = rLoc ∧ C[a] = C[rLoc]) := by
          rintro ⟨h1a, h1b⟩; exact h ⟨h1a, List.nodup_iff_injective_getElem.mp hC_nd h1b⟩
        simp only [h, h', ↓reduceIte]; exact Fin.ext hidx_a
    have hp2 : p[i + 1]'(by omega) = enc b := by
      simp only [hget (i + 1) hi, h2]; dsimp only [enc]
      by_cases h : t = rLoc ∧ b = rLoc
      · have h' : t = rLoc ∧ C[b] = C[rLoc] := ⟨h.1, congrArg (fun j => C[j]) h.2⟩
        simp only [eq_true h, eq_true h', ↓reduceIte]
      · have h' : ¬(t = rLoc ∧ C[b] = C[rLoc]) := by
          rintro ⟨h1a, h1b⟩; exact h ⟨h1a, List.nodup_iff_injective_getElem.mp hC_nd h1b⟩
        simp only [h, h', ↓reduceIte]; exact Fin.ext hidx_b
    have hmp : (enc a, enc b) ∈ p.zip p.tail :=
      mem_zip_tail_iff_exists_getElem.mpr ⟨i, by omega, hp1, hp2⟩
    exact ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp.2.2.2) _ hmp, p, hp, hmp⟩
  refine ⟨hneD, ⟨p₀, hp₀⟩, fun u v huv hnotBD =>
    ⟨sungDAG_ab_sep_out hC_nd hC_scc rLoc hind hD habG hB_in_C hno_back enc (fun _ => rfl)
        hverts_iff hadj_of_BG huv hnotBD,
     sungDAG_ab_sep_in hC_nd rLoc hind hD hne habG hB_in_C hno_back enc (fun _ => rfl)
        hverts_iff hadj_of_BG huv hnotBD⟩, ?_⟩
  · -- Acyclicity of `BD` follows immediately from acyclicity of `D`.
    intro v c ⟨hc_w, hc_len⟩
    exact isDigraphAcyclic_of_isSungDAG hC_nd hC_scc rLoc hind hD v c
      ⟨⟨hc_w.1, hc_w.2.1, hc_w.2.2.imp fun _ _ h => BD.adj_sub h⟩, hc_len⟩

/-- Helper: if `w` strictly splits an AB weak superbubble `(s, t)`, then both sub-components
`B(s, w)` and `B(w, t)` lie inside `B(s, t)` avoiding `t` and `s` respectively. -/
private theorem weakSuperbubbleComponent_split_subset {V : Type*} {G : Digraph V} {s t w : V}
    (hab : IsWeakSuperbubbleSimplifiedAB G s t)
    (hw : w ∈ (weakSuperbubbleComponent G s t).verts) (hws : w ≠ s) (hwt : w ≠ t) :
    (∀ x ∈ (weakSuperbubbleComponent G s w).verts,
      x ∈ (weakSuperbubbleComponent G s t).verts ∧ x ≠ t) ∧
    (∀ x ∈ (weakSuperbubbleComponent G w t).verts,
      x ∈ (weakSuperbubbleComponent G s t).verts ∧ x ≠ s) := by
  let B := weakSuperbubbleComponent G s t
  obtain ⟨p₀, hp₀, hwp₀⟩ : ∃ p₀, G.IsDipath s t p₀ ∧ w ∈ p₀ := by
    rcases hw with rfl | rfl | ⟨p₀, hp₀, hwp₀⟩
    · exact absurd rfl hws
    · exact absurd rfl hwt
    · exact ⟨p₀, hp₀, hwp₀⟩
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ :
      ∃ p₁ p₂, IsDiwalk B.toDigraph s w p₁ ∧ IsDiwalk B.toDigraph w t p₂ := by
    have hchB : p₀.IsChain B.Adj :=
      Digraph.isChain_iff_forall_mem_zip_tail.mpr fun e he =>
        ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hp₀.2.2.2) e he, p₀, hp₀, he⟩
    obtain ⟨p₁, p₂, hp₁, hp₂, _⟩ :=
      split_isDiwalk_at_mem (⟨hp₀.2.1, hp₀.2.2.1, hchB⟩ : IsDiwalk B.toDigraph s t p₀) hwp₀
    exact ⟨p₁, p₂, hp₁, hp₂⟩
  constructor
  · intro x hx
    rcases hx with rfl | rfl | ⟨q, hq, hxq⟩
    · exact ⟨Or.inl rfl, hab.1⟩
    · exact ⟨hw, hwt⟩
    · have hqB : q.IsChain B.Adj := by
        rw [List.isChain_iff_getElem]
        by_contra hnot
        push Not at hnot
        classical
        let S : Finset ℕ := (Finset.range (q.length - 1)).filter fun i =>
          ∃ hi : i + 1 < q.length, ¬B.Adj (q[i]'(by omega)) (q[i + 1]'hi)
        have hS_ne : S.Nonempty := by
          obtain ⟨i, hi, hna⟩ := hnot
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hna⟩⟩
        let j := S.max' hS_ne
        obtain ⟨_, hj1, hnotB⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
        have hqj1_in : q[j + 1]'hj1 ∈ B.verts := by
          by_cases hlast : j + 2 < q.length
          · have hmax : ¬¬B.Adj (q[j + 1]'hj1) (q[j + 2]'hlast) := fun hna => by
              have : j + 1 ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), hlast, hna⟩
              have := Finset.le_max' S (j + 1) this; omega
            exact B.left_mem (Classical.not_not.mp hmax)
          · have hneq : q ≠ [] := by intro h; simp [h] at hj1
            have hgl := hq.2.2.1
            rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
            have hqw : q[j + 1]'hj1 = w := by
              have : j + 1 = q.length - 1 := by omega
              simpa [this] using Option.some.inj hgl
            rw [hqw]; exact hw
        have hstep := List.isChain_iff_getElem.mp hq.2.2.2 j hj1
        have hqs : q[j + 1]'hj1 = s := (hab.2.2.1 _ _ hstep hnotB).2 hqj1_in
        have hq0 : q[0]'(by omega) = s := Option.some.inj (by
          rw [← hq.2.1, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)])
        have := nodup_getElem_inj' hq.1 hj1 (by omega) (hqs.trans hq0.symm)
        omega
      have hxB : x ∈ B.verts := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxq
        by_cases hi1 : i + 1 < q.length
        · exact B.left_mem (List.isChain_iff_getElem.mp hqB i hi1)
        · have hneq : q ≠ [] := by intro h; simp [h] at hi
          have hgl := hq.2.2.1
          rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
          have : i = q.length - 1 := by omega
          simpa [this, Option.some.inj hgl] using hw
      refine ⟨hxB, fun hxt => ?_⟩
      subst x
      obtain ⟨_, q₂, _, hq₂, _⟩ :=
        split_isDiwalk_at_mem (⟨hq.2.1, hq.2.2.1, hqB⟩ : IsDiwalk B.toDigraph s w q) hxq
      have hcyc := isDiwalk_append_tail hq₂ hp₂
      have hlen2 : 2 ≤ q₂.length := by
        cases q₂ with
        | nil => simp [isDiwalk_iff] at hq₂
        | cons a r =>
          cases r with
          | nil => exact absurd (Option.some.inj (hq₂.1.symm.trans hq₂.2.1)).symm hwt
          | cons _ _ => simp
      have hlenp2 : 2 ≤ p₂.length := by
        cases p₂ with
        | nil => simp [isDiwalk_iff] at hp₂
        | cons a r =>
          cases r with
          | nil => exact absurd (Option.some.inj (hp₂.1.symm.trans hp₂.2.1)) hwt
          | cons _ _ => simp
      exact hab.2.2.2 t (q₂ ++ p₂.tail) ⟨hcyc, by
        simp only [List.length_append, List.length_tail]; omega⟩
  · intro x hx
    rcases hx with rfl | rfl | ⟨q, hq, hxq⟩
    · exact ⟨hw, hws⟩
    · exact ⟨Or.inr (Or.inl rfl), hab.1.symm⟩
    · have hqB : q.IsChain B.Adj := by
        rw [List.isChain_iff_getElem]
        by_contra hnot
        push Not at hnot
        classical
        let S : Finset ℕ := (Finset.range (q.length - 1)).filter fun i =>
          ∃ hi : i + 1 < q.length, ¬B.Adj (q[i]'(by omega)) (q[i + 1]'hi)
        have hS_ne : S.Nonempty := by
          obtain ⟨i, hi, hna⟩ := hnot
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, hna⟩⟩
        let j := S.min' hS_ne
        obtain ⟨_, hj1, hnotB⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
        have hqj_in : q[j]'(by omega) ∈ B.verts := by
          by_cases hj0 : j = 0
          · have hq0 : q[0]'(by omega) = w := Option.some.inj (by
              rw [← hq.2.1, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)])
            simpa [hj0, hq0] using hw
          · have hmin : ¬¬B.Adj (q[j - 1]'(by omega)) (q[j]'(by omega)) := fun hna => by
              have : j - 1 ∈ S := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by omega, by
                  simpa [show j - 1 + 1 = j by omega] using hna⟩
              have := Finset.min'_le S (j - 1) this; omega
            exact B.right_mem (Classical.not_not.mp hmin)
        have hstep := List.isChain_iff_getElem.mp hq.2.2.2 j hj1
        have hqt : q[j]'(by omega) = t := (hab.2.2.1 _ _ hstep hnotB).1 hqj_in
        have hneq : q ≠ [] := by intro h; simp [h] at hj1
        have hgl := hq.2.2.1
        rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
        have := nodup_getElem_inj' hq.1 (by omega) (by omega)
          (hqt.trans (Option.some.inj hgl).symm)
        omega
      have hxB : x ∈ B.verts := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxq
        by_cases hi1 : i + 1 < q.length
        · exact B.left_mem (List.isChain_iff_getElem.mp hqB i hi1)
        · have hneq : q ≠ [] := by intro h; simp [h] at hi
          have hgl := hq.2.2.1
          rw [List.getLast?_eq_some_getLast hneq, List.getLast_eq_getElem] at hgl
          have hi_eq : i = q.length - 1 := by omega
          have hqi : q[i]'hi = t := by simpa [hi_eq] using Option.some.inj hgl
          exact hqi.symm ▸ Or.inr (Or.inl rfl)
      refine ⟨hxB, fun hxs => ?_⟩
      subst x
      obtain ⟨q₁, _, hq₁, _, _⟩ :=
        split_isDiwalk_at_mem (⟨hq.2.1, hq.2.2.1, hqB⟩ : IsDiwalk B.toDigraph w t q) hxq
      have hcyc := isDiwalk_append_tail hp₁ hq₁
      have hlen1 : 2 ≤ q₁.length := by
        cases q₁ with
        | nil => simp [isDiwalk_iff] at hq₁
        | cons a r =>
          cases r with
          | nil => exact absurd (Option.some.inj (hq₁.1.symm.trans hq₁.2.1)) hws
          | cons _ _ => simp
      have hlenp1 : 2 ≤ p₁.length := by
        cases p₁ with
        | nil => simp [isDiwalk_iff] at hp₁
        | cons a r =>
          cases r with
          | nil => exact absurd (Option.some.inj (hp₁.1.symm.trans hp₁.2.1)).symm hws
          | cons _ _ => simp
      exact hab.2.2.2 s (p₁ ++ q₁.tail) ⟨hcyc, by
        simp only [List.length_append, List.length_tail]; omega⟩

/-- Helper: vertex-interior correspondence between `BG(C[s], C[t])` and `BD(s', t')` when `C[rLoc]`
is not strictly interior. -/
private theorem sungDAG_interior_mem_iff {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (habG : IsWeakSuperbubbleSimplifiedAB (toDigraph G) C[s] C[t])
    (hr_bd : C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
      rLoc = s ∨ rLoc = t)
    (w : Fin C.length) (hws : w ≠ s) (hwt : w ≠ t) :
    C[w] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts ↔
      (⟨w.val, by have := hD.n_eq; omega⟩ : Fin D.n) ∈
        (weakSuperbubbleComponent (toDigraph D)
          ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)).verts := by
  have hn := hD.n_eq
  obtain ⟨hB_in_C, hno_back⟩ := sung_internal_backArc_eq_root hC_nd hC_scc rLoc hind habG hr_bd
  constructor
  · intro hwBG
    have hwr : w ≠ rLoc := fun h =>
      (hr_bd (h ▸ hwBG)).elim (fun h1 => hws (h.trans h1)) (fun h1 => hwt (h.trans h1))
    rcases hwBG with h | h | ⟨q, hq, hwq⟩
    · exact absurd (List.nodup_iff_injective_getElem.mp hC_nd h) hws
    · exact absurd (List.nodup_iff_injective_getElem.mp hC_nd h) hwt
    · obtain ⟨p, hp, hlen, hget⟩ := lift_dipath_sung hC_nd rLoc hind hD hne hq
        (fun x hx => hB_in_C x (Or.inr (Or.inr ⟨q, hq, hx⟩)))
        (fun a b hmem hle => hno_back a b
          ⟨(Digraph.isChain_iff_forall_mem_zip_tail.mp hq.2.2.2) _ hmem, q, hq, hmem⟩ hle)
      obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem hwq
      have hnw : ¬(t = rLoc ∧ C[w] = C[rLoc]) := by
        rintro ⟨_, h⟩; exact hwr (List.nodup_iff_injective_getElem.mp hC_nd h)
      have hpi : p[i]'(by omega) = ⟨w.val, by omega⟩ := by
        simp only [(hget i hi).2, hiw, hnw, ↓reduceIte]
        exact Fin.ext (List.Nodup.idxOf_getElem hC_nd w.val w.isLt)
      exact Or.inr (Or.inr ⟨p, hp, hpi ▸ List.getElem_mem (by omega)⟩)
  · intro hwBD
    rcases hwBD with h | h | ⟨p, hp, hwp⟩
    · exact absurd (Fin.ext (congrArg (Fin.val (n := D.n)) h) : w = s) hws
    · exfalso
      have hv := congrArg (Fin.val (n := D.n)) h
      rw [sungExit_eq] at hv
      split_ifs at hv
      · dsimp only at hv; omega
      · exact hwt (Fin.ext hv)
    · have hq := (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).2.2
      have hdec : sungDecode rLoc (⟨w.val, by omega⟩ : Fin D.n) = w := by
        simp [sungDecode_eq, w.isLt]
      exact Or.inr (Or.inr ⟨_, hq,
        List.mem_map.mpr ⟨⟨w.val, by omega⟩, hwp, congrArg (fun j : Fin C.length => C[j]) hdec⟩⟩)

/-- **Unconditional soundness of the Sung DAG:** for ANY SCC `C` (isolated or non-isolated) and
ANY vertex `rLoc : Fin C.length`, every weak superbubble `(s, sungExit t)` of `D` projects to a
weak superbubble `(C[s], C[t])` of `G`. -/
theorem isWeakSuperbubble_of_sungDAG {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (hD_ws : IsWeakSuperbubbleSimplified (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t)) :
    IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] := by
  have hn := hD.n_eq
  obtain ⟨habG, hr_bd⟩ := isWeakSuperbubbleAB_of_sungDAG hC_nd hC_scc rLoc hind hD hne hD_ws.1
  obtain ⟨hB_in_C, _⟩ := sung_internal_backArc_eq_root hC_nd hC_scc rLoc hind habG hr_bd
  refine ⟨habG, fun w hw hws hwt ⟨h1, h2⟩ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hB_in_C w hw)
  let w' : Fin C.length := ⟨j, hj⟩
  have hws' : w' ≠ s := fun h => hws (congrArg (fun i : Fin C.length => C[i]) h)
  have hwt' : w' ≠ t := fun h => hwt (congrArg (fun i : Fin C.length => C[i]) h)
  have hwr' : w' ≠ rLoc := fun h =>
    (hr_bd (h ▸ hw)).elim (fun h1 => hws' (h.trans h1)) (fun h1 => hwt' (h.trans h1))
  have hwBD :=
    (sungDAG_interior_mem_iff hC_nd hC_scc rLoc hind hD hne habG hr_bd w' hws' hwt').mp hw
  have hw_exit : sungExit hD.n_eq rLoc w' = ⟨w'.val, by omega⟩ := by simp [sungExit_eq, hwr']
  obtain ⟨hsub1, hsub2⟩ := weakSuperbubbleComponent_split_subset habG hw hws hwt
  have hr_bd1 : C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[w']).verts →
      rLoc = s ∨ rLoc = w' := fun hr => by
    have ⟨hrin, hrt⟩ := hsub1 C[rLoc] hr
    rcases hr_bd hrin with rfl | rfl
    · exact Or.inl rfl
    · exact absurd rfl hrt
  have hr_bd2 : C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[w'] C[t]).verts →
      rLoc = w' ∨ rLoc = t := fun hr => by
    have ⟨hrin, hrs⟩ := hsub2 C[rLoc] hr
    rcases hr_bd hrin with rfl | rfl
    · exact absurd rfl hrs
    · exact Or.inr rfl
  have h1D := sungDAG_isWeakSuperbubbleAB_of hC_nd hC_scc rLoc hind hD hws'.symm h1 hr_bd1
  rw [hw_exit] at h1D
  have h2D := sungDAG_isWeakSuperbubbleAB_of hC_nd hC_scc rLoc hind hD hwt' h2 hr_bd2
  exact hD_ws.2 ⟨w'.val, by omega⟩ hwBD
    (fun h => hws' (Fin.ext (congrArg (Fin.val (n := D.n)) h)))
    (fun h => by
      have hv := congrArg (Fin.val (n := D.n)) h
      rw [sungExit_eq] at hv; split_ifs at hv
      · dsimp only at hv; omega
      · exact hwt' (Fin.ext hv))
    ⟨h1D, h2D⟩

/-- **Conditional completeness of the Sung DAG:** if `C[rLoc]` is not a strict interior vertex of
the weak superbubble `(C[s], C[t])` in `G`, then `(s, sungExit t)` is a weak superbubble in `D`. -/
theorem sungDAG_isWeakSuperbubble_of {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (hG_ws : IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t])
    (hr_bd : C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
      rLoc = s ∨ rLoc = t) :
    IsWeakSuperbubbleSimplified (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t) := by
  have hn := hD.n_eq
  have habD := sungDAG_isWeakSuperbubbleAB_of hC_nd hC_scc rLoc hind hD hne hG_ws.1 hr_bd
  refine ⟨habD, fun u hu hus hut ⟨h1D, h2D⟩ => ?_⟩
  have hu_lt : u.val < C.length := by
    rcases hu with rfl | rfl | ⟨p, hp, hup⟩
    · exact absurd rfl hus
    · exact absurd rfl hut
    · rcases (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).1 u hup with h | ⟨htr, heqk⟩
      · exact h
      · exfalso; exact hut (Fin.ext (heqk.trans (by simp [sungExit_eq, htr])))
  let w' : Fin C.length := ⟨u.val, hu_lt⟩
  have hu_eq : u = ⟨w'.val, by omega⟩ := Fin.ext rfl
  have hws' : w' ≠ s := fun h => hus (Fin.ext (congrArg (Fin.val (n := C.length)) h))
  have hwt' : w' ≠ t := by
    intro hwt_eq
    rcases hu with rfl | rfl | ⟨p, hp, hup⟩
    · exact absurd rfl hus
    · exact absurd rfl hut
    · by_cases htr : t = rLoc
      · have hur : u = ⟨rLoc.val, by omega⟩ :=
          Fin.ext (congrArg (Fin.val (n := C.length)) (hwt_eq.trans htr))
        exact (project_dipath_sung hC_nd hC_scc rLoc hind hD hne hp).2.1 htr (hur ▸ hup)
      · exact hut (by
          simp only [sungExit_eq, htr, ↓reduceIte]
          exact Fin.ext (congrArg (Fin.val (n := C.length)) hwt_eq))
  have hwBG :=
    (sungDAG_interior_mem_iff hC_nd hC_scc rLoc hind hD hne hG_ws.1 hr_bd w' hws' hwt').mpr
      (hu_eq ▸ hu)
  have hwr' : w' ≠ rLoc := fun h =>
    (hr_bd (h ▸ hwBG)).elim (fun h1 => hws' (h.trans h1)) (fun h1 => hwt' (h.trans h1))
  have hw_exit : sungExit hD.n_eq rLoc w' = u := by
    simp only [sungExit_eq, hwr', ↓reduceIte]; exact hu_eq.symm
  have h1G := (isWeakSuperbubbleAB_of_sungDAG hC_nd hC_scc rLoc hind hD hws'.symm
    (hw_exit.symm ▸ h1D)).1
  have h2G := (isWeakSuperbubbleAB_of_sungDAG hC_nd hC_scc rLoc hind hD hwt'
    (hu_eq ▸ h2D)).1
  exact hG_ws.2 C[w'] hwBG (fun h => hws' (List.nodup_iff_injective_getElem.mp hC_nd h))
    (fun h => hwt' (List.nodup_iff_injective_getElem.mp hC_nd h)) ⟨h1G, h2G⟩

/-- **Witness Sung DAG equivalence:** if `C[rLoc]` is not a strict interior vertex of `(C[s], C[t])`
whenever `(C[s], C[t])` is a weak superbubble in `G`, then `(s, sungExit t)` is a weak superbubble
in `D` iff `(C[s], C[t])` is a weak superbubble in `G`. -/
theorem isWeakSuperbubble_sungDAG_iff_of_not_interior {G : Graph} {C : List (Fin G.n)}
    (hC_nd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) {adjC : Fin C.length → List (Fin C.length)}
    (hind : IsInducedSubgraph G C adjC) {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t)
    (hnot_int : IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] →
      C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
        rLoc = s ∨ rLoc = t) :
    IsWeakSuperbubbleSimplified (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t) ↔
    IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] :=
  ⟨isWeakSuperbubble_of_sungDAG hC_nd hC_scc rLoc hind hD hne,
   fun hG => sungDAG_isWeakSuperbubble_of hC_nd hC_scc rLoc hind hD hne hG (hnot_int hG)⟩

/-- **Exact Sung DAG weak superbubble correspondence (non-isolated SCC):** for any distinct
`s, t : Fin C.length` in a non-isolated SCC `C` with boundary vertex `rLoc`, `(s, sungExit t)` is a
weak superbubble in `D` iff `(C[s], C[t])` is a weak superbubble in `G`. -/
theorem isWeakSuperbubble_sungDAG_iff {G : Graph} {C : List (Fin G.n)} (hC_nd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v)
    (rLoc : Fin C.length) (hbd : hasExtIn G C C[rLoc] ∨ hasExtOut G C C[rLoc])
    {adjC : Fin C.length → List (Fin C.length)} (hind : IsInducedSubgraph G C adjC)
    {D : Graph} (hD : IsSungDAG G C rLoc adjC D)
    {s t : Fin C.length} (hne : s ≠ t) :
    IsWeakSuperbubbleSimplified (toDigraph D)
      ⟨s.val, by have := hD.n_eq; omega⟩ (sungExit hD.n_eq rLoc t) ↔
    IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] :=
  isWeakSuperbubble_sungDAG_iff_of_not_interior hC_nd hC_scc rLoc hind hD hne fun hG =>
    boundary_not_interior_of_ext hC_nd hC_scc rLoc hbd hG.1

end Papers.arxiv_2605_13074
