module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeMWUDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Primal Routing Soundness of the Integer MWU Concurrent Flow Solver

This module proves primal soundness (`mwuConcurrentFlow_none_spec`) for the integer Garg–Könemann
MWU solver defined in `PolyTimeMWUDefs.lean`: whenever `mwuConcurrentFlow k edges A p q = none` on
a valid indexed graph where all positive-weight pairs are mutually reachable, the `A`-product
demand `D_A` is routable with congestion `q / p = 1 / φ`.

## Main results

- `Papers.arxiv_2602_15015.mwuConcurrentFlow_none_spec`: exact primal routing certificate
  `Routable (indexedGraph k edges) (productDemand ...) (q / p)` reconstructed from the MWU
  shortest-path trace.
-/

public section

namespace Papers.arxiv_2602_15015

section MWUPrimalSoundness

private lemma mwuChunks_spec {k m : ℕ} {A : List ℕ} {p q : ℕ}
    (hden : 0 < mwuDen A q) (hshort : 2 * mwuTotalDemand k A p < m * mwuDen A q) :
    let chunks := mwuChunks k m A p q
    chunks.length ≤ m + k * k ∧
    (∀ ch ∈ chunks, ch.1.1 < ch.1.2 ∧ ch.1.2 < k ∧ 0 < ch.2 ∧ ch.2 ≤ mwuDen A q ∧
      0 < mwuDemandNum A p ch.1.1 ch.1.2) ∧
    (∀ uv ∈ mwuPairs k,
      ((chunks.filter fun ch => decide (ch.1 = uv)).map Prod.snd).sum =
        mwuDemandNum A p uv.1 uv.2) := by
  set den := mwuDen A q
  have hfull_eq : ∀ uv ∈ mwuPairs k, min m (mwuDemandNum A p uv.1 uv.2 / den) =
      mwuDemandNum A p uv.1 uv.2 / den := by
    intro uv huv
    have hle_tot : mwuDemandNum A p uv.1 uv.2 ≤ mwuTotalDemand k A p := by
      rw [mwuTotalDemand_eq_sum]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨uv, huv, rfl⟩)
    have hlt_m : mwuDemandNum A p uv.1 uv.2 / den < m := by
      rw [Nat.div_lt_iff_lt_mul hden]; omega
    exact Nat.min_eq_right hlt_m.le
  have hlen : (mwuChunks k m A p q).length ≤ m + k * k := by
    rw [mwuChunks_eq_flatMap]
    dsimp only [den]
    rw [List.length_flatMap]
    have hterm : ∀ uv ∈ mwuPairs k,
        (List.replicate (min m (mwuDemandNum A p uv.1 uv.2 / den)) (uv, den) ++
          if decide (0 < mwuDemandNum A p uv.1 uv.2 % den) then
            [(uv, mwuDemandNum A p uv.1 uv.2 % den)] else []).length ≤
        mwuDemandNum A p uv.1 uv.2 / den + 1 := by
      intro uv _
      rw [List.length_append, List.length_replicate]
      split_ifs <;> simp
    have hsum1 : ((mwuPairs k).map fun uv =>
        (List.replicate (min m (mwuDemandNum A p uv.1 uv.2 / den)) (uv, den) ++
          if decide (0 < mwuDemandNum A p uv.1 uv.2 % den) then
            [(uv, mwuDemandNum A p uv.1 uv.2 % den)] else []).length).sum ≤
        ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2 / den + 1).sum :=
      List.sum_le_sum hterm
    have hsplit : ∀ l : List (ℕ × ℕ),
        (l.map fun uv => mwuDemandNum A p uv.1 uv.2 / den + 1).sum =
        (l.map fun uv => mwuDemandNum A p uv.1 uv.2 / den).sum + l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    have hdiv_sum : ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2 / den).sum * den ≤
        mwuTotalDemand k A p := by
      rw [mwuTotalDemand_eq_sum]
      have haux : ∀ l : List (ℕ × ℕ),
          (l.map fun uv => mwuDemandNum A p uv.1 uv.2 / den).sum * den ≤
          (l.map fun uv => mwuDemandNum A p uv.1 uv.2).sum := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons, Nat.add_mul]
          exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
      exact haux (mwuPairs k)
    have hq_le_m : ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2 / den).sum ≤ m := by
      nlinarith
    have hpairs_le := length_mwuPairs_le k
    rw [hsplit] at hsum1
    exact hsum1.trans (by omega)
  refine ⟨hlen, ?_, ?_⟩
  · intro ch hch
    rw [mwuChunks_eq_flatMap] at hch
    dsimp only [den] at hch
    rcases List.mem_flatMap.mp hch with ⟨uv, huv, hmem⟩
    have ⟨h1, h2⟩ := mem_mwuPairs_iff.mp huv
    rcases List.mem_append.mp hmem with hrep | hrem
    · obtain ⟨hpos_full, rfl⟩ := List.mem_replicate.mp hrep
      have hdiv_pos : 0 < mwuDemandNum A p uv.1 uv.2 / den := by
        have : 0 < min m (mwuDemandNum A p uv.1 uv.2 / den) := Nat.pos_of_ne_zero hpos_full
        omega
      have hnum_pos : 0 < mwuDemandNum A p uv.1 uv.2 := by
        by_contra h0; simp [show mwuDemandNum A p uv.1 uv.2 = 0 by omega] at hdiv_pos
      exact ⟨h1, h2, hden, le_rfl, hnum_pos⟩
    · split_ifs at hrem with hpos_rem
      · rw [List.mem_singleton] at hrem; subst hrem
        have hrem_pos : 0 < mwuDemandNum A p uv.1 uv.2 % den := of_decide_eq_true hpos_rem
        have hrem_lt : mwuDemandNum A p uv.1 uv.2 % den < den := Nat.mod_lt _ hden
        have hnum_pos : 0 < mwuDemandNum A p uv.1 uv.2 := by
          by_contra h0; simp [show mwuDemandNum A p uv.1 uv.2 = 0 by omega] at hrem_pos
        exact ⟨h1, h2, hrem_pos, hrem_lt.le, hnum_pos⟩
      · simp at hrem
  · intro uv huv
    rw [mwuChunks_eq_flatMap]
    dsimp only [den]
    have hsum_flatMap : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → List ℕ),
        (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
      intro l f; induction l with
      | nil => simp
      | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons,
          List.sum_cons, ih]
    rw [List.filter_flatMap, List.map_flatMap, hsum_flatMap]
    have hnodup := nodup_mwuPairs k
    have hother : ∀ uv' ∈ mwuPairs k,
        (((List.replicate (min m (mwuDemandNum A p uv'.1 uv'.2 / den)) (uv', den) ++
          if decide (0 < mwuDemandNum A p uv'.1 uv'.2 % den) then
            [(uv', mwuDemandNum A p uv'.1 uv'.2 % den)] else []).filter
            fun ch => decide (ch.1 = uv)).map Prod.snd).sum =
        if uv' = uv then mwuDemandNum A p uv.1 uv.2 else 0 := by
      intro uv' huv'
      by_cases heq : uv' = uv
      · subst heq
        simp only [↓reduceIte]
        rw [hfull_eq uv' huv', List.filter_append, List.map_append, List.sum_append]
        have hrep_f : (List.replicate (mwuDemandNum A p uv'.1 uv'.2 / den) (uv', den)).filter
            (fun ch => decide (ch.1 = uv')) =
            List.replicate (mwuDemandNum A p uv'.1 uv'.2 / den) (uv', den) := by
          apply List.filter_eq_self.mpr
          intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
        rw [hrep_f, List.map_replicate, List.sum_replicate, smul_eq_mul]
        split_ifs with hrem
        · simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have := Nat.div_add_mod (mwuDemandNum A p uv'.1 uv'.2) den
          nlinarith
        · simp only [List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
          have hrem0 : mwuDemandNum A p uv'.1 uv'.2 % den = 0 := by
            simp only [decide_eq_true_eq, not_lt, Nat.le_zero] at hrem; exact hrem
          have := Nat.div_add_mod (mwuDemandNum A p uv'.1 uv'.2) den
          nlinarith
      · simp only [heq, ↓reduceIte]
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨ch, hch, rfl⟩
        have ⟨hmem, hdec⟩ := List.mem_filter.mp hch
        have hch1 : ch.1 = uv' := by
          rcases List.mem_append.mp hmem with h1 | h2
          · exact congrArg Prod.fst (List.mem_replicate.mp h1).2
          · split_ifs at h2
            · rw [List.mem_singleton] at h2; rw [h2]
            · simp at h2
        exact absurd (hch1.symm.trans (of_decide_eq_true hdec)) heq
    rw [List.map_congr_left hother, ← List.sum_toFinset _ hnodup, Finset.sum_ite_eq']
    simp [huv]

/-- Ghost route produced by one MWU chunk when routing from `ch.1.1` to `ch.1.2` along the
Bellman–Ford shortest path in `L`, scaled by `scale`. -/
private noncomputable def ghostChunkRoute {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (scale : ℝ) (hscale : 0 ≤ scale) (ch : (ℕ × ℕ) × ℕ) :
    List (FlowRoute (indexedGraph k edges)) :=
  if hu : ch.1.1 < k then
    if hv' : ch.1.2 < k then
      match hget : (bellmanFord k edges L ch.1.1).getD ch.1.2 none with
      | none => []
      | some (_d, _ps) =>
        let hval := (bellmanFord_dist_eq hv L (s := ⟨ch.1.1, hu⟩) (v := ⟨ch.1.2, hv'⟩) hget).2.2
        let w := hval.exists_walk.choose
        [⟨⟨ch.1.1, hu⟩, ⟨ch.1.2, hv'⟩, w.reverse, (ch.2 : ℝ) * scale,
          mul_nonneg (Nat.cast_nonneg _) hscale⟩]
    else []
  else []

/-- Run a list of chunks from initial weights `L`, returning `(accumulated ghost routes, final L)`.
-/
private noncomputable def ghostRunChunks {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (den : ℕ) (scale : ℝ) (hscale : 0 ≤ scale) :
    List ((ℕ × ℕ) × ℕ) → List ℕ → List (FlowRoute (indexedGraph k edges)) × List ℕ
  | [], L => ([], L)
  | ch :: rest, L =>
    let rs1 := ghostChunkRoute hv L scale hscale ch
    let L1 := mwuRouteChunk k edges den L ch
    let (rs2, L2) := ghostRunChunks hv den scale hscale rest L1
    (rs1 ++ rs2, L2)

private lemma ghostRunChunks_snd {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (den : ℕ) (scale : ℝ) (hscale : 0 ≤ scale) (cs : List ((ℕ × ℕ) × ℕ)) (L : List ℕ) :
    (ghostRunChunks hv den scale hscale cs L).2 =
      cs.foldl (mwuRouteChunk k edges den) L := by
  induction cs generalizing L with
  | nil => rfl
  | cons ch rest ih =>
    simp only [ghostRunChunks, List.foldl_cons, ← ih]

private lemma weightedDistReal_mono_weights {k : ℕ} {edges : List (ℕ × ℕ)}
    {L₁ L₂ : List ℕ} (hle : ∀ ei, L₁.getD ei 0 ≤ L₂.getD ei 0) (u v : Fin k) :
    weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L₁) u v ≤
      weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L₂) u v := by
  by_cases hr : (indexedGraph k edges).Reachable u v
  · obtain ⟨p, hp⟩ := weightedDist_achieved_by_path (indexedGraph k edges)
      (unnormEdgeLen k edges L₂) hr
    have hp_real : weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L₂) u v =
        weightedWalkLen (unnormEdgeLen k edges L₂) p.1 := by
      rw [weightedDistReal_eq_toReal, ← hp, ENNReal.toReal_ofReal (weightedWalkLen_nonneg _ _)]
    rw [hp_real]
    refine (weightedDistReal_le_of_walk (unnormEdgeLen k edges L₁) p.1).trans ?_
    rw [weightedWalkLen_eq_sum, weightedWalkLen_eq_sum]
    apply List.sum_le_sum
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      rw [unnormEdgeLen_apply, unnormEdgeLen_apply]
      exact_mod_cast hle _
  · rw [weightedDistReal_eq_toReal, weightedDistReal_eq_toReal,
      weightedDist_eq_top_of_not_reachable _ hr,
      weightedDist_eq_top_of_not_reachable _ hr]

private lemma ghostChunkRoute_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {den : ℕ} (hden : 0 < den) {scale : ℝ} (hscale : 0 ≤ scale)
    {L : List ℕ} (hL_len : L.length = edges.length) (hL_pos : ∀ w ∈ L, 0 < w)
    {ch : (ℕ × ℕ) × ℕ} (hch1 : ch.1.1 < ch.1.2) (hch2 : ch.1.2 < k)
    (hch_le : ch.2 ≤ den)
    (hreach : (indexedGraph k edges).Reachable ⟨ch.1.1, lt_trans hch1 hch2⟩ ⟨ch.1.2, hch2⟩) :
    let rs := ghostChunkRoute hv L scale hscale ch
    let L' := mwuRouteChunk k edges den L ch
    (∀ u v : Fin k, u.1 < v.1 →
      (rs.map fun r => if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum =
        if (u.1, v.1) = ch.1 then (ch.2 : ℝ) * scale else 0) ∧
    (∀ ei (hei : ei < edges.length),
      let load := (rs.map fun r =>
        r.amount * (r.walk.edges.count (edgeSym2OfIdx hv ei hei) : ℝ)).sum
      (L.getD ei 0 : ℝ) * ((3 : ℝ) / 2) ^ (if load = 0 then (0 : ℝ) else (ch.2 : ℝ) / (den : ℝ)) ≤
        (L'.getD ei 0 : ℝ) ∧
      (load = 0 ∨ load = (ch.2 : ℝ) * scale)) ∧
    ((L'.sum : ℝ) - (L.sum : ℝ) ≤
      (ch.2 : ℝ) / (2 * (den : ℝ)) *
        weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L)
          ⟨ch.1.1, lt_trans hch1 hch2⟩ ⟨ch.1.2, hch2⟩ + (k : ℝ)) := by
  have hu : ch.1.1 < k := lt_trans hch1 hch2
  obtain ⟨⟨d, ps⟩, hget⟩ := Option.isSome_iff_exists.mp
    ((bellmanFord_spec hv L ⟨ch.1.1, hu⟩ ⟨ch.1.2, hch2⟩).mpr hreach)
  obtain ⟨hd_eq, hps_len, hval⟩ := bellmanFord_dist_eq hv L hget
  have hps_nodup : ps.Nodup := bellmanFord_path_nodup hv hL_len hL_pos hget
  have hps_lt : ∀ ei ∈ ps, ei < edges.length := hval.hlt
  let w := hval.exists_walk.choose
  have hw_spec : w.edges = ps.attach.map (fun x => edgeSym2OfIdx hv x.1 (hps_lt x.1 x.2)) ∧
      weightedWalkLen (unnormEdgeLen k edges L) w = (d : ℝ) := hval.exists_walk.choose_spec
  have hrs_eq : ghostChunkRoute hv L scale hscale ch =
      [⟨⟨ch.1.1, hu⟩, ⟨ch.1.2, hch2⟩, w.reverse, (ch.2 : ℝ) * scale,
        mul_nonneg (Nat.cast_nonneg _) hscale⟩] := by
    unfold ghostChunkRoute
    simp only [hu, hch2, ↓reduceDIte]
    split
    · next h => rw [hget] at h; cases h
    · next d' ps' h =>
      rw [hget] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hcount : ∀ ei (hei : ei < edges.length),
      w.reverse.edges.count (edgeSym2OfIdx hv ei hei) = if ei ∈ ps then 1 else 0 := by
    intro ei hei
    rw [SimpleGraph.Walk.edges_reverse, List.count_reverse, hw_spec.1]
    have hinj : Function.Injective
        (fun x : {j // j ∈ ps} => edgeSym2OfIdx hv x.1 (hps_lt x.1 x.2)) := fun a b h =>
      Subtype.ext (edgeSym2OfIdx_injective hv (hps_lt a.1 a.2) (hps_lt b.1 b.2) h)
    by_cases hmem : ei ∈ ps
    · have h1 := List.count_map_of_injective ps.attach
        (fun x : {j // j ∈ ps} => edgeSym2OfIdx hv x.1 (hps_lt x.1 x.2)) hinj ⟨ei, hmem⟩
      rw [h1]
      simp only [hmem, ↓reduceIte]
      exact (List.nodup_iff_count_eq_one.mp (List.nodup_attach.mpr hps_nodup)) ⟨ei, hmem⟩
        (List.mem_attach ps ⟨ei, hmem⟩)
    · simp only [hmem, ↓reduceIte]
      apply List.count_eq_zero.mpr
      intro hin
      rcases List.mem_map.mp hin with ⟨x, _, hx⟩
      have heq := edgeSym2OfIdx_injective hv (hps_lt x.1 x.2) hei hx
      exact hmem (heq ▸ x.2)
  have hL'_get : ∀ ei (hei : ei < edges.length),
      (mwuRouteChunk k edges den L ch).getD ei 0 =
        if ei ∈ ps then mwuUpdateEdge den ch.2 (L.getD ei 0) else L.getD ei 0 := by
    intro ei hei
    rw [mwuRouteChunk_eq_map, List.getD_eq_getElem _ _ (by simp [hei]), List.getElem_map,
      List.getElem_range]
    dsimp only
    rw [hget, Option.map_some, Option.getD_some]
    by_cases hmem : ei ∈ ps
    · have hany : ps.any (fun j => decide (j = ei)) = true :=
        List.any_eq_true.mpr ⟨ei, hmem, decide_eq_true rfl⟩
      simp [hany, hmem]
    · have hany : ps.any (fun j => decide (j = ei)) = false :=
        List.any_eq_false.mpr fun j hj => by
          simp only [decide_eq_true_eq]
          intro heq
          exact hmem (heq ▸ hj)
      simp [hany, hmem]
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    rw [hrs_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases heq : (u.1, v.1) = ch.1
    · have h1 : ch.1.1 = u.1 := (Prod.mk.inj heq).1.symm
      have h2 : ch.1.2 = v.1 := (Prod.mk.inj heq).2.symm
      have hsym : s((⟨ch.1.1, hu⟩ : Fin k), (⟨ch.1.2, hch2⟩ : Fin k)) = s(u, v) := by
        rw [show (⟨ch.1.1, hu⟩ : Fin k) = u from Fin.ext h1,
          show (⟨ch.1.2, hch2⟩ : Fin k) = v from Fin.ext h2]
      simp [hsym, heq]
    · have hne : s((⟨ch.1.1, hu⟩ : Fin k), (⟨ch.1.2, hch2⟩ : Fin k)) ≠ s(u, v) := by
        intro hsym
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact heq (Prod.ext (congrArg Fin.val h1).symm (congrArg Fin.val h2).symm)
        · have c1 := congrArg Fin.val h1
          have c2 := congrArg Fin.val h2
          dsimp at c1 c2; omega
      simp [hne, heq]
  · intro ei hei
    rw [hrs_eq, hL'_get ei hei]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcount ei hei]
    by_cases hmem : ei ∈ ps
    · simp only [hmem, ↓reduceIte, Nat.cast_one, mul_one]
      refine ⟨?_, Or.inr trivial⟩
      split_ifs with h0
      · rw [Real.rpow_zero, mul_one]
        exact_mod_cast mwuUpdateEdge_ge den ch.2 (L.getD ei 0)
      · have hx0 : (0 : ℝ) ≤ (ch.2 : ℝ) / (den : ℝ) := by positivity
        have hx1 : (ch.2 : ℝ) / (den : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hden)]; exact_mod_cast hch_le
        have hrpow := three_halves_rpow_le hx0 hx1
        have hstep := mwuUpdateEdge_real_ge (w := L.getD ei 0) hden hch_le
        have hdiv_eq : (ch.2 : ℝ) / (den : ℝ) / 2 = (ch.2 : ℝ) / (2 * (den : ℝ)) := by ring
        rw [hdiv_eq] at hrpow
        exact (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)).trans hstep
    · simp only [hmem, ↓reduceIte, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, le_rfl,
        true_or, and_self]
  · have hsum_diff :
        ((mwuRouteChunk k edges den L ch).sum : ℝ) - (L.sum : ℝ) =
          ∑ ei : Fin edges.length,
            (((mwuRouteChunk k edges den L ch).getD ei.1 0 : ℝ) - (L.getD ei.1 0 : ℝ)) := by
      have hsumL' : ((mwuRouteChunk k edges den L ch).sum : ℝ) =
          ∑ ei : Fin edges.length, ((mwuRouteChunk k edges den L ch).getD ei.1 0 : ℝ) := by
        have h1 : (∑ ei : Fin edges.length, (mwuRouteChunk k edges den L ch).getD ei.1 0) =
            (mwuRouteChunk k edges den L ch).sum := by
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp [mwuRouteChunk_length])
          intro i hi _
          simp only [List.getElem_ofFn]
          exact List.getD_eq_getElem _ 0 (by simpa [mwuRouteChunk_length] using hi)
        exact_mod_cast h1.symm
      have hsumL : (L.sum : ℝ) = ∑ ei : Fin edges.length, (L.getD ei.1 0 : ℝ) := by
        have h1 : (∑ ei : Fin edges.length, L.getD ei.1 0) = L.sum := by
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp [hL_len])
          intro i hi _
          simp only [List.getElem_ofFn]
          exact List.getD_eq_getElem _ 0 (by omega)
        exact_mod_cast h1.symm
      rw [hsumL', hsumL, Finset.sum_sub_distrib]
    rw [hsum_diff]
    have hterm_le : ∀ ei : Fin edges.length,
        (((mwuRouteChunk k edges den L ch).getD ei.1 0 : ℝ) - (L.getD ei.1 0 : ℝ)) ≤
          if ei.1 ∈ ps then
            (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei.1 0 : ℝ) + 1
          else 0 := by
      intro ei
      rw [hL'_get ei.1 ei.2]
      by_cases hmem : ei.1 ∈ ps
      · simp only [hmem, ↓reduceIte]
        have hle := mwuUpdateEdge_real_le (w := L.getD ei.1 0) hden hch_le
        have hring : (L.getD ei.1 0 : ℝ) * (ch.2 : ℝ) / (2 * (den : ℝ)) =
            (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei.1 0 : ℝ) := by ring
        linarith
      · simp [hmem]
    have hsum_le :
        (∑ ei : Fin edges.length,
          (((mwuRouteChunk k edges den L ch).getD ei.1 0 : ℝ) - (L.getD ei.1 0 : ℝ))) ≤
        ∑ ei : Fin edges.length,
          if ei.1 ∈ ps then (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei.1 0 : ℝ) + 1 else 0 :=
      Finset.sum_le_sum fun ei _ => hterm_le ei
    have hps_sum :
        (∑ ei : Fin edges.length,
          if ei.1 ∈ ps then (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei.1 0 : ℝ) + 1 else 0) =
        (ch.2 : ℝ) / (2 * (den : ℝ)) * (d : ℝ) + (ps.length : ℝ) := by
      have hd_sum : (d : ℝ) = (ps.map fun ei => (L.getD ei 0 : ℝ)).sum := by
        rw [← hw_spec.2, weightedWalkLen_eq_sum, hw_spec.1, List.map_map]
        have hcongr : ps.attach.map
            ((unnormEdgeLen k edges L).len ∘ fun x => edgeSym2OfIdx hv x.1 (hps_lt x.1 x.2)) =
            ps.map fun ei => (L.getD ei 0 : ℝ) := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp only [List.getElem_map, List.getElem_attach, Function.comp_def]
          have hi_ps : i < ps.length := by simpa using hi
          exact unnormEdgeLen_edgeSym2OfIdx hv L ps[i] (hps_lt ps[i] (List.getElem_mem hi_ps))
        rw [hcongr]
      have hfin_eq :
          (∑ ei : Fin edges.length,
            if ei.1 ∈ ps then (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei.1 0 : ℝ) + 1 else 0) =
          (ps.map fun ei => (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei 0 : ℝ) + 1).sum := by
        rw [← List.sum_toFinset _ hps_nodup, ← Finset.sum_filter]
        refine Finset.sum_bij (fun (ei : Fin edges.length) _ => ei.1)
          (fun ei hei => by
            have := (Finset.mem_filter.mp hei).2
            exact List.mem_toFinset.mpr this)
          (fun a _ b _ h => Fin.ext h)
          (fun j hj => ⟨⟨j, hps_lt j (List.mem_toFinset.mp hj)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hj⟩, rfl⟩)
          (fun _ _ => rfl)
      have hmap_add :
          (ps.map fun ei => (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei 0 : ℝ) + 1).sum =
          (ch.2 : ℝ) / (2 * (den : ℝ)) * (ps.map fun ei => (L.getD ei 0 : ℝ)).sum +
            (ps.length : ℝ) := by
        have haux : ∀ l : List ℕ,
            (l.map fun ei => (ch.2 : ℝ) / (2 * (den : ℝ)) * (L.getD ei 0 : ℝ) + 1).sum =
            (ch.2 : ℝ) / (2 * (den : ℝ)) * (l.map fun ei => (L.getD ei 0 : ℝ)).sum +
              (l.length : ℝ) := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
            linarith
        exact haux ps
      rw [hfin_eq, hmap_add, ← hd_sum]
    have hps_le_k : (ps.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hps_len
    rw [hd_eq] at hps_sum
    linarith

/-- Inductive specification of running a list of demand chunks `cs` from initial weights `L`:
(1) exact demand routed for every ordered pair `u < v`, (2) exponential edge-weight lower bound
`L[ei] * (3/2)^(load / (den * scale)) ≤ L_end[ei]`, and (3) additive potential upper bound against
the final weights `L_end`. -/
private lemma ghostRunChunks_bounds {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {den : ℕ} (hden : 0 < den) {scale : ℝ} (hscale : 0 < scale)
    {cs : List ((ℕ × ℕ) × ℕ)}
    (hcs : ∀ ch ∈ cs, ∃ h1 : ch.1.1 < ch.1.2, ∃ h2 : ch.1.2 < k, 0 < ch.2 ∧ ch.2 ≤ den ∧
      (indexedGraph k edges).Reachable ⟨ch.1.1, lt_trans h1 h2⟩ ⟨ch.1.2, h2⟩)
    {L : List ℕ} (hL_len : L.length = edges.length) (hL_pos : ∀ w ∈ L, 0 < w) :
    let res := ghostRunChunks hv den scale hscale.le cs L
    res.2.length = edges.length ∧
    (∀ w ∈ res.2, 0 < w) ∧
    (∀ ei < edges.length, L.getD ei 0 ≤ res.2.getD ei 0) ∧
    (∀ u v : Fin k, u.1 < v.1 →
      (res.1.map fun r => if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum =
        ((cs.filter fun ch => decide (ch.1 = (u.1, v.1))).map Prod.snd).sum * scale) ∧
    (∀ ei (hei : ei < edges.length),
      let load := (res.1.map fun r =>
        r.amount * (r.walk.edges.count (edgeSym2OfIdx hv ei hei) : ℝ)).sum
      (L.getD ei 0 : ℝ) * ((3 : ℝ) / 2) ^ (load / ((den : ℝ) * scale)) ≤
        (res.2.getD ei 0 : ℝ)) ∧
    ((res.2.sum : ℝ) - (L.sum : ℝ) ≤
      (cs.map fun ch =>
        if h : ch.1.1 < k ∧ ch.1.2 < k then
          (ch.2 : ℝ) / (2 * (den : ℝ)) *
            weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges res.2)
              ⟨ch.1.1, h.1⟩ ⟨ch.1.2, h.2⟩
        else 0).sum + (cs.length * k : ℝ)) := by
  induction cs generalizing L with
  | nil =>
    dsimp only [ghostRunChunks]
    refine ⟨hL_len, hL_pos, fun _ _ => le_rfl, fun _ _ _ => by simp, fun ei hei => by simp, ?_⟩
    simp
  | cons ch rest ih =>
    obtain ⟨h1, h2, hch_pos, hch_le, hreach⟩ := hcs ch (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, ∃ h1' : c.1.1 < c.1.2, ∃ h2' : c.1.2 < k, 0 < c.2 ∧ c.2 ≤ den ∧
        (indexedGraph k edges).Reachable ⟨c.1.1, lt_trans h1' h2'⟩ ⟨c.1.2, h2'⟩ :=
      fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    let L1 := mwuRouteChunk k edges den L ch
    have hL1_len : L1.length = edges.length := mwuRouteChunk_length k edges den L ch
    have hL1_ge : ∀ ei < edges.length, L.getD ei 0 ≤ L1.getD ei 0 :=
      fun ei hei => mwuRouteChunk_getD_ge k edges den L ch hei
    have hL1_pos : ∀ w ∈ L1, 0 < w := by
      intro w hw
      obtain ⟨ei, hei, rfl⟩ := List.mem_iff_getElem.mp hw
      have hei' : ei < edges.length := by rwa [← hL1_len]
      have hge := hL1_ge ei hei'
      rw [List.getD_eq_getElem _ _ hei] at hge
      have h0 : 0 < L.getD ei 0 := by
        rw [List.getD_eq_getElem L 0 (by omega)]
        exact hL_pos _ (List.getElem_mem (by omega))
      exact lt_of_lt_of_le h0 hge
    obtain ⟨hstep_dem, hstep_edge, hstep_pot⟩ :=
      ghostChunkRoute_spec hv hden hscale.le hL_len hL_pos h1 h2 hch_le hreach
    obtain ⟨h2_len, h2_pos, h2_ge, h2_dem, h2_edge, h2_pot⟩ := ih hrest hL1_len hL1_pos
    dsimp only [ghostRunChunks]
    refine ⟨h2_len, h2_pos, fun ei hei => (hL1_ge ei hei).trans (h2_ge ei hei), ?_, ?_, ?_⟩
    · intro u v huv
      rw [List.map_append, List.sum_append, hstep_dem u v huv, h2_dem u v huv, List.filter_cons]
      by_cases heq : ch.1 = (u.1, v.1)
      · simp only [heq, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add]
        ring
      · have heq' : ¬((u.1, v.1) = ch.1) := fun h => heq h.symm
        simp [heq, heq']
    · intro ei hei
      rw [List.map_append, List.sum_append]
      obtain ⟨he_step, hload_cases⟩ := hstep_edge ei hei
      have he_rest := h2_edge ei hei
      set l1 := ((ghostChunkRoute hv L scale hscale.le ch).map fun r =>
        r.amount * (r.walk.edges.count (edgeSym2OfIdx hv ei hei) : ℝ)).sum
      set l2 := ((ghostRunChunks hv den scale hscale.le rest L1).1.map fun r =>
        r.amount * (r.walk.edges.count (edgeSym2OfIdx hv ei hei) : ℝ)).sum
      have hexp1 : l1 / ((den : ℝ) * scale) =
          if l1 = 0 then 0 else (ch.2 : ℝ) / (den : ℝ) := by
        rcases hload_cases with h0 | hval
        · simp [h0]
        · have hne : l1 ≠ 0 := by
            rw [hval]
            exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)) hscale.ne'
          simp only [hne, ↓reduceIte]
          rw [hval]
          have hsc_ne : scale ≠ 0 := hscale.ne'
          field_simp [hsc_ne]
      rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), ← mul_assoc, hexp1]
      exact (mul_le_mul_of_nonneg_right he_step (Real.rpow_nonneg (by norm_num) _)).trans he_rest
    · have hL_le_end : ∀ ei, L.getD ei 0 ≤
          (ghostRunChunks hv den scale hscale.le rest L1).2.getD ei 0 := by
        intro ei
        by_cases hei : ei < edges.length
        · exact (hL1_ge ei hei).trans (h2_ge ei hei)
        · rw [List.getD_eq_default L 0 (by omega)]; exact Nat.zero_le _
      have hdist_mono := weightedDistReal_mono_weights (k := k) (edges := edges) hL_le_end
        ⟨ch.1.1, lt_trans h1 h2⟩ ⟨ch.1.2, h2⟩
      have hterm1 : (L1.sum : ℝ) - (L.sum : ℝ) ≤
          (ch.2 : ℝ) / (2 * (den : ℝ)) *
            weightedDistReal (indexedGraph k edges)
              (unnormEdgeLen k edges (ghostRunChunks hv den scale hscale.le rest L1).2)
              ⟨ch.1.1, lt_trans h1 h2⟩ ⟨ch.1.2, h2⟩ + (k : ℝ) := by
        have hnn : (0 : ℝ) ≤ (ch.2 : ℝ) / (2 * (den : ℝ)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdist_mono hnn]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        lt_trans h1 h2, h2, and_self, ↓reduceDIte]
      have hmul : ((rest.length : ℝ) + 1) * (k : ℝ) = (rest.length : ℝ) * (k : ℝ) + (k : ℝ) := by
        ring
      have hcast : ((rest.length * k : ℕ) : ℝ) = (rest.length : ℝ) * (k : ℝ) := by push_cast; rfl
      have hcast2 : (((rest.length + 1) * k : ℕ) : ℝ) = ((rest.length : ℝ) + 1) * (k : ℝ) := by
        push_cast; rfl
      linarith

/-- Ghost accumulation over `t` MWU phases when no phase triggers the dual certificate. -/
private noncomputable def ghostRunPhases {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (A : List ℕ) (p q : ℕ) (scale : ℝ) (hscale : 0 ≤ scale) :
    ℕ → List ℕ → List (FlowRoute (indexedGraph k edges)) × List ℕ
  | 0, L => ([], L)
  | t + 1, L =>
    let (rsPrev, LPrev) := ghostRunPhases hv A p q scale hscale t L
    let cs := (mwuChunks k edges.length A p q).take (edges.length + k * k)
    let (rsStep, LNext) := ghostRunChunks hv (mwuDen A q) scale hscale cs LPrev
    (rsPrev ++ rsStep, LNext)

private lemma mwuIterStep_none_eq {k : ℕ} {edges : List (ℕ × ℕ)} {A : List ℕ} {p q : ℕ}
    {L0 : List ℕ} {T : ℕ}
    (hnone : ((mwuIterStep k edges A p q)^[T] (none, L0)).1 = none) :
    ∀ t ≤ T,
      ((mwuIterStep k edges A p q)^[t] (none, L0)).1 = none ∧
      (t < T → mwuDualPasses k edges A p q
        (mwuPhase k edges A p q ((mwuIterStep k edges A p q)^[t] (none, L0)).2) = false) ∧
      ((mwuIterStep k edges A p q)^[t] (none, L0)).2 = (mwuPhase k edges A p q)^[t] L0 := by
  have hmono : ∀ a b, a ≤ b →
      ((mwuIterStep k edges A p q)^[a] (none, L0)).1.isSome = true →
      ((mwuIterStep k edges A p q)^[b] (none, L0)).1.isSome = true := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact id
    | succ b ih =>
      intro ha
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact ha
      · have hb := ih (Nat.lt_succ_iff.mp hlt) ha
        rw [Function.iterate_succ_apply', mwuIterStep_eq_ite]
        simp only [hb, ↓reduceIte]
  intro t ht
  have ht_none : ((mwuIterStep k edges A p q)^[t] (none, L0)).1 = none := by
    by_contra hne
    have hsome : ((mwuIterStep k edges A p q)^[t] (none, L0)).1.isSome = true :=
      Option.isSome_iff_ne_none.mpr hne
    have hT := hmono t T ht hsome
    rw [hnone] at hT; cases hT
  have hL_eq : ∀ s ≤ T,
      ((mwuIterStep k edges A p q)^[s] (none, L0)).2 = (mwuPhase k edges A p q)^[s] L0 := by
    intro s hs
    induction s with
    | zero => rfl
    | succ s ih =>
      have hs_none : ((mwuIterStep k edges A p q)^[s] (none, L0)).1 = none := by
        by_contra hne
        have hT := hmono s T (by omega) (Option.isSome_iff_ne_none.mpr hne)
        rw [hnone] at hT; cases hT
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mwuIterStep_eq_ite]
      simp only [hs_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [ih (by omega)]
  refine ⟨ht_none, ?_, hL_eq t ht⟩
  intro hlt
  have hsucc_none : ((mwuIterStep k edges A p q)^[t + 1] (none, L0)).1 = none := by
    by_contra hne
    have hT := hmono (t + 1) T hlt (Option.isSome_iff_ne_none.mpr hne)
    rw [hnone] at hT; cases hT
  rw [Function.iterate_succ_apply', mwuIterStep_eq_ite] at hsucc_none
  simp only [ht_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsucc_none
  by_contra hpass
  have hpass' : mwuDualPasses k edges A p q
      (mwuPhase k edges A p q ((mwuIterStep k edges A p q)^[t] (none, L0)).2) = true :=
    Bool.eq_true_of_not_eq_false hpass
  simp only [hpass', ↓reduceIte] at hsucc_none
  cases hsucc_none

/-- **Primal soundness of `mwuConcurrentFlow`**: whenever `mwuConcurrentFlow k edges A p q = none`
on a valid indexed graph where all positive-weight vertex pairs are mutually reachable, the
`A`-product demand is routable with congestion `q / p = 1 / φ`. -/
theorem mwuConcurrentFlow_none_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {A : List ℕ} (hA : A.length = k) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hAsum : 0 < A.sum)
    (hreach : ∀ u v : Fin k, 0 < A.getD u.1 0 → 0 < A.getD v.1 0 →
      (indexedGraph k edges).Reachable u v)
    (hnone : mwuConcurrentFlow k edges A p q = none) :
    Routable (indexedGraph k edges)
      (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)) ((q : ℝ) / (p : ℝ)) := by
  rw [mwuConcurrentFlow_eq_ite] at hnone
  dsimp only at hnone
  by_cases htriv : (edges.isEmpty || decide (mwuTotalDemand k A p = 0)) = true
  · -- Zero off-diagonal product demand: routable with empty flow and congestion `0 ≤ q / p`.
    have hzero : ∀ u v : Fin k, u ≠ v →
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v = 0 := by
      intro u v hne
      have hWtot : totalWeight (natWeight (listWeight k A)) = (A.sum : ℝ) :=
        totalWeight_listWeight hA
      rw [productDemand_val_of_ne _ hne, hWtot, natWeight_apply, natWeight_apply,
        listWeight_apply, listWeight_apply]
      rcases Bool.or_eq_true_iff.mp htriv with hemp | htot0
      · have hed_nil : edges = [] := List.isEmpty_iff.mp hemp
        by_contra hnz
        have hAu : 0 < A.getD u.1 0 := by
          by_contra h0
          have h0' : A.getD u.1 0 = 0 := by omega
          rw [h0'] at hnz; simp at hnz
        have hAv : 0 < A.getD v.1 0 := by
          by_contra h0
          have h0' : A.getD v.1 0 = 0 := by omega
          rw [h0'] at hnz; simp at hnz
        obtain ⟨w⟩ := hreach u v hAu hAv
        cases w with
        | nil => exact hne rfl
        | cons hadj _ =>
          rw [indexedGraph_adj_iff, hed_nil] at hadj; simp at hadj
      · have htot : mwuTotalDemand k A p = 0 := of_decide_eq_true htot0
        have hpair0 : A.getD u.1 0 * A.getD v.1 0 = 0 := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hmem : (u.1, v.1) ∈ mwuPairs k := mem_mwuPairs_iff.mpr ⟨hlt, v.2⟩
            have hle := List.le_sum_of_mem
              (List.mem_map.mpr ⟨(u.1, v.1), hmem, rfl⟩ :
                mwuDemandNum A p u.1 v.1 ∈ (mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2)
            rw [show ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2).sum = 0 from htot]
              at hle
            rw [mwuDemandNum_eq_mul] at hle
            have h0 : p * A.getD u.1 0 * A.getD v.1 0 = 0 := by omega
            rcases Nat.mul_eq_zero.mp h0 with hp0 | hv0
            · rcases Nat.mul_eq_zero.mp hp0 with hp0' | hu0
              · omega
              · rw [hu0, zero_mul]
            · rw [hv0, mul_zero]
          · have hmem : (v.1, u.1) ∈ mwuPairs k := mem_mwuPairs_iff.mpr ⟨hgt, u.2⟩
            have hle := List.le_sum_of_mem
              (List.mem_map.mpr ⟨(v.1, u.1), hmem, rfl⟩ :
                mwuDemandNum A p v.1 u.1 ∈ (mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2)
            rw [show ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2).sum = 0 from htot]
              at hle
            rw [mwuDemandNum_eq_mul] at hle
            have h0 : p * A.getD v.1 0 * A.getD u.1 0 = 0 := by omega
            rcases Nat.mul_eq_zero.mp h0 with hp0 | hu0
            · rcases Nat.mul_eq_zero.mp hp0 with hp0' | hv0
              · omega
              · rw [hv0, mul_zero]
            · rw [hu0, zero_mul]
        have hmul0 : (A.getD u.1 0 : ℝ) * (A.getD v.1 0 : ℝ) = 0 := by exact_mod_cast hpair0
        rw [hmul0, zero_div]
    rw [routable_iff]
    refine ⟨by positivity, ⟨[], fun u v hne => by simp [hzero u v hne]⟩, fun e => ?_⟩
    rw [MulticommodityFlow.edgeLoad_eq_sum]
    simp only [List.map_nil, List.sum_nil]
    positivity
  · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hnone
    by_cases hshort : decide (edges.length * mwuDen A q ≤ 2 * mwuTotalDemand k A p) = true
    · simp only [hshort, ↓reduceIte] at hnone; cases hnone
    · simp only [hshort, Bool.false_eq_true, ↓reduceIte] at hnone
      have hm_pos : 0 < edges.length := by
        simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or] at htriv
        exact List.length_pos_iff.mpr htriv.1
      have hden_pos : 0 < mwuDen A q := Nat.mul_pos hq hAsum
      have hshort_lt : 2 * mwuTotalDemand k A p < edges.length * mwuDen A q := by
        simp only [decide_eq_true_eq, not_le] at hshort; exact hshort
      obtain ⟨hcs_len, hcs_mem, hcs_sum⟩ := mwuChunks_spec hden_pos hshort_lt
      have hcs_take : (mwuChunks k edges.length A p q).take (edges.length + k * k) =
          mwuChunks k edges.length A p q := List.take_of_length_le hcs_len
      set m := edges.length
      set T := mwuPhaseCount m
      set M := mwuInitM k m
      set L0 := List.replicate m M
      have hT_pos : 0 < T := mwuPhaseCount_pos m
      have hM_pos : 0 < M := mwuInitM_pos k m
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hWR : (0 : ℝ) < (A.sum : ℝ) := by exact_mod_cast hAsum
      have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      let scale : ℝ := 1 / ((T : ℝ) * (p : ℝ) * (A.sum : ℝ))
      have hscale_pos : 0 < scale := by positivity
      have hcs_valid : ∀ ch ∈ mwuChunks k m A p q,
          ∃ h1 : ch.1.1 < ch.1.2, ∃ h2 : ch.1.2 < k, 0 < ch.2 ∧ ch.2 ≤ mwuDen A q ∧
            (indexedGraph k edges).Reachable ⟨ch.1.1, lt_trans h1 h2⟩ ⟨ch.1.2, h2⟩ := by
        intro ch hch
        obtain ⟨h1, h2, hc_pos, hc_le, hnum_pos⟩ := hcs_mem ch hch
        have hAu : 0 < A.getD ch.1.1 0 := by
          by_contra h0
          have h0' : A.getD ch.1.1 0 = 0 := by omega
          rw [mwuDemandNum_eq_mul, h0'] at hnum_pos; simp at hnum_pos
        have hAv : 0 < A.getD ch.1.2 0 := by
          by_contra h0
          have h0' : A.getD ch.1.2 0 = 0 := by omega
          rw [mwuDemandNum_eq_mul, h0'] at hnum_pos; simp at hnum_pos
        exact ⟨h1, h2, hc_pos, hc_le, hreach ⟨ch.1.1, lt_trans h1 h2⟩ ⟨ch.1.2, h2⟩ hAu hAv⟩
      have hiter_none := mwuIterStep_none_eq hnone
      -- Prove the inductive phase invariant for `t ≤ T`.
      have hphase_inv : ∀ t ≤ T,
          let res := ghostRunPhases hv A p q scale hscale_pos.le t L0
          res.2 = (mwuPhase k edges A p q)^[t] L0 ∧
          res.2.length = m ∧
          (∀ w ∈ res.2, M ≤ w) ∧
          (∀ u v : Fin k, u.1 < v.1 →
            (res.1.map fun r => if s(r.src, r.dst) = s(u, v) then r.amount else 0).sum =
              (t : ℝ) * (mwuDemandNum A p u.1 v.1 : ℝ) * scale) ∧
          (∀ ei (hei : ei < m),
            let load := (res.1.map fun r =>
              r.amount * (r.walk.edges.count (edgeSym2OfIdx hv ei hei) : ℝ)).sum
            (M : ℝ) * ((3 : ℝ) / 2) ^ (load / ((mwuDen A q : ℝ) * scale)) ≤
              (res.2.getD ei 0 : ℝ)) ∧
          ((res.2.sum : ℝ) ≤ ((32 : ℝ) / 23) ^ t * (L0.sum : ℝ)) := by
        intro t
        induction t with
        | zero =>
          intro _
          dsimp only [ghostRunPhases]
          refine ⟨rfl, List.length_replicate,
            fun w hw => by rw [List.mem_replicate] at hw; exact hw.2.ge,
            fun _ _ _ => by simp, fun ei hei => ?_, by simp⟩
          simp only [List.map_nil, List.sum_nil, zero_div, Real.rpow_zero, mul_one]
          rw [List.getD_eq_getElem L0 0 (by simp [L0, hei]), List.getElem_replicate]
        | succ t ih =>
          intro ht_le
          obtain ⟨h2_eq, h2_len, h2_geM, h2_dem, h2_edge, h2_pot⟩ := ih (by omega)
          have h2_pos : ∀ w ∈ (ghostRunPhases hv A p q scale hscale_pos.le t L0).2, 0 < w :=
            fun w hw => lt_of_lt_of_le hM_pos (h2_geM w hw)
          have hstep := ghostRunChunks_bounds hv hden_pos hscale_pos
            (cs := (mwuChunks k m A p q).take (m + k * k))
            (by rw [hcs_take]; exact hcs_valid) h2_len h2_pos
          obtain ⟨hs_len, _, hs_ge, hs_dem, hs_edge, hs_pot⟩ := hstep
          have hnext_eq :
              (ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2 =
                (mwuPhase k edges A p q)^[t + 1] L0 := by
            simp only [ghostRunPhases, Function.iterate_succ_apply', ← h2_eq]
            exact ghostRunChunks_snd hv (mwuDen A q) scale hscale_pos.le _ _
          have hnext_geM :
              ∀ w ∈ (ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2, M ≤ w := by
            intro w hw
            dsimp only [ghostRunPhases] at hw ⊢
            obtain ⟨ei, hei, rfl⟩ := List.mem_iff_getElem.mp hw
            have hei' : ei < m := by change ei < edges.length; rwa [← hs_len]
            have h1 := hs_ge ei hei'
            rw [List.getD_eq_getElem _ _ hei] at h1
            have h2 : M ≤ (ghostRunPhases hv A p q scale hscale_pos.le t L0).2.getD ei 0 := by
              rw [List.getD_eq_getElem _ _ (by omega)]
              exact h2_geM _ (List.getElem_mem (by omega))
            exact h2.trans h1
          have hdual_fail :
              2 * mwuDualLHS k edges A p
                  (ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2 <
                mwuDen A q *
                  (ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2.sum := by
            have hfail := (hiter_none t (by omega)).2.1 (by omega)
            have hEq2 := (hiter_none t (by omega)).2.2
            rw [hEq2, ← h2_eq] at hfail
            have hLnext_eq : mwuPhase k edges A p q
                (ghostRunPhases hv A p q scale hscale_pos.le t L0).2 =
                (ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2 := by
              simp only [ghostRunPhases]
              exact (ghostRunChunks_snd hv (mwuDen A q) scale hscale_pos.le _ _).symm
            rw [hLnext_eq] at hfail
            exact (mwuDualPasses_eq_false_iff ..).mp hfail
          have hpot_step :
              ((ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2.sum : ℝ) ≤
                ((32 : ℝ) / 23) ^ (t + 1) * (L0.sum : ℝ) := by
            set Lprev := (ghostRunPhases hv A p q scale hscale_pos.le t L0).2
            set Lnext := (ghostRunPhases hv A p q scale hscale_pos.le (t + 1) L0).2
            -- Relate the sum of chunk distances in `hs_pot` to `mwuDualLHS k edges A p Lnext`.
            have hsum_chunks :
                (((mwuChunks k m A p q).take (m + k * k)).map fun ch =>
                  if h : ch.1.1 < k ∧ ch.1.2 < k then
                    (ch.2 : ℝ) / (2 * (mwuDen A q : ℝ)) *
                      weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                        ⟨ch.1.1, h.1⟩ ⟨ch.1.2, h.2⟩
                  else 0).sum =
                (mwuDualLHS k edges A p Lnext : ℝ) / (2 * (mwuDen A q : ℝ)) := by
              rw [hcs_take]
              rw [mwuDualLHS_real_eq hv hA hp Lnext hreach]
              have hsym : ∀ u v : Fin k,
                  (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
                    weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext) u v =
                  (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val v u *
                    weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext) v u := by
                intro u v; rw [(productDemand _ _).symm u v, weightedDistReal_comm]
              -- Partition chunks by pair `uv ∈ mwuPairs k`.
              have hgroup :
                  ((mwuChunks k m A p q).map fun ch =>
                    if h : ch.1.1 < k ∧ ch.1.2 < k then
                      (ch.2 : ℝ) / (2 * (mwuDen A q : ℝ)) *
                        weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                          ⟨ch.1.1, h.1⟩ ⟨ch.1.2, h.2⟩
                    else 0).sum =
                  ((mwuPairs k).map fun uv =>
                    if h : uv.1 < k ∧ uv.2 < k then
                      (mwuDemandNum A p uv.1 uv.2 : ℝ) / (2 * (mwuDen A q : ℝ)) *
                        weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                          ⟨uv.1, h.1⟩ ⟨uv.2, h.2⟩
                    else 0).sum := by
                have hpart : ∀ (f : ℕ × ℕ → ℝ) (cs : List ((ℕ × ℕ) × ℕ)),
                    (∀ ch ∈ cs, ch.1 ∈ mwuPairs k) →
                    (cs.map fun ch => (ch.2 : ℝ) * f ch.1).sum =
                    ((mwuPairs k).map fun uv =>
                      (((cs.filter fun ch => decide (ch.1 = uv)).map Prod.snd).sum : ℝ) *
                        f uv).sum := by
                  intro f cs hmem_cs
                  induction cs with
                  | nil => simp
                  | cons c rs ih_c =>
                    simp only [List.map_cons, List.sum_cons, List.filter_cons]
                    rw [ih_c (fun x hx => hmem_cs x (List.mem_cons_of_mem _ hx))]
                    have hc_in : c.1 ∈ mwuPairs k := hmem_cs c (List.mem_cons_self ..)
                    have hstep_sum :
                        ((mwuPairs k).map fun uv =>
                          (((if decide (c.1 = uv) then
                              c :: rs.filter fun ch => decide (ch.1 = uv)
                            else rs.filter fun ch => decide (ch.1 = uv)).map Prod.snd).sum : ℝ) *
                            f uv).sum =
                        ((mwuPairs k).map fun uv =>
                          ((((rs.filter fun ch => decide (ch.1 = uv)).map Prod.snd).sum : ℝ) *
                            f uv) + (if uv = c.1 then (c.2 : ℝ) * f c.1 else 0)).sum := by
                      congr 1
                      apply List.map_congr_left
                      intro uv _
                      by_cases heq : uv = c.1
                      · subst heq; simp only [decide_true, ↓reduceIte, List.map_cons,
                          List.sum_cons, Nat.cast_add]; ring
                      · have heq' : ¬(c.1 = uv) := fun h => heq h.symm
                        simp [heq, heq']
                    rw [hstep_sum]
                    have hadd : ∀ l : List (ℕ × ℕ), ∀ a b : ℕ × ℕ → ℝ,
                        (l.map fun x => a x + b x).sum = (l.map a).sum + (l.map b).sum := by
                      intro l a b; induction l with
                      | nil => simp
                      | cons x t iht => simp only [List.map_cons, List.sum_cons, iht]; ring
                    have hite : ((mwuPairs k).map fun uv =>
                        if uv = c.1 then (c.2 : ℝ) * f c.1 else 0).sum = (c.2 : ℝ) * f c.1 := by
                      rw [← List.sum_toFinset _ (nodup_mwuPairs k), Finset.sum_ite_eq']
                      simp [hc_in]
                    rw [hadd, hite, add_comm]
                let f : ℕ × ℕ → ℝ := fun uv =>
                  if h : uv.1 < k ∧ uv.2 < k then
                    (1 / (2 * (mwuDen A q : ℝ))) *
                      weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                        ⟨uv.1, h.1⟩ ⟨uv.2, h.2⟩
                  else 0
                have h1 :
                    ((mwuChunks k m A p q).map fun ch =>
                      if h : ch.1.1 < k ∧ ch.1.2 < k then
                        (ch.2 : ℝ) / (2 * (mwuDen A q : ℝ)) *
                          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                            ⟨ch.1.1, h.1⟩ ⟨ch.1.2, h.2⟩
                      else 0).sum =
                    ((mwuChunks k m A p q).map fun ch => (ch.2 : ℝ) * f ch.1).sum := by
                  congr 1; apply List.map_congr_left; intro ch _
                  dsimp only [f]; split_ifs <;> ring
                rw [h1, hpart f _ (fun ch hch => by
                  obtain ⟨a, b, _, _, _⟩ := hcs_mem ch hch; exact mem_mwuPairs_iff.mpr ⟨a, b⟩)]
                congr 1; apply List.map_congr_left; intro uv huv
                rw [hcs_sum uv huv]
                dsimp only [f]; split_ifs <;> ring
              rw [hgroup]
              have hdiag : ∀ u : Fin k,
                  (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u u *
                    weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext) u u = 0 :=
                fun u => by rw [(productDemand _ _).diag_zero u, zero_mul]
              rw [unorderedPairSum_fin_eq_mwuPairs _ hsym hdiag (fun uv =>
                if h : uv.1 < k ∧ uv.2 < k then
                  (mwuDemandNum A p uv.1 uv.2 : ℝ) / ((p : ℝ) * (A.sum : ℝ)) *
                    weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                      ⟨uv.1, h.1⟩ ⟨uv.2, h.2⟩
                else 0)]
              · have hmul_sum :
                    (p : ℝ) * (A.sum : ℝ) *
                      ((mwuPairs k).map fun uv =>
                        if h : uv.1 < k ∧ uv.2 < k then
                          (mwuDemandNum A p uv.1 uv.2 : ℝ) / ((p : ℝ) * (A.sum : ℝ)) *
                            weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                              ⟨uv.1, h.1⟩ ⟨uv.2, h.2⟩
                        else 0).sum / (2 * (mwuDen A q : ℝ)) =
                    ((mwuPairs k).map fun uv =>
                      (p : ℝ) * (A.sum : ℝ) *
                        (if h : uv.1 < k ∧ uv.2 < k then
                          (mwuDemandNum A p uv.1 uv.2 : ℝ) / ((p : ℝ) * (A.sum : ℝ)) *
                            weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges Lnext)
                              ⟨uv.1, h.1⟩ ⟨uv.2, h.2⟩
                        else 0) / (2 * (mwuDen A q : ℝ))).sum := by
                  have hlin : ∀ (c : ℝ) (l : List (ℕ × ℕ)) (g : ℕ × ℕ → ℝ),
                      c * (l.map g).sum = (l.map fun x => c * g x).sum := by
                    intro c l g; induction l with
                    | nil => simp
                    | cons x t iht => simp only [List.map_cons, List.sum_cons, mul_add, iht]
                  have hdiv : ∀ (c : ℝ) (l : List (ℕ × ℕ)) (g : ℕ × ℕ → ℝ),
                      (l.map g).sum / c = (l.map fun x => g x / c).sum := by
                    intro c l g; induction l with
                    | nil => simp
                    | cons x t iht => simp only [List.map_cons, List.sum_cons, iht, add_div]
                  rw [hlin, hdiv]
                rw [hmul_sum]
                congr 1; apply List.map_congr_left; intro uv _
                split_ifs
                · field_simp [hpR.ne', hWR.ne']
                · simp
              · intro u v huv
                have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ huv
                simp only [u.2, v.2, and_self, ↓reduceDIte]
                rw [productDemand_val_of_ne _ hne, totalWeight_listWeight hA,
                  natWeight_apply, natWeight_apply, listWeight_apply, listWeight_apply,
                  mwuDemandNum_eq_mul]
                push_cast
                field_simp [hpR.ne', hWR.ne']
            have hLnext_def : Lnext =
                (ghostRunChunks hv (mwuDen A q) scale hscale_pos.le
                  ((mwuChunks k m A p q).take (m + k * k)) Lprev).2 := rfl
            rw [← hLnext_def] at hs_pot
            rw [hsum_chunks] at hs_pot
            have hdual_r :
                (mwuDualLHS k edges A p Lnext : ℝ) / (2 * (mwuDen A q : ℝ)) <
                  (Lnext.sum : ℝ) / 4 := by
              have hdenR : (0 : ℝ) < (mwuDen A q : ℝ) := by exact_mod_cast hden_pos
              have h1 : 2 * (mwuDualLHS k edges A p Lnext : ℝ) <
                  (mwuDen A q : ℝ) * (Lnext.sum : ℝ) := by exact_mod_cast hdual_fail
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
              linarith
            have hadd_small :
                (((mwuChunks k m A p q).take (m + k * k)).length : ℝ) * (k : ℝ) ≤
                  (Lnext.sum : ℝ) / 32 := by
              have hlen_le : ((mwuChunks k m A p q).take (m + k * k)).length ≤ m + k * k := by
                rw [hcs_take]; exact hcs_len
              have hLnext_len : Lnext.length = m := hs_len
              have hLsum_ge : m * M ≤ Lnext.sum := by
                have h1 : (List.replicate m M).sum ≤ Lnext.sum := by
                  have hsum_eq : (List.replicate m M).sum = ∑ ei : Fin m, M := by
                    simp [List.sum_replicate]
                  have hsum_Lnext : Lnext.sum = ∑ ei : Fin m, Lnext.getD ei.1 0 := by
                    rw [← List.sum_ofFn]
                    congr 1
                    apply List.ext_getElem (by simp [hLnext_len])
                    intro i hi _
                    simp only [List.getElem_ofFn]
                    exact (List.getD_eq_getElem Lnext 0 (by omega)).symm
                  rw [hsum_eq, hsum_Lnext]
                  refine Finset.sum_le_sum fun ei _ => ?_
                  rw [List.getD_eq_getElem Lnext 0 (by omega)]
                  exact hnext_geM _ (List.getElem_mem (by omega))
                simpa [List.sum_replicate] using h1
              have hnat : 32 * (((mwuChunks k m A p q).take (m + k * k)).length * k) ≤
                  Lnext.sum := by
                have h32 : 32 * ((m + k * k) * k) ≤ M := mul_le_mwuInitM k m
                have h1 : 32 * (((mwuChunks k m A p q).take (m + k * k)).length * k) ≤
                    32 * ((m + k * k) * k) :=
                  Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right k hlen_le)
                have h2 : M ≤ m * M := Nat.le_mul_of_pos_left M hm_pos
                omega
              have hreal : 32 * ((((mwuChunks k m A p q).take (m + k * k)).length : ℝ) * (k : ℝ)) ≤
                  (Lnext.sum : ℝ) := by exact_mod_cast hnat
              linarith
            have hstep_ratio : (Lnext.sum : ℝ) ≤ ((32 : ℝ) / 23) * (Lprev.sum : ℝ) := by
              linarith
            calc (Lnext.sum : ℝ) ≤ ((32 : ℝ) / 23) * (Lprev.sum : ℝ) := hstep_ratio
              _ ≤ ((32 : ℝ) / 23) * (((32 : ℝ) / 23) ^ t * (L0.sum : ℝ)) :=
                mul_le_mul_of_nonneg_left h2_pot (by norm_num)
              _ = ((32 : ℝ) / 23) ^ (t + 1) * (L0.sum : ℝ) := by rw [pow_succ]; ring
          refine ⟨hnext_eq, hs_len, hnext_geM, ?_, ?_, hpot_step⟩
          · intro u v huv
            simp only [ghostRunPhases, List.map_append, List.sum_append]
            rw [h2_dem u v huv, hs_dem u v huv, hcs_take,
              hcs_sum (u.1, v.1) (mem_mwuPairs_iff.mpr ⟨huv, v.2⟩), Nat.cast_add, Nat.cast_one]
            ring
          · intro ei hei
            simp only [ghostRunPhases, List.map_append, List.sum_append]
            have h1 := h2_edge ei hei
            have h2 := hs_edge ei hei
            rw [add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _)).trans h2
      have hT_all := hphase_inv T le_rfl
      dsimp only at hT_all
      set finalRes := ghostRunPhases hv A p q scale hscale_pos.le T L0
      obtain ⟨_, hT_len, _, hT_dem, hT_edge, hT_pot⟩ := hT_all
      -- Build the explicit `MulticommodityFlow` from `finalRes.1`.
      rw [routable_iff]
      refine ⟨by positivity, ⟨finalRes.1, ?_⟩, ?_⟩
      · intro u v hne
        have hWtot : totalWeight (natWeight (listWeight k A)) = (A.sum : ℝ) :=
          totalWeight_listWeight hA
        rw [productDemand_val_of_ne _ hne, hWtot, natWeight_apply, natWeight_apply,
          listWeight_apply, listWeight_apply]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · refine Eq.trans (b := (T : ℝ) * (mwuDemandNum A p u.1 v.1 : ℝ) * scale) ?_ ?_
          · rw [← hT_dem u v hlt]
            exact congrArg List.sum (List.map_congr_left fun r _ => by
              by_cases h : s(r.src, r.dst) = s(u, v) <;> simp [h])
          · rw [mwuDemandNum_eq_mul]
            dsimp only [scale]
            rw [Nat.cast_mul, Nat.cast_mul]
            field_simp [hTR.ne', hpR.ne', hWR.ne']
        · refine Eq.trans (b := (T : ℝ) * (mwuDemandNum A p v.1 u.1 : ℝ) * scale) ?_ ?_
          · rw [← hT_dem v u hgt]
            exact congrArg List.sum (List.map_congr_left fun r _ => by
              rw [Sym2.eq_swap (a := u) (b := v)]
              by_cases h : s(r.src, r.dst) = s(v, u) <;> simp [h])
          · rw [mwuDemandNum_eq_mul]
            dsimp only [scale]
            rw [Nat.cast_mul, Nat.cast_mul]
            field_simp [hTR.ne', hpR.ne', hWR.ne']
      · intro e
        rw [MulticommodityFlow.edgeLoad_eq_sum]
        by_cases he : e ∈ (indexedGraph k edges).edgeFinset
        · -- Find unique edge index `ei < m` with `e = edgeSym2OfIdx hv ei hei`.
          have hex : ∃ ei, ∃ hei : ei < m, edgeSym2OfIdx hv ei hei = e := by
            induction e using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, indexedGraph_adj_iff] at he
              rcases he.2 with hmem | hmem
              · let ei := edges.idxOf (a.1, b.1)
                have hei : ei < m := List.idxOf_lt_length_of_mem hmem
                have hget : edges[ei] = (a.1, b.1) := List.getElem_idxOf hei
                have h1k : edges[ei].1 < k := by rw [hget]; exact a.2
                have h2k : edges[ei].2 < k := by rw [hget]; exact b.2
                refine ⟨ei, hei, ?_⟩
                rw [edgeSym2OfIdx_eq hv ei hei h1k h2k]
                have ha : (⟨edges[ei].1, h1k⟩ : Fin k) = a := Fin.ext (by dsimp only; rw [hget])
                have hb : (⟨edges[ei].2, h2k⟩ : Fin k) = b := Fin.ext (by dsimp only; rw [hget])
                rw [ha, hb]
              · let ei := edges.idxOf (b.1, a.1)
                have hei : ei < m := List.idxOf_lt_length_of_mem hmem
                have hget : edges[ei] = (b.1, a.1) := List.getElem_idxOf hei
                have h1k : edges[ei].1 < k := by rw [hget]; exact b.2
                have h2k : edges[ei].2 < k := by rw [hget]; exact a.2
                refine ⟨ei, hei, ?_⟩
                rw [edgeSym2OfIdx_eq hv ei hei h1k h2k]
                have ha : (⟨edges[ei].1, h1k⟩ : Fin k) = b := Fin.ext (by dsimp only; rw [hget])
                have hb : (⟨edges[ei].2, h2k⟩ : Fin k) = a := Fin.ext (by dsimp only; rw [hget])
                rw [ha, hb, Sym2.eq_swap]
          obtain ⟨ei, hei, rfl⟩ := hex
          set load := (finalRes.1.map fun r =>
            r.amount * (r.walk.edges.count (edgeSym2OfIdx hv ei hei) : ℝ)).sum
          have h1 := hT_edge ei hei
          have h2 : (finalRes.2.getD ei 0 : ℝ) ≤ (finalRes.2.sum : ℝ) := by
            have : finalRes.2.getD ei 0 ≤ finalRes.2.sum := by
              rw [List.getD_eq_getElem _ 0 (by omega)]
              exact List.le_sum_of_mem (List.getElem_mem (by omega))
            exact_mod_cast this
          have hL0_sum : (L0.sum : ℝ) = (m : ℝ) * (M : ℝ) := by
            have : L0.sum = m * M := by simp [L0, List.sum_replicate]
            exact_mod_cast this
          have hchain : (M : ℝ) * ((3 : ℝ) / 2) ^ (load / ((mwuDen A q : ℝ) * scale)) ≤
              ((32 : ℝ) / 23) ^ T * ((m : ℝ) * (M : ℝ)) := by
            rw [← hL0_sum]; exact h1.trans (h2.trans hT_pot)
          have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
          have hcancel : ((3 : ℝ) / 2) ^ (load / ((mwuDen A q : ℝ) * scale)) ≤
              ((32 : ℝ) / 23) ^ T * (m : ℝ) := by
            nlinarith
          -- Bound `m < (69/64)^T` using `(69/64)^10 > 2` and `2^(clog 2 (m + 1) + 1) > m`.
          have hm_lt_pow : (m : ℝ) < ((69 : ℝ) / 64) ^ T := by
            set c := Nat.clog 2 (m + 1) + 1
            have hm_lt_2 : m < 2 ^ c := by
              have hle : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) :=
                Nat.le_pow_clog (by norm_num) (m + 1)
              have hpow : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ c :=
                Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
              omega
            have h10 : (2 : ℝ) < ((69 : ℝ) / 64) ^ 10 := by norm_num
            have hT_eq : T = 10 * c := rfl
            rw [hT_eq, pow_mul]
            calc (m : ℝ) < ((2 ^ c : ℕ) : ℝ) := by exact_mod_cast hm_lt_2
              _ = (2 : ℝ) ^ c := by push_cast; rfl
              _ < (((69 : ℝ) / 64) ^ 10) ^ c :=
                pow_lt_pow_left₀ h10 (by positivity) (by positivity)
          have hlt_pow : ((3 : ℝ) / 2) ^ (load / ((mwuDen A q : ℝ) * scale)) <
              ((3 : ℝ) / 2) ^ (T : ℝ) := by
            have hprod : ((32 : ℝ) / 23) ^ T * ((69 : ℝ) / 64) ^ T = ((3 : ℝ) / 2) ^ T := by
              rw [← mul_pow]; norm_num
            calc ((3 : ℝ) / 2) ^ (load / ((mwuDen A q : ℝ) * scale))
                ≤ ((32 : ℝ) / 23) ^ T * (m : ℝ) := hcancel
              _ < ((32 : ℝ) / 23) ^ T * ((69 : ℝ) / 64) ^ T :=
                mul_lt_mul_of_pos_left hm_lt_pow (by positivity)
              _ = ((3 : ℝ) / 2) ^ T := hprod
              _ = ((3 : ℝ) / 2) ^ (T : ℝ) := (Real.rpow_natCast _ _).symm
          have hF_lt_T : load / ((mwuDen A q : ℝ) * scale) < (T : ℝ) :=
            (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3 / 2)).mp hlt_pow
          have hden_scale_pos : 0 < (mwuDen A q : ℝ) * scale := by
            have : (0 : ℝ) < (mwuDen A q : ℝ) := by exact_mod_cast hden_pos
            positivity
          have hload_lt : load < (T : ℝ) * ((mwuDen A q : ℝ) * scale) :=
            (div_lt_iff₀ hden_scale_pos).mp hF_lt_T
          have hrhs_eq : (T : ℝ) * ((mwuDen A q : ℝ) * scale) = (q : ℝ) / (p : ℝ) := by
            rw [mwuDen_eq_mul]
            dsimp only [scale]
            rw [Nat.cast_mul]
            field_simp [hTR.ne', hpR.ne', hWR.ne']
          linarith
        · -- Non-edge: no walk in `indexedGraph k edges` uses `e`, so load is `0 ≤ q / p`.
          have hzero : (finalRes.1.map fun r => r.amount * (r.walk.edges.count e : ℝ)).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
            have hnot : e ∉ r.walk.edges := fun hm =>
              he (SimpleGraph.mem_edgeFinset.mpr (r.walk.edges_subset_edgeSet hm))
            simp [List.count_eq_zero.mpr hnot]
          rw [hzero]; positivity

end MWUPrimalSoundness


end Papers.arxiv_2602_15015
