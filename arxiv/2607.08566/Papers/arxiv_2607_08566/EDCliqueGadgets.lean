module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.CliqueGadgets
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ED-String `$k$-clique` Gadgets and Canonical Word-RAM Encodings (Section 4.2)

This module formalizes the ED-string `$k$-clique` gadgets (`main.tex:403-438`, **Lemma 12** and
**Corollary 13**), together with canonical injective Word-RAM encodings (`encEDStringNat`,
`encGDStringNat`, `encWordNat`) and pre-sorted lexicographic order theorems for all six clique
gadget segments.

## Main definitions

* `Papers.arxiv_2607_08566.edCliqueText`, `Papers.arxiv_2607_08566.edCliquePattern`:
  the ED string `T̃^k_G = S̃(G) · E(G)^{k-2} · Γ(G) · E(G)^{k-2} · T̃(G)` and pattern `P̃_S`.
* `Papers.arxiv_2607_08566.encEDStringNat`, `Papers.arxiv_2607_08566.encGDStringNat`,
  `Papers.arxiv_2607_08566.encWordNat`: canonical injective Word-RAM encodings over `ℕ`.

## Main results

* `Papers.arxiv_2607_08566.lemma_ed_reduction`: **Lemma 12** (`lem:ed-reduction`,
  `main.tex:432-434`).
* `Papers.arxiv_2607_08566.corollary_ed_reduction`: **Corollary 13** (`cor:ed-reduction`,
  `main.tex:436-438`).
* `Papers.arxiv_2607_08566.sort_gdStartSeg`, `Papers.arxiv_2607_08566.sort_gdEndSeg`,
  `Papers.arxiv_2607_08566.sort_gdEdgeSeg`, `Papers.arxiv_2607_08566.sort_edStartSeg`,
  `Papers.arxiv_2607_08566.sort_edEndSeg`, `Papers.arxiv_2607_08566.sort_edConnSeg`:
  all six gadget segments emit in already-sorted lexicographic order.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
* Karl Bringmann, Allan Grønlund, and Kasper Green Larsen, *A dichotomy for regular expression
  membership testing*, FOCS 2016.
-/

public section

namespace Papers.arxiv_2607_08566

/-! ### 5. ED-string clique gadgets (Lemma 12 & Corollary 13) -/

/-- ED start gadget `s̃(v_i) = $ M[1..i-1]` (`$ = n + 1`, `main.tex:405`). -/
@[expose] def edVertexStart (n : ℕ) (v : Fin n) : List ℕ :=
  [n + 1] ++ (cliqueM n).take v.val

/-- Explicit concatenation form of `edVertexStart n v`. -/
theorem edVertexStart_eq (n : ℕ) (v : Fin n) :
    edVertexStart n v = [n + 1] ++ (cliqueM n).take v.val := rfl

/-- ED end gadget `t̃(v_i) = M[i..n] $` (`main.tex:406`). -/
@[expose] def edVertexEnd (n : ℕ) (v : Fin n) : List ℕ :=
  (cliqueM n).drop v.val ++ [n + 1]

/-- Explicit concatenation form of `edVertexEnd n v`. -/
theorem edVertexEnd_eq (n : ℕ) (v : Fin n) :
    edVertexEnd n v = (cliqueM n).drop v.val ++ [n + 1] := rfl

/-- ED connector gadget `g(v_i, v_j) = M[i..n] $ ? $ M[1..j-1]` (`? = n + 2`,
`main.tex:407`). -/
@[expose] def edConnStr (n : ℕ) (u v : Fin n) : List ℕ :=
  (cliqueM n).drop u.val ++ [n + 1, n + 2, n + 1] ++ (cliqueM n).take v.val

/-- Explicit concatenation form of `edConnStr n u v`. -/
theorem edConnStr_eq (n : ℕ) (u v : Fin n) :
    edConnStr n u v =
      (cliqueM n).drop u.val ++ [n + 1, n + 2, n + 1] ++ (cliqueM n).take v.val := rfl

/-- ED start segment `S̃(G) = { s̃(v) : v ∈ V(G) }` (`main.tex:412`). -/
@[expose] def edStartSeg (n : ℕ) (hn : 0 < n) : EDSegment ℕ where
  strings := Finset.univ.image (edVertexStart n)
  nonempty := ⟨edVertexStart n ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- ED end segment `T̃(G) = { t̃(v) : v ∈ V(G) }` (`main.tex:413`). -/
@[expose] def edEndSeg (n : ℕ) (hn : 0 < n) : EDSegment ℕ where
  strings := Finset.univ.image (edVertexEnd n)
  nonempty := ⟨edVertexEnd n ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- ED connector segment `Γ(G) = { g(u, v) : (u, v) ∈ E(G) }` (`main.tex:414`). -/
@[expose] def edConnSeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ∃ u v, G.Adj u v) : EDSegment ℕ where
  strings := (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).image
    fun p ↦ edConnStr n p.1 p.2
  nonempty := by
    obtain ⟨u, v, huv⟩ := hE
    exact ⟨edConnStr n u v,
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩⟩

/-- Core ED string `T̃^k_G = S̃(G) · E(G)^{k-2} · Γ(G) · E(G)^{k-2} · T̃(G)` (`main.tex:420`). -/
@[expose] def edCliqueTextCore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (hn : 0 < n) (hE : ∃ u v, G.Adj u v) : EDString ℕ :=
  ⟨[edStartSeg n hn] ++ List.replicate (k - 2) (gdEdgeSeg G hE).toEDSegment ++
    [edConnSeg G hE] ++ List.replicate (k - 2) (gdEdgeSeg G hE).toEDSegment ++
    [edEndSeg n hn]⟩

/-- Explicit constructor form of `edCliqueTextCore`. -/
theorem edCliqueTextCore_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (hn : 0 < n) (hE : ∃ u v, G.Adj u v) :
    edCliqueTextCore G k hn hE =
      ⟨[edStartSeg n hn] ++ List.replicate (k - 2) (gdEdgeSeg G hE).toEDSegment ++
        [edConnSeg G hE] ++ List.replicate (k - 2) (gdEdgeSeg G hE).toEDSegment ++
        [edEndSeg n hn]⟩ := rfl

/-- Total ED string `T̃^k_G` for any graph `G` on `Fin n` (`main.tex:420`): equals
`edCliqueTextCore` when `0 < n` and `E(G) ≠ ∅`, and `gdDummyText.toEDString` otherwise. -/
@[expose] def edCliqueText {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    EDString ℕ :=
  if h : 0 < n ∧ ∃ u v, G.Adj u v then
    edCliqueTextCore G k h.1 h.2
  else
    gdDummyText.toEDString

/-- Case-split characterization of `edCliqueText`. -/
theorem edCliqueText_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    edCliqueText G k =
      if h : 0 < n ∧ ∃ u v, G.Adj u v then edCliqueTextCore G k h.1 h.2
      else gdDummyText.toEDString := rfl

/-- ED query pattern `P̃_S = $ P_S $ ? $ P_S $` (`main.tex:427`). -/
@[expose] def edCliquePattern (n : ℕ) (S : List (Fin n)) : List ℕ :=
  [n + 1] ++ gdCliquePattern n S ++ [n + 1, n + 2, n + 1] ++ gdCliquePattern n S ++ [n + 1]

/-- Explicit concatenation form of `edCliquePattern n S`. -/
theorem edCliquePattern_eq (n : ℕ) (S : List (Fin n)) :
    edCliquePattern n S =
      [n + 1] ++ gdCliquePattern n S ++ [n + 1, n + 2, n + 1] ++
        gdCliquePattern n S ++ [n + 1] := rfl

@[simp]
theorem edCliquePattern_length (n : ℕ) (S : List (Fin n)) :
    (edCliquePattern n S).length = 2 * ((S.length + 1) * n + 3 * S.length) + 5 := by
  simp only [edCliquePattern, List.length_append, List.length_cons, List.length_nil,
    gdCliquePattern_length]
  ring

private theorem dollar_not_mem_edgeChain (n : ℕ) (uL : Fin n) (es : List (Fin n × Fin n))
    (uR : Fin n) : n + 1 ∉ joinWith 0 (edgeChainBlocks n uL es uR) := by
  rw [joinWith_edgeChainBlocks]
  have hM : ∀ x ∈ cliqueM n, x ≠ n + 1 := fun x hx ↦ by
    have := (lt_succ_of_mem_cliqueM hx).2; omega
  have htake : n + 1 ∉ (cliqueM n).take uL.val := fun h ↦ hM _ (List.mem_of_mem_take h) rfl
  have hdrop : n + 1 ∉ (cliqueM n).drop uR.val := fun h ↦ hM _ (List.mem_of_mem_drop h) rfl
  simp only [List.mem_append, List.mem_flatMap, not_or, htake, hdrop, not_false_eq_true, and_true,
    true_and]
  rintro ⟨p, _, hp⟩
  simp only [gdEdgeStr_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (h | h | h | h) | h
  · exact hM _ (List.mem_of_mem_drop h) rfl
  · omega
  · have := p.2.isLt; omega
  · omega
  · exact hM _ (List.mem_of_mem_take h) rfl

/-- If both `P` and `W` begin with `d`, end with `d`, and contain the exact same number of
occurrences of `d`, then `P <:+: W` implies `P = W`. -/
private theorem eq_of_infix_of_ends_and_count {d : ℕ} {P W : List ℕ}
    (hW_head : ∃ W', W = d :: W') (hW_last : ∃ W', W = W' ++ [d])
    (hcnt : P.count d = W.count d) (hinf : P <:+: W) : P = W := by
  obtain ⟨pref, suff, heq⟩ := hinf
  have hc := congrArg (List.count d) heq
  rw [List.count_append, List.count_append, hcnt] at hc
  have hdp : d ∉ pref := List.count_eq_zero.mp (by omega)
  have hds : d ∉ suff := List.count_eq_zero.mp (by omega)
  have hpref : pref = [] := by
    cases pref with
    | nil => rfl
    | cons a as =>
      obtain ⟨W', rfl⟩ := hW_head
      simp only [List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) hdp
  have hsuff : suff = [] := by
    cases suff using List.reverseRecOn with
    | nil => rfl
    | append_singleton as a =>
      obtain ⟨W', rfl⟩ := hW_last
      have heq' : (pref ++ P ++ as) ++ [a] = W' ++ [d] := by simpa [List.append_assoc] using heq
      have ha : a = d := (List.append_inj_right' heq' rfl |> List.singleton_inj.mp)
      exact absurd (ha ▸ List.mem_append_right as (List.mem_singleton_self a)) hds
  subst hpref; subst hsuff
  simpa using heq

/-- **Lemma 12** (`lem:ed-reduction`, `main.tex:432-434`, adapted from [bringmannDichotomy2016]):
for `k ≥ 2`, a graph `G` on `n` vertices, and any `(k - 2)`-clique `S`, the pattern `P̃_S` occurs
in `T̃^k_G` if and only if there exist two vertices `u, v` such that `S ∪ {u, v}` is a `k`-clique
in `G`. -/
theorem lemma_ed_reduction {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : List (Fin n)) (hlen : S.length = k - 2)
    (hclique : G.IsNClique (k - 2) S.toFinset) :
    (edCliqueText G k).Occurs (edCliquePattern n S) ↔
      ∃ u v : Fin n, G.IsNClique k (insert u (insert v S.toFinset)) := by
  by_cases hvalid : 0 < n ∧ ∃ u v, G.Adj u v
  · obtain ⟨hn, hE⟩ := hvalid
    have htext : edCliqueText G k = edCliqueTextCore G k hn hE := by
      simp [edCliqueText, hn, hE]
    rw [htext]
    have hlang : ∀ W, W ∈ (edCliqueTextCore G k hn hE).language ↔
        ∃ (u₀ u v v₀ : Fin n) (esL esR : List (Fin n × Fin n)),
          esL.length = k - 2 ∧ esR.length = k - 2 ∧
          (∀ p ∈ esL, G.Adj p.1 p.2) ∧ (∀ p ∈ esR, G.Adj p.1 p.2) ∧ G.Adj u v ∧
          W = [n + 1] ++ joinWith (n + 1)
            [joinWith 0 (edgeChainBlocks n u₀ esL u), [n + 2],
             joinWith 0 (edgeChainBlocks n v esR v₀)] ++ [n + 1] := by
      intro W
      have hseg : edCliqueTextCore G k hn hE =
          (EDString.mk [edStartSeg n hn]).append
            ((EDString.mk (List.replicate (k - 2) (gdEdgeSeg G hE).toEDSegment)).append
              ((EDString.mk [edConnSeg G hE]).append
                ((EDString.mk (List.replicate (k - 2) (gdEdgeSeg G hE).toEDSegment)).append
                  (EDString.mk [edEndSeg n hn])))) := by
        simp [edCliqueTextCore, EDString.append_mk, List.append_assoc]
      rw [hseg, EDString.language_append, EDString.language_append, EDString.language_append,
        EDString.language_append, mem_stringProd_iff]
      constructor
      · rintro ⟨s, hs, _, ⟨mL, hmL, _, ⟨g, hg, _, ⟨mR, hmR, t, ht, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        simp only [EDString.language_mk_singleton, edStartSeg, Finset.mem_coe, Finset.mem_image,
          Finset.mem_univ, true_and] at hs
        simp only [EDString.language_mk_singleton, edEndSeg, Finset.mem_coe, Finset.mem_image,
          Finset.mem_univ, true_and] at ht
        simp only [EDString.language_mk_singleton, edConnSeg, Finset.mem_coe, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and] at hg
        obtain ⟨u₀, rfl⟩ := hs
        obtain ⟨v₀, rfl⟩ := ht
        obtain ⟨⟨u, v⟩, huv, rfl⟩ := hg
        obtain ⟨esL, hlenL, hadjL, rfl⟩ :=
          (mem_language_replicate_edgeSeg G hE (k - 2) mL).mp hmL
        obtain ⟨esR, hlenR, hadjR, rfl⟩ :=
          (mem_language_replicate_edgeSeg G hE (k - 2) mR).mp hmR
        refine ⟨u₀, u, v, v₀, esL, esR, hlenL, hlenR, hadjL, hadjR, huv, ?_⟩
        simp only [joinWith_cons_cons, joinWith_singleton, joinWith_edgeChainBlocks,
          edVertexStart, edVertexEnd, edConnStr, List.append_assoc, List.cons_append,
          List.nil_append]
      · rintro ⟨u₀, u, v, v₀, esL, esR, hlenL, hlenR, hadjL, hadjR, huv, rfl⟩
        refine ⟨edVertexStart n u₀, ?_, _,
          ⟨esL.flatMap fun p ↦ gdEdgeStr n p.1 p.2,
            (mem_language_replicate_edgeSeg G hE (k - 2) _).mpr ⟨esL, hlenL, hadjL, rfl⟩,
            _, ⟨edConnStr n u v, ?_, _,
              ⟨esR.flatMap fun p ↦ gdEdgeStr n p.1 p.2,
                (mem_language_replicate_edgeSeg G hE (k - 2) _).mpr ⟨esR, hlenR, hadjR, rfl⟩,
                edVertexEnd n v₀, ?_, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        · simp [edStartSeg]
        · simp only [EDString.language_mk_singleton, edConnSeg, Finset.mem_coe, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(u, v), huv, rfl⟩
        · simp [edEndSeg]
        · simp only [joinWith_cons_cons, joinWith_singleton, joinWith_edgeChainBlocks,
            edVertexStart, edVertexEnd, edConnStr, List.append_assoc, List.cons_append,
            List.nil_append]
    have hpat_eq : edCliquePattern n S =
        [n + 1] ++ joinWith (n + 1) [gdCliquePattern n S, [n + 2], gdCliquePattern n S] ++
          [n + 1] := by
      simp [edCliquePattern, joinWith_cons_cons, joinWith_singleton, List.append_assoc]
    have hd_pat : n + 1 ∉ gdCliquePattern n S := fun hm ↦ by
      have := gdCliquePattern_le_n hm; omega
    constructor
    · rintro ⟨W, hW, hinf⟩
      obtain ⟨u₀, u, v, v₀, esL, esR, hlenL, hlenR, hadjL, hadjR, huv, rfl⟩ := (hlang W).mp hW
      have hW_free : ∀ b ∈ [joinWith 0 (edgeChainBlocks n u₀ esL u), [n + 2],
          joinWith 0 (edgeChainBlocks n v esR v₀)], n + 1 ∉ b := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact dollar_not_mem_edgeChain n u₀ esL u
        · simp
        · exact dollar_not_mem_edgeChain n v esR v₀
      have hP_free : ∀ b ∈ [gdCliquePattern n S, [n + 2], gdCliquePattern n S], n + 1 ∉ b := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> simp [hd_pat]
      have hcnt : (edCliquePattern n S).count (n + 1) =
          ([n + 1] ++ joinWith (n + 1) [joinWith 0 (edgeChainBlocks n u₀ esL u), [n + 2],
            joinWith 0 (edgeChainBlocks n v esR v₀)] ++ [n + 1]).count (n + 1) := by
        rw [hpat_eq]
        simp only [List.count_append, List.count_singleton_self,
          count_joinWith (List.cons_ne_nil _ _) hP_free,
          count_joinWith (List.cons_ne_nil _ _) hW_free, List.length_cons, List.length_nil]
      have hEq := eq_of_infix_of_ends_and_count
        ⟨joinWith (n + 1) [joinWith 0 (edgeChainBlocks n u₀ esL u), [n + 2],
          joinWith 0 (edgeChainBlocks n v esR v₀)] ++ [n + 1], by simp⟩
        ⟨[n + 1] ++ joinWith (n + 1) [joinWith 0 (edgeChainBlocks n u₀ esL u), [n + 2],
          joinWith 0 (edgeChainBlocks n v esR v₀)], rfl⟩
        hcnt hinf
      rw [hpat_eq] at hEq
      have hmid := List.append_cancel_left (List.append_cancel_right hEq)
      have hblocks := joinWith_inj (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hP_free hW_free
        hmid
      simp only [List.cons.injEq, true_and, and_true] at hblocks
      obtain ⟨hL_eq, hR_eq⟩ := hblocks
      rw [← joinWith_patBlocks n S] at hL_eq hR_eq
      have hblL := joinWith_inj (patBlocks_ne_nil n S) (edgeChainBlocks_ne_nil n u₀ esL u)
        (patBlocks_zero_free n S) (edgeChainBlocks_zero_free n u₀ esL u) hL_eq
      have hblR := joinWith_inj (patBlocks_ne_nil n S) (edgeChainBlocks_ne_nil n v esR v₀)
        (patBlocks_zero_free n S) (edgeChainBlocks_zero_free n v esR v₀) hR_eq
      -- Left chain forces every edge in `esL` to be `(u, S[r])`.
      have hu_adj : ∀ w ∈ S, G.Adj u w := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hw
        have hdst : ∀ j (hj : j < esL.length), (esL[j]'hj).2 = S[j]'(by omega) := by
          intro j hj
          have hget := congrArg (fun l : List (List ℕ) ↦ l[2 * j + 1]?) hblL
          rw [List.getElem?_eq_getElem (by rw [patBlocks_length]; omega),
            List.getElem?_eq_getElem (by rw [edgeChainBlocks_length]; omega)] at hget
          have heq := Option.some.inj hget
          rw [patBlocks_getElem_odd n S j (by omega),
            edgeChainBlocks_getElem_odd n u₀ esL u j hj] at heq
          simp only [List.cons.injEq, and_true] at heq
          exact Fin.ext (by omega)
        have hsrc : ∀ j (hj : j < esL.length), (esL[j]'hj).1 = u := by
          -- Induct backwards from `esL.length - 1` down to `0` using the last block.
          have hback : ∀ d (hd : d < esL.length),
              (esL[esL.length - 1 - d]'(by omega)).1 = u := by
            intro d
            induction d with
            | zero =>
              intro hd
              have hget := congrArg (fun l : List (List ℕ) ↦ l[2 * esL.length]?) hblL
              rw [List.getElem?_eq_getElem (by rw [patBlocks_length]; omega),
                List.getElem?_eq_getElem (by rw [edgeChainBlocks_length]; omega)] at hget
              have heq := Option.some.inj hget
              have hpl : (patBlocks n S)[2 * esL.length]'(by rw [patBlocks_length]; omega) =
                  cliqueM n := by
                have hlen_eq : esL.length = S.length := by omega
                simpa [hlen_eq] using patBlocks_getElem_even n S S.length (le_refl _)
              rw [hpl, edgeChainBlocks_getElem_last n u₀ esL u (by omega)] at heq
              have hlen_e := congrArg List.length heq
              simp only [cliqueM_length, List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left (Nat.le_of_lt (esL[esL.length - 1]'(by omega)).1.isLt)] at hlen_e
              exact Fin.ext (by have := u.isLt; simp only [Nat.sub_zero]; omega)
            | succ d ih =>
              intro hd
              have hnext := ih (by omega)
              set j := esL.length - 1 - (d + 1)
              have hj1 : j + 1 < esL.length := by omega
              have hget := congrArg (fun l : List (List ℕ) ↦ l[2 * (j + 1)]?) hblL
              rw [List.getElem?_eq_getElem (by rw [patBlocks_length]; omega),
                List.getElem?_eq_getElem (by rw [edgeChainBlocks_length]; omega)] at hget
              have heq := Option.some.inj hget
              rw [patBlocks_getElem_even n S (j + 1) (by omega),
                edgeChainBlocks_getElem_even_interior n u₀ esL u j hj1] at heq
              have hlen_e := congrArg List.length heq
              simp only [cliqueM_length, List.length_append, List.length_take, List.length_drop,
                Nat.min_eq_left (Nat.le_of_lt (esL[j]'(by omega)).1.isLt)] at hlen_e
              have hidx : j + 1 = esL.length - 1 - d := by omega
              have hfin : (esL[j]'(by omega)).1.val = (esL[j + 1]'hj1).1.val := by
                have := (esL[j + 1]'hj1).1.isLt; omega
              exact Fin.ext (hfin.trans (by simpa [hidx] using congrArg Fin.val hnext))
          intro j hj
          have hsub : esL.length - 1 - (esL.length - 1 - j) = j := by omega
          simpa [hsub] using hback (esL.length - 1 - j) (by omega)
        have hres : r < esL.length := by omega
        have hadj := hadjL (esL[r]'hres) (List.getElem_mem hres)
        rw [hsrc r hres, hdst r hres] at hadj
        exact hadj
      -- Right chain forces every edge in `esR` to be `(v, S[r])`.
      have hv_adj : ∀ w ∈ S, G.Adj v w := by
        intro w hw
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hw
        have hdst : ∀ j (hj : j < esR.length), (esR[j]'hj).2 = S[j]'(by omega) := by
          intro j hj
          have hget := congrArg (fun l : List (List ℕ) ↦ l[2 * j + 1]?) hblR
          rw [List.getElem?_eq_getElem (by rw [patBlocks_length]; omega),
            List.getElem?_eq_getElem (by rw [edgeChainBlocks_length]; omega)] at hget
          have heq := Option.some.inj hget
          rw [patBlocks_getElem_odd n S j (by omega),
            edgeChainBlocks_getElem_odd n v esR v₀ j hj] at heq
          simp only [List.cons.injEq, and_true] at heq
          exact Fin.ext (by omega)
        have hsrc : ∀ j (hj : j < esR.length), (esR[j]'hj).1 = v := by
          intro j
          induction j with
          | zero =>
            intro hj
            have hget := congrArg (fun l : List (List ℕ) ↦ l[0]?) hblR
            rw [List.getElem?_eq_getElem (by rw [patBlocks_length]; omega),
              List.getElem?_eq_getElem (by rw [edgeChainBlocks_length]; omega)] at hget
            have heq := Option.some.inj hget
            have hpl : (patBlocks n S)[0]'(by rw [patBlocks_length]; omega) = cliqueM n :=
              patBlocks_getElem_even n S 0 (Nat.zero_le _)
            rw [hpl, edgeChainBlocks_getElem_zero_of_pos n v esR v₀ hj] at heq
            have hlen_e := congrArg List.length heq
            simp only [cliqueM_length, List.length_append, List.length_take, List.length_drop,
              Nat.min_eq_left (Nat.le_of_lt v.isLt)] at hlen_e
            exact Fin.ext (by have := (esR[0]'hj).1.isLt; omega)
          | succ j ih =>
            intro hj
            have hprev := ih (by omega)
            have hget := congrArg (fun l : List (List ℕ) ↦ l[2 * (j + 1)]?) hblR
            rw [List.getElem?_eq_getElem (by rw [patBlocks_length]; omega),
              List.getElem?_eq_getElem (by rw [edgeChainBlocks_length]; omega)] at hget
            have heq := Option.some.inj hget
            rw [patBlocks_getElem_even n S (j + 1) (by omega),
              edgeChainBlocks_getElem_even_interior n v esR v₀ j hj] at heq
            have hlen_e := congrArg List.length heq
            simp only [cliqueM_length, List.length_append, List.length_take, List.length_drop,
              Nat.min_eq_left (Nat.le_of_lt (esR[j]'(by omega)).1.isLt)] at hlen_e
            have hfin : (esR[j + 1]'hj).1.val = (esR[j]'(by omega)).1.val := by
              have := (esR[j + 1]'hj).1.isLt; omega
            exact Fin.ext (hfin.trans (congrArg Fin.val hprev))
        have hres : r < esR.length := by omega
        have hadj := hadjR (esR[r]'hres) (List.getElem_mem hres)
        rw [hsrc r hres, hdst r hres] at hadj
        exact hadj
      have hcl_v : G.IsNClique (k - 1) (insert v S.toFinset) := by
        rw [show k - 1 = (k - 2) + 1 by omega]
        exact hclique.insert fun w hw ↦ hv_adj w (List.mem_toFinset.mp hw)
      refine ⟨u, v, ?_⟩
      rw [show k = (k - 1) + 1 by omega]
      apply hcl_v.insert
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact huv
      · exact hu_adj w (List.mem_toFinset.mp hwS)
    · rintro ⟨u, v, hcl⟩
      have hv_not_S : v ∉ S.toFinset := by
        intro hm
        have h1 := hcl.card_eq
        rw [Finset.insert_eq_of_mem hm] at h1
        have h2 := Finset.card_insert_le u S.toFinset
        rw [hclique.card_eq] at h2; omega
      have hu_not_vS : u ∉ insert v S.toFinset := by
        intro hm
        have h1 := hcl.card_eq
        rw [Finset.insert_eq_of_mem hm, Finset.card_insert_of_notMem hv_not_S,
          hclique.card_eq] at h1
        omega
      have huv : G.Adj u v := hcl.isClique (Finset.mem_insert_self u _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
        (fun h ↦ hu_not_vS (by rw [h]; exact Finset.mem_insert_self v _))
      have hu_adj : ∀ w ∈ S, G.Adj u w := fun w hw ↦
        hcl.isClique (Finset.mem_insert_self u _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw)))
          (fun h ↦ hu_not_vS (by
            rw [h]; exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw)))
      have hv_adj : ∀ w ∈ S, G.Adj v w := fun w hw ↦
        hcl.isClique (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hw)))
          (fun h ↦ hv_not_S (by rw [h]; exact List.mem_toFinset.mpr hw))
      have hchain : ∀ (a : Fin n) (L : List (Fin n)),
          joinWith 0 (edgeChainBlocks n a (L.map fun w ↦ (a, w)) a) = gdCliquePattern n L := by
        intro a L
        rw [joinWith_edgeChainBlocks]
        induction L with
        | nil => simp [gdCliquePattern_eq, List.take_append_drop]
        | cons w rest ih =>
          simp only [List.map_cons, List.flatMap_cons, gdEdgeStr_eq, gdCliquePattern_eq]
          calc (cliqueM n).take a.val ++
                (((cliqueM n).drop a.val ++ [0, w.val + 1, 0] ++ (cliqueM n).take a.val) ++
                  ((rest.map fun w ↦ (a, w)).flatMap fun p ↦ gdEdgeStr n p.1 p.2)) ++
                (cliqueM n).drop a.val
              = ((cliqueM n).take a.val ++ (cliqueM n).drop a.val) ++
                  ([0, w.val + 1, 0] ++
                    ((cliqueM n).take a.val ++
                      ((rest.map fun w ↦ (a, w)).flatMap fun p ↦ gdEdgeStr n p.1 p.2) ++
                      (cliqueM n).drop a.val)) := by simp only [List.append_assoc]
            _ = cliqueM n ++ ([0, w.val + 1, 0] ++ gdCliquePattern n rest) := by
                rw [List.take_append_drop, ih]
            _ = cliqueM n ++ ([0, w.val + 1, 0] ++ cliqueM n ++
                  rest.flatMap fun w ↦ [0, w.val + 1, 0] ++ cliqueM n) := by
                simp only [gdCliquePattern_eq, List.append_assoc]
      refine ⟨edCliquePattern n S, ?_, List.infix_refl _⟩
      rw [hpat_eq, hlang]
      refine ⟨u, u, v, v, S.map fun w ↦ (u, w), S.map fun w ↦ (v, w),
        by simp [hlen], by simp [hlen], ?_, ?_, huv, ?_⟩
      · intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact hu_adj w hw
      · intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact hv_adj w hw
      · rw [hchain u S, hchain v S]
  · -- Degenerate case: `n = 0` or `G` has no edges.
    simp only [edCliqueText, hvalid, ↓reduceDIte]
    constructor
    · rintro ⟨W, hW, pref, suff, heq⟩
      exfalso
      simp only [gdDummyText_eq, GDString.toEDString_mk, List.map_cons, List.map_nil,
        EDString.language_mk_singleton, GDSegment.toEDSegment_strings, Finset.coe_singleton,
        Set.mem_singleton_iff] at hW
      subst hW
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append, edCliquePattern_length, List.length_singleton] at hlen_eq
      omega
    · rintro ⟨u, v, hcl⟩
      exfalso
      have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ u))
      have hcard_ge : 2 ≤ (insert u (insert v S.toFinset)).card := by rw [hcl.card_eq]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (insert u (insert v S.toFinset)).card)
      exact hvalid ⟨hn, x, y, hcl.isClique hx hy hxy⟩

/-- **Corollary 13** (`cor:ed-reduction`, `main.tex:436-438`): size, length, and pattern-length
bounds for `edCliqueText` and `edCliquePattern`, together with the exact 2-vertex extension
equivalence. -/
theorem corollary_ed_reduction {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (edCliqueText G k).length ≤ 2 * k - 1 ∧
    (edCliqueText G k).size ≤
      2 * n * (n + 1) + n ^ 2 * (2 * n + 3) + 2 * (k - 2) * n ^ 2 * (n + 3) + 1 ∧
    ∀ S : List (Fin n), S.length = k - 2 → G.IsNClique (k - 2) S.toFinset →
      (edCliquePattern n S).length = 2 * ((k - 1) * n + 3 * (k - 2)) + 5 ∧
      ((edCliqueText G k).Occurs (edCliquePattern n S) ↔
        ∃ u v : Fin n, G.IsNClique k (insert u (insert v S.toFinset))) := by
  have hlen_b : (edCliqueText G k).length ≤ 2 * k - 1 := by
    unfold edCliqueText
    split_ifs with h
    · simp [edCliqueTextCore, EDString.length_mk]; omega
    · simp [gdDummyText_eq, GDString.toEDString_mk, EDString.length_mk]; omega
  have hsize_b : (edCliqueText G k).size ≤
      2 * n * (n + 1) + n ^ 2 * (2 * n + 3) + 2 * (k - 2) * n ^ 2 * (n + 3) + 1 := by
    unfold edCliqueText
    split_ifs with h
    · rcases h with ⟨hn, hE⟩
      have hstart : (edStartSeg n hn).size ≤ n * (n + 1) := by
        calc (edStartSeg n hn).size
            = ∑ s ∈ (edStartSeg n hn).strings, max s.length 1 := rfl
          _ ≤ ∑ _s ∈ (edStartSeg n hn).strings, (n + 1) := by
              apply Finset.sum_le_sum; intro s hs
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
              simp only [edVertexStart, List.length_append, List.length_singleton,
                List.length_take, cliqueM_length]
              omega
          _ = (edStartSeg n hn).strings.card * (n + 1) := by simp
          _ ≤ n * (n + 1) := Nat.mul_le_mul_right _
              (Finset.card_image_le.trans (by simp))
      have hend : (edEndSeg n hn).size ≤ n * (n + 1) := by
        calc (edEndSeg n hn).size
            = ∑ s ∈ (edEndSeg n hn).strings, max s.length 1 := rfl
          _ ≤ ∑ _s ∈ (edEndSeg n hn).strings, (n + 1) := by
              apply Finset.sum_le_sum; intro s hs
              obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
              simp only [edVertexEnd, List.length_append, List.length_singleton,
                List.length_drop, cliqueM_length]
              omega
          _ = (edEndSeg n hn).strings.card * (n + 1) := by simp
          _ ≤ n * (n + 1) := Nat.mul_le_mul_right _
              (Finset.card_image_le.trans (by simp))
      have hconn : (edConnSeg G hE).size ≤ n ^ 2 * (2 * n + 3) := by
        calc (edConnSeg G hE).size
            = ∑ s ∈ (edConnSeg G hE).strings, max s.length 1 := rfl
          _ ≤ ∑ _s ∈ (edConnSeg G hE).strings, (2 * n + 3) := by
              apply Finset.sum_le_sum; intro s hs
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
              simp only [edConnStr, List.length_append, List.length_drop, List.length_take,
                List.length_cons, List.length_nil, cliqueM_length]
              omega
          _ = (edConnSeg G hE).strings.card * (2 * n + 3) := by simp
          _ ≤ (n * n) * (2 * n + 3) := Nat.mul_le_mul_right _
              (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp)))
          _ = n ^ 2 * (2 * n + 3) := by ring
      have hedge : (gdEdgeSeg G hE).toEDSegment.size ≤ n ^ 2 * (n + 3) := by
        rw [← GDSegment.size_eq_toEDSegment_size, GDSegment.size_eq_width_mul_card,
          GDSegment.card_eq_strings_card]
        have hc : (gdEdgeSeg G hE).strings.card ≤ n * n :=
          Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by
            simp [Fintype.card_prod]))
        have hwid : (gdEdgeSeg G hE).width = n + 3 := rfl
        rw [hwid]
        calc (n + 3) * (gdEdgeSeg G hE).strings.card ≤ (n + 3) * (n * n) :=
              Nat.mul_le_mul_left _ hc
          _ = n ^ 2 * (n + 3) := by ring
      have htot : (edCliqueTextCore G k hn hE).size =
          (edStartSeg n hn).size + (k - 2) * (gdEdgeSeg G hE).toEDSegment.size +
            (edConnSeg G hE).size + (k - 2) * (gdEdgeSeg G hE).toEDSegment.size +
            (edEndSeg n hn).size := by
        simp [edCliqueTextCore, EDString.size_mk, List.map_replicate, List.sum_replicate,
          smul_eq_mul]; ring
      rw [htot]
      have h2e : (k - 2) * (gdEdgeSeg G hE).toEDSegment.size +
          (k - 2) * (gdEdgeSeg G hE).toEDSegment.size ≤ 2 * (k - 2) * n ^ 2 * (n + 3) := by
        have hmul := Nat.mul_le_mul_left (k - 2) hedge
        linarith only [hmul, show 2 * ((k - 2) * (n ^ 2 * (n + 3))) =
          2 * (k - 2) * n ^ 2 * (n + 3) by ring]
      linarith only [hstart, hend, hconn, h2e]
    · simp [gdDummyText_eq, GDString.toEDString_mk, EDString.size_mk,
        GDSegment.toEDSegment_strings, EDSegment.size_eq_sum]
  refine ⟨hlen_b, hsize_b, fun S hlen hcl ↦ ?_⟩
  refine ⟨?_, lemma_ed_reduction hk G S hlen hcl⟩
  rw [edCliquePattern_length, hlen]
  have : k - 2 + 1 = k - 1 := by omega
  rw [this]

/-! ### 6. Canonical Word-RAM encodings for `EDString ℕ`, `GDString ℕ`, and `List ℕ` -/

/-- Decidable total lexicographic order on `List ℕ` (`[] ≤ l`; head-first comparison). -/
@[expose] def natListRel : List ℕ → List ℕ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ natListRel xs ys)

instance decidableNatListRel : DecidableRel natListRel := fun xs ys ↦ by
  induction xs generalizing ys with
  | nil => exact isTrue trivial
  | cons a xs ih =>
    cases ys with
    | nil => exact isFalse id
    | cons b ys =>
      have := ih ys
      exact inferInstanceAs (Decidable (a < b ∨ (a = b ∧ natListRel xs ys)))

private theorem natListRel_refl (xs : List ℕ) : natListRel xs xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact Or.inr ⟨rfl, ih⟩

theorem natListRel_antisymm : ∀ xs ys : List ℕ,
    natListRel xs ys → natListRel ys xs → xs = ys := by
  intro xs
  induction xs with
  | nil => intro ys _ h2; cases ys with | nil => rfl | cons _ _ => exact False.elim h2
  | cons a xs ih =>
    intro ys h1 h2
    cases ys with
    | nil => exact False.elim h1
    | cons b ys =>
      rcases h1 with hlt | ⟨rfl, h1'⟩
      · rcases h2 with hgt | ⟨rfl, _⟩ <;> omega
      · rcases h2 with hgt | ⟨_, h2'⟩
        · omega
        · exact congrArg (a :: ·) (ih ys h1' h2')

theorem natListRel_trans : ∀ xs ys zs : List ℕ,
    natListRel xs ys → natListRel ys zs → natListRel xs zs := by
  intro xs
  induction xs with
  | nil => intros; trivial
  | cons a xs ih =>
    intro ys zs h1 h2
    cases ys with
    | nil => exact False.elim h1
    | cons b ys =>
      cases zs with
      | nil => exact False.elim h2
      | cons c zs =>
        rcases h1 with hlt1 | ⟨rfl, h1'⟩
        · rcases h2 with hlt2 | ⟨rfl, _⟩
          · exact Or.inl (lt_trans hlt1 hlt2)
          · exact Or.inl hlt1
        · rcases h2 with hlt2 | ⟨rfl, h2'⟩
          · exact Or.inl hlt2
          · exact Or.inr ⟨rfl, ih ys zs h1' h2'⟩

theorem natListRel_total : ∀ xs ys : List ℕ, natListRel xs ys ∨ natListRel ys xs := by
  intro xs
  induction xs with
  | nil => intro _; exact Or.inl trivial
  | cons a xs ih =>
    intro ys
    cases ys with
    | nil => exact Or.inr trivial
    | cons b ys =>
      by_cases hab : a < b
      · exact Or.inl (Or.inl hab)
      · by_cases hba : b < a
        · exact Or.inr (Or.inl hba)
        · have heq : a = b := by omega
          subst heq
          rcases ih ys with h | h
          · exact Or.inl (Or.inr ⟨rfl, h⟩)
          · exact Or.inr (Or.inr ⟨rfl, h⟩)

instance instAntisymmNatListRel : Std.Antisymm natListRel :=
  ⟨natListRel_antisymm⟩
instance instTotalNatListRel : Std.Total natListRel :=
  ⟨natListRel_total⟩
instance instTransNatListRel : IsTrans (List ℕ) natListRel :=
  ⟨natListRel_trans⟩

/-- Canonical Word-RAM encoding of a pattern over `ℕ`: `[P.length] ++ P`. -/
@[expose] def encWordNat (P : List ℕ) : List ℕ :=
  P.length :: P

/-- Explicit cons form of `encWordNat P`. -/
theorem encWordNat_eq (P : List ℕ) : encWordNat P = P.length :: P := rfl

@[simp]
theorem encWordNat_length (P : List ℕ) : (encWordNat P).length = P.length + 1 := rfl

theorem encWordNat_injective : Function.Injective encWordNat := by
  intro P₁ P₂ h
  simp only [encWordNat, List.cons.injEq] at h
  exact h.2

/-- Canonical Word-RAM encoding of a single `EDSegment ℕ`:
`[card] ++ flatMap (fun s ↦ s.length :: s) (seg.strings.sort natListRel)`. -/
@[expose] def encEDSegmentNat (seg : EDSegment ℕ) : List ℕ :=
  seg.strings.card :: (seg.strings.sort natListRel).flatMap fun s ↦ s.length :: s

/-- Explicit cons-flatMap form of `encEDSegmentNat seg`. -/
theorem encEDSegmentNat_eq (seg : EDSegment ℕ) :
    encEDSegmentNat seg =
      seg.strings.card :: (seg.strings.sort natListRel).flatMap fun s ↦ s.length :: s := rfl

/-- Canonical Word-RAM encoding of an `EDString ℕ`:
`[T.length] ++ T.segments.flatMap encEDSegmentNat`. -/
@[expose] def encEDStringNat (T : EDString ℕ) : List ℕ :=
  T.segments.length :: T.segments.flatMap encEDSegmentNat

/-- Explicit cons-flatMap form of `encEDStringNat T`. -/
theorem encEDStringNat_eq (T : EDString ℕ) :
    encEDStringNat T = T.segments.length :: T.segments.flatMap encEDSegmentNat := rfl

/-- Canonical Word-RAM encoding of a `GDString ℕ`, delegating to `encEDStringNat T.toEDString`. -/
@[expose] def encGDStringNat (T : GDString ℕ) : List ℕ :=
  encEDStringNat T.toEDString

/-- Characterization of `encGDStringNat T` via `encEDStringNat T.toEDString`. -/
theorem encGDStringNat_eq (T : GDString ℕ) :
    encGDStringNat T = encEDStringNat T.toEDString := rfl

/-- Encoded length of an `EDSegment ℕ` is at most `1 + 2 * seg.size`. -/
theorem encEDSegmentNat_length_le (seg : EDSegment ℕ) :
    (encEDSegmentNat seg).length ≤ 1 + 2 * seg.size := by
  simp only [encEDSegmentNat, List.length_cons, List.length_flatMap, List.length_cons]
  have hperm := Finset.sort_perm_toList seg.strings natListRel
  have hsum : ((seg.strings.sort natListRel).map fun s : List ℕ ↦ s.length + 1).sum =
      ∑ s ∈ seg.strings, (s.length + 1) := by
    rw [hperm.map _ |>.sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum]
  have hle : ∑ s ∈ seg.strings, (s.length + 1) ≤ 2 * seg.size := by
    rw [EDSegment.size_eq_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _; omega
  omega

/-- Encoded length of an `EDString ℕ` is at most `1 + 3 * T.size`. -/
theorem encEDStringNat_length_le (T : EDString ℕ) :
    (encEDStringNat T).length ≤ 1 + 3 * T.size := by
  rcases T with ⟨segs⟩
  simp only [encEDStringNat, EDString.size_mk, List.length_cons, List.length_flatMap]
  suffices h : (segs.map fun s ↦ (encEDSegmentNat s).length).sum ≤
      3 * (segs.map EDSegment.size).sum by omega
  induction segs with
  | nil => simp
  | cons seg rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := encEDSegmentNat_length_le seg
    have hpos := seg.size_pos
    omega

/-- Encoded length of a `GDString ℕ` is at most `1 + 3 * T.size`. -/
theorem encGDStringNat_length_le (T : GDString ℕ) :
    (encGDStringNat T).length ≤ 1 + 3 * T.size := by
  have hsz : T.toEDString.size = T.size := by
    rw [GDString.size_eq_sum_map, EDString.size_eq_sum_map, GDString.toEDString_segments,
      List.map_map]
    congr 1; apply List.map_congr_left; intro s _
    exact (GDSegment.size_eq_toEDSegment_size s).symm
  rw [encGDStringNat, ← hsz]
  exact encEDStringNat_length_le T.toEDString

/-- Helper: decoding prefix of length-prefixed blocks is injective. -/
private theorem flatMap_lenPrefix_append_inj {xs ys : List (List ℕ)} {r₁ r₂ : List ℕ}
    (hlen : xs.length = ys.length)
    (heq : (xs.flatMap fun s ↦ s.length :: s) ++ r₁ =
      (ys.flatMap fun s ↦ s.length :: s) ++ r₂) :
    xs = ys ∧ r₁ = r₂ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simpa using heq
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq] at heq
      obtain ⟨hab_len, htail⟩ := heq
      have hab : a = b := by
        have h1 := congrArg (List.take a.length) htail
        rw [List.take_left, hab_len, List.take_left] at h1
        exact h1
      subst hab
      have hrest := List.append_cancel_left htail
      obtain ⟨has, hr⟩ := ih (by simpa using hlen) hrest
      exact ⟨congrArg (a :: ·) has, hr⟩

/-- `encEDSegmentNat` is prefix-free (hence injective). -/
private theorem encEDSegmentNat_append_inj {s₁ s₂ : EDSegment ℕ} {r₁ r₂ : List ℕ}
    (heq : encEDSegmentNat s₁ ++ r₁ = encEDSegmentNat s₂ ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  simp only [encEDSegmentNat, List.cons_append, List.cons.injEq] at heq
  obtain ⟨hcard, htail⟩ := heq
  have hlen : (s₁.strings.sort natListRel).length = (s₂.strings.sort natListRel).length := by
    simp [hcard]
  obtain ⟨hsort, hr⟩ := flatMap_lenPrefix_append_inj hlen htail
  have hset : s₁.strings = s₂.strings := by
    ext x
    rw [← Finset.mem_sort natListRel, ← Finset.mem_sort natListRel, hsort]
  exact ⟨EDSegment.ext hset, hr⟩

/-- `encEDStringNat` is injective on `EDString ℕ`. -/
theorem encEDStringNat_injective : Function.Injective encEDStringNat := by
  intro T₁ T₂ h
  rcases T₁ with ⟨segs₁⟩
  rcases T₂ with ⟨segs₂⟩
  simp only [encEDStringNat, List.cons.injEq] at h
  obtain ⟨hlen, hflat⟩ := h
  have hgen : ∀ (l₁ l₂ : List (EDSegment ℕ)), l₁.length = l₂.length →
      l₁.flatMap encEDSegmentNat = l₂.flatMap encEDSegmentNat → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl _; cases l₂ with | nil => rfl | cons _ _ => simp at hl
    | cons a as ih =>
      intro l₂ hl hf
      cases l₂ with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.flatMap_cons] at hf
        obtain ⟨rfl, hrest⟩ := encEDSegmentNat_append_inj hf
        exact congrArg (a :: ·) (ih bs (by simpa using hl) hrest)
  exact congrArg EDString.mk (hgen segs₁ segs₂ hlen hflat)

/-- `GDString.toEDString` is injective (segment width is uniquely determined by nonemptiness). -/
theorem gdString_toEDString_injective : Function.Injective (GDString.toEDString (α := ℕ)) := by
  intro T₁ T₂ h
  rcases T₁ with ⟨segs₁⟩
  rcases T₂ with ⟨segs₂⟩
  have hsegs : segs₁.map GDSegment.toEDSegment = segs₂.map GDSegment.toEDSegment :=
    congrArg EDString.segments h
  have hseg_inj : Function.Injective (GDSegment.toEDSegment (α := ℕ)) := by
    intro a b hab
    have hstr : a.strings = b.strings := congrArg EDSegment.strings hab
    obtain ⟨s, hs⟩ := a.nonempty
    have hwid : a.width = b.width :=
      (a.length_eq s hs).symm.trans (b.length_eq s (hstr ▸ hs))
    exact GDSegment.ext hwid hstr
  exact congrArg GDString.mk (List.map_injective_iff.mpr hseg_inj hsegs)

/-- `encGDStringNat` is injective on `GDString ℕ`. -/
theorem encGDStringNat_injective : Function.Injective encGDStringNat :=
  encEDStringNat_injective.comp gdString_toEDString_injective

/-! ### 7. Pre-sorted lexicographic order of all six clique gadget segments -/

private theorem natListRel_strict_of_append_lt {p : List ℕ} {a b : ℕ} {u v : List ℕ}
    (hab : a < b) : natListRel (p ++ a :: u) (p ++ b :: v) := by
  induction p with
  | nil => exact Or.inl hab
  | cons x xs ih => exact Or.inr ⟨rfl, ih⟩

private theorem natListRel_of_prefix {p u : List ℕ} : natListRel p (p ++ u) := by
  induction p with
  | nil => trivial
  | cons x xs ih => exact Or.inr ⟨rfl, ih⟩

private theorem natListRel_append_left {p u v : List ℕ} (h : natListRel u v) :
    natListRel (p ++ u) (p ++ v) := by
  induction p with
  | nil => exact h
  | cons x xs ih => exact Or.inr ⟨rfl, ih⟩

private theorem sort_eq_of_pairwise {S : Finset (List ℕ)} {L : List (List ℕ)}
    (hnd : L.Nodup) (hpair : L.Pairwise natListRel) (hmem : ∀ s, s ∈ L ↔ s ∈ S) :
    S.sort natListRel = L := by
  have hperm : (S.sort natListRel).Perm L := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup S natListRel) hnd]
    intro s; rw [Finset.mem_sort, hmem]
  exact hperm.eq_of_pairwise' (Finset.pairwise_sort S natListRel) hpair

private theorem gdVertexStart_strict_mono {n : ℕ} {u v : Fin n} (huv : u.val < v.val) :
    natListRel (gdVertexStart n u) (gdVertexStart n v) ∧ gdVertexStart n u ≠ gdVertexStart n v := by
  have hsplit_u : gdVertexStart n u =
      List.replicate (n - v.val) 0 ++ (0 :: (List.replicate (v.val - u.val - 1) 0 ++
        (cliqueM n).take u.val)) := by
    have hadd : n - u.val = (n - v.val) + ((v.val - u.val - 1) + 1) := by omega
    simp only [gdVertexStart_eq, hadd, List.replicate_add, List.replicate_succ, List.append_assoc,
      List.cons_append]
  have hsplit_v : gdVertexStart n v =
      List.replicate (n - v.val) 0 ++ (1 :: ((cliqueM n).take v.val).tail) := by
    have hpos : 0 < ((cliqueM n).take v.val).length := by simp; omega
    have hhead : ((cliqueM n).take v.val)[0]'hpos = 1 := by simp [cliqueM_eq_map]
    have hcons : (cliqueM n).take v.val = 1 :: ((cliqueM n).take v.val).tail := by
      cases ht : (cliqueM n).take v.val with
      | nil => simp [ht] at hpos
      | cons a as =>
        simp only [ht, List.getElem_cons_zero] at hhead
        simp [hhead]
    rw [gdVertexStart_eq]
    conv_lhs => rw [hcons]
  refine ⟨?_, ?_⟩
  · rw [hsplit_u, hsplit_v]
    exact natListRel_strict_of_append_lt (by omega)
  · intro heq
    rw [hsplit_u, hsplit_v] at heq
    have h1 := List.append_cancel_left heq
    simp at h1

private theorem gdVertexEnd_strict_mono {n : ℕ} {u v : Fin n} (huv : u.val < v.val) :
    natListRel (gdVertexEnd n u) (gdVertexEnd n v) ∧ gdVertexEnd n u ≠ gdVertexEnd n v := by
  have hdrop : ∀ w : Fin n, ∃ rest, (cliqueM n).drop w.val = (w.val + 1) :: rest := by
    intro w
    have hpos : w.val < (cliqueM n).length := by simp
    refine ⟨((cliqueM n).drop w.val).tail, ?_⟩
    rw [List.drop_eq_getElem_cons hpos, cliqueM_getElem n w.val w.isLt]
    simp
  obtain ⟨ru, hru⟩ := hdrop u
  obtain ⟨rv, hrv⟩ := hdrop v
  simp only [gdVertexEnd_eq, hru, hrv, List.cons_append]
  refine ⟨Or.inl (by omega), ?_⟩
  intro h; simp only [List.cons.injEq] at h; omega

private theorem gdEdgeStr_strict_mono {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (hlt : u₁.val < u₂.val ∨ (u₁ = u₂ ∧ v₁.val < v₂.val)) :
    natListRel (gdEdgeStr n u₁ v₁) (gdEdgeStr n u₂ v₂) ∧
      gdEdgeStr n u₁ v₁ ≠ gdEdgeStr n u₂ v₂ := by
  rcases hlt with hu | ⟨rfl, hv⟩
  · have hdrop : ∀ w : Fin n, ∃ rest, (cliqueM n).drop w.val = (w.val + 1) :: rest := by
      intro w
      refine ⟨((cliqueM n).drop w.val).tail, ?_⟩
      rw [List.drop_eq_getElem_cons (by simp), cliqueM_getElem n w.val w.isLt]; simp
    obtain ⟨r1, hr1⟩ := hdrop u₁
    obtain ⟨r2, hr2⟩ := hdrop u₂
    simp only [gdEdgeStr_eq, hr1, hr2, List.cons_append]
    exact ⟨Or.inl (by omega), fun h ↦ by simp only [List.cons.injEq] at h; omega⟩
  · simp only [gdEdgeStr_eq, List.append_assoc, List.cons_append, List.nil_append]
    have h1 : (cliqueM n).drop u₁.val ++ 0 :: (v₁.val + 1) :: 0 :: (cliqueM n).take u₁.val =
        ((cliqueM n).drop u₁.val ++ [0]) ++ (v₁.val + 1) :: (0 :: (cliqueM n).take u₁.val) := by
      simp [List.append_assoc]
    have h2 : (cliqueM n).drop u₁.val ++ 0 :: (v₂.val + 1) :: 0 :: (cliqueM n).take u₁.val =
        ((cliqueM n).drop u₁.val ++ [0]) ++ (v₂.val + 1) :: (0 :: (cliqueM n).take u₁.val) := by
      simp [List.append_assoc]
    rw [h1, h2]
    refine ⟨natListRel_strict_of_append_lt (by omega), fun h ↦ ?_⟩
    have hc := List.append_cancel_left h
    simp only [List.cons.injEq] at hc; omega

private theorem edVertexStart_strict_mono {n : ℕ} {u v : Fin n} (huv : u.val < v.val) :
    natListRel (edVertexStart n u) (edVertexStart n v) ∧
      edVertexStart n u ≠ edVertexStart n v := by
  have htake : (cliqueM n).take v.val =
      (cliqueM n).take u.val ++ ((cliqueM n).drop u.val).take (v.val - u.val) := by
    rw [← List.take_append_drop u.val ((cliqueM n).take v.val), List.take_take,
      Nat.min_eq_left (Nat.le_of_lt huv), List.drop_take]
  refine ⟨?_, ?_⟩
  · simp only [edVertexStart, htake, ← List.append_assoc]
    exact natListRel_of_prefix
  · intro h
    have hl := congrArg List.length h
    simp [edVertexStart] at hl; omega

private theorem edVertexEnd_strict_mono {n : ℕ} {u v : Fin n} (huv : u.val < v.val) :
    natListRel (edVertexEnd n u) (edVertexEnd n v) ∧ edVertexEnd n u ≠ edVertexEnd n v := by
  have hdrop : ∀ w : Fin n, ∃ rest, (cliqueM n).drop w.val = (w.val + 1) :: rest := by
    intro w
    refine ⟨((cliqueM n).drop w.val).tail, ?_⟩
    rw [List.drop_eq_getElem_cons (by simp), cliqueM_getElem n w.val w.isLt]; simp
  obtain ⟨r1, hr1⟩ := hdrop u
  obtain ⟨r2, hr2⟩ := hdrop v
  simp only [edVertexEnd, hr1, hr2, List.cons_append]
  exact ⟨Or.inl (by omega), fun h ↦ by simp only [List.cons.injEq] at h; omega⟩

private theorem edConnStr_strict_mono {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n}
    (hlt : u₁.val < u₂.val ∨ (u₁ = u₂ ∧ v₁.val < v₂.val)) :
    natListRel (edConnStr n u₁ v₁) (edConnStr n u₂ v₂) ∧
      edConnStr n u₁ v₁ ≠ edConnStr n u₂ v₂ := by
  rcases hlt with hu | ⟨rfl, hv⟩
  · have hdrop : ∀ w : Fin n, ∃ rest, (cliqueM n).drop w.val = (w.val + 1) :: rest := by
      intro w
      refine ⟨((cliqueM n).drop w.val).tail, ?_⟩
      rw [List.drop_eq_getElem_cons (by simp), cliqueM_getElem n w.val w.isLt]; simp
    obtain ⟨r1, hr1⟩ := hdrop u₁
    obtain ⟨r2, hr2⟩ := hdrop u₂
    simp only [edConnStr, hr1, hr2, List.cons_append]
    exact ⟨Or.inl (by omega), fun h ↦ by simp only [List.cons.injEq] at h; omega⟩
  · have htake : (cliqueM n).take v₂.val =
        (cliqueM n).take v₁.val ++ ((cliqueM n).drop v₁.val).take (v₂.val - v₁.val) := by
      rw [← List.take_append_drop v₁.val ((cliqueM n).take v₂.val), List.take_take,
        Nat.min_eq_left (Nat.le_of_lt hv), List.drop_take]
    refine ⟨?_, ?_⟩
    · simp only [edConnStr, htake, ← List.append_assoc]
      exact natListRel_of_prefix
    · intro h
      have hl := congrArg List.length h
      simp [edConnStr] at hl; omega

/-- Helper: sorted order of `(List.finRange n).map f` when `f` is strictly monotone into
`(List ℕ, natListRel)`. -/
private theorem sort_image_finRange {n : ℕ} (f : Fin n → List ℕ)
    (hmono : ∀ u v : Fin n, u.val < v.val → natListRel (f u) (f v) ∧ f u ≠ f v) :
    (Finset.univ.image f).sort natListRel = (List.finRange n).map f := by
  have hlt_pw : (List.finRange n).Pairwise (fun u v ↦ u.val < v.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij; simpa using hij
  apply sort_eq_of_pairwise
  · rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
    intro u _ v _ huv
    rcases lt_trichotomy u.val v.val with h | h | h
    · exact absurd huv (hmono u v h).2
    · exact Fin.ext h
    · exact absurd huv.symm (hmono v u h).2
  · rw [List.pairwise_map]
    exact hlt_pw.imp fun h ↦ (hmono _ _ h).1
  · intro s; simp

/-- Helper: sorted order of row-major filtered pairs `((u, v) : Fin n × Fin n)` when `f` is
strictly monotone in lexicographic `(u, v)` order. -/
private theorem sort_image_adjPairs {n : ℕ} (P : Fin n → Fin n → Prop) [∀ u v, Decidable (P u v)]
    (f : Fin n → Fin n → List ℕ)
    (hmono : ∀ u₁ v₁ u₂ v₂ : Fin n,
      (u₁.val < u₂.val ∨ (u₁ = u₂ ∧ v₁.val < v₂.val)) →
      natListRel (f u₁ v₁) (f u₂ v₂) ∧ f u₁ v₁ ≠ f u₂ v₂) :
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ P p.1 p.2).image
        fun p ↦ f p.1 p.2).sort natListRel =
      ((List.finRange n).flatMap fun u ↦
        (List.finRange n).filterMap fun v ↦ if P u v then some (f u v) else none) := by
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun u ↦
      ((List.finRange n).filter fun v ↦ decide (P u v)).map fun v ↦ (u, v)
  have hflat : ((List.finRange n).flatMap fun u ↦
      (List.finRange n).filterMap fun v ↦ if P u v then some (f u v) else none) =
      pairs.map fun p ↦ f p.1 p.2 := by
    simp only [pairs, List.map_flatMap, List.map_map]
    congr 1; funext u
    induction (List.finRange n) with
    | nil => simp
    | cons v rest ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hp : P u v
      · simp [hp, ih]
      · simp [hp, ih]
  rw [hflat]
  have hlex_pw : pairs.Pairwise fun p₁ p₂ ↦
      p₁.1.val < p₂.1.val ∨ (p₁.1 = p₂.1 ∧ p₁.2.val < p₂.2.val) := by
    simp only [pairs, List.pairwise_flatMap]
    refine ⟨fun u _ ↦ ?_, ?_⟩
    · rw [List.pairwise_map]
      have hpw : (List.finRange n).Pairwise fun v₁ v₂ ↦ v₁.val < v₂.val := by
        rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij
      exact (hpw.filter _).imp fun h ↦ Or.inr ⟨rfl, h⟩
    · have hpw : (List.finRange n).Pairwise fun u₁ u₂ ↦ u₁.val < u₂.val := by
        rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa using hij
      exact hpw.imp fun h p₁ hp₁ p₂ hp₂ ↦ by
        simp only [List.mem_map, List.mem_filter] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, rfl⟩ := hp₂
        exact Or.inl h
  apply sort_eq_of_pairwise
  · rw [List.nodup_map_iff_inj_on]
    · intro p₁ _ p₂ _ heq
      rcases lt_trichotomy p₁.1.val p₂.1.val with hu | hu | hu
      · exact absurd heq (hmono p₁.1 p₁.2 p₂.1 p₂.2 (Or.inl hu)).2
      · have hu' : p₁.1 = p₂.1 := Fin.ext hu
        rcases lt_trichotomy p₁.2.val p₂.2.val with hv | hv | hv
        · exact absurd heq (hmono p₁.1 p₁.2 p₂.1 p₂.2 (Or.inr ⟨hu', hv⟩)).2
        · exact Prod.ext hu' (Fin.ext hv)
        · exact absurd heq.symm (hmono p₂.1 p₂.2 p₁.1 p₁.2 (Or.inr ⟨hu'.symm, hv⟩)).2
      · exact absurd heq.symm (hmono p₂.1 p₂.2 p₁.1 p₁.2 (Or.inl hu)).2
    · exact hlex_pw.imp fun h heq ↦ by subst heq; rcases h with h | ⟨_, h⟩ <;> omega
  · rw [List.pairwise_map]
    exact hlex_pw.imp fun h ↦ (hmono _ _ _ _ h).1
  · intro s
    simp only [pairs, List.mem_map, List.mem_flatMap, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨_, ⟨u, v, hp, rfl⟩, rfl⟩; exact ⟨(u, v), hp, rfl⟩
    · rintro ⟨⟨u, v⟩, hp, rfl⟩; exact ⟨(u, v), ⟨u, v, hp, rfl⟩, rfl⟩

/-- `gdStartSeg` is already lexicographically sorted in `0..n-1` order. -/
theorem sort_gdStartSeg (n : ℕ) (hn : 0 < n) :
    (gdStartSeg n hn).strings.sort natListRel = (List.finRange n).map (gdVertexStart n) :=
  sort_image_finRange (gdVertexStart n) (fun _ _ h ↦ gdVertexStart_strict_mono h)

/-- `gdEndSeg` is already lexicographically sorted in `0..n-1` order. -/
theorem sort_gdEndSeg (n : ℕ) (hn : 0 < n) :
    (gdEndSeg n hn).strings.sort natListRel = (List.finRange n).map (gdVertexEnd n) :=
  sort_image_finRange (gdVertexEnd n) (fun _ _ h ↦ gdVertexEnd_strict_mono h)

/-- `gdEdgeSeg` is already lexicographically sorted in row-major `(u, v)` order. -/
theorem sort_gdEdgeSeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ∃ u v, G.Adj u v) :
    (gdEdgeSeg G hE).strings.sort natListRel =
      ((List.finRange n).flatMap fun u ↦
        (List.finRange n).filterMap fun v ↦
          if G.Adj u v then some (gdEdgeStr n u v) else none) :=
  sort_image_adjPairs G.Adj (gdEdgeStr n) (fun _ _ _ _ h ↦ gdEdgeStr_strict_mono h)

/-- `edStartSeg` is already lexicographically sorted in `0..n-1` order. -/
theorem sort_edStartSeg (n : ℕ) (hn : 0 < n) :
    (edStartSeg n hn).strings.sort natListRel = (List.finRange n).map (edVertexStart n) :=
  sort_image_finRange (edVertexStart n) (fun _ _ h ↦ edVertexStart_strict_mono h)

/-- `edEndSeg` is already lexicographically sorted in `0..n-1` order. -/
theorem sort_edEndSeg (n : ℕ) (hn : 0 < n) :
    (edEndSeg n hn).strings.sort natListRel = (List.finRange n).map (edVertexEnd n) :=
  sort_image_finRange (edVertexEnd n) (fun _ _ h ↦ edVertexEnd_strict_mono h)

/-- `edConnSeg` is already lexicographically sorted in row-major `(u, v)` order. -/
theorem sort_edConnSeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ∃ u v, G.Adj u v) :
    (edConnSeg G hE).strings.sort natListRel =
      ((List.finRange n).flatMap fun u ↦
        (List.finRange n).filterMap fun v ↦
          if G.Adj u v then some (edConnStr n u v) else none) :=
  sort_image_adjPairs G.Adj (edConnStr n) (fun _ _ _ _ h ↦ edConnStr_strict_mono h)

end Papers.arxiv_2607_08566
