module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanay Bhattacharjee, Ameya Panse, Jayalal
   Sarma, "A Hierarchy of Tinhofer Graphs: Separations and Membership Testing",
   arXiv:2605.19702, https://arxiv.org/abs/2605.19702. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19702.FPTEngine

import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-Parameter Tractable Graph Isomorphism for Bounded Tinhofer Deficiency (`Proposition 1.5`)

Completes Section 6 (`Proposition 1.5`, `prop:introfptalgoforktin`, `k-tinhofer.tex:190-195,
728-733`) of Bhattacharjee, Panse, and Sarma (`arXiv:2605.19702`) under standard Lean axioms by
proving semantic soundness and completeness of the compressed deterministic Tinhofer loop and
exhaustive bounded-remainder search from `FPTEngine.lean`:

* **`prop_introfptalgoforktin` (`Proposition 1.5`)**: on instances `(G, H, k)` promised that
  `(uncoloredGraph G.induced).tinhoferDeficiency ≤ k`, deciding whether `G` and `H` are isomorphic
  belongs to
  `promiseClass (FPT encTinhoferDeficiencyGI TinhoferDeficiencyGIInstance.deficiencyBound)`.
* **`tinhoferDeficiencySlice_mem_PromiseP`**: for every fixed integer $k \in \mathbb{N}$, testing
  isomorphism of graphs `(G, H)` promised to have Tinhofer deficiency at most $k$ belongs to
  `PromiseP encGraphIsomorphism`.
* **`nonvacuity_prop_introfptalgoforktin`**: concrete 4-vertex yes- and no-instances inhabiting
  `TinhoferDeficiencyGIPromise.yes` and `TinhoferDeficiencyGIPromise.no` and separated by
  `tinhoferDeficiencyAccepted`.
-/

public section

namespace Papers.arxiv_2605_19702

open PaperLib Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Semantic Correctness & `Proposition 1.5` (`prop:introfptalgoforktin`) -/

section SemanticProof

/-- Joint evaluation of `s = (cG, cH)` on `G.induced ⊕g H.induced`. -/
private noncomputable def evalJoint (G H : Graph) (s : List ℕ × List ℕ) :
    {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices} → ℕ
  | .inl u => s.1.getD (G.vertexEquiv.symm u) 0
  | .inr w => s.2.getD (H.vertexEquiv.symm w) 0

private lemma ker_evalJoint_compressRefineStep (G H : Graph)
    (hn : H.distinctVertices.length = G.distinctVertices.length)
    (s : List ℕ × List ℕ)
    (hb1 : ∀ a ∈ s.1, a ≤ 2 * G.distinctVertices.length)
    (hb2 : ∀ b ∈ s.2, b ≤ 2 * G.distinctVertices.length) :
    Setoid.ker (evalJoint G H (compressRefineStep (G, H) s)) =
      Setoid.ker ((G.induced ⊕g H.induced).refineColoring (evalJoint G H s)) := by
  set n := G.distinctVertices.length
  let J := G.induced ⊕g H.induced
  let sigG := vertexSig (2 * n) G s.1
  let sigH := vertexSig (2 * n) H s.2
  let allSigs := (List.range n).map sigG ++ (List.range n).map sigH
  have hval_bound : ∀ z : {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices},
      evalJoint G H s z ≤ 2 * n := by
    rintro (u | w)
    · dsimp only [evalJoint]
      by_cases hlt : (G.vertexEquiv.symm u : ℕ) < s.1.length
      · exact hb1 _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
    · dsimp only [evalJoint]
      by_cases hlt : (H.vertexEquiv.symm w : ℕ) < s.2.length
      · exact hb2 _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  have hsig_of : ∀ z : {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices},
      ∃ sg ∈ allSigs,
        evalJoint G H (compressRefineStep (G, H) s) z = allSigs.idxOf sg ∧
        sg.1 = evalJoint G H s z ∧
        ∀ col ≤ 2 * n,
          sg.2.getD col 0 =
            Multiset.count col ((J.neighborFinset z).val.map (evalJoint G H s)) := by
    rintro (u | w)
    · let i := G.vertexEquiv.symm u
      have hi : (i : ℕ) < n := i.isLt
      have hmem : sigG i ∈ allSigs :=
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi))
      refine ⟨sigG i, hmem, ?_, rfl, fun col hcol => ?_⟩
      · exact compressRefineStep_fst_getD (G, H) s hi
      · rw [show (sigG i).2.getD col 0 = _ from vertexSig_snd_getD (2 * n) G s.1 i hcol]
        rw [SimpleGraph.neighborFinset_sum_inl, Finset.map_val, Multiset.map_map]
        have heq_fin : G.induced.neighborFinset u =
            ((Finset.univ : Finset (Fin n)).filter
              fun j : Fin n => G.adjIndex i (j : ℕ) = true).map G.vertexEquiv.toEmbedding := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
          constructor
          · intro hadj
            refine ⟨G.vertexEquiv.symm v, ?_, G.vertexEquiv.apply_symm_apply v⟩
            rw [← Graph.induced_adj_vertexEquiv]
            simpa [i] using hadj
          · rintro ⟨j, hj, rfl⟩
            have hadj := (Graph.induced_adj_vertexEquiv G i j).mpr hj
            simpa [i] using hadj
        rw [heq_fin, Finset.map_val, Multiset.map_map, Multiset.count_map,
          ← Finset.filter_val, ← Finset.card_def]
        have hrange : List.range n = List.ofFn (fun j : Fin n => (j : ℕ)) :=
          List.ext_getElem (by simp) fun _ _ _ => by simp
        rw [hrange, List.countP_ofFn]
        symm
        refine congrArg Finset.card ?_
        ext j
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
          Function.comp_apply, Function.Embedding.inl_apply, evalJoint, Equiv.coe_toEmbedding,
          Equiv.symm_apply_apply]
        exact and_congr_right fun _ => eq_comm
    · let i := H.vertexEquiv.symm w
      have hiH : (i : ℕ) < H.distinctVertices.length := i.isLt
      have hi : (i : ℕ) < n := hiH.trans_eq hn
      have hmem : sigH i ∈ allSigs :=
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))
      refine ⟨sigH i, hmem, ?_, rfl, fun col hcol => ?_⟩
      · exact compressRefineStep_snd_getD (G, H) s hi
      · rw [show (sigH i).2.getD col 0 = _ from vertexSig_snd_getD (2 * n) H s.2 i hcol]
        rw [SimpleGraph.neighborFinset_sum_inr, Finset.map_val, Multiset.map_map]
        have heq_fin : H.induced.neighborFinset w =
            ((Finset.univ : Finset (Fin H.distinctVertices.length)).filter
              fun j : Fin H.distinctVertices.length =>
                H.adjIndex i (j : ℕ) = true).map H.vertexEquiv.toEmbedding := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
          constructor
          · intro hadj
            refine ⟨H.vertexEquiv.symm v, ?_, H.vertexEquiv.apply_symm_apply v⟩
            rw [← Graph.induced_adj_vertexEquiv]
            simpa [i] using hadj
          · rintro ⟨j, hj, rfl⟩
            have hadj := (Graph.induced_adj_vertexEquiv H i j).mpr hj
            simpa [i] using hadj
        rw [heq_fin, Finset.map_val, Multiset.map_map, Multiset.count_map,
          ← Finset.filter_val, ← Finset.card_def]
        have hrange : List.range H.distinctVertices.length =
            List.ofFn (fun j : Fin H.distinctVertices.length => (j : ℕ)) :=
          List.ext_getElem (by simp) fun _ _ _ => by simp
        rw [hrange, List.countP_ofFn]
        symm
        refine congrArg Finset.card ?_
        ext j
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
          Function.comp_apply, Function.Embedding.inr_apply, evalJoint, Equiv.coe_toEmbedding,
          Equiv.symm_apply_apply]
        exact and_congr_right fun _ => eq_comm
  ext x y
  obtain ⟨sgx, hmx, hex, hx1, hx2⟩ := hsig_of x
  obtain ⟨sgy, hmy, hey, hy1, hy2⟩ := hsig_of y
  rw [Setoid.ker_def, Setoid.ker_def, hex, hey, SimpleGraph.refineColoring_eq_refineColoring_iff]
  have hidx_iff : allSigs.idxOf sgx = allSigs.idxOf sgy ↔ sgx = sgy := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have hlt_x := List.idxOf_lt_length_iff.mpr hmx
    have hlt_y := List.idxOf_lt_length_iff.mpr hmy
    have hg := congrArg (fun idx => allSigs.getD idx sgx) h
    rwa [List.getD_eq_getElem _ _ hlt_x, List.getD_eq_getElem _ _ hlt_y,
      List.getElem_idxOf hlt_x, List.getElem_idxOf hlt_y] at hg
  rw [hidx_iff, Prod.ext_iff, hx1, hy1]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hlist
    rw [Multiset.ext]
    intro col
    by_cases hle : col ≤ 2 * n
    · rw [← hx2 col hle, ← hy2 col hle, hlist]
    · have h0x : Multiset.count col ((J.neighborFinset x).val.map (evalJoint G H s)) = 0 := by
        refine Multiset.count_eq_zero.mpr fun hm => hle ?_
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hm
        exact hval_bound z
      have h0y : Multiset.count col ((J.neighborFinset y).val.map (evalJoint G H s)) = 0 := by
        refine Multiset.count_eq_zero.mpr fun hm => hle ?_
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hm
        exact hval_bound z
      rw [h0x, h0y]
  · intro hmult
    have hlen_sgx : sgx.2.length = 2 * n + 1 := by
      rcases List.mem_append.mp hmx with h | h
      · obtain ⟨_, _, hseq⟩ := List.mem_map.mp h
        rw [← hseq]; simp [sigG]
      · obtain ⟨_, _, hseq⟩ := List.mem_map.mp h
        rw [← hseq]; simp [sigH]
    have hlen_sgy : sgy.2.length = 2 * n + 1 := by
      rcases List.mem_append.mp hmy with h | h
      · obtain ⟨_, _, hseq⟩ := List.mem_map.mp h
        rw [← hseq]; simp [sigG]
      · obtain ⟨_, _, hseq⟩ := List.mem_map.mp h
        rw [← hseq]; simp [sigH]
    refine List.ext_getElem (hlen_sgx.trans hlen_sgy.symm) fun col hcx hcy => ?_
    have hcol_le : col ≤ 2 * n := by omega
    have hx_c := hx2 col hcol_le
    have hy_c := hy2 col hcol_le
    rw [List.getD_eq_getElem _ _ hcx] at hx_c
    rw [List.getD_eq_getElem _ _ hcy] at hy_c
    rw [hx_c, hy_c, hmult]

private lemma ker_evalJoint_compressStabilize {β : Type*} (G H : Graph)
    (hn : H.distinctVertices.length = G.distinctVertices.length)
    (s : List ℕ × List ℕ)
    (hb1 : ∀ a ∈ s.1, a ≤ 2 * G.distinctVertices.length)
    (hb2 : ∀ b ∈ s.2, b ≤ 2 * G.distinctVertices.length)
    (θ : {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices} → β)
    (hker0 : Setoid.ker (evalJoint G H s) = Setoid.ker θ) :
    Setoid.ker (evalJoint G H (compressStabilize (G, H) s)) =
      Setoid.ker ((G.induced ⊕g H.induced).stableColoring θ) := by
  have hcard : Fintype.card ({v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices}) =
      2 * G.distinctVertices.length := by
    rw [Fintype.card_sum, Graph.card_vertexSubtype, Graph.card_vertexSubtype,
      ← Graph.length_distinctVertices, ← Graph.length_distinctVertices, hn]
    omega
  rw [SimpleGraph.stableColoring_eq, hcard, compressStabilize_eq]
  have hiter : ∀ r : ℕ,
      (∀ a ∈ ((compressRefineStep (G, H))^[r] s).1, a ≤ 2 * G.distinctVertices.length) ∧
      (∀ b ∈ ((compressRefineStep (G, H))^[r] s).2, b ≤ 2 * G.distinctVertices.length) ∧
      Setoid.ker (evalJoint G H ((compressRefineStep (G, H))^[r] s)) =
        Setoid.ker ((G.induced ⊕g H.induced).refinementColoring θ r) := by
    intro r
    induction r with
    | zero =>
      rw [SimpleGraph.refinementColoring_zero]
      exact ⟨hb1, hb2, hker0⟩
    | succ r ih =>
      obtain ⟨hr1, hr2, hkr⟩ := ih
      rw [Function.iterate_succ_apply', SimpleGraph.refinementColoring_succ]
      obtain ⟨_, _, h1, h2⟩ :=
        compressRefineStep_bounds (G, H) ((compressRefineStep (G, H))^[r] s)
      refine ⟨fun a ha => (h1 a ha).le, fun b hb => (h2 b hb).le, ?_⟩
      rw [ker_evalJoint_compressRefineStep G H hn _ hr1 hr2]
      exact le_antisymm
        ((G.induced ⊕g H.induced).ker_refineColoring_mono hkr.le)
        ((G.induced ⊕g H.induced).ker_refineColoring_mono hkr.ge)
  exact (hiter (2 * G.distinctVertices.length)).2.2

private lemma count_getD_ge_two_iff {l : List ℕ} {n : ℕ} (hlen : l.length = n) {i : Fin n} :
    2 ≤ l.count (l.getD i 0) ↔
      ∃ i' : Fin n, i' ≠ i ∧ l.getD i' 0 = l.getD i 0 := by
  let S := (Finset.univ : Finset (Fin n)).filter
    fun j : Fin n => l.getD (j : ℕ) 0 = l.getD (i : ℕ) 0
  have hcount_fin : l.count (l.getD i 0) = S.card := by
    have hl : l = List.ofFn (fun j : Fin n => l.getD (j : ℕ) 0) := by
      refine List.ext_getElem (by simp [hlen]) fun t ht _ => ?_
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ ht]
    have hc := congrArg (List.count (l.getD (i : ℕ) 0)) hl
    rw [hc, List.count_eq_countP, List.countP_ofFn]
    refine congrArg Finset.card ?_
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
  rw [hcount_fin]
  have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  constructor
  · intro hge2
    have h1lt : 1 < S.card := by omega
    obtain ⟨j, hj, hne⟩ := Finset.exists_mem_ne h1lt i
    exact ⟨j, hne, (Finset.mem_filter.mp hj).2⟩
  · rintro ⟨i', hne, heq⟩
    have hi'mem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i', heq⟩
    have h1lt : 1 < S.card := Finset.one_lt_card.mpr ⟨i', hi'mem, i, himem, hne⟩
    omega

private lemma detTinhoferRun_spec (x : TinhoferDeficiencyGIInstance)
    (hn : x.second.distinctVertices.length = x.first.distinctVertices.length) :
    let G := x.first
    let H := x.second
    let n := G.distinctVertices.length
    let k' := min n x.deficiencyBound
    let t := tinhoferTargetSteps n k'
    let st := detTinhoferRun x
    st.1.1.length = n ∧ st.1.2.length = n ∧
      (st.2 = false →
        (uncoloredGraph G.induced).IsKTinhofer t →
        ¬ Nonempty (G.induced ≃g H.induced)) ∧
      (st.2 = true →
        ∃ (χ : {v // v ∈ G.vertices} → IteratedColor Unit t)
          (ψ : {w // w ∈ H.vertices} → IteratedColor Unit t),
          TinhoferColorReach G.induced H.induced (fun _ => ()) (fun _ => ()) t χ ψ ∧
          Setoid.ker (evalJoint G H st.1) =
            Setoid.ker ((G.induced ⊕g H.induced).stableColoring (Sum.elim χ ψ))) := by
  set G := x.first
  set H := x.second
  set n := G.distinctVertices.length
  set k' := min n x.deficiencyBound
  set t := tinhoferTargetSteps n k'
  let J := G.induced ⊕g H.induced
  have hcardG : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  have hcardH : Fintype.card {w // w ∈ H.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices, hn]
  let s₀ := compressStabilize (G, H) (List.replicate n 0, List.replicate n 0)
  have hloop : ∀ m ≤ t,
      let st := (detTinhoferStep (G, H))^[m] (s₀, decide (n = H.distinctVertices.length))
      st.1.1.length = n ∧ st.1.2.length = n ∧
      (∀ a ∈ st.1.1, a ≤ 2 * n) ∧ (∀ b ∈ st.1.2, b ≤ 2 * n) ∧
      (n > 0 → (∀ a ∈ st.1.1, a < 2 * n) ∧ (∀ b ∈ st.1.2, b < 2 * n)) ∧
      (st.2 = false →
        (uncoloredGraph G.induced).IsKTinhofer t →
        ¬ Nonempty (G.induced ≃g H.induced)) ∧
      (st.2 = true →
        ∃ (χ : {v // v ∈ G.vertices} → IteratedColor Unit m)
          (ψ : {w // w ∈ H.vertices} → IteratedColor Unit m),
          TinhoferColorReach G.induced H.induced (fun _ => ()) (fun _ => ()) m χ ψ ∧
          Setoid.ker (evalJoint G H st.1) =
            Setoid.ker (J.stableColoring (Sum.elim χ ψ))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Function.iterate_zero, id_eq, hn, decide_true]
      have hs₀_b : s₀.1.length = n ∧ s₀.2.length = n ∧
          (∀ a ∈ s₀.1, a ≤ 2 * n) ∧ (∀ b ∈ s₀.2, b ≤ 2 * n) ∧
          (n > 0 → (∀ a ∈ s₀.1, a < 2 * n) ∧ (∀ b ∈ s₀.2, b < 2 * n)) := by
        dsimp only [s₀]
        rw [compressStabilize_eq]
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · have hn0' : G.distinctVertices.length = 0 := hn0
          simp [hn0, hn0']
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n ≠ 0)
          have hit : (compressRefineStep (G, H))^[2 * G.distinctVertices.length]
              (List.replicate n 0, List.replicate n 0) =
              compressRefineStep (G, H) ((compressRefineStep (G, H))^[r]
                (List.replicate n 0, List.replicate n 0)) := by
            change (compressRefineStep (G, H))^[2 * n] _ = _
            rw [hr, Function.iterate_succ_apply']
          rw [hit]
          obtain ⟨h1, h2, h3, h4⟩ := compressRefineStep_bounds (G, H)
            ((compressRefineStep (G, H))^[r] (List.replicate n 0, List.replicate n 0))
          dsimp only at h1 h2 h3 h4
          exact ⟨h1, h2, fun a ha => (h3 a ha).le, fun b hb => (h4 b hb).le,
            fun _ => ⟨h3, h4⟩⟩
      refine ⟨hs₀_b.1, hs₀_b.2.1, hs₀_b.2.2.1, hs₀_b.2.2.2.1, hs₀_b.2.2.2.2,
        (fun h => nomatch h), fun _ => ⟨fun _ => (), fun _ => (), .zero, ?_⟩⟩
      refine ker_evalJoint_compressStabilize G H hn (List.replicate n 0, List.replicate n 0)
        (fun a ha => by rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_le _)
        (fun b hb => by rw [(List.mem_replicate.mp hb).2]; exact Nat.zero_le _)
        (Sum.elim (fun _ => ()) (fun _ => ())) ?_
      ext z₁ z₂
      rcases z₁ with u₁ | w₁ <;> rcases z₂ with u₂ | w₂ <;>
        simp [Setoid.ker_def, evalJoint, List.getD_eq_getElem?_getD, List.getElem?_replicate] <;>
        split_ifs <;> rfl
    | succ m ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply']
      set st := (detTinhoferStep (G, H))^[m] (s₀, decide (n = H.distinctVertices.length))
      obtain ⟨hl1, hl2, hb1, hb2, hlt2n, hfalse, htrue⟩ := ih (Nat.le_of_succ_le hm)
      have hst_eta : st = (st.1, st.2) := Prod.ext rfl rfl
      rw [hst_eta]
      cases hst_ok : st.2
      · rw [detTinhoferStep_false]
        dsimp only
        exact ⟨hl1, hl2, hb1, hb2, hlt2n, fun _ => hfalse hst_ok, (fun h => nomatch h)⟩
      · obtain ⟨χ, ψ, hreach, hker_st⟩ := htrue hst_ok
        rw [detTinhoferStep_true]
        dsimp only
        cases hu_find : (List.range n).find?
            fun u => decide (2 ≤ st.1.1.count (st.1.1.getD u 0)) with
        | none =>
          dsimp only
          have hbotG : Setoid.ker (G.induced.stableColoring χ) = ⊥ := by
            refine eq_bot_iff.mpr fun u₁ u₂ hu_col => ?_
            by_contra hne_u
            let i₁ := G.vertexEquiv.symm u₁
            let i₂ := G.vertexEquiv.symm u₂
            have hne_i : i₂ ≠ i₁ := fun h => hne_u (G.vertexEquiv.symm.injective h.symm)
            have hJ_col : Setoid.ker (J.stableColoring (Sum.elim χ ψ))
                (Sum.inl u₂) (Sum.inl u₁) := by
              rw [Setoid.ker_def, SimpleGraph.stableColoring_eq, Fintype.card_sum,
                SimpleGraph.refinementColoring_sum_inl, SimpleGraph.refinementColoring_sum_inl]
              have hst := G.induced.ker_stableColoring (χ₀ := χ)
                (m := Fintype.card {v // v ∈ G.vertices} + Fintype.card {w // w ∈ H.vertices})
                (by omega)
              exact (Setoid.ext_iff.mp hst u₂ u₁).mpr hu_col.symm
            have heval : st.1.1.getD i₂ 0 = st.1.1.getD i₁ 0 := by
              simpa [evalJoint, i₁, i₂] using (Setoid.ext_iff.mp hker_st _ _).mpr hJ_col
            have hge2 : 2 ≤ st.1.1.count (st.1.1.getD i₁ 0) :=
              (count_getD_ge_two_iff hl1).mpr ⟨i₂, hne_i, heval⟩
            have hnone := List.find?_eq_none.mp hu_find i₁ (List.mem_range.mpr i₁.isLt)
            exact absurd (decide_eq_true hge2) hnone
          have hstep : TinhoferColorStep G.induced H.induced χ ψ (Sum.inl ∘ χ) (Sum.inl ∘ ψ) :=
            Or.inl ⟨hbotG, rfl, rfl⟩
          refine ⟨hl1, hl2, hb1, hb2, hlt2n, (fun h => nomatch h),
            fun _ => ⟨Sum.inl ∘ χ, Sum.inl ∘ ψ, .succ hreach hstep, ?_⟩⟩
          rw [hker_st]
          refine PaperLib.SimpleGraph.ker_stableColoring_congr J ?_
          ext z₁ z₂
          rcases z₁ with _ | _ <;> rcases z₂ with _ | _ <;> simp [Setoid.ker_def]
        | some u_idx =>
          dsimp only
          have hu_mem := List.mem_of_find?_eq_some hu_find
          have hu_lt : u_idx < n := List.mem_range.mp hu_mem
          have hn_pos : 0 < n := by omega
          have hp_u := List.find?_some hu_find
          have hu_ge2 : 2 ≤ st.1.1.count (st.1.1.getD u_idx 0) :=
            of_decide_eq_true hp_u
          let u_fin : Fin n := ⟨u_idx, hu_lt⟩
          let u_v : {v // v ∈ G.vertices} := G.vertexEquiv u_fin
          obtain ⟨i'_fin, hne_i', heq_i'⟩ := (count_getD_ge_two_iff (i := u_fin) hl1).mp hu_ge2
          let u'_v : {v // v ∈ G.vertices} := G.vertexEquiv i'_fin
          have hu'_ne : u'_v ≠ u_v := G.vertexEquiv.injective.ne hne_i'
          have hcol_u'u : G.induced.stableColoring χ u'_v = G.induced.stableColoring χ u_v := by
            have heval_eq : Setoid.ker (evalJoint G H st.1) (Sum.inl u'_v) (Sum.inl u_v) := by
              simpa [Setoid.ker_def, evalJoint, u'_v, u_v, u_fin] using heq_i'
            have hJ_eq : J.stableColoring (Sum.elim χ ψ) (Sum.inl u'_v) =
                J.stableColoring (Sum.elim χ ψ) (Sum.inl u_v) :=
              (Setoid.ext_iff.mp hker_st _ _).mp heval_eq
            rw [SimpleGraph.stableColoring_eq, SimpleGraph.refinementColoring_sum_inl,
              SimpleGraph.refinementColoring_sum_inl] at hJ_eq
            rw [SimpleGraph.stableColoring_eq]
            exact SimpleGraph.refinementColoring_eq_of_le
              (by rw [Fintype.card_sum]; omega) hJ_eq
          cases hw_find : (List.range n).find?
              fun w => decide (st.1.2.getD w 0 = st.1.1.getD u_idx 0) with
          | none =>
            refine ⟨hl1, hl2, hb1, hb2, hlt2n, fun _ hTin ⟨φ₀⟩ => ?_, (fun h => nomatch h)⟩
            have hiso0 : Nonempty (ColoredIso (uncoloredGraph G.induced)
                (uncoloredGraph H.induced)) := ⟨⟨φ₀, fun _ => rfl⟩⟩
            obtain ⟨φ⟩ := (isKTinhofer_iff_forall_reach (uncoloredGraph G.induced) t).mp hTin
              (uncoloredGraph H.induced) hiso0 (Nat.le_of_succ_le hm) hreach
            have hJ_iso : J.stableColoring (Sum.elim χ ψ) (Sum.inr (φ u_v)) =
                J.stableColoring (Sum.elim χ ψ) (Sum.inl u_v) := by
              rw [SimpleGraph.stableColoring_eq, SimpleGraph.refinementColoring_sum_inr,
                SimpleGraph.refinementColoring_sum_inl]
              exact φ.refinementColoring_apply _ u_v
            have heval_w : evalJoint G H st.1 (Sum.inr (φ u_v)) =
                evalJoint G H st.1 (Sum.inl u_v) :=
              (Setoid.ext_iff.mp hker_st _ _).mpr hJ_iso
            let w_fin := H.vertexEquiv.symm (φ u_v)
            have hw_lt : (w_fin : ℕ) < n := w_fin.isLt.trans_eq hn
            have hw_eq : st.1.2.getD w_fin 0 = st.1.1.getD u_idx 0 := by
              simpa [evalJoint, u_v, u_fin, w_fin] using heval_w
            have hnone := List.find?_eq_none.mp hw_find w_fin (List.mem_range.mpr hw_lt)
            exact absurd (decide_eq_true hw_eq) hnone
          | some w_idx =>
            dsimp only
            have hw_lt : w_idx < n := List.mem_range.mp (List.mem_of_find?_eq_some hw_find)
            have hp_w := List.find?_some hw_find
            have hw_eq : st.1.2.getD w_idx 0 = st.1.1.getD u_idx 0 :=
              of_decide_eq_true hp_w
            let w_fin : Fin H.distinctVertices.length := ⟨w_idx, hw_lt.trans_eq hn.symm⟩
            let w_v : {w // w ∈ H.vertices} := H.vertexEquiv w_fin
            have href_uw : H.induced.refinementColoring ψ
                (Fintype.card {v // v ∈ G.vertices} + Fintype.card {w // w ∈ H.vertices}) w_v =
                G.induced.refinementColoring χ
                  (Fintype.card {v // v ∈ G.vertices} +
                    Fintype.card {w // w ∈ H.vertices}) u_v := by
              have heval_uw : Setoid.ker (evalJoint G H st.1) (Sum.inr w_v) (Sum.inl u_v) := by
                simpa [Setoid.ker_def, evalJoint, w_v, w_fin, u_v, u_fin] using hw_eq
              have hJ_uw : J.stableColoring (Sum.elim χ ψ) (Sum.inr w_v) =
                  J.stableColoring (Sum.elim χ ψ) (Sum.inl u_v) :=
                (Setoid.ext_iff.mp hker_st _ _).mp heval_uw
              rw [SimpleGraph.stableColoring_eq, Fintype.card_sum,
                SimpleGraph.refinementColoring_sum_inr,
                SimpleGraph.refinementColoring_sum_inl] at hJ_uw
              exact hJ_uw
            let χ' := PaperLib.SimpleGraph.individualizeVertex χ u_v
            let ψ' := PaperLib.SimpleGraph.individualizeVertex ψ w_v
            have hstep : TinhoferColorStep G.induced H.induced χ ψ χ' ψ' :=
              Or.inr ⟨u_v, w_v, ⟨u'_v, hu'_ne, hcol_u'u⟩, href_uw, rfl, rfl⟩
            let cG' := (List.range n).map fun i => if i = u_idx then 2 * n else st.1.1.getD i 0
            let cH' := (List.range n).map fun j => if j = w_idx then 2 * n else st.1.2.getD j 0
            have hcG'_b : ∀ a ∈ cG', a ≤ 2 * n := by
              intro a ha
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
              split_ifs
              · exact le_rfl
              · have hilt : i < st.1.1.length := (List.mem_range.mp hi).trans_eq hl1.symm
                exact hb1 _ (by rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem _)
            have hcH'_b : ∀ b ∈ cH', b ≤ 2 * n := by
              intro b hb
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
              split_ifs
              · exact le_rfl
              · have hjlt : j < st.1.2.length := (List.mem_range.mp hj).trans_eq hl2.symm
                exact hb2 _ (by rw [List.getD_eq_getElem _ _ hjlt]; exact List.getElem_mem _)
            have hstab_b : (compressStabilize (G, H) (cG', cH')).1.length = n ∧
                (compressStabilize (G, H) (cG', cH')).2.length = n ∧
                (∀ a ∈ (compressStabilize (G, H) (cG', cH')).1, a < 2 * n) ∧
                (∀ b ∈ (compressStabilize (G, H) (cG', cH')).2, b < 2 * n) := by
              rw [compressStabilize_eq]
              obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n ≠ 0)
              have hit : (compressRefineStep (G, H))^[2 * G.distinctVertices.length] (cG', cH') =
                  compressRefineStep (G, H) ((compressRefineStep (G, H))^[r] (cG', cH')) := by
                change (compressRefineStep (G, H))^[2 * n] _ = _
                rw [hr, Function.iterate_succ_apply']
              rw [hit]
              exact compressRefineStep_bounds (G, H) _
            refine ⟨hstab_b.1, hstab_b.2.1,
              fun a ha => (hstab_b.2.2.1 a ha).le, fun b hb => (hstab_b.2.2.2 b hb).le,
              fun _ => ⟨hstab_b.2.2.1, hstab_b.2.2.2⟩,
              (fun h => nomatch h), fun _ => ⟨χ', ψ', .succ hreach hstep, ?_⟩⟩
            obtain ⟨hltG, hltH⟩ := hlt2n hn_pos
            have hval_lt : ∀ z : {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices},
                evalJoint G H st.1 z < 2 * n := by
              rintro (u | w)
              · dsimp only [evalJoint]
                have hilt : (G.vertexEquiv.symm u : ℕ) < st.1.1.length :=
                  (G.vertexEquiv.symm u).isLt.trans_eq hl1.symm
                exact hltG _ (by rw [List.getD_eq_getElem _ _ hilt]; exact List.getElem_mem _)
              · dsimp only [evalJoint]
                have hjlt : (H.vertexEquiv.symm w : ℕ) < st.1.2.length :=
                  (H.vertexEquiv.symm w).isLt.trans_eq (hn.trans hl2.symm)
                exact hltH _ (by rw [List.getD_eq_getElem _ _ hjlt]; exact List.getElem_mem _)
            let indStab : {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices} →
                SimpleGraph.RefinementColor (IteratedColor Unit m)
                  (Fintype.card ({v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices})) ⊕ Unit :=
              fun z => if z = Sum.inl u_v ∨ z = Sum.inr w_v then .inr ()
                else .inl (J.stableColoring (Sum.elim χ ψ) z)
            have hker_fresh : Setoid.ker (evalJoint G H (cG', cH')) = Setoid.ker indStab := by
              have hval_c' : ∀ z : {v // v ∈ G.vertices} ⊕ {w // w ∈ H.vertices},
                  evalJoint G H (cG', cH') z =
                    if z = Sum.inl u_v ∨ z = Sum.inr w_v then 2 * n
                    else evalJoint G H st.1 z := by
                rintro (u | w)
                · have hi : (G.vertexEquiv.symm u : ℕ) < n := (G.vertexEquiv.symm u).isLt
                  have heq_u : ((G.vertexEquiv.symm u : ℕ) = u_idx) ↔ u = u_v := by
                    refine ⟨fun h => ?_, fun h => by subst h; simp [u_v, u_fin]⟩
                    have hf : G.vertexEquiv.symm u = u_fin := Fin.ext h
                    exact (G.vertexEquiv.eq_symm_apply.mp hf.symm).symm
                  have hlt_cG' : (G.vertexEquiv.symm u : ℕ) < cG'.length := by simp [cG', hi]
                  dsimp only [evalJoint]
                  rw [List.getD_eq_getElem _ _ hlt_cG']
                  simp [cG', heq_u]
                · have hj : (H.vertexEquiv.symm w : ℕ) < n :=
                    (H.vertexEquiv.symm w).isLt.trans_eq hn
                  have heq_w : ((H.vertexEquiv.symm w : ℕ) = w_idx) ↔ w = w_v := by
                    refine ⟨fun h => ?_, fun h => by subst h; simp [w_v, w_fin]⟩
                    have hf : H.vertexEquiv.symm w = w_fin := Fin.ext h
                    exact (H.vertexEquiv.eq_symm_apply.mp hf.symm).symm
                  have hlt_cH' : (H.vertexEquiv.symm w : ℕ) < cH'.length := by simp [cH', hj]
                  dsimp only [evalJoint]
                  rw [List.getD_eq_getElem _ _ hlt_cH']
                  simp [cH', heq_w]
              ext z₁ z₂
              rw [Setoid.ker_def, Setoid.ker_def, hval_c' z₁, hval_c' z₂]
              dsimp only [indStab]
              by_cases h1 : z₁ = Sum.inl u_v ∨ z₁ = Sum.inr w_v <;>
                by_cases h2 : z₂ = Sum.inl u_v ∨ z₂ = Sum.inr w_v
              · simp [h1, h2]
              · have hne : 2 * n ≠ evalJoint G H st.1 z₂ := (hval_lt z₂).ne'
                simp [h1, h2, hne]
              · have hne : evalJoint G H st.1 z₁ ≠ 2 * n := (hval_lt z₁).ne
                simp [h1, h2, hne]
              · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq]
                exact Setoid.ext_iff.mp hker_st z₁ z₂
            rw [ker_evalJoint_compressStabilize G H hn (cG', cH') hcG'_b hcH'_b indStab hker_fresh]
            have hle_init : Setoid.ker indStab ≤ Setoid.ker (Sum.elim χ' ψ') := by
              intro z₁ z₂ hz
              rw [Setoid.ker_def] at hz ⊢
              dsimp only [indStab] at hz
              by_cases h1 : z₁ = Sum.inl u_v ∨ z₁ = Sum.inr w_v <;>
                by_cases h2 : z₂ = Sum.inl u_v ∨ z₂ = Sum.inr w_v <;>
                simp only [h1, h2, ↓reduceIte] at hz
              · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                  simp [χ', ψ']
              · nomatch hz
              · nomatch hz
              · have hstab_eq : J.stableColoring (Sum.elim χ ψ) z₁ =
                    J.stableColoring (Sum.elim χ ψ) z₂ := Sum.inl.inj hz
                have hbase := J.ker_stableColoring_le hstab_eq
                rcases z₁ with u₁ | w₁ <;> rcases z₂ with u₂ | w₂
                · have hne1 : u₁ ≠ u_v := fun h => h1 (Or.inl (congrArg Sum.inl h))
                  have hne2 : u₂ ≠ u_v := fun h => h2 (Or.inl (congrArg Sum.inl h))
                  simpa [χ', hne1, hne2] using hbase
                · have hne1 : u₁ ≠ u_v := fun h => h1 (Or.inl (congrArg Sum.inl h))
                  have hne2 : w₂ ≠ w_v := fun h => h2 (Or.inr (congrArg Sum.inr h))
                  simpa [χ', ψ', hne1, hne2] using hbase
                · have hne1 : w₁ ≠ w_v := fun h => h1 (Or.inr (congrArg Sum.inr h))
                  have hne2 : u₂ ≠ u_v := fun h => h2 (Or.inl (congrArg Sum.inl h))
                  simpa [χ', ψ', hne1, hne2] using hbase
                · have hne1 : w₁ ≠ w_v := fun h => h1 (Or.inr (congrArg Sum.inr h))
                  have hne2 : w₂ ≠ w_v := fun h => h2 (Or.inr (congrArg Sum.inr h))
                  simpa [ψ', hne1, hne2] using hbase
            refine le_antisymm (PaperLib.SimpleGraph.ker_stableColoring_mono J hle_init)
              (J.isGreatest_ker_stableColoring.2
                ⟨?_, J.isEquitablePartition_ker_iff.mpr J.isEquitable_stableColoring⟩)
            have hinit' : Setoid.ker (J.stableColoring (Sum.elim χ' ψ')) ≤
                Setoid.ker (Sum.elim χ' ψ') := J.ker_stableColoring_le
            have hcoarse : Setoid.ker (Sum.elim χ' ψ') ≤ Setoid.ker (Sum.elim χ ψ) := by
              intro z₁ z₂ hz
              rw [Setoid.ker_def] at hz ⊢
              have hcol0_uw : ψ w_v = χ u_v := by
                have h0 := SimpleGraph.refinementColoring_eq_of_le (Nat.zero_le _) href_uw
                rwa [SimpleGraph.refinementColoring_zero,
                  SimpleGraph.refinementColoring_zero] at h0
              rcases z₁ with u₁ | w₁ <;> rcases z₂ with u₂ | w₂ <;>
                dsimp only [Sum.elim_inl, Sum.elim_inr] at hz ⊢
              · exact (PaperLib.SimpleGraph.ker_individualizeVertex_iff.mp hz).2
              · by_cases h1 : u₁ = u_v <;> by_cases h2 : w₂ = w_v
                · rw [h1, h2, hcol0_uw]
                · simp [χ', ψ', h1, h2] at hz
                · simp [χ', ψ', h1, h2] at hz
                · simpa [χ', ψ', h1, h2] using hz
              · by_cases h1 : w₁ = w_v <;> by_cases h2 : u₂ = u_v
                · rw [h1, h2, hcol0_uw]
                · simp [χ', ψ', h1, h2] at hz
                · simp [χ', ψ', h1, h2] at hz
                · simpa [χ', ψ', h1, h2] using hz
              · exact (PaperLib.SimpleGraph.ker_individualizeVertex_iff.mp hz).2
            have hstab' : Setoid.ker (J.stableColoring (Sum.elim χ' ψ')) ≤
                Setoid.ker (J.stableColoring (Sum.elim χ ψ)) :=
              PaperLib.SimpleGraph.ker_stableColoring_mono J hcoarse
            intro z₁ z₂ hz
            have hz_ind := hinit' hz
            have hz_st := hstab' hz
            have hit_iff : (z₁ = Sum.inl u_v ∨ z₁ = Sum.inr w_v) ↔
                (z₂ = Sum.inl u_v ∨ z₂ = Sum.inr w_v) := by
              have h_inr : ∀ z, Sum.elim χ' ψ' z = .inr () ↔
                  z = Sum.inl u_v ∨ z = Sum.inr w_v := by
                rintro (u | w) <;>
                  simp [χ', ψ', PaperLib.SimpleGraph.individualizeVertex_eq_inr_iff]
              rw [← h_inr z₁, ← h_inr z₂, hz_ind]
            rw [Setoid.ker_def]
            dsimp only [indStab]
            by_cases h1 : z₁ = Sum.inl u_v ∨ z₁ = Sum.inr w_v
            · have h2 := hit_iff.mp h1
              simp [h1, h2]
            · have h2 := hit_iff.not.mp h1
              simp only [h1, h2, ↓reduceIte, Sum.inl.injEq]
              exact hz_st
  obtain ⟨hl1, hl2, _, _, _, hfalse, htrue⟩ := hloop t le_rfl
  exact ⟨hl1, hl2, hfalse, htrue⟩

/-- Concrete decision set separated in `FPT` by bounded-remainder exhaustive search. -/
def tinhoferDeficiencyAccepted : Set TinhoferDeficiencyGIInstance :=
  {x | ∃ r < 2 ^ searchBranchBits x, checkCandidateBranch (x, r) = true}

/-- **Soundness of `checkCandidateBranch` (unconditional)**: if `checkCandidateBranch (x, r) = true`
for any `r : ℕ`, then `x.first.induced` and `x.second.induced` are isomorphic. -/
theorem nonempty_iso_of_checkCandidateBranch {x : TinhoferDeficiencyGIInstance} {r : ℕ}
    (h : checkCandidateBranch (x, r) = true) :
    Nonempty (x.first.induced ≃g x.second.induced) := by
  rw [checkCandidateBranch_eq] at h
  dsimp only at h
  generalize detTinhoferRun x = st at h
  split_ifs at h with hguard
  have ⟨_, hn_eq⟩ : st.2 = true ∧ x.first.distinctVertices.length =
      x.second.distinctVertices.length := by
    simpa using hguard
  simp only [Bool.and_eq_true, Graph.enumeratesBool_eq_true_iff, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨hnd, hmem⟩, hadj⟩ := h
  set n := x.first.distinctVertices.length
  set cand := (List.range n).map fun i =>
    if decide (2 ≤ st.1.1.count (st.1.1.getD i 0)) then
      let remG := (List.range n).filter fun i =>
        decide (2 ≤ st.1.1.count (st.1.1.getD i 0))
      let remH := (List.range n).filter fun j =>
        decide (2 ≤ st.1.2.count (st.1.2.getD j 0))
      let m := remG.length
      remH.getD ((List.range m).countP fun c => r.bits.getD (m * remG.idxOf i + c) false) 0
    else
      ((List.range n).find? fun j =>
        decide (st.1.2.getD j 0 = st.1.1.getD i 0)).getD 0
  have hcand_len : cand.length = n := by simp [cand]
  let τ_fun (i : Fin n) : Fin n :=
    ⟨cand[i.val]'(i.isLt.trans_eq hcand_len.symm),
      (hmem _).mp (List.getElem_mem _)⟩
  have hτ_inj : Function.Injective τ_fun := by
    intro i₁ i₂ heq
    have hval := congrArg Fin.val heq
    have hget_eq : cand.get ⟨i₁.val, i₁.isLt.trans_eq hcand_len.symm⟩ =
        cand.get ⟨i₂.val, i₂.isLt.trans_eq hcand_len.symm⟩ := hval
    have hfin_eq := (List.nodup_iff_injective_get.mp hnd) hget_eq
    exact Fin.ext (Fin.mk.inj hfin_eq)
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
  exact (mem_GraphIsomorphism_iff_exists_perm hn_eq.symm).mpr ⟨τ, fun i j => by
    have hget_i : cand.getD i 0 = τ i := List.getD_eq_getElem _ _ (i.isLt.trans_eq hcand_len.symm)
    have hget_j : cand.getD j 0 = τ j := List.getD_eq_getElem _ _ (j.isLt.trans_eq hcand_len.symm)
    have ha := hadj i i.isLt j j.isLt
    rwa [hget_i, hget_j] at ha⟩

/-- **Completeness of `tinhoferDeficiencyAccepted` under the Tinhofer-deficiency promise**:
every yes-instance `x ∈ TinhoferDeficiencyGIPromise.yes` belongs to `tinhoferDeficiencyAccepted`. -/
theorem mem_tinhoferDeficiencyAccepted_of_yes {x : TinhoferDeficiencyGIInstance}
    (hx : x ∈ TinhoferDeficiencyGIPromise.yes) :
    x ∈ tinhoferDeficiencyAccepted := by
  obtain ⟨hdef, ⟨φ₀⟩⟩ := hx
  have hn_eq_raw : x.second.distinctVertices.length = x.first.distinctVertices.length :=
    length_distinctVertices_eq_of_mem_GraphIsomorphism ⟨φ₀⟩
  have hspec := detTinhoferRun_spec x hn_eq_raw
  dsimp only at hspec
  generalize hst_def : detTinhoferRun x = st at hspec
  obtain ⟨hl1, hl2, hfalse, htrue⟩ := hspec
  set G := x.first
  set H := x.second
  set n := G.distinctVertices.length
  have hn_eq : H.distinctVertices.length = n := hn_eq_raw
  have hdef_min : (uncoloredGraph G.induced).tinhoferDeficiency ≤ min n x.deficiencyBound :=
    le_min (by
      have hc := tinhoferDeficiency_le_card (uncoloredGraph G.induced)
      rwa [Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hc) hdef
  have hTin := isKTinhofer_tinhoferTargetSteps (uncoloredGraph G.induced) hdef_min
  have hcardG : Fintype.card {v // v ∈ G.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  rw [hcardG] at hTin
  have hok : st.2 = true := by
    cases hst2 : st.2
    · exact False.elim (hfalse hst2 hTin ⟨φ₀⟩)
    · rfl
  obtain ⟨χ, ψ, hreach, hker_st⟩ := htrue hok
  obtain ⟨φ⟩ := (isKTinhofer_iff_forall_reach (uncoloredGraph G.induced) _).mp hTin
    (uncoloredGraph H.induced) ⟨⟨φ₀, fun _ => rfl⟩⟩ le_rfl hreach
  let τ : Fin n ≃ Fin n :=
    G.vertexEquiv.trans (φ.toEquiv.trans (H.vertexEquiv.symm.trans (finCongr hn_eq)))
  have hτ_adj : ∀ i j : Fin n, H.adjIndex (τ i) (τ j) = G.adjIndex i j := by
    intro i j
    rw [Bool.eq_iff_iff]
    have hjH : (τ j : ℕ) < H.distinctVertices.length := (τ j).isLt.trans_eq hn_eq.symm
    have hiH : (τ i : ℕ) < H.distinctVertices.length := (τ i).isLt.trans_eq hn_eq.symm
    have h1 := Graph.induced_adj_vertexEquiv H ⟨τ i, hiH⟩ ⟨τ j, hjH⟩
    have h2 := Graph.induced_adj_vertexEquiv G i j
    have heq_i : H.vertexEquiv ⟨τ i, hiH⟩ = φ (G.vertexEquiv i) := by
      simp [τ, finCongr]
    have heq_j : H.vertexEquiv ⟨τ j, hjH⟩ = φ (G.vertexEquiv j) := by
      simp [τ, finCongr]
    rw [heq_i, heq_j] at h1
    exact h1.symm.trans (φ.adj_apply_iff.trans h2)
  have hτ_col : ∀ i : Fin n, st.1.2.getD (τ i) 0 = st.1.1.getD i 0 := by
    intro i
    have hJ_eq : (G.induced ⊕g H.induced).stableColoring (Sum.elim χ ψ)
        (Sum.inr (φ (G.vertexEquiv i))) =
        (G.induced ⊕g H.induced).stableColoring (Sum.elim χ ψ) (Sum.inl (G.vertexEquiv i)) := by
      rw [SimpleGraph.stableColoring_eq, SimpleGraph.refinementColoring_sum_inr,
        SimpleGraph.refinementColoring_sum_inl]
      exact φ.refinementColoring_apply _ (G.vertexEquiv i)
    have heval := (Setoid.ext_iff.mp hker_st _ _).mpr hJ_eq
    have hsymm : (H.vertexEquiv.symm (φ (G.vertexEquiv i)) : ℕ) = (τ i : ℕ) := by
      simp [τ]
    rw [Setoid.ker_def] at heval
    dsimp only [evalJoint] at heval
    rwa [hsymm, Equiv.symm_apply_apply] at heval
  have hcount_eq : ∀ col : ℕ, st.1.2.count col = st.1.1.count col := by
    intro col
    have hlG : st.1.1 = List.ofFn (fun i : Fin n => st.1.1.getD (i : ℕ) 0) :=
      List.ext_getElem (by simp [hl1]) fun i hi _ => by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hi]
    have hlH : st.1.2 = List.ofFn (fun j : Fin n => st.1.2.getD (j : ℕ) 0) :=
      List.ext_getElem (by simp [hl2]) fun j hj _ => by
        rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
    rw [hlG, hlH, List.count_eq_countP, List.count_eq_countP, List.countP_ofFn, List.countP_ofFn]
    refine Finset.card_bij (fun j _ => τ.symm j)
      (fun j hj => by
        have hc := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [beq_iff_eq, ← hτ_col (τ.symm j), τ.apply_symm_apply, ← beq_iff_eq])
      (fun _ _ _ _ h => τ.symm.injective h)
      (fun i hi => ⟨τ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hc := (Finset.mem_filter.mp hi).2
        rwa [beq_iff_eq, hτ_col i, ← beq_iff_eq]⟩, τ.symm_apply_apply i⟩)
  let remG := (List.range n).filter fun i => decide (2 ≤ st.1.1.count (st.1.1.getD i 0))
  let remH := (List.range n).filter fun j => decide (2 ≤ st.1.2.count (st.1.2.getD j 0))
  let m := remG.length
  have hm_le : m ≤ 2 * min n x.deficiencyBound := by
    have hns_bound : (nonSingletonFinset (G.induced.stableColoring χ)).card ≤
        2 * min n x.deficiencyBound := by
      have haux : ∀ (n₀ : ℕ), Fintype.card {v // v ∈ G.vertices} = n₀ →
          ∀ (χ' : {v // v ∈ G.vertices} →
              IteratedColor Unit (tinhoferTargetSteps n₀ (min n x.deficiencyBound)))
            (ψ' : {w // w ∈ H.vertices} →
              IteratedColor Unit (tinhoferTargetSteps n₀ (min n x.deficiencyBound))),
            TinhoferColorReach G.induced H.induced (fun _ => ()) (fun _ => ())
              (tinhoferTargetSteps n₀ (min n x.deficiencyBound)) χ' ψ' →
            (nonSingletonFinset (G.induced.stableColoring χ')).card ≤
              2 * min n x.deficiencyBound := by
        rintro _ rfl χ' ψ' hr'
        exact card_nonSingleton_le_two_mul_of_tinhoferReach
          (uncoloredGraph G.induced) (uncoloredGraph H.induced) (min n x.deficiencyBound) hr'
      exact haux n hcardG χ ψ hreach
    have hremG_card : remG.length =
        (nonSingletonFinset (G.induced.stableColoring χ)).card := by
      have hnodup : remG.Nodup := List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_bij
        (fun i hi => G.vertexEquiv ⟨i, List.mem_range.mp
          (List.mem_filter.mp (List.mem_toFinset.mp hi)).1⟩)
        (fun i hi => by
          obtain ⟨hr, hge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
          let i_fin : Fin n := ⟨i, List.mem_range.mp hr⟩
          have hge_prop : 2 ≤ st.1.1.count (st.1.1.getD i 0) := of_decide_eq_true hge
          obtain ⟨i', hne, heq⟩ := (count_getD_ge_two_iff (i := i_fin) hl1).mp hge_prop
          refine mem_nonSingletonFinset.mpr ⟨G.vertexEquiv i',
            G.vertexEquiv.injective.ne hne, ?_⟩
          have heval : Setoid.ker (evalJoint G H st.1)
              (Sum.inl (G.vertexEquiv i')) (Sum.inl (G.vertexEquiv i_fin)) := by
            simpa [Setoid.ker_def, evalJoint, i_fin] using heq
          have hJ := (Setoid.ext_iff.mp hker_st _ _).mp heval
          rw [Setoid.ker_def, SimpleGraph.stableColoring_eq,
            SimpleGraph.refinementColoring_sum_inl, SimpleGraph.refinementColoring_sum_inl] at hJ
          rw [SimpleGraph.stableColoring_eq]
          exact SimpleGraph.refinementColoring_eq_of_le
            (by rw [Fintype.card_sum]; omega) hJ)
        (fun i₁ _ i₂ _ heq => congrArg Fin.val (G.vertexEquiv.injective heq))
        (fun v hv => by
          obtain ⟨v', hne, hcol⟩ := mem_nonSingletonFinset.mp hv
          let i_fin := G.vertexEquiv.symm v
          let i'_fin := G.vertexEquiv.symm v'
          have hJ : Setoid.ker ((G.induced ⊕g H.induced).stableColoring (Sum.elim χ ψ))
              (Sum.inl v') (Sum.inl v) := by
            rw [Setoid.ker_def, SimpleGraph.stableColoring_eq, Fintype.card_sum,
              SimpleGraph.refinementColoring_sum_inl, SimpleGraph.refinementColoring_sum_inl]
            have hst_eq := G.induced.ker_stableColoring (χ₀ := χ)
              (m := Fintype.card {v // v ∈ G.vertices} + Fintype.card {w // w ∈ H.vertices})
              (by omega)
            exact (Setoid.ext_iff.mp hst_eq v' v).mpr hcol
          have heval : st.1.1.getD i'_fin 0 = st.1.1.getD i_fin 0 := by
            simpa [evalJoint, i_fin, i'_fin] using (Setoid.ext_iff.mp hker_st _ _).mpr hJ
          have hge2 : 2 ≤ st.1.1.count (st.1.1.getD i_fin 0) :=
            (count_getD_ge_two_iff hl1).mpr ⟨i'_fin, G.vertexEquiv.symm.injective.ne hne, heval⟩
          refine ⟨i_fin, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr i_fin.isLt, decide_eq_true hge2⟩),
            G.vertexEquiv.apply_symm_apply v⟩)
    exact hremG_card.trans_le hns_bound
  let f_map (a : ℕ) : ℕ :=
    if ha : a < m then
      let i : Fin n :=
        ⟨remG[a]'ha, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ha)).1⟩
      remH.idxOf (τ i : ℕ)
    else 0
  have hf_lt : ∀ (a : ℕ) (ha : a < m), f_map a < remH.length ∧ remH.getD (f_map a) 0 =
      (τ ⟨remG[a]'ha, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ha)).1⟩ : ℕ) := by
    intro a ha
    let i : Fin n := ⟨remG[a]'ha, List.mem_range.mp (List.mem_filter.mp (List.getElem_mem ha)).1⟩
    have hi_ge2 : 2 ≤ st.1.1.count (st.1.1.getD i 0) :=
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ha)).2
    have hτ_mem : (τ i : ℕ) ∈ remH := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (τ i).isLt, decide_eq_true ?_⟩
      rwa [hτ_col i, hcount_eq]
    have hidx_lt : remH.idxOf (τ i : ℕ) < remH.length := List.idxOf_lt_length_iff.mpr hτ_mem
    have hf_eq : f_map a = remH.idxOf (τ i : ℕ) := by simp [f_map, ha, i]
    refine ⟨hf_eq ▸ hidx_lt, ?_⟩
    rw [hf_eq, List.getD_eq_getElem _ _ hidx_lt, List.getElem_idxOf hidx_lt]
  have hremH_len : remH.length = m := by
    have hndG : remG.Nodup := List.nodup_range.filter _
    have hndH : remH.Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hndH, show m = remG.toFinset.card from
      (List.toFinset_card_of_nodup hndG).symm]
    refine Finset.card_bij
      (fun j hj =>
        (τ.symm ⟨j, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1⟩ : ℕ))
      (fun j hj => by
        obtain ⟨hr, hge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
        let j_fin : Fin n := ⟨j, List.mem_range.mp hr⟩
        have hge' : 2 ≤ st.1.1.count (st.1.1.getD (τ.symm j_fin) 0) := by
          have hc := of_decide_eq_true hge
          rwa [← hτ_col (τ.symm j_fin), τ.apply_symm_apply, ← hcount_eq]
        exact List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr (τ.symm j_fin).isLt, decide_eq_true hge'⟩))
      (fun j₁ hj₁ j₂ hj₂ h => by
        have hf : (⟨j₁, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj₁)).1⟩ :
            Fin n) =
            ⟨j₂, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hj₂)).1⟩ :=
          τ.symm.injective (Fin.ext h)
        exact congrArg Fin.val hf)
      (fun i hi => by
        obtain ⟨hr, hge⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
        let i_fin : Fin n := ⟨i, List.mem_range.mp hr⟩
        have hge' : 2 ≤ st.1.2.count (st.1.2.getD (τ i_fin) 0) := by
          have hc := of_decide_eq_true hge
          rwa [hτ_col i_fin, hcount_eq]
        exact ⟨τ i_fin, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr (τ i_fin).isLt, decide_eq_true hge'⟩),
          congrArg Fin.val (τ.symm_apply_apply i_fin)⟩)
  let w : List Bool := unaryBlocks m (m * m) f_map
  let r : ℕ := w.foldr Nat.bit 1
  have hr_lt : r < 2 ^ searchBranchBits x := by
    have h1 : r < 2 ^ (w.length + 1) := Nat.foldr_bit_one_lt w
    rw [length_unaryBlocks] at h1
    have hmin_eq : min m (2 * min n x.deficiencyBound) = m := min_eq_left hm_le
    rw [searchBranchBits_eq, hst_def]
    change r < 2 ^ (min m (2 * min n x.deficiencyBound) * min m (2 * min n x.deficiencyBound) + 1)
    rwa [hmin_eq]
  refine ⟨r, hr_lt, ?_⟩
  rw [checkCandidateBranch_eq, hst_def]
  dsimp only
  have hguard_false : (!st.2 || !decide (n = H.distinctVertices.length)) = false := by
    simp [hok, hn_eq]
  rw [hguard_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcand_eq : ((List.range n).map fun i =>
      if decide (2 ≤ st.1.1.count (st.1.1.getD i 0)) then
        remH.getD ((List.range m).countP fun c => r.bits.getD (m * remG.idxOf i + c) false) 0
      else
        ((List.range n).find? fun j =>
          decide (st.1.2.getD j 0 = st.1.1.getD i 0)).getD 0) =
      List.ofFn (fun i : Fin n => (τ i : ℕ)) := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi_lt : i < n := by simpa using hi
    let i_fin : Fin n := ⟨i, hi_lt⟩
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    by_cases hge2 : 2 ≤ st.1.1.count (st.1.1.getD i 0)
    · simp only [decide_eq_true hge2, ↓reduceIte]
      have hi_rem : i ∈ remG := List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, decide_eq_true hge2⟩
      have ha_lt : remG.idxOf i < m := List.idxOf_lt_length_iff.mpr hi_rem
      have hbits_eq : r.bits = w ++ [true] := Nat.bits_foldr_bit_one w
      have hcountP : ((List.range m).countP fun c =>
          r.bits.getD (m * remG.idxOf i + c) false) = f_map (remG.idxOf i) := by
        have hc_eq : ((List.range m).countP fun c =>
            r.bits.getD (m * remG.idxOf i + c) false) =
            ((List.range m).countP fun c => w.getD (m * remG.idxOf i + c) false) := by
          refine List.countP_congr fun c hc => ?_
          have hclt : c < m := List.mem_range.mp hc
          have hj_lt : m * remG.idxOf i + c < w.length := by
            rw [length_unaryBlocks]
            calc m * remG.idxOf i + c < m * (remG.idxOf i + 1) := by rw [Nat.mul_succ]; omega
              _ ≤ m * m := Nat.mul_le_mul_left m ha_lt
          rw [hbits_eq, List.getD_append _ _ _ _ hj_lt]
        rw [hc_eq]
        exact countP_unaryBlocks (N := m * m)
          (by rw [← hremH_len]; exact (hf_lt _ ha_lt).1.le)
          (Nat.mul_le_mul_left m ha_lt)
      rw [hcountP, (hf_lt _ ha_lt).2]
      have hget_idx : remG[remG.idxOf i]'ha_lt = i := List.getElem_idxOf ha_lt
      congr 2
      exact Fin.ext hget_idx
    · simp only [decide_eq_false hge2, Bool.false_eq_true, ↓reduceIte]
      have hunique : ∀ j < n, st.1.2.getD j 0 = st.1.1.getD i 0 → j = (τ i_fin : ℕ) := by
        intro j hj hcol_j
        let j_fin : Fin n := ⟨j, hj⟩
        by_contra hne_j
        have hne_symm : τ.symm j_fin ≠ i_fin := fun h =>
          hne_j (congrArg Fin.val ((congrArg τ h).symm.trans (τ.apply_symm_apply j_fin)).symm)
        have heq_col : st.1.1.getD (τ.symm j_fin) 0 = st.1.1.getD i_fin 0 := by
          rw [← hτ_col (τ.symm j_fin), τ.apply_symm_apply]
          exact hcol_j
        exact hge2 ((count_getD_ge_two_iff hl1).mpr ⟨τ.symm j_fin, hne_symm, heq_col⟩)
      have hfind_some : ((List.range n).find? fun j =>
          decide (st.1.2.getD j 0 = st.1.1.getD i 0)) = some (τ i_fin : ℕ) := by
        cases hf : (List.range n).find? fun j =>
            decide (st.1.2.getD j 0 = st.1.1.getD i 0) with
        | none =>
          exfalso
          have hnone := List.find?_eq_none.mp hf (τ i_fin) (List.mem_range.mpr (τ i_fin).isLt)
          exact hnone (decide_eq_true (hτ_col i_fin))
        | some j =>
          have hj_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          have hp_j := List.find?_some hf
          have hj_col : st.1.2.getD j 0 = st.1.1.getD i 0 := of_decide_eq_true hp_j
          exact congrArg some (hunique j hj_lt hj_col)
      rw [hfind_some]
      rfl
  rw [hcand_eq]
  simp only [Bool.and_eq_true, Graph.enumeratesBool_eq_true_iff, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  refine ⟨⟨List.nodup_ofFn.mpr (fun a b h => τ.injective (Fin.ext h)), fun v => ?_⟩,
    fun i hi j hj => ?_⟩
  · simp only [List.mem_ofFn]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (τ a).isLt,
      fun hv => ⟨τ.symm ⟨v, hv⟩, by simp⟩⟩
  · rw [List.getD_ofFn_of_lt _ hi, List.getD_ofFn_of_lt _ hj]
    exact hτ_adj ⟨i, hi⟩ ⟨j, hj⟩

/-- `tinhoferDeficiencyAccepted` is decidable in $2^{4 (k + 1)^2} \cdot \mathrm{poly}(|x|)$ time
(`DecidableInPowerExpTime` with exponent $p = 2$). -/
theorem decidableInPowerExpTime_tinhoferDeficiencyAccepted :
    DecidableInPowerExpTime tinhoferDeficiencyAccepted encTinhoferDeficiencyGI
      TinhoferDeficiencyGIInstance.deficiencyBound 2 := by
  have htriv : DecidableInPowerExpTime ({true} : Set Bool) encBool (fun _ => 0) 0 := by
    have hp : ({true} : Set Bool) ∈ P encBool :=
      ⟨id, id', fun b => by cases b <;> simp⟩
    obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hp
    refine ⟨0, k, (mem_DTIME_iff_decidableInTimeO.mp hk).mono 1 (fun b => ?_)
      fun _ => by positivity⟩
    have := pow_le_pow_left₀ (b := ((encBool b).length : ℝ) + 1)
      (Nat.cast_nonneg _) (by linarith) k
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, one_mul]
    push_cast; linarith
  have hsearch := DecidableInPowerExpTime.of_exhaustiveSearch
    (A := tinhoferDeficiencyAccepted) (B := ({true} : Set Bool))
    (encA := encTinhoferDeficiencyGI) (encB := encBool)
    (μA := TinhoferDeficiencyGIInstance.deficiencyBound) (μB := fun _ => 0)
    (f := checkCandidateBranch) (ν := searchBranchBits)
    (C := 4) (K := 0) (q := 2) (b := 0) (p := 0)
    computableInPolyTime_checkCandidateBranch
    computableInPolyTime_searchBranchBits
    (fun _ => Iff.rfl)
    (fun x => by
      rw [searchBranchBits_eq]
      dsimp only
      set m := min (((List.range x.first.distinctVertices.length).filter fun i =>
          decide (2 ≤ (detTinhoferRun x).1.1.count
            ((detTinhoferRun x).1.1.getD i 0))).length)
        (2 * min x.first.distinctVertices.length x.deficiencyBound)
      have hm_le : m ≤ 2 * x.deficiencyBound :=
        (Nat.min_le_right _ _).trans (Nat.mul_le_mul_left 2 (Nat.min_le_right _ _))
      have hnat : m * m + 1 ≤ 4 * (x.deficiencyBound + 1) ^ 2 := by
        nlinarith
      have hcast : ((m * m + 1 : ℕ) : ℝ) ≤ ((4 * (x.deficiencyBound + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Real.rpow_two] using hcast)
    (fun _ _ => by simp)
    le_rfl htriv
  simpa using hsearch

/-- **`Proposition 1.5` (`prop:introfptalgoforktin`, `k-tinhofer.tex:190-195, 728-733`)**:
Graph Isomorphism parameterized by a promised upper bound $k$ on the Tinhofer deficiency of the
first graph is fixed-parameter tractable (`promiseClass (FPT ...)`). -/
theorem prop_introfptalgoforktin :
    TinhoferDeficiencyGIPromise ∈
      promiseClass (FPT encTinhoferDeficiencyGI TinhoferDeficiencyGIInstance.deficiencyBound) := by
  refine ⟨tinhoferDeficiencyAccepted,
    decidableInPowerExpTime_mem_FPT decidableInPowerExpTime_tinhoferDeficiencyAccepted,
    fun _ hx => mem_tinhoferDeficiencyAccepted_of_yes hx, ?_⟩
  refine Set.disjoint_left.mpr fun _ hacc hno => ?_
  obtain ⟨_, _, hcheck⟩ := hacc
  exact hno.2 (nonempty_iso_of_checkCandidateBranch hcheck)

/-- **Constant-Deficiency Slice Corollary of `Proposition 1.5`**: for every fixed integer
$k \in \mathbb{N}$, testing isomorphism of graphs `(G, H)` promised to have Tinhofer deficiency at
most $k$ belongs to `PromiseP encGraphIsomorphism`. -/
theorem tinhoferDeficiencySlice_mem_PromiseP (k : ℕ) :
    TinhoferDeficiencySlicePromise k ∈ PromiseP encGraphIsomorphism := by
  obtain ⟨A, hA_fpt, hyes, hdisj⟩ := prop_introfptalgoforktin
  obtain ⟨g, hg_fpt, hA_g⟩ := mem_FPT_iff_computableInFPTTime.mp hA_fpt
  let embed (x : GraphIsomorphismInstance) : TinhoferDeficiencyGIInstance :=
    ⟨x.first, x.second, k⟩
  have hembed : ComputableInPolyTime embed encGraphIsomorphism encTinhoferDeficiencyGI :=
    encTinhoferDeficiencyGI_mk_polyTime (encGraphIsomorphism_first_polyTime id')
      (encGraphIsomorphism_second_polyTime id') (const k)
  have hcomp_fpt : ComputableInFPTTime (g ∘ embed) encGraphIsomorphism encBool (fun _ => k) :=
    hg_fpt.comp (hembed.computableInFPTTime fun _ => k) (h := id) (fun _ => le_rfl)
  let B : Set GraphIsomorphismInstance := {x | (g ∘ embed) x = true}
  have hB_fpt : B ∈ FPT encGraphIsomorphism (fun _ => k) :=
    mem_FPT_iff_computableInFPTTime.mpr ⟨g ∘ embed, hcomp_fpt, fun _ => Iff.rfl⟩
  rw [FPT_eq_P_of_le (K := k) (fun _ => le_rfl)] at hB_fpt
  refine ⟨B, hB_fpt, fun x hx => ?_, Set.disjoint_left.mpr fun x hxB hxno => ?_⟩
  · exact (hA_g (embed x)).mp (hyes ⟨hx.1, hx.2⟩)
  · have hxA : embed x ∈ A := (hA_g (embed x)).mpr hxB
    exact Set.disjoint_left.mp hdisj hxA ⟨hxno.1, hxno.2⟩

/-- Joint non-vacuity witness for `Proposition 1.5`: non-trivial 4-vertex yes-instance and
non-isomorphic 4-vertex no-instance both satisfy `TinhoferDeficiencyGIPromise` at $k = 0$ and are
correctly separated by `tinhoferDeficiencyAccepted`. -/
theorem nonvacuity_prop_introfptalgoforktin :
    ∃ (xYes xNo : TinhoferDeficiencyGIInstance),
      xYes.first.distinctVertices.length = 4 ∧
      xYes ∈ TinhoferDeficiencyGIPromise.yes ∧
      xYes ∈ tinhoferDeficiencyAccepted ∧
      xNo.first.distinctVertices.length = 4 ∧
      xNo ∈ TinhoferDeficiencyGIPromise.no ∧
      xNo ∉ tinhoferDeficiencyAccepted := by
  let gCycle4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩
  let gEmpty4 : Graph := ⟨[0, 1, 2, 3], []⟩
  have hEmpty_tin : (uncoloredGraph gEmpty4.induced).tinhoferDeficiency = 0 := by
    rw [tinhoferDeficiency_eq_zero_iff]
    have hcard4 : Fintype.card {v // v ∈ gEmpty4.vertices} = 4 := by decide
    rw [hcard4, introthmcharacterization (uncoloredGraph gEmpty4.induced) 3]
    intro S _
    refine le_antisymm (stabilizerOrbitSetoid_le_stablePartitionAfter _ _) fun u v huv => ?_
    by_cases heq : u = v
    · subst heq; exact ((uncoloredGraph gEmpty4.induced).stabilizerOrbitSetoid S).refl u
    · have hu_not : u ∉ S := fun huS => heq
        (PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem huS
          ((uncoloredGraph gEmpty4.induced).graph.ker_stableColoring_le huv))
      have hv_not : v ∉ S := fun hvS => heq
        (PaperLib.SimpleGraph.eq_of_ker_individualizeSet_of_mem hvS
          (((Setoid.ker _).symm
            ((uncoloredGraph gEmpty4.induced).graph.ker_stableColoring_le huv)))).symm
      let sw : gEmpty4.induced ≃g gEmpty4.induced :=
        { toEquiv := Equiv.swap u v
          map_rel_iff' := fun {a b} => by
            simp [gEmpty4, Graph.induced, Graph.toSimpleGraph, SimpleGraph.fromRel_adj] }
      refine ⟨⟨sw, fun _ => rfl⟩, fun s hs => ?_, Equiv.swap_apply_left u v⟩
      have hsu : s ≠ u := fun h => hu_not (h ▸ hs)
      have hsv : s ≠ v := fun h => hv_not (h ▸ hs)
      exact Equiv.swap_apply_of_ne_of_ne hsu hsv
  let xYes : TinhoferDeficiencyGIInstance := ⟨gEmpty4, gEmpty4, 0⟩
  let xNo : TinhoferDeficiencyGIInstance := ⟨gEmpty4, gCycle4, 0⟩
  have hxYes : xYes ∈ TinhoferDeficiencyGIPromise.yes :=
    ⟨by simp [xYes, hEmpty_tin], ⟨SimpleGraph.Iso.refl⟩⟩
  have hxNo : xNo ∈ TinhoferDeficiencyGIPromise.no := by
    refine ⟨by simp [xNo, hEmpty_tin], fun ⟨φ⟩ => ?_⟩
    let u₀ : {v // v ∈ gCycle4.vertices} := ⟨0, by decide⟩
    let u₁ : {v // v ∈ gCycle4.vertices} := ⟨1, by decide⟩
    have hadj : gCycle4.induced.Adj u₀ u₁ := by
      simp [gCycle4, u₀, u₁, Graph.induced, Graph.toSimpleGraph, SimpleGraph.fromRel_adj]
    have hadj' : gEmpty4.induced.Adj (φ.symm u₀) (φ.symm u₁) := φ.symm.map_adj_iff.mpr hadj
    simp [gEmpty4, Graph.induced, Graph.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj'
  refine ⟨xYes, xNo, by decide, hxYes, mem_tinhoferDeficiencyAccepted_of_yes hxYes,
    by decide, hxNo, fun ⟨_, _, hcheck⟩ => hxNo.2 (nonempty_iso_of_checkCandidateBranch hcheck)⟩

end SemanticProof

end Papers.arxiv_2605_19702
