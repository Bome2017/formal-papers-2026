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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.KosarajuProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.CrossSCCProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.IsolatedSCCProg
import CslibFrontier.Tactic.Realize

/-!
# Per-SCC Weak Superbubble Enumeration Loop (`sccLoopProg`)

Word-RAM loop iterating over all strongly connected components `C` of a directed graph `G`
computed by `kosarajuProg`: skips trivial SCCs (`|C| ≤ 1`), extracts each nontrivial SCC via
`extractSCCProg`, selects a non-interior witness vertex (boundary vertex for non-isolated SCCs, or
Engine 3 `isolatedSCCWitnessProg` for isolated SCCs), and enumerates all intra-`C` weak superbubbles
via `sungProg` in total `O(|V| + |E|)` time.

## Main definitions

* `Papers.«arxiv-2605.13074».SCCLoopEnv`: environment tuple for `sccLoopStep`.
* `Papers.«arxiv-2605.13074».sccLoopStep`, `Papers.«arxiv-2605.13074».sccLoopStepSafe`: single-SCC
  dispatch step and realization precondition.
* `Papers.«arxiv-2605.13074».sccLoopProg`: full per-SCC iteration over all SCCs.

## Main results

* `Papers.«arxiv-2605.13074».sccLoopStep_realizes`,
  `Papers.«arxiv-2605.13074».sccLoopProg_realizes`: `Basis.exact` realization certificates.
* `Papers.«arxiv-2605.13074».sccLoop_spec`: full soundness, `Nodup`, `ValidHistory`, frontier, and
  `O(G.n + G.m)` cost specification for `sccLoopProg`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pure helpers for SCC condensation indexing and degree sums -/

private theorem compPrefixLen_full {α : Type*} (comps : List (List α)) :
    compPrefixLen comps comps.length = comps.flatten.length := by
  rw [compPrefixLen_eq]
  rw [List.take_length, List.length_flatten]

private theorem finAt_comp_slice {n : ℕ} (comps : List (List (Fin n))) (base : ℕ)
    (mem : ℕ → ℕ) (hflat : FinAt comps.flatten base mem) (c : ℕ) (hc : c < comps.length) :
    FinAt (comps[c]'hc) (base + compPrefixLen comps c) mem := by
  have hsplit : comps = comps.take c ++ (comps[c]'hc) :: comps.drop (c + 1) := by
    conv_lhs => rw [← List.take_append_drop c comps]
    rw [List.drop_eq_getElem_cons hc]
  have hfl : comps.flatten =
      ((comps.take c).flatten ++ (comps[c]'hc)) ++ (comps.drop (c + 1)).flatten := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons, List.append_assoc]
  have hplen : (comps.take c).flatten.length = compPrefixLen comps c := by
    rw [List.length_flatten]; rfl
  intro q hq
  have hq_fl : compPrefixLen comps c + q < comps.flatten.length := by
    rw [hfl, List.length_append, List.length_append, hplen]; omega
  have hget : comps.flatten[compPrefixLen comps c + q]'hq_fl = (comps[c]'hc)[q]'hq := by
    have h1 : (comps.flatten)[compPrefixLen comps c + q]'hq_fl =
        (((comps.take c).flatten ++ (comps[c]'hc)) ++ (comps.drop (c + 1)).flatten)[
          compPrefixLen comps c + q]'(by rw [← hfl]; exact hq_fl) := by
      congr 1
    rw [h1, List.getElem_append_left (by rw [List.length_append, hplen]; omega),
      List.getElem_append_right (by rw [hplen]; omega)]
    simp only [hplen, Nat.add_sub_cancel_left]
  have hm := hflat (compPrefixLen comps c + q) hq_fl
  rw [hget] at hm
  simpa [Nat.add_assoc] using hm

private theorem indexComponents_eq_iff {G : Graph} (c : ℕ) (hc : c < (kosarajuComps G).length)
    (v : Fin G.n) :
    indexComponents (kosarajuComps G) v = c ↔ v ∈ (kosarajuComps G)[c]'hc := by
  have hcond := isSCCCondensation_kosarajuComps G
  constructor
  · intro heq
    have hmem := hcond.mem_getElem_indexComponents v
    subst heq; exact hmem
  · intro hv
    exact indexComponents_eq_of_mem hcond.nodup_flatten hc hv

private theorem scc_iff_of_kosaraju {G : Graph} (c : ℕ) (hc : c < (kosarajuComps G).length) :
    let C := (kosarajuComps G)[c]'hc
    C.Nodup ∧ (∀ u ∈ C, ∀ v : Fin G.n, v ∈ C ↔ StronglyConnected G.adj u v) := by
  have hcond := isSCCCondensation_kosarajuComps G
  have hmem : (kosarajuComps G)[c]'hc ∈ kosarajuComps G := List.getElem_mem hc
  refine ⟨(List.nodup_flatten.mp hcond.nodup_flatten).1 _ hmem, fun u hu v => ?_⟩
  constructor
  · intro hv; exact (hcond.same_comp_iff u v).mp ⟨_, hmem, hu, hv⟩
  · intro hsc
    obtain ⟨C', hC', hu', hv'⟩ := (hcond.same_comp_iff u v).mpr hsc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC'
    have hieq : i = c := (indexComponents_eq_of_mem hcond.nodup_flatten hi hu').symm.trans
      (indexComponents_eq_of_mem hcond.nodup_flatten hc hu)
    subst hieq; exact hv'

private theorem indMultiDigraph_stronglyConnected {G : Graph} {C : List (Fin G.n)}
    (hnd : C.Nodup) (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) :
    (indMultiDigraph G C).IsStronglyConnected := by
  intro a b
  have hind := isInducedSubgraph_indGraph G hnd
  have hrt := induced_reach_of_scc hnd hC_scc hind a b
  induction hrt with
  | refl => exact .refl
  | tail _ hxy ih =>
    exact ih.tail ((indMultiDigraph_edgeAll_iff G hnd _ _).mpr ((hind _ _).mp hxy))

private theorem pairsAt_to_multiPairsAt {G : Graph} {C : List (Fin G.n)} {pairB : ℕ}
    {mem : ℕ → ℕ} (hp : PairsAt (indPairs G C) pairB mem) :
    MultiPairsAt (indMultiDigraph G C) pairB mem :=
  fun e => hp e.val e.isLt

private theorem pairsAt_append {n : ℕ} {l₁ l₂ : List (Fin n × Fin n)} {base : ℕ} {mem : ℕ → ℕ}
    (h1 : PairsAt l₁ base mem) (h2 : PairsAt l₂ (base + 2 * l₁.length) mem) :
    PairsAt (l₁ ++ l₂) base mem := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < l₁.length
  · rw [List.getElem_append_left hlt]; exact h1 i hlt
  · rw [List.getElem_append_right (by omega)]
    have h := h2 (i - l₁.length) (by omega)
    have ha : base + 2 * l₁.length + (i - l₁.length) + (i - l₁.length) = base + i + i := by omega
    rw [ha] at h; exact h

private theorem kosarajuComps_len_le (G : Graph) : (kosarajuComps G).length ≤ G.n := by
  have hcond := isSCCCondensation_kosarajuComps G
  have hflat : (kosarajuComps G).flatten.length = G.n := by
    simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
  have h1 : ∀ ls : List (List (Fin G.n)),
      (∀ x ∈ ls, 1 ≤ x.length) → ls.length ≤ ls.flatten.length := by
    intro ls; induction ls with
    | nil => intro _; simp
    | cons a r ih =>
      intro hne
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have ha := hne a List.mem_cons_self
      have hr := ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))
      omega
  have hle := h1 (kosarajuComps G) fun x hx => List.length_pos_of_ne_nil (hcond.ne_nil x hx)
  omega

private theorem compPrefixLen_le_n (G : Graph) (c : ℕ) :
    compPrefixLen (kosarajuComps G) c ≤ G.n := by
  have hcond := isSCCCondensation_kosarajuComps G
  have hflat : (kosarajuComps G).flatten.length = G.n := by
    simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
  have h1 : compPrefixLen (kosarajuComps G) c ≤
      compPrefixLen (kosarajuComps G) (kosarajuComps G).length := by
    simp only [compPrefixLen_eq]
    have hsub := List.take_append_drop c (kosarajuComps G)
    have hlen1 := congrArg (fun l => (l.map List.length).sum) hsub
    simp only [List.map_append, List.sum_append] at hlen1
    rw [List.take_length]; omega
  rw [compPrefixLen_full, hflat] at h1; exact h1

private theorem combine_scc_weakSuperbubbles {G : Graph} {c : ℕ}
    (hc_lt : c < (kosarajuComps G).length) {C : List (Fin G.n)}
    (hC_eq : C = (kosarajuComps G)[c]'hc_lt)
    {prefL : List (Fin G.n × Fin G.n)} (hnd_p : prefL.Nodup)
    (hlen_p : prefL.length ≤ G.n + compPrefixLen (kosarajuComps G) c)
    (hmem_p : ∀ u v : Fin G.n, (u, v) ∈ prefL ↔
      IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
      (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c))
    (rLoc : Fin C.length)
    (hw : ∀ a b : Fin C.length, a ≠ b →
      IsWeakSuperbubbleSimplified (toDigraph G) C[a] C[b] →
      C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[a] C[b]).verts →
      rLoc = a ∨ rLoc = b) :
    let newL := sungWeakSuperbubbles G C rLoc
    (prefL ++ newL).Nodup ∧
    (prefL ++ newL).length ≤ G.n + compPrefixLen (kosarajuComps G) (c + 1) ∧
    ∀ u v : Fin G.n, (u, v) ∈ prefL ++ newL ↔
      IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
      (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c + 1) := by
  subst hC_eq
  have hC_scc := scc_iff_of_kosaraju c hc_lt
  have hpref_s := compPrefixLen_succ (kosarajuComps G) hc_lt
  have hs := sungWeakSuperbubbles_spec G hC_scc.1 hC_scc.2 rLoc hw
  have hsw_len : (sungWeakSuperbubbles G ((kosarajuComps G)[c]'hc_lt) rLoc).length ≤
      ((kosarajuComps G)[c]'hc_lt).length := hs.2.1
  refine ⟨List.nodup_append.mpr ⟨hnd_p, hs.1, fun p1 hp1 p2 hp2 heq => ?_⟩,
    by rw [List.length_append]; omega, fun u v => ?_⟩
  · subst heq
    have h1 := (hmem_p p1.1 p1.2).mp hp1
    have h2 := (hs.2.2 p1.1 p1.2).mp hp2
    have hsc12 : StronglyConnected G.adj p1.1 p1.2 := (hC_scc.2 p1.1 h2.1 p1.2).mp h2.2.1
    have hidx : indexComponents (kosarajuComps G) p1.1 = c :=
      (indexComponents_eq_iff c hc_lt p1.1).mpr h2.1
    rcases h1.2 with hns | hlt
    · exact hns hsc12
    · omega
  · rw [List.mem_append, hmem_p u v, hs.2.2 u v]
    constructor
    · rintro (⟨hws, hns | hlt⟩ | ⟨huC, _, hws⟩)
      · exact ⟨hws, Or.inl hns⟩
      · exact ⟨hws, Or.inr (by omega)⟩
      · have hidx : indexComponents (kosarajuComps G) u = c :=
          (indexComponents_eq_iff c hc_lt u).mpr huC
        exact ⟨hws, Or.inr (by omega)⟩
    · rintro ⟨hws, hns | hlt⟩
      · exact Or.inl ⟨hws, Or.inl hns⟩
      · by_cases heqc : indexComponents (kosarajuComps G) u = c
        · have huC : u ∈ (kosarajuComps G)[c]'hc_lt :=
            (indexComponents_eq_iff c hc_lt u).mp heqc
          by_cases hsc_uv : StronglyConnected G.adj u v
          · exact Or.inr ⟨huC, (hC_scc.2 u huC v).mpr hsc_uv, hws⟩
          · exact Or.inl ⟨hws, Or.inl hsc_uv⟩
        · exact Or.inl ⟨hws, Or.inr (by omega)⟩

/-! ### Per-SCC loop step and loop (`sccLoopProg`) -/

/-- Environment tuple for `sccLoopStep`:
`(((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))`. -/
abbrev SCCLoopEnv :=
  ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ × ℕ))

/-- One iteration of the per-SCC weak-superbubble loop: processes SCC `c`, appending all intra-SCC
weak superbubbles to `outB` starting at `outCnt` and returning `(c + 1, outCnt')`. -/
def sccLoopStep : SCCLoopEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((((offB, edgeB), (revOffB, revEdgeB)),
      ((compOfB, compOffB), (compVertsB, locIdB, outB))), (c, outCnt))) => do
    let cStart ← Memory.read (compOffB + c)
    let cEnd ← Memory.read (compOffB + c + 1)
    if cStart + 2 ≤ cEnd then
      let k := cEnd - cStart
      let ((indPairB, indOffB, indEdgeB), (extInB, extOutB), (mC, bdLoc)) ←
        extractSCCProg (((offB, edgeB), (revOffB, revEdgeB)),
          ((compOfB, compVertsB, locIdB), (cStart, k, c)))
      if bdLoc < k then
        let outCnt' ← sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
          ((compVertsB, outB), (cStart, outCnt))), (k, mC, bdLoc))
        pure (c + 1, outCnt')
      else
        let rLoc ← isolatedSCCWitnessProg (indPairB, (k, mC))
        let outCnt' ← sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
          ((compVertsB, outB), (cStart, outCnt))), (k, mC, rLoc))
        pure (c + 1, outCnt')
    else
      pure (c + 1, outCnt)

/-- Realization precondition for `sccLoopStep`. -/
@[expose] def sccLoopStepSafe (w : ℕ) (d : SCCLoopEnv × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((offB, edgeB), (revOffB, revEdgeB)),
    ((compOfB, compOffB), (compVertsB, locIdB, outB))), (c, outCnt)) := d
  let cStart := s.mem (compOffB + c)
  let cEnd := s.mem (compOffB + c + 1)
  Fits w (compOffB + c + 1) ∧ Fits w (c + 1) ∧ Fits w (cStart + 2) ∧
  (cStart + 2 ≤ cEnd →
    let k := cEnd - cStart
    let pExt := extractSCCProg (((offB, edgeB), (revOffB, revEdgeB)),
      ((compOfB, compVertsB, locIdB), (cStart, k, c)))
    let rExt := (Memory.spec 0).clientResult s pExt
    let s1 := (Memory.spec 0).clientState s pExt
    let indPairB := rExt.1.1; let indOffB := rExt.1.2.1; let indEdgeB := rExt.1.2.2
    let extInB := rExt.2.1.1; let extOutB := rExt.2.1.2
    let mC := rExt.2.2.1; let bdLoc := rExt.2.2.2
    (∃ (G : Graph) (C : List (Fin G.n)),
      C.Nodup ∧ C.length = k ∧
      offB + G.n + 1 ≤ locIdB ∧ edgeB + G.m ≤ locIdB ∧
      revOffB + G.n + 1 ≤ locIdB ∧ revEdgeB + G.m ≤ locIdB ∧
      compOfB + G.n ≤ locIdB ∧ compVertsB + cStart + k ≤ locIdB ∧
      locIdB + G.n ≤ s.frontier ∧
      Fits w (s.frontier + extractSCCSpace k (outDegreeSum G.adj C) + 1) ∧
      CSRAt G.adj offB edgeB s.mem ∧
      CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem ∧
      (∀ v : Fin G.n, s.mem (compOfB + v.val) = c ↔ v ∈ C) ∧
      FinAt C (compVertsB + cStart) s.mem) ∧
    (bdLoc < k →
      sungProgSafe w ((((indOffB, indEdgeB), (extInB, extOutB)),
        ((compVertsB, outB), (cStart, outCnt))), (k, mC, bdLoc)) s1) ∧
    (¬bdLoc < k →
      let pIso := isolatedSCCWitnessProg (indPairB, (k, mC))
      let rLoc := (Memory.spec 0).clientResult s1 pIso
      let s2 := (Memory.spec 0).clientState s1 pIso
      isolatedSCCWitnessSafe w (indPairB, (k, mC)) s1 ∧
      sungProgSafe w ((((indOffB, indEdgeB), (extInB, extOutB)),
        ((compVertsB, outB), (cStart, outCnt))), (k, mC, rLoc)) s2))

theorem sccLoopStep_realizes :
    Realizes .exact sccLoopStep
      (WordEncoding.encode (α := SCCLoopEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) sccLoopStepSafe (fun _ _ => 0) := by
  unfold sccLoopStep
  realize [extractSCCProg_realizes, isolatedSCCWitnessProg_realizes, sungProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨oB, eB⟩, ⟨roB, reB⟩⟩, ⟨⟨coB, cfB⟩, ⟨cvB, lB, outB⟩⟩⟩, ⟨c, outCnt⟩⟩
    dsimp only [sccLoopStepSafe] at h ⊢
    obtain ⟨hf1, hf2, hf3, hbr⟩ := h
    first
    | exact hf1.of_le (by omega)
    | exact hf3
    | (dsimp only at *; omega)
    | (dsimp only at *; exact (hbr (by omega)).1)
    | (dsimp only at *; exact (hbr (by omega)).2.1 (by omega))
    | (dsimp only at *; exact ((hbr (by omega)).2.2 (by omega)).1)
    | (dsimp only at *; exact ((hbr (by omega)).2.2 (by omega)).2))

/-- Full per-SCC Word-RAM loop enumerating intra-SCC weak superbubbles over all SCCs. -/
@[expose] def sccLoopProg : (SCCLoopEnv × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (env, (numC, outCnt0)) => iterate sccLoopStep env numC (0, outCnt0)

theorem sccLoopProg_realizes :
    Realizes .exact sccLoopProg
      (WordEncoding.encode (α := SCCLoopEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe sccLoopStep sccLoopStepSafe w d.1 d.2.1 (0, d.2.2) s)
      (fun _ _ => 0) := by
  unfold sccLoopProg
  realize [sccLoopStep_realizes]
  refine iterationSafe_map (step := sccLoopStep) (safe := sccLoopStepSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

/-! ### Per-branch single-step specifications for `sccLoopStep` -/

private theorem kosaraju_basic_facts (G : Graph) :
    (kosarajuComps G).flatten.length = G.n ∧
    (kosarajuComps G).length ≤ G.n ∧
    csrOffset (transposeAdj G.adj (List.finRange G.n)) G.n = G.m := by
  have hcond := isSCCCondensation_kosarajuComps G
  refine ⟨by simpa [Fintype.card_fin] using hcond.length_flatten_eq_card,
    kosarajuComps_len_le G, ?_⟩
  rw [show transposeAdj G.adj (List.finRange G.n) = adjFromPairs G.n (revPairs G) from
    (adjFromPairs_revPairs G).symm, csrOffset_adjFromPairs_full, length_revPairs]; rfl

private theorem scc_bounds_mem_facts (G : Graph)
    {compOffB locIdB outB c : ℕ} {s t : Memory.State}
    (hdcf : compOffB + G.n + 1 ≤ locIdB) (hdo_lt_cf : outB + 4 * G.n ≤ compOffB)
    (hcf : ∀ k ≤ (kosarajuComps G).length,
      s.mem (compOffB + k) = compPrefixLen (kosarajuComps G) k)
    (hc_lt : c < (kosarajuComps G).length)
    (hout_t : ∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t.mem a = s.mem a) :
    compPrefixLen (kosarajuComps G) (c + 1) ≤ G.n ∧
    t.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c ∧
    t.mem (compOffB + c + 1) = compPrefixLen (kosarajuComps G) (c + 1) := by
  have hcl := kosarajuComps_len_le G
  refine ⟨compPrefixLen_le_n G (c + 1), ?_, ?_⟩
  · rw [hout_t _ (by omega) (Or.inr (by omega))]; exact hcf c (le_of_lt hc_lt)
  · rw [hout_t _ (by omega) (Or.inr (by omega)), Nat.add_assoc]
    exact hcf (c + 1) (Nat.succ_le_of_lt hc_lt)

private theorem validHistory_two_reads {w a1 a2 v1 v2 : ℕ} {α : Type}
    {t : Memory.State} {k : ℕ → ℕ → Memory.Prog α}
    (h1 : a1 < t.frontier) (h2 : a2 < t.frontier)
    (hm1 : t.mem a1 = v1) (hm2 : t.mem a2 = v2)
    (hk : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (k v1 v2))) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
      (do let x ← Memory.read a1; let y ← Memory.read a2; k x y)) := by
  refine validHistory_read_bind h1 ?_; rw [hm1]
  refine validHistory_read_bind h2 ?_; rw [hm2]
  exact hk

/-- Non-isolated branch (`findBdIdx G C < C.length`) of `sccLoopStep` on a nontrivial SCC `C`. -/
private theorem sccLoopStep_nonisolated_spec (G : Graph)
    {w offB edgeB revOffB revEdgeB compOfB compOffB compVertsB locIdB outB : ℕ}
    {s t : Memory.State} (hwf_t : Memory.WellFormed w t)
    (hdo : offB + G.n + 1 ≤ outB) (hde : edgeB + G.m ≤ outB)
    (hdro : revOffB + G.n + 1 ≤ locIdB) (hdre : revEdgeB + G.m ≤ locIdB)
    (hdco : compOfB + G.n ≤ locIdB) (hdcf : compOffB + G.n + 1 ≤ locIdB)
    (hdcv : compVertsB + G.n ≤ locIdB)
    (hdo_lt_l : outB + 4 * G.n ≤ locIdB)
    (hdo_lt_ro : outB + 4 * G.n ≤ revOffB) (hdo_lt_re : outB + 4 * G.n ≤ revEdgeB)
    (hdo_lt_co : outB + 4 * G.n ≤ compOfB) (hdo_lt_cf : outB + 4 * G.n ≤ compOffB)
    (hdo_lt_cv : outB + 4 * G.n ≤ compVertsB)
    (hfr_l : locIdB + G.n ≤ s.frontier) (hfr_ge : s.frontier ≤ t.frontier)
    (hfit : Fits w (s.frontier + 415 * G.n + 135 * G.m + 100))
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hrcsr : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v)
    (hcf : ∀ c ≤ (kosarajuComps G).length,
      s.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c)
    (hcv : FinAt (kosarajuComps G).flatten compVertsB s.mem)
    {c : ℕ} (hc_lt : c < (kosarajuComps G).length)
    {C : List (Fin G.n)} (hC_eq : C = (kosarajuComps G)[c]'hc_lt)
    (h2C : 2 ≤ C.length) (hbd : findBdIdx G C < C.length)
    (hfr_t_le : t.frontier + 235 * C.length + 67 * outDegreeSum G.adj C ≤
      s.frontier + 235 * G.n + 67 * G.m)
    {prefL : List (Fin G.n × Fin G.n)} (hnd_p : prefL.Nodup)
    (hlen_p : prefL.length ≤ G.n + compPrefixLen (kosarajuComps G) c)
    (hmem_p : ∀ u v : Fin G.n, (u, v) ∈ prefL ↔
      IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
      (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c))
    (hp_t : PairsAt prefL outB t.mem)
    (hout_t : ∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t.mem a = s.mem a) :
    let env : SCCLoopEnv :=
      (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
    let prog := sccLoopStep (env, (c, prefL.length))
    let res := (Memory.spec 0).clientResult t prog
    let t2 := (Memory.spec 0).clientState t prog
    sccLoopStepSafe w (env, (c, prefL.length)) t ∧
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
    memoryCost prog t ≤
      2 + 1014 * C.length + 413 * outDegreeSum G.adj C +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C ∧
    t.frontier ≤ t2.frontier ∧
    t2.frontier ≤ t.frontier + 235 * C.length + 67 * outDegreeSum G.adj C ∧
    (∃ newL : List (Fin G.n × Fin G.n),
      (prefL ++ newL).Nodup ∧
      (prefL ++ newL).length ≤ G.n + compPrefixLen (kosarajuComps G) (c + 1) ∧
      res = (c + 1, (prefL ++ newL).length) ∧
      PairsAt (prefL ++ newL) outB t2.mem ∧
      (∀ u v : Fin G.n, (u, v) ∈ prefL ++ newL ↔
        IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
        (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c + 1))) ∧
    (∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t2.mem a = s.mem a) := by
  let env : SCCLoopEnv :=
    (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
  have hcond := isSCCCondensation_kosarajuComps G
  obtain ⟨hflat_len, hcomps_le, hrev_m⟩ := kosaraju_basic_facts G
  have hC_scc : C.Nodup ∧ (∀ u ∈ C, ∀ v : Fin G.n, v ∈ C ↔ StronglyConnected G.adj u v) :=
    hC_eq ▸ scc_iff_of_kosaraju c hc_lt
  have hpref_s : compPrefixLen (kosarajuComps G) (c + 1) =
      compPrefixLen (kosarajuComps G) c + C.length := by
    rw [hC_eq]; exact compPrefixLen_succ (kosarajuComps G) hc_lt
  obtain ⟨hcEnd_le, hcStart_m, hcEnd_m⟩ :=
    scc_bounds_mem_facts G hdcf hdo_lt_cf hcf hc_lt hout_t
  have hG_m : csrOffset G.adj G.n = G.m := rfl
  have hdOut_C_le : outDegreeSum G.adj C ≤ G.m := by
    have hdrop_s : (kosarajuComps G).drop c = C :: (kosarajuComps G).drop (c + 1) := by
      rw [hC_eq]; exact List.drop_eq_getElem_cons hc_lt
    have hsub : ((kosarajuComps G).drop c).flatten.Nodup :=
      hcond.nodup_flatten.sublist (List.drop_sublist c (kosarajuComps G)).flatten
    have h1 := outDegreeSum_le_csrOffset G.adj hsub
    rw [hdrop_s, List.flatten_cons, outDegreeSum_append, hG_m] at h1; omega
  have hdo_l : offB + G.n + 1 ≤ locIdB := by omega
  have hde_l : edgeB + G.m ≤ locIdB := by omega
  have hcond_true : compPrefixLen (kosarajuComps G) c + 2 ≤
      compPrefixLen (kosarajuComps G) (c + 1) := by omega
  have hdiff_k : compPrefixLen (kosarajuComps G) (c + 1) -
      compPrefixLen (kosarajuComps G) c = C.length := by omega
  have hcsr_t : CSRAt G.adj offB edgeB t.mem :=
    csrAt_of_eqOn hcsr le_rfl
      (fun a _ ha2 => hout_t a (by omega) (Or.inl (by omega)))
      (fun a _ ha2 => hout_t a (by omega) (Or.inl (by omega)))
  have hrcsr_t : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB t.mem :=
    csrAt_of_eqOn hrcsr (le_of_eq hrev_m)
      (fun a _ ha2 => hout_t a (by omega) (Or.inr (by omega)))
      (fun a _ ha2 => hout_t a (by omega) (Or.inr (by omega)))
  have hco_t : ∀ v : Fin G.n, t.mem (compOfB + v.val) = c ↔ v ∈ C := fun v => by
    rw [hout_t _ (by have := v.isLt; omega) (Or.inr (by omega)), hco v, hC_eq]
    exact indexComponents_eq_iff c hc_lt v
  have hcv_t : FinAt C (compVertsB + compPrefixLen (kosarajuComps G) c) t.mem := by
    have hfl_t : FinAt (kosarajuComps G).flatten compVertsB t.mem := fun q hq => by
      rw [hout_t _ (by rw [hflat_len] at hq; omega) (Or.inr (by omega))]; exact hcv q hq
    rw [hC_eq]; exact finAt_comp_slice (kosarajuComps G) compVertsB t.mem hfl_t c hc_lt
  have hex_def : extractSCCSpace C.length (outDegreeSum G.adj C) =
      4 * C.length + 3 * outDegreeSum G.adj C + 1 := rfl
  have hext := extractSCCProg_spec G hC_scc.1 (w := w) (offB := offB) (edgeB := edgeB)
    (revOffB := revOffB) (revEdgeB := revEdgeB) (compOfB := compOfB)
    (compVertsB := compVertsB) (locIdB := locIdB)
    (cStart := compPrefixLen (kosarajuComps G) c) (cId := c)
    hwf_t hdo_l hde_l hdro hdre hdco (by omega) (by omega)
    (hfit.of_le (by omega)) hcsr_t hrcsr_t hco_t hcv_t
  let pExt := extractSCCProg (((offB, edgeB), (revOffB, revEdgeB)),
    ((compOfB, compVertsB, locIdB), (compPrefixLen (kosarajuComps G) c, C.length, c)))
  let t1 := (Memory.spec 0).clientState t pExt
  let extInB := t.frontier
  let extOutB := t.frontier + C.length
  let indOffB := t.frontier + 3 * C.length
  let indEdgeB := t.frontier + 4 * C.length + 1 + 2 * outDegreeSum G.adj C
  let mC := (indPairs G C).length
  have hmC_le : mC ≤ outDegreeSum G.adj C := length_indPairs_le G C
  have hsung_def : sungSpace C.length mC = 28 * C.length + 6 * mC + 55 := rfl
  have hm_ext : memoryCost pExt t ≤
      19 * C.length + 13 * outDegreeSum G.adj C +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C + 2 := hext.2.1
  have ht1_fr : t1.frontier = t.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) :=
    hext.2.2.2.1
  have hwf1 : Memory.WellFormed w t1 := wellFormed_clientState hwf_t hext.1
  have ht1_lt : ∀ a < locIdB, t1.mem a = t.mem a := hext.2.2.2.2.2.2.2.2
  have hcv1 : FinAt C (compVertsB + compPrefixLen (kosarajuComps G) c) t1.mem := fun q hq =>
    (ht1_lt _ (by omega)).trans (hcv_t q hq)
  let rLoc : Fin C.length := ⟨findBdIdx G C, hbd⟩
  have hwit : ∀ a b : Fin C.length, a ≠ b →
      IsWeakSuperbubbleSimplified (toDigraph G) C[a] C[b] →
      C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[a] C[b]).verts →
      rLoc = a ∨ rLoc = b := fun a b _ hws hr =>
    boundary_not_interior_of_ext hC_scc.1 hC_scc.2 rLoc
      ((findBdIdx_spec G C).2.1 hbd) hws.1 hr
  have hlen_sw : (sungWeakSuperbubbles G C rLoc).length ≤ C.length :=
    (sungWeakSuperbubbles_spec G hC_scc.1 hC_scc.2 rLoc hwit).2.1
  have hsung := sungProg_spec G hC_scc.1 hC_scc.2 rLoc hwit
    (indOffB := indOffB) (indEdgeB := indEdgeB) (extInB := extInB) (extOutB := extOutB)
    (compVertsB := compVertsB) (outB := outB)
    (cStart := compPrefixLen (kosarajuComps G) c) (outCnt := prefL.length) hwf1
    (by rw [ht1_fr]; dsimp only [indOffB]; omega)
    (by rw [ht1_fr]; dsimp only [indEdgeB]; omega)
    (by rw [ht1_fr]; dsimp only [extInB]; omega)
    (by rw [ht1_fr]; dsimp only [extOutB]; omega)
    (by rw [ht1_fr]; omega)
    (by rw [ht1_fr]; omega)
    (Or.inr (by omega))
    (hfit.of_le (by rw [ht1_fr]; simp only [sungSpace_eq]; omega))
    hext.2.2.2.2.2.1 hext.2.2.2.2.2.2.1 hext.2.2.2.2.2.2.2.1 hcv1
  let pSung := sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
    ((compVertsB, outB), (compPrefixLen (kosarajuComps G) c, prefL.length))),
    (C.length, mC, findBdIdx G C))
  let t2 := (Memory.spec 0).clientState t1 pSung
  have hm_sung : memoryCost pSung t1 ≤ 160 * C.length + 80 * mC + 287 := hsung.2.2.1
  have hsung_pres : ∀ addr < t1.frontier,
      (addr < outB + 2 * prefL.length ∨
        outB + 2 * (prefL.length + (sungWeakSuperbubbles G C rLoc).length) ≤ addr) →
      t2.mem addr = t1.mem addr := hsung.2.2.2.2.2.2
  have hstep_r : (Memory.spec 0).clientResult t (sccLoopStep (env, (c, prefL.length))) =
      (c + 1, (prefL ++ sungWeakSuperbubbles G C rLoc).length) := by
    unfold sccLoopStep
    rw [clientResult_bind_read, hcStart_m, clientResult_bind_read, hcEnd_m,
      ite_eq_left hcond_true]
    dsimp only; rw [hdiff_k, clientResult_bind, hext.2.2.1]
    dsimp only; rw [ite_eq_left hbd, clientResult_bind, hsung.2.2.2.1,
      clientResult_pure, List.length_append]
  have hstep_s : (Memory.spec 0).clientState t (sccLoopStep (env, (c, prefL.length))) = t2 := by
    unfold sccLoopStep
    rw [clientState_bind_read, hcStart_m, clientState_bind_read, hcEnd_m,
      ite_eq_left hcond_true]
    dsimp only; rw [hdiff_k, clientState_bind, hext.2.2.1]
    dsimp only; rw [ite_eq_left hbd, clientState_bind, clientState_pure]
  have hstep_v : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (sccLoopStep (env, (c, prefL.length)))) := by
    unfold sccLoopStep
    refine validHistory_two_reads (by omega) (by omega) hcStart_m hcEnd_m ?_
    rw [ite_eq_left hcond_true]; dsimp only; rw [hdiff_k]
    refine validHistory_bind_step hext.1 ?_
    rw [hext.2.2.1]; dsimp only; rw [ite_eq_left hbd]
    exact validHistory_bind_step hsung.2.1 (validHistory_pure _ _ _)
  have hstep_m : memoryCost (sccLoopStep (env, (c, prefL.length))) t ≤
      2 + 1014 * C.length + 413 * outDegreeSum G.adj C +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C := by
    unfold sccLoopStep
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcStart_m,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcEnd_m,
      ite_eq_left hcond_true]
    dsimp only; rw [hdiff_k, memoryCost_bind', hext.2.2.1]
    dsimp only; rw [ite_eq_left hbd, memoryCost_bind', memoryCost_pure]
    change 1 + (1 + (memoryCost pExt t + (memoryCost pSung t1 + 0))) ≤ _
    omega
  have hsafe1 : sccLoopStepSafe w (env, (c, prefL.length)) t := by
    dsimp only [sccLoopStepSafe, env]; rw [hcStart_m, hcEnd_m]
    refine ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), fun _ => ?_⟩
    rw [hdiff_k]
    refine ⟨⟨G, C, hC_scc.1, rfl, hdo_l, hde_l, hdro, hdre, hdco, by omega, by omega,
        hfit.of_le (by omega), hcsr_t, hrcsr_t, hco_t, hcv_t⟩,
      fun _ => ?_, fun hne => absurd (by rw [hext.2.2.1]; exact hbd) hne⟩
    rw [hext.2.2.1]; exact hsung.1
  have ht2_fr : t2.frontier = t.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) +
      sungSpace C.length mC := by rw [hsung.2.2.2.2.1, ht1_fr]
  have hp_t2 : PairsAt (prefL ++ sungWeakSuperbubbles G C rLoc) outB t2.mem :=
    pairsAt_append (fun q hq => by
      rw [hsung_pres _ (by rw [ht1_fr]; omega) (Or.inl (by omega)),
        hsung_pres _ (by rw [ht1_fr]; omega) (Or.inl (by omega)),
        ht1_lt _ (by omega), ht1_lt _ (by omega)]
      exact hp_t q hq) hsung.2.2.2.2.2.1
  have hout_t2 : ∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t2.mem a = s.mem a :=
    fun a ha hno => by
      rw [hsung_pres a (by rw [ht1_fr]; omega)
        (hno.imp (fun h => by omega) (fun h => by omega)),
        ht1_lt a ha]
      exact hout_t a ha hno
  have hcomb := combine_scc_weakSuperbubbles hc_lt hC_eq hnd_p hlen_p hmem_p rLoc hwit
  refine ⟨hsafe1, hstep_v, hstep_m, by rw [hstep_s, ht2_fr]; omega,
    by rw [hstep_s, ht2_fr]; omega,
    ⟨sungWeakSuperbubbles G C rLoc, hcomb.1, hcomb.2.1, hstep_r,
      by rw [hstep_s]; exact hp_t2, hcomb.2.2⟩,
    fun a ha hno => by rw [hstep_s]; exact hout_t2 a ha hno⟩

/-- Isolated branch (`¬findBdIdx G C < C.length`) of `sccLoopStep` on a nontrivial SCC `C`:
invokes Engine 3 (`isolatedSCCWitnessProg`) then `sungProg`. -/
private theorem sccLoopStep_isolated_spec (G : Graph)
    {w offB edgeB revOffB revEdgeB compOfB compOffB compVertsB locIdB outB : ℕ}
    {s t : Memory.State} (hwf_t : Memory.WellFormed w t)
    (hdo : offB + G.n + 1 ≤ outB) (hde : edgeB + G.m ≤ outB)
    (hdro : revOffB + G.n + 1 ≤ locIdB) (hdre : revEdgeB + G.m ≤ locIdB)
    (hdco : compOfB + G.n ≤ locIdB) (hdcf : compOffB + G.n + 1 ≤ locIdB)
    (hdcv : compVertsB + G.n ≤ locIdB)
    (hdo_lt_l : outB + 4 * G.n ≤ locIdB)
    (hdo_lt_ro : outB + 4 * G.n ≤ revOffB) (hdo_lt_re : outB + 4 * G.n ≤ revEdgeB)
    (hdo_lt_co : outB + 4 * G.n ≤ compOfB) (hdo_lt_cf : outB + 4 * G.n ≤ compOffB)
    (hdo_lt_cv : outB + 4 * G.n ≤ compVertsB)
    (hfr_l : locIdB + G.n ≤ s.frontier) (hfr_ge : s.frontier ≤ t.frontier)
    (hfit : Fits w (s.frontier + 415 * G.n + 135 * G.m + 100))
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hrcsr : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v)
    (hcf : ∀ c ≤ (kosarajuComps G).length,
      s.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c)
    (hcv : FinAt (kosarajuComps G).flatten compVertsB s.mem)
    {c : ℕ} (hc_lt : c < (kosarajuComps G).length)
    {C : List (Fin G.n)} (hC_eq : C = (kosarajuComps G)[c]'hc_lt)
    (h2C : 2 ≤ C.length) (hbd : ¬findBdIdx G C < C.length)
    (hfr_t_le : t.frontier + 235 * C.length + 67 * outDegreeSum G.adj C ≤
      s.frontier + 235 * G.n + 67 * G.m)
    {prefL : List (Fin G.n × Fin G.n)} (hnd_p : prefL.Nodup)
    (hlen_p : prefL.length ≤ G.n + compPrefixLen (kosarajuComps G) c)
    (hmem_p : ∀ u v : Fin G.n, (u, v) ∈ prefL ↔
      IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
      (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c))
    (hp_t : PairsAt prefL outB t.mem)
    (hout_t : ∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t.mem a = s.mem a) :
    let env : SCCLoopEnv :=
      (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
    let prog := sccLoopStep (env, (c, prefL.length))
    let res := (Memory.spec 0).clientResult t prog
    let t2 := (Memory.spec 0).clientState t prog
    sccLoopStepSafe w (env, (c, prefL.length)) t ∧
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
    memoryCost prog t ≤
      2 + 1014 * C.length + 413 * outDegreeSum G.adj C +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C ∧
    t.frontier ≤ t2.frontier ∧
    t2.frontier ≤ t.frontier + 235 * C.length + 67 * outDegreeSum G.adj C ∧
    (∃ newL : List (Fin G.n × Fin G.n),
      (prefL ++ newL).Nodup ∧
      (prefL ++ newL).length ≤ G.n + compPrefixLen (kosarajuComps G) (c + 1) ∧
      res = (c + 1, (prefL ++ newL).length) ∧
      PairsAt (prefL ++ newL) outB t2.mem ∧
      (∀ u v : Fin G.n, (u, v) ∈ prefL ++ newL ↔
        IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
        (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c + 1))) ∧
    (∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t2.mem a = s.mem a) := by
  let env : SCCLoopEnv :=
    (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
  have hcond := isSCCCondensation_kosarajuComps G
  obtain ⟨hflat_len, hcomps_le, hrev_m⟩ := kosaraju_basic_facts G
  have hC_scc : C.Nodup ∧ (∀ u ∈ C, ∀ v : Fin G.n, v ∈ C ↔ StronglyConnected G.adj u v) :=
    hC_eq ▸ scc_iff_of_kosaraju c hc_lt
  have hpref_s : compPrefixLen (kosarajuComps G) (c + 1) =
      compPrefixLen (kosarajuComps G) c + C.length := by
    rw [hC_eq]; exact compPrefixLen_succ (kosarajuComps G) hc_lt
  obtain ⟨hcEnd_le, hcStart_m, hcEnd_m⟩ :=
    scc_bounds_mem_facts G hdcf hdo_lt_cf hcf hc_lt hout_t
  have hG_m : csrOffset G.adj G.n = G.m := rfl
  have hdOut_C_le : outDegreeSum G.adj C ≤ G.m := by
    have hdrop_s : (kosarajuComps G).drop c = C :: (kosarajuComps G).drop (c + 1) := by
      rw [hC_eq]; exact List.drop_eq_getElem_cons hc_lt
    have hsub : ((kosarajuComps G).drop c).flatten.Nodup :=
      hcond.nodup_flatten.sublist (List.drop_sublist c (kosarajuComps G)).flatten
    have h1 := outDegreeSum_le_csrOffset G.adj hsub
    rw [hdrop_s, List.flatten_cons, outDegreeSum_append, hG_m] at h1; omega
  have hdo_l : offB + G.n + 1 ≤ locIdB := by omega
  have hde_l : edgeB + G.m ≤ locIdB := by omega
  have hcond_true : compPrefixLen (kosarajuComps G) c + 2 ≤
      compPrefixLen (kosarajuComps G) (c + 1) := by omega
  have hdiff_k : compPrefixLen (kosarajuComps G) (c + 1) -
      compPrefixLen (kosarajuComps G) c = C.length := by omega
  have hcsr_t : CSRAt G.adj offB edgeB t.mem :=
    csrAt_of_eqOn hcsr le_rfl
      (fun a _ ha2 => hout_t a (by omega) (Or.inl (by omega)))
      (fun a _ ha2 => hout_t a (by omega) (Or.inl (by omega)))
  have hrcsr_t : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB t.mem :=
    csrAt_of_eqOn hrcsr (le_of_eq hrev_m)
      (fun a _ ha2 => hout_t a (by omega) (Or.inr (by omega)))
      (fun a _ ha2 => hout_t a (by omega) (Or.inr (by omega)))
  have hco_t : ∀ v : Fin G.n, t.mem (compOfB + v.val) = c ↔ v ∈ C := fun v => by
    rw [hout_t _ (by have := v.isLt; omega) (Or.inr (by omega)), hco v, hC_eq]
    exact indexComponents_eq_iff c hc_lt v
  have hcv_t : FinAt C (compVertsB + compPrefixLen (kosarajuComps G) c) t.mem := by
    have hfl_t : FinAt (kosarajuComps G).flatten compVertsB t.mem := fun q hq => by
      rw [hout_t _ (by rw [hflat_len] at hq; omega) (Or.inr (by omega))]; exact hcv q hq
    rw [hC_eq]; exact finAt_comp_slice (kosarajuComps G) compVertsB t.mem hfl_t c hc_lt
  have hex_def : extractSCCSpace C.length (outDegreeSum G.adj C) =
      4 * C.length + 3 * outDegreeSum G.adj C + 1 := rfl
  have hext := extractSCCProg_spec G hC_scc.1 (w := w) (offB := offB) (edgeB := edgeB)
    (revOffB := revOffB) (revEdgeB := revEdgeB) (compOfB := compOfB)
    (compVertsB := compVertsB) (locIdB := locIdB)
    (cStart := compPrefixLen (kosarajuComps G) c) (cId := c)
    hwf_t hdo_l hde_l hdro hdre hdco (by omega) (by omega)
    (hfit.of_le (by omega)) hcsr_t hrcsr_t hco_t hcv_t
  let pExt := extractSCCProg (((offB, edgeB), (revOffB, revEdgeB)),
    ((compOfB, compVertsB, locIdB), (compPrefixLen (kosarajuComps G) c, C.length, c)))
  let t1 := (Memory.spec 0).clientState t pExt
  let extInB := t.frontier
  let extOutB := t.frontier + C.length
  let indOffB := t.frontier + 3 * C.length
  let indPairB := t.frontier + 4 * C.length + 1
  let indEdgeB := t.frontier + 4 * C.length + 1 + 2 * outDegreeSum G.adj C
  let mC := (indPairs G C).length
  have hmC_le : mC ≤ outDegreeSum G.adj C := length_indPairs_le G C
  have hsung_def : sungSpace C.length mC = 28 * C.length + 6 * mC + 55 := rfl
  have hm_ext : memoryCost pExt t ≤
      19 * C.length + 13 * outDegreeSum G.adj C +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C + 2 := hext.2.1
  have ht1_fr : t1.frontier = t.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) :=
    hext.2.2.2.1
  have hwf1 : Memory.WellFormed w t1 := wellFormed_clientState hwf_t hext.1
  have ht1_lt : ∀ a < locIdB, t1.mem a = t.mem a := hext.2.2.2.2.2.2.2.2
  have hcv1 : FinAt C (compVertsB + compPrefixLen (kosarajuComps G) c) t1.mem := fun q hq =>
    (ht1_lt _ (by omega)).trans (hcv_t q hq)
  have hMn : (indMultiDigraph G C).n = C.length := rfl
  have hMm : (indMultiDigraph G C).m = mC := rfl
  have hiso := isolatedSCCWitnessProg_spec hC_scc.1 hC_scc.2 h2C
    (M := indMultiDigraph G C) rfl (indMultiDigraph_stronglyConnected hC_scc.1 hC_scc.2)
    (fun a b => indMultiDigraph_edgeAll_iff G hC_scc.1 a b)
    (w := w) (indPairB := indPairB) (s := t1)
    (by rw [ht1_fr]; dsimp only [indPairB]; omega) hwf1
    (hfit.of_le (by rw [ht1_fr]; omega))
    (pairsAt_to_multiPairsAt hext.2.2.2.2.1)
  let pIso := isolatedSCCWitnessProg (indPairB, (C.length, mC))
  let rVal := (Memory.spec 0).clientResult t1 pIso
  let t15 := (Memory.spec 0).clientState t1 pIso
  have hm_iso : memoryCost pIso t1 ≤ 670 * C.length + 320 * mC + 40 := hiso.2.2.1
  obtain ⟨hrVal, hwit_iso⟩ := hiso.2.2.2.2.2.1
  let rLoc : Fin C.length := ⟨rVal, hrVal⟩
  have hwf15 : Memory.WellFormed w t15 := wellFormed_clientState hwf1 hiso.2.1
  have ht15_ge : t1.frontier ≤ t15.frontier := hiso.2.2.2.1
  have ht15_le : t15.frontier ≤ t1.frontier + 169 * C.length + 58 * mC + 10 := hiso.2.2.2.2.1
  have ht15_ge' : t.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) ≤ t15.frontier :=
    le_trans (le_of_eq ht1_fr.symm) ht15_ge
  have ht15_le' : t15.frontier ≤ t.frontier + extractSCCSpace C.length (outDegreeSum G.adj C) +
      169 * C.length + 58 * mC + 10 :=
    le_trans ht15_le (by rw [ht1_fr])
  have ht15_lt : ∀ a < t1.frontier, t15.mem a = t1.mem a := hiso.2.2.2.2.2.2
  have hind_n : (indGraph G C).n = C.length := rfl
  have hcsr15 : CSRAt (indGraph G C).adj indOffB indEdgeB t15.mem :=
    csrAt_of_eqOn hext.2.2.2.2.2.1 (le_of_eq (csrOffset_adjFromPairs_full (indPairs G C)))
      (fun a _ ha2 => ht15_lt a (by rw [ht1_fr]; omega))
      (fun a _ ha2 => ht15_lt a (by rw [ht1_fr]; omega))
  have hei15 : ∀ a : Fin C.length, t15.mem (extInB + a.val) = (hasExtInB G C a).toNat :=
    fun a => (ht15_lt _ (by have := a.isLt; rw [ht1_fr]; dsimp only [extInB]; omega)).trans
      (hext.2.2.2.2.2.2.1 a)
  have heo15 : ∀ a : Fin C.length, t15.mem (extOutB + a.val) = (hasExtOutB G C a).toNat :=
    fun a => (ht15_lt _ (by have := a.isLt; rw [ht1_fr]; dsimp only [extOutB]; omega)).trans
      (hext.2.2.2.2.2.2.2.1 a)
  have hcv15 : FinAt C (compVertsB + compPrefixLen (kosarajuComps G) c) t15.mem := fun q hq =>
    (ht15_lt _ (by rw [ht1_fr]; omega)).trans (hcv1 q hq)
  have hlen_sw : (sungWeakSuperbubbles G C rLoc).length ≤ C.length :=
    (sungWeakSuperbubbles_spec G hC_scc.1 hC_scc.2 rLoc hwit_iso).2.1
  have hsung := sungProg_spec G hC_scc.1 hC_scc.2 rLoc hwit_iso
    (indOffB := indOffB) (indEdgeB := indEdgeB) (extInB := extInB) (extOutB := extOutB)
    (compVertsB := compVertsB) (outB := outB)
    (cStart := compPrefixLen (kosarajuComps G) c) (outCnt := prefL.length) hwf15
    (le_trans (by dsimp only [indOffB]; omega) ht15_ge')
    (le_trans (by dsimp only [indEdgeB]; omega) ht15_ge')
    (le_trans (by dsimp only [extInB]; omega) ht15_ge')
    (le_trans (by dsimp only [extOutB]; omega) ht15_ge')
    (le_trans (by omega) ht15_ge')
    (le_trans (by omega) ht15_ge')
    (Or.inr (by omega))
    (hfit.of_le (by simp only [sungSpace_eq]; omega))
    hcsr15 hei15 heo15 hcv15
  let pSung := sungProg ((((indOffB, indEdgeB), (extInB, extOutB)),
    ((compVertsB, outB), (compPrefixLen (kosarajuComps G) c, prefL.length))),
    (C.length, mC, rVal))
  let t2 := (Memory.spec 0).clientState t15 pSung
  have hm_sung : memoryCost pSung t15 ≤ 160 * C.length + 80 * mC + 287 := hsung.2.2.1
  have hsung_pres : ∀ addr < t15.frontier,
      (addr < outB + 2 * prefL.length ∨
        outB + 2 * (prefL.length + (sungWeakSuperbubbles G C rLoc).length) ≤ addr) →
      t2.mem addr = t15.mem addr := hsung.2.2.2.2.2.2
  have hstep_r : (Memory.spec 0).clientResult t (sccLoopStep (env, (c, prefL.length))) =
      (c + 1, (prefL ++ sungWeakSuperbubbles G C rLoc).length) := by
    unfold sccLoopStep
    rw [clientResult_bind_read, hcStart_m, clientResult_bind_read, hcEnd_m,
      ite_eq_left hcond_true]
    dsimp only; rw [hdiff_k, clientResult_bind, hext.2.2.1]
    dsimp only; rw [ite_eq_right hbd, clientResult_bind, clientResult_bind,
      hsung.2.2.2.1, clientResult_pure, List.length_append]
  have hstep_s : (Memory.spec 0).clientState t (sccLoopStep (env, (c, prefL.length))) = t2 := by
    unfold sccLoopStep
    rw [clientState_bind_read, hcStart_m, clientState_bind_read, hcEnd_m,
      ite_eq_left hcond_true]
    dsimp only; rw [hdiff_k, clientState_bind, hext.2.2.1]
    dsimp only; rw [ite_eq_right hbd, clientState_bind, clientState_bind, clientState_pure]
  have hstep_v : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (sccLoopStep (env, (c, prefL.length)))) := by
    unfold sccLoopStep
    refine validHistory_two_reads (by omega) (by omega) hcStart_m hcEnd_m ?_
    rw [ite_eq_left hcond_true]; dsimp only; rw [hdiff_k]
    refine validHistory_bind_step hext.1 ?_
    rw [hext.2.2.1]; dsimp only; rw [ite_eq_right hbd]
    exact validHistory_bind_step hiso.2.1
      (validHistory_bind_step hsung.2.1 (validHistory_pure _ _ _))
  have hstep_m : memoryCost (sccLoopStep (env, (c, prefL.length))) t ≤
      2 + 1014 * C.length + 413 * outDegreeSum G.adj C +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C := by
    unfold sccLoopStep
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcStart_m,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcEnd_m,
      ite_eq_left hcond_true]
    dsimp only; rw [hdiff_k, memoryCost_bind', hext.2.2.1]
    dsimp only; rw [ite_eq_right hbd, memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change 1 + (1 + (memoryCost pExt t + (memoryCost pIso t1 + (memoryCost pSung t15 + 0)))) ≤ _
    omega
  have hsafe1 : sccLoopStepSafe w (env, (c, prefL.length)) t := by
    dsimp only [sccLoopStepSafe, env]; rw [hcStart_m, hcEnd_m]
    refine ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), fun _ => ?_⟩
    rw [hdiff_k]
    refine ⟨⟨G, C, hC_scc.1, rfl, hdo_l, hde_l, hdro, hdre, hdco, by omega, by omega,
        hfit.of_le (by omega), hcsr_t, hrcsr_t, hco_t, hcv_t⟩,
      fun hlt => absurd (by rw [hext.2.2.1] at hlt; exact hlt) hbd, fun _ => ?_⟩
    rw [hext.2.2.1]; exact ⟨hiso.1, hsung.1⟩
  have ht2_fr : t2.frontier = t15.frontier + sungSpace C.length mC := hsung.2.2.2.2.1
  have hp_t2 : PairsAt (prefL ++ sungWeakSuperbubbles G C rLoc) outB t2.mem :=
    pairsAt_append (fun q hq => by
      rw [hsung_pres _ (by omega) (Or.inl (by omega)),
        hsung_pres _ (by omega) (Or.inl (by omega)),
        ht15_lt _ (by rw [ht1_fr]; omega), ht15_lt _ (by rw [ht1_fr]; omega),
        ht1_lt _ (by omega), ht1_lt _ (by omega)]
      exact hp_t q hq) hsung.2.2.2.2.2.1
  have hout_t2 : ∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t2.mem a = s.mem a :=
    fun a ha hno => by
      rw [hsung_pres a (by omega) (hno.imp (fun h => by omega) (fun h => by omega)),
        ht15_lt a (by rw [ht1_fr]; omega), ht1_lt a ha]
      exact hout_t a ha hno
  have hcomb := combine_scc_weakSuperbubbles hc_lt hC_eq hnd_p hlen_p hmem_p rLoc hwit_iso
  refine ⟨hsafe1, hstep_v, hstep_m, by rw [hstep_s, ht2_fr]; omega,
    by rw [hstep_s, ht2_fr]; omega,
    ⟨sungWeakSuperbubbles G C rLoc, hcomb.1, hcomb.2.1, hstep_r,
      by rw [hstep_s]; exact hp_t2, hcomb.2.2⟩,
    fun a ha hno => by rw [hstep_s]; exact hout_t2 a ha hno⟩

/-! ### Full induction specification for `sccLoopProg` -/

/-- Full induction spec for `sccLoopProg` over all SCCs `0 .. (kosarajuComps G).length - 1`. -/
theorem sccLoop_spec (G : Graph)
    {w offB edgeB revOffB revEdgeB compOfB compOffB compVertsB locIdB outB : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hdo : offB + G.n + 1 ≤ outB) (hde : edgeB + G.m ≤ outB)
    (hdro : revOffB + G.n + 1 ≤ locIdB) (hdre : revEdgeB + G.m ≤ locIdB)
    (hdco : compOfB + G.n ≤ locIdB) (hdcf : compOffB + G.n + 1 ≤ locIdB)
    (hdcv : compVertsB + G.n ≤ locIdB)
    (hdo_lt_l : outB + 4 * G.n ≤ locIdB)
    (hdo_lt_ro : outB + 4 * G.n ≤ revOffB) (hdo_lt_re : outB + 4 * G.n ≤ revEdgeB)
    (hdo_lt_co : outB + 4 * G.n ≤ compOfB) (hdo_lt_cf : outB + 4 * G.n ≤ compOffB)
    (hdo_lt_cv : outB + 4 * G.n ≤ compVertsB)
    (hfr_l : locIdB + G.n ≤ s.frontier)
    (hfit : Fits w (s.frontier + 415 * G.n + 135 * G.m + 100))
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hrcsr : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s.mem)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v)
    (hcf : ∀ c ≤ (kosarajuComps G).length,
      s.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c)
    (hcv : FinAt (kosarajuComps G).flatten compVertsB s.mem)
    (hcross : PairsAt (crossWeakSuperbubbles G) outB s.mem) :
    let env : SCCLoopEnv :=
      (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
    let prog := sccLoopProg (env, ((kosarajuComps G).length, (crossWeakSuperbubbles G).length))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    iterationSafe sccLoopStep sccLoopStepSafe w env (kosarajuComps G).length
      (0, (crossWeakSuperbubbles G).length) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 1016 * G.n + 416 * G.m ∧
    s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 235 * G.n + 67 * G.m ∧
    (∃ outL : List (Fin G.n × Fin G.n),
      outL.Nodup ∧ outL.length ≤ 2 * G.n ∧
      res.2 = outL.length ∧
      PairsAt outL outB t.mem ∧
      ∀ u v : Fin G.n, (u, v) ∈ outL ↔ IsWeakSuperbubbleSimplified (toDigraph G) u v) ∧
    (∀ a < outB, t.mem a = s.mem a) := by
  let env : SCCLoopEnv :=
    (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
  have hcond := isSCCCondensation_kosarajuComps G
  obtain ⟨hflat_len, hcomps_le, hrev_m⟩ := kosaraju_basic_facts G
  have hdOut_tot : outDegreeSum G.adj (kosarajuComps G).flatten ≤ G.m :=
    outDegreeSum_le_csrOffset G.adj hcond.nodup_flatten
  have hdIn_tot : outDegreeSum (transposeAdj G.adj (List.finRange G.n))
      (kosarajuComps G).flatten ≤ G.m :=
    hrev_m ▸ outDegreeSum_le_csrOffset (transposeAdj G.adj (List.finRange G.n)) hcond.nodup_flatten
  have hgo : ∀ (rem c : ℕ) (t : Memory.State) (prefL : List (Fin G.n × Fin G.n)),
      c + rem = (kosarajuComps G).length → Memory.WellFormed w t →
      s.frontier ≤ t.frontier →
      t.frontier + 235 * ((kosarajuComps G).drop c).flatten.length +
        67 * outDegreeSum G.adj ((kosarajuComps G).drop c).flatten ≤
        s.frontier + 235 * G.n + 67 * G.m →
      prefL.Nodup → prefL.length ≤ G.n + compPrefixLen (kosarajuComps G) c →
      (∀ u v : Fin G.n, (u, v) ∈ prefL ↔
        IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
        (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c)) →
      PairsAt prefL outB t.mem →
      (∀ a < locIdB, (a < outB ∨ outB + 4 * G.n ≤ a) → t.mem a = s.mem a) →
      let prog := iterate sccLoopStep env rem (c, prefL.length)
      let res := (Memory.spec 0).clientResult t prog
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe sccLoopStep sccLoopStepSafe w env rem (c, prefL.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤
        2 * rem + 1014 * ((kosarajuComps G).drop c).flatten.length +
        413 * outDegreeSum G.adj ((kosarajuComps G).drop c).flatten +
        3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n))
          ((kosarajuComps G).drop c).flatten ∧
      t.frontier ≤ tEnd.frontier ∧
      tEnd.frontier ≤ t.frontier + 235 * ((kosarajuComps G).drop c).flatten.length +
        67 * outDegreeSum G.adj ((kosarajuComps G).drop c).flatten ∧
      (∃ outL : List (Fin G.n × Fin G.n),
        outL.Nodup ∧ outL.length ≤ 2 * G.n ∧
        res.2 = outL.length ∧
        PairsAt outL outB tEnd.mem ∧
        ∀ u v : Fin G.n, (u, v) ∈ outL ↔ IsWeakSuperbubbleSimplified (toDigraph G) u v) ∧
      (∀ a < outB, tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro c t prefL hsum _ _ _ hnd_p hlen_p hmem_p hp_t hout_t
      have hc : c = (kosarajuComps G).length := by omega
      subst hc
      have hplen : compPrefixLen (kosarajuComps G) (kosarajuComps G).length = G.n := by
        rw [compPrefixLen_full, hflat_len]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientState_pure],
        by unfold iterate; rw [clientState_pure]; omega,
        ⟨prefL, hnd_p, by omega, by unfold iterate; rw [clientResult_pure],
         by unfold iterate; rw [clientState_pure]; exact hp_t,
         fun u v => by
           rw [hmem_p u v]
           exact ⟨fun h => h.1, fun h => ⟨h, Or.inr (hcond.indexComponents_lt u)⟩⟩⟩,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout_t a (by omega) (Or.inl ha)⟩
    | succ rem ih =>
      intro c t prefL hsum hwf_t hfr_ge hfr_bud hnd_p hlen_p hmem_p hp_t hout_t
      have hc_lt : c < (kosarajuComps G).length := by omega
      set C := (kosarajuComps G)[c]'hc_lt with hC_eq
      have hC_scc : C.Nodup ∧ (∀ u ∈ C, ∀ v : Fin G.n, v ∈ C ↔ StronglyConnected G.adj u v) :=
        hC_eq ▸ scc_iff_of_kosaraju c hc_lt
      have hdrop_s : (kosarajuComps G).drop c = C :: (kosarajuComps G).drop (c + 1) :=
        List.drop_eq_getElem_cons hc_lt
      have hfl_s : ((kosarajuComps G).drop c).flatten.length =
          C.length + ((kosarajuComps G).drop (c + 1)).flatten.length := by
        rw [hdrop_s, List.flatten_cons, List.length_append]
      have hdOut_s : outDegreeSum G.adj ((kosarajuComps G).drop c).flatten =
          outDegreeSum G.adj C + outDegreeSum G.adj ((kosarajuComps G).drop (c + 1)).flatten := by
        rw [hdrop_s, List.flatten_cons, outDegreeSum_append]
      have hdIn_s : outDegreeSum (transposeAdj G.adj (List.finRange G.n))
            ((kosarajuComps G).drop c).flatten =
          outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C +
            outDegreeSum (transposeAdj G.adj (List.finRange G.n))
              ((kosarajuComps G).drop (c + 1)).flatten := by
        rw [hdrop_s, List.flatten_cons, outDegreeSum_append]
      have hpref_s : compPrefixLen (kosarajuComps G) (c + 1) =
          compPrefixLen (kosarajuComps G) c + C.length :=
        compPrefixLen_succ (kosarajuComps G) hc_lt
      obtain ⟨hcEnd_le, hcStart_m, hcEnd_m⟩ :=
        scc_bounds_mem_facts G hdcf hdo_lt_cf hcf hc_lt hout_t
      by_cases h2C : 2 ≤ C.length
      · have hst :=
          if hbd : findBdIdx G C < C.length then
            sccLoopStep_nonisolated_spec G hwf_t hdo hde hdro hdre hdco hdcf hdcv
              hdo_lt_l hdo_lt_ro hdo_lt_re hdo_lt_co hdo_lt_cf hdo_lt_cv hfr_l hfr_ge hfit
              hcsr hrcsr hco hcf hcv hc_lt hC_eq h2C hbd (by omega) hnd_p hlen_p hmem_p hp_t hout_t
          else
            sccLoopStep_isolated_spec G hwf_t hdo hde hdro hdre hdco hdcf hdcv
              hdo_lt_l hdo_lt_ro hdo_lt_re hdo_lt_co hdo_lt_cf hdo_lt_cv hfr_l hfr_ge hfit
              hcsr hrcsr hco hcf hcv hc_lt hC_eq h2C hbd (by omega) hnd_p hlen_p hmem_p hp_t hout_t
        obtain ⟨hsafe1, hstep_v, hstep_m, hfr2_ge, hfr2_le,
          ⟨newL, hnd2, hlen2, hstep_r, hp_t2, hmem2⟩, hout_t2⟩ := hst
        let t2 := (Memory.spec 0).clientState t (sccLoopStep (env, (c, prefL.length)))
        have hfr2_ge' : t.frontier ≤ t2.frontier := hfr2_ge
        have hfr2_le' : t2.frontier ≤ t.frontier + 235 * C.length + 67 * outDegreeSum G.adj C :=
          hfr2_le
        have hstep_m' : memoryCost (sccLoopStep (env, (c, prefL.length))) t ≤
            2 + 1014 * C.length + 413 * outDegreeSum G.adj C +
              3 * outDegreeSum (transposeAdj G.adj (List.finRange G.n)) C := hstep_m
        have hih := ih (c + 1) t2 (prefL ++ newL) (by omega)
          (wellFormed_clientState hwf_t hstep_v) (by omega) (by omega)
          hnd2 hlen2 hmem2 hp_t2 hout_t2
        refine ⟨⟨hsafe1, by rw [hstep_r]; exact hih.1⟩,
          validHistory_bind_step hstep_v (by rw [hstep_r]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hstep_r]
             have h1 : memoryCost (iterate sccLoopStep env rem (c + 1, (prefL ++ newL).length))
                 t2 ≤ _ := hih.2.2.1
             change memoryCost (sccLoopStep (env, (c, prefL.length))) t +
               memoryCost (iterate sccLoopStep env rem (c + 1, (prefL ++ newL).length)) t2 ≤ _
             omega,
          by unfold iterate; rw [clientState_bind, hstep_r]
             have h1 := hih.2.2.2.1
             change t.frontier ≤ ((Memory.spec 0).clientState t2
               (iterate sccLoopStep env rem (c + 1, (prefL ++ newL).length))).frontier
             omega,
          by unfold iterate; rw [clientState_bind, hstep_r]
             have h1 := hih.2.2.2.2.1
             change ((Memory.spec 0).clientState t2
               (iterate sccLoopStep env rem (c + 1, (prefL ++ newL).length))).frontier ≤ _
             omega,
          by unfold iterate; rw [clientResult_bind, clientState_bind, hstep_r]
             exact hih.2.2.2.2.2.1,
          fun a ha => by
            unfold iterate; rw [clientState_bind, hstep_r]; exact hih.2.2.2.2.2.2 a ha⟩
      · -- Trivial SCC `C` (`C.length ≤ 1`): skip in `2` reads
        have hcond_false : ¬compPrefixLen (kosarajuComps G) c + 2 ≤
            compPrefixLen (kosarajuComps G) (c + 1) := by omega
        have hstep_r : (Memory.spec 0).clientResult t (sccLoopStep (env, (c, prefL.length))) =
            (c + 1, prefL.length) := by
          unfold sccLoopStep
          rw [clientResult_bind_read, hcStart_m, clientResult_bind_read, hcEnd_m,
            ite_eq_right hcond_false, clientResult_pure]
        have hstep_s : (Memory.spec 0).clientState t
            (sccLoopStep (env, (c, prefL.length))) = t := by
          unfold sccLoopStep
          rw [clientState_bind_read, hcStart_m, clientState_bind_read, hcEnd_m,
            ite_eq_right hcond_false, clientState_pure]
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (sccLoopStep (env, (c, prefL.length)))) := by
          unfold sccLoopStep
          refine validHistory_two_reads (by omega) (by omega) hcStart_m hcEnd_m ?_
          rw [ite_eq_right hcond_false]; exact validHistory_pure _ _ _
        have hstep_m : memoryCost (sccLoopStep (env, (c, prefL.length))) t ≤ 2 := by
          unfold sccLoopStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcStart_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcEnd_m,
            ite_eq_right hcond_false, memoryCost_pure]
        have hsafe1 : sccLoopStepSafe w (env, (c, prefL.length)) t := by
          dsimp only [sccLoopStepSafe, env]; rw [hcStart_m, hcEnd_m]
          exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
            fun h => absurd h hcond_false⟩
        have hmem_next : ∀ u v : Fin G.n, (u, v) ∈ prefL ↔
            IsWeakSuperbubbleSimplified (toDigraph G) u v ∧
            (¬StronglyConnected G.adj u v ∨ indexComponents (kosarajuComps G) u < c + 1) := by
          intro u v; rw [hmem_p u v]; constructor
          · rintro ⟨hws, hns | hlt⟩
            · exact ⟨hws, Or.inl hns⟩
            · exact ⟨hws, Or.inr (by omega)⟩
          · rintro ⟨hws, hns | hlt⟩
            · exact ⟨hws, Or.inl hns⟩
            · by_cases heqc : indexComponents (kosarajuComps G) u = c
              · by_cases hsc_uv : StronglyConnected G.adj u v
                · exfalso
                  have huC : u ∈ C := hC_eq ▸ (indexComponents_eq_iff c hc_lt u).mp heqc
                  have hvC : v ∈ C := (hC_scc.2 u huC v).mpr hsc_uv
                  obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem huC
                  obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hvC
                  have hiu_iv : iu = iv := by omega
                  exact hws.1.1 (by subst hiu_iv; rfl)
                · exact ⟨hws, Or.inl hsc_uv⟩
              · exact ⟨hws, Or.inr (by omega)⟩
        have hih := ih (c + 1) t prefL (by omega) hwf_t hfr_ge (by omega)
          hnd_p (by omega) hmem_next hp_t hout_t
        refine ⟨⟨hsafe1, by rw [hstep_r, hstep_s]; exact hih.1⟩,
          validHistory_bind_step hstep_v (by rw [hstep_r, hstep_s]; exact hih.2.1),
          by unfold iterate; rw [memoryCost_bind', hstep_r, hstep_s]
             have := hih.2.2.1; omega,
          by unfold iterate; rw [clientState_bind, hstep_r, hstep_s]; exact hih.2.2.2.1,
          by unfold iterate; rw [clientState_bind, hstep_r, hstep_s]
             have := hih.2.2.2.2.1; omega,
          by unfold iterate; rw [clientResult_bind, clientState_bind, hstep_r, hstep_s]
             exact hih.2.2.2.2.2.1,
          fun a ha => by
            unfold iterate; rw [clientState_bind, hstep_r, hstep_s]
            exact hih.2.2.2.2.2.2 a ha⟩
  have hcw := crossWeakSuperbubbles_spec G
  have h0 := hgo (kosarajuComps G).length 0 s (crossWeakSuperbubbles G) (Nat.zero_add _) hwf le_rfl
    (by simp only [List.drop_zero, hflat_len]; omega) hcw.1
    (by simpa [compPrefixLen_eq] using hcw.2.1)
    (fun u v => by rw [hcw.2.2 u v]; simp) hcross (fun _ _ _ => rfl)
  simp only [List.drop_zero, hflat_len] at h0
  refine ⟨h0.1, h0.2.1,
    by dsimp only [sccLoopProg]; have h1 := h0.2.2.1; dsimp only [env] at h1; omega,
    h0.2.2.2.1,
    by dsimp only [sccLoopProg]; have h1 := h0.2.2.2.2.1; dsimp only [env] at h1; omega,
    h0.2.2.2.2.2.1, h0.2.2.2.2.2.2⟩

end Papers.arxiv_2605_13074
