module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoma Aoshima, Takashi Horiyama, Atsuki
   Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi, "Hardness of Forcing
   Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3", arXiv:2608.18617,
   https://arxiv.org/abs/2608.18617. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18617.Defs
import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Positions
import CslibFrontier.Computability.Complexity.Problems.Graph.PerfectMatchingPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Chain-Gadget Graph Construction for Afshani–Hatami–Mahmoodian (2004) (`arXiv:2608.18617`)

Constructs the polynomial-time chain-gadget graph `chainGraph` and reduction map `fgpm3ToFpm5` from
`ForcingGPMBipartiteMaxDeg 3` to `ForcingPMBipartiteMaxDeg 5`, proving polynomial-time
computability, bipartiteness equivalence, and the maximum-degree bound `≤ 5`.
-/

public section

namespace Papers.arxiv_2608_18617

open _root_.SimpleGraph PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

namespace AfshaniGadget

/-- Tag `8 * v` for an original vertex `v` of `G`. -/
abbrev origV (v : ℕ) : ℕ := 8 * v

/-- Gadget vertex `x_1` in block `c`. -/
abbrev gx1 (c : ℕ) : ℕ := 8 * c + 1

/-- Gadget vertex `x_2` in block `c`. -/
abbrev gx2 (c : ℕ) : ℕ := 8 * c + 2

/-- Gadget vertex `x_3` in block `c`. -/
abbrev gx3 (c : ℕ) : ℕ := 8 * c + 3

/-- Gadget vertex `y_1` in block `c`. -/
abbrev gy1 (c : ℕ) : ℕ := 8 * c + 4

/-- Gadget vertex `y_2` in block `c`. -/
abbrev gy2 (c : ℕ) : ℕ := 8 * c + 5

/-- Gadget vertex `y_3` in block `c`. -/
abbrev gy3 (c : ℕ) : ℕ := 8 * c + 6

/-- Payload projection `origV v / 8 = v`. -/
theorem origV_div (v : ℕ) : origV v / 8 = v := by dsimp [origV]; omega

/-- Congruence class `origV v % 8 = 0`. -/
theorem origV_mod (v : ℕ) : origV v % 8 = 0 := by dsimp [origV]; omega

/-- Injectivity of `origV`. -/
theorem origV_inj {a b : ℕ} (h : origV a = origV b) : a = b := by dsimp [origV] at h; omega

/-- Payload projection `gx1 c / 8 = c`. -/
theorem gx1_div (c : ℕ) : gx1 c / 8 = c := by dsimp [gx1]; omega

/-- Congruence class `gx1 c % 8 = 1`. -/
theorem gx1_mod (c : ℕ) : gx1 c % 8 = 1 := by dsimp [gx1]; omega

/-- Injectivity of `gx1`. -/
theorem gx1_inj {a b : ℕ} (h : gx1 a = gx1 b) : a = b := by dsimp [gx1] at h; omega

/-- Payload projection `gx2 c / 8 = c`. -/
theorem gx2_div (c : ℕ) : gx2 c / 8 = c := by dsimp [gx2]; omega

/-- Congruence class `gx2 c % 8 = 2`. -/
theorem gx2_mod (c : ℕ) : gx2 c % 8 = 2 := by dsimp [gx2]; omega

/-- Injectivity of `gx2`. -/
theorem gx2_inj {a b : ℕ} (h : gx2 a = gx2 b) : a = b := by dsimp [gx2] at h; omega

/-- Payload projection `gx3 c / 8 = c`. -/
theorem gx3_div (c : ℕ) : gx3 c / 8 = c := by dsimp [gx3]; omega

/-- Congruence class `gx3 c % 8 = 3`. -/
theorem gx3_mod (c : ℕ) : gx3 c % 8 = 3 := by dsimp [gx3]; omega

/-- Injectivity of `gx3`. -/
theorem gx3_inj {a b : ℕ} (h : gx3 a = gx3 b) : a = b := by dsimp [gx3] at h; omega

/-- Payload projection `gy1 c / 8 = c`. -/
theorem gy1_div (c : ℕ) : gy1 c / 8 = c := by dsimp [gy1]; omega

/-- Congruence class `gy1 c % 8 = 4`. -/
theorem gy1_mod (c : ℕ) : gy1 c % 8 = 4 := by dsimp [gy1]; omega

/-- Injectivity of `gy1`. -/
theorem gy1_inj {a b : ℕ} (h : gy1 a = gy1 b) : a = b := by dsimp [gy1] at h; omega

/-- Payload projection `gy2 c / 8 = c`. -/
theorem gy2_div (c : ℕ) : gy2 c / 8 = c := by dsimp [gy2]; omega

/-- Congruence class `gy2 c % 8 = 5`. -/
theorem gy2_mod (c : ℕ) : gy2 c % 8 = 5 := by dsimp [gy2]; omega

/-- Injectivity of `gy2`. -/
theorem gy2_inj {a b : ℕ} (h : gy2 a = gy2 b) : a = b := by dsimp [gy2] at h; omega

/-- Payload projection `gy3 c / 8 = c`. -/
theorem gy3_div (c : ℕ) : gy3 c / 8 = c := by dsimp [gy3]; omega

/-- Congruence class `gy3 c % 8 = 6`. -/
theorem gy3_mod (c : ℕ) : gy3 c % 8 = 6 := by dsimp [gy3]; omega

/-- Injectivity of `gy3`. -/
theorem gy3_inj {a b : ℕ} (h : gy3 a = gy3 b) : a = b := by dsimp [gy3] at h; omega

/-- Boolean membership test for an undirected edge `e` in `edges`. -/
abbrev inMatchingBool (edges : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  decide (e ∈ edges ∨ (e.2, e.1) ∈ edges)

/-- Number of gadget blocks per chain: `k + 1` whenever `k < |V(G)|`. -/
def chainRepeats (x : ForcingGPMInstance) : ℕ :=
  ((List.range x.graph.distinctVertices.length).filter fun t ↦ decide (t ≤ x.bound)).length

/-- Series chain-gadget graph replacing each non-`edges` edge of `G` by `r` copies of a 6-vertex
upper-triangular bipartite gadget. -/
def chainGraph (G : Graph) (edges : List (ℕ × ℕ)) (r : ℕ) : Graph :=
  let es := G.edgeList
  let m := es.length
  let rm1 := (List.range r).tail.length
  { vertices :=
      (G.distinctVertices.map origV) ++
        ((List.range m).flatMap fun i ↦
          if inMatchingBool edges (es.getD i (0, 0)) then
            []
          else
            (List.range r).flatMap fun t ↦
              let c := i * r + t
              [gx1 c, gx2 c, gx3 c, gy1 c, gy2 c, gy3 c])
    edges :=
      (List.range m).flatMap fun i ↦
        let e := es.getD i (0, 0)
        if inMatchingBool edges e then
          [(origV e.1, origV e.2)]
        else
          ((List.range r).flatMap fun t ↦
            let c := i * r + t
            let prev := if decide (t = 0) then origV e.1 else gx3 (i * r + (t - 1))
            [(prev, gy1 c), (gx1 c, gy1 c), (gx1 c, gy2 c), (gx1 c, gy3 c),
              (gx2 c, gy2 c), (gx2 c, gy3 c), (gx3 c, gy3 c)]) ++
            [(gx3 (i * r + rm1), origV e.2)] }

private theorem bool_ite_eq_ite {α : Type*} (b : Bool) (t e : α)
    (i₁ i₂ : Decidable (b = true)) :
    @ite α (b = true) i₁ t e = @ite α (b = true) i₂ t e := by
  cases b <;> simp

private theorem computableInPolyTime_inMatchingBool :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) ↦ inMatchingBool p.1 p.2)
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat)) encBool := by
  unfold inMatchingBool
  let encP := encPair (encList (encPair encNat encNat)) (encPair encNat encNat)
  have hm : ComputableInPolyTime Prod.fst encP (encList (encPair encNat encNat)) := fst _ _
  have he : ComputableInPolyTime Prod.snd encP (encPair encNat encNat) := snd _ _
  have he_swap : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) ↦ (p.2.2, p.2.1))
      encP (encPair encNat encNat) :=
    ((snd encNat encNat).comp he).prod ((fst encNat encNat).comp he)
  have h1 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) ↦ decide (p.2 ∈ p.1))
      encP encBool :=
    (by fun_prop : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (q.1 ∈ q.2))
      (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp (he.prod hm)
  have h2 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × (ℕ × ℕ) ↦ decide ((p.2.2, p.2.1) ∈ p.1))
      encP encBool :=
    (by fun_prop : ComputableInPolyTime (fun q : (ℕ × ℕ) × List (ℕ × ℕ) ↦ decide (q.1 ∈ q.2))
      (encPair (encPair encNat encNat) (encList (encPair encNat encNat))) encBool).comp
      (he_swap.prod hm)
  exact decide_or h1 h2

private theorem computableInPolyTime_chainRepeats :
    ComputableInPolyTime chainRepeats encForcingGPMInstance encUnary := by
  unfold chainRepeats
  have hr : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ List.range x.graph.distinctVertices.length)
      encForcingGPMInstance (encList encUnary) :=
    range.comp ((length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp (encForcingGPMInstance_graph_polyTime id')))
  have hfilt : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦
        (List.range x.graph.distinctVertices.length).filter fun t ↦ decide (t ≤ x.bound))
      encForcingGPMInstance (encList encUnary) :=
    filterWithInput hr (binary_le' (unary_to_binary.comp (snd _ _))
      (encForcingGPMInstance_bound_polyTime (fst _ _)))
  exact (length_list encUnary).comp hfilt

private theorem computableInPolyTime_chainGraph_comp :
    ComputableInPolyTime (fun x : ForcingGPMInstance ↦
      chainGraph x.graph x.matching (chainRepeats x))
      encForcingGPMInstance encGraph := by
  have hG : ComputableInPolyTime ForcingGPMInstance.graph encForcingGPMInstance encGraph :=
    encForcingGPMInstance_graph_polyTime id'
  have hM : ComputableInPolyTime ForcingGPMInstance.matching
      encForcingGPMInstance (encList (encPair encNat encNat)) := by
    change ComputableInPolyTime _ _ Graph.encMatching
    exact encForcingGPMInstance_matching_polyTime id'
  have hes : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ x.graph.edgeList)
      encForcingGPMInstance (encList (encPair encNat encNat)) :=
    Graph.computableInPolyTime_edgeList.comp hG
  have hrm : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ List.range x.graph.edgeList.length)
      encForcingGPMInstance (encList encUnary) :=
    range.comp ((length_list (encPair encNat encNat)).comp hes)
  have hr_u : ComputableInPolyTime chainRepeats encForcingGPMInstance encUnary :=
    computableInPolyTime_chainRepeats
  have hr_b : ComputableInPolyTime chainRepeats encForcingGPMInstance encNat :=
    unary_to_binary.comp hr_u
  have hrr : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ List.range (chainRepeats x))
      encForcingGPMInstance (encList encUnary) :=
    range.comp hr_u
  have hrm1_b : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ (List.range (chainRepeats x)).tail.length)
      encForcingGPMInstance encNat :=
    unary_to_binary.comp ((length_list encUnary).comp ((listTail encUnary).comp hrr))
  have hv1 : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ x.graph.distinctVertices.map origV)
      encForcingGPMInstance (encList encNat) := by
    refine mapWithInput (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    exact binary_mul' (const 8) (snd _ _)
  have hv2 : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦
        (List.range x.graph.edgeList.length).flatMap fun i ↦
          if inMatchingBool x.matching (x.graph.edgeList.getD i (0, 0)) then
            []
          else
            (List.range (chainRepeats x)).flatMap fun t ↦
              let c := i * chainRepeats x + t
              [gx1 c, gx2 c, gx3 c, gy1 c, gy2 c, gy3 c])
      encForcingGPMInstance (encList encNat) := by
    refine flatMapWithInput hrm ?_
    let encP := encPair encForcingGPMInstance encUnary
    have hxP : ComputableInPolyTime Prod.fst encP encForcingGPMInstance := fst _ _
    have hiP_u : ComputableInPolyTime Prod.snd encP encUnary := snd _ _
    have heP : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦ p.1.graph.edgeList.getD p.2 (0, 0))
        encP (encPair encNat encNat) :=
      listGetDWithInput (hes.comp hxP) hiP_u (0, 0)
    have hcondP : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦
          inMatchingBool p.1.matching (p.1.graph.edgeList.getD p.2 (0, 0)))
        encP encBool :=
      ComputableInPolyTime.comp'
        (f := fun q : List (ℕ × ℕ) × (ℕ × ℕ) ↦ inMatchingBool q.1 q.2)
        (g := fun p : ForcingGPMInstance × ℕ ↦ (p.1.matching, p.1.graph.edgeList.getD p.2 (0, 0)))
        computableInPolyTime_inMatchingBool ((hM.comp hxP).prod heP)
    have hinner : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦
          (List.range (chainRepeats p.1)).flatMap fun t ↦
            let c := p.2 * chainRepeats p.1 + t
            [gx1 c, gx2 c, gx3 c, gy1 c, gy2 c, gy3 c])
        encP (encList encNat) := by
      dsimp only [gx1, gx2, gx3, gy1, gy2, gy3]
      refine flatMapWithInput (hrr.comp hxP) ?_
      let encQ := encPair encP encUnary
      have hiQ : ComputableInPolyTime (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ q.1.2)
          encQ encNat := unary_to_binary.comp ((snd _ _).comp (fst _ _))
      have hrQ : ComputableInPolyTime (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ chainRepeats q.1.1)
          encQ encNat := hr_b.comp ((fst _ _).comp (fst _ _))
      have htQ : ComputableInPolyTime (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ q.2)
          encQ encNat := unary_to_binary.comp (snd _ _)
      have h8c : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ 8 * (q.1.2 * chainRepeats q.1.1 + q.2))
          encQ encNat :=
        binary_mul' (const 8) (binary_add' (binary_mul' hiQ hrQ) htQ)
      exact (binary_add' h8c (const 1)).cons'
        ((binary_add' h8c (const 2)).cons'
        ((binary_add' h8c (const 3)).cons'
        ((binary_add' h8c (const 4)).cons'
        ((binary_add' h8c (const 5)).cons'
        ((binary_add' h8c (const 6)).cons' (const []))))))
    refine of_enc_eq (ite' hcondP (const []) hinner) fun p ↦ congrArg (encList encNat) ?_
    exact bool_ite_eq_ite _ _ _ _ _
  have hverts : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ (chainGraph x.graph x.matching (chainRepeats x)).vertices)
      encForcingGPMInstance (encList encNat) :=
    (listAppend encNat).comp (hv1.prod hv2)
  have hedges : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ (chainGraph x.graph x.matching (chainRepeats x)).edges)
      encForcingGPMInstance (encList (encPair encNat encNat)) := by
    dsimp only [chainGraph]
    refine flatMapWithInput hrm ?_
    let encP := encPair encForcingGPMInstance encUnary
    have hxP : ComputableInPolyTime Prod.fst encP encForcingGPMInstance := fst _ _
    have hiP_u : ComputableInPolyTime Prod.snd encP encUnary := snd _ _
    have hiP_b : ComputableInPolyTime Prod.snd encP encNat := unary_to_binary.comp hiP_u
    have heP : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦ p.1.graph.edgeList.getD p.2 (0, 0))
        encP (encPair encNat encNat) :=
      listGetDWithInput (hes.comp hxP) hiP_u (0, 0)
    have he1P : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦ origV (p.1.graph.edgeList.getD p.2 (0, 0)).1)
        encP encNat :=
      binary_mul' (const 8) ((fst encNat encNat).comp heP)
    have he2P : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦ origV (p.1.graph.edgeList.getD p.2 (0, 0)).2)
        encP encNat :=
      binary_mul' (const 8) ((snd encNat encNat).comp heP)
    have hcondP : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦
          inMatchingBool p.1.matching (p.1.graph.edgeList.getD p.2 (0, 0)))
        encP encBool :=
      ComputableInPolyTime.comp'
        (f := fun q : List (ℕ × ℕ) × (ℕ × ℕ) ↦ inMatchingBool q.1 q.2)
        (g := fun p : ForcingGPMInstance × ℕ ↦ (p.1.matching, p.1.graph.edgeList.getD p.2 (0, 0)))
        computableInPolyTime_inMatchingBool ((hM.comp hxP).prod heP)
    have hmatchBr : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦
          [(origV (p.1.graph.edgeList.getD p.2 (0, 0)).1,
            origV (p.1.graph.edgeList.getD p.2 (0, 0)).2)])
        encP (encList (encPair encNat encNat)) :=
      (he1P.prod he2P).cons' (const [])
    have hblocks : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦
          (List.range (chainRepeats p.1)).flatMap fun t ↦
            let c := p.2 * chainRepeats p.1 + t
            let prev :=
              if decide (t = 0) then origV (p.1.graph.edgeList.getD p.2 (0, 0)).1
              else gx3 (p.2 * chainRepeats p.1 + (t - 1))
            [(prev, gy1 c), (gx1 c, gy1 c), (gx1 c, gy2 c), (gx1 c, gy3 c),
              (gx2 c, gy2 c), (gx2 c, gy3 c), (gx3 c, gy3 c)])
        encP (encList (encPair encNat encNat)) := by
      dsimp only [gx1, gx2, gx3, gy1, gy2, gy3]
      refine flatMapWithInput (hrr.comp hxP) ?_
      let encQ := encPair encP encUnary
      have hpQ : ComputableInPolyTime Prod.fst encQ encP := fst _ _
      have hiQ : ComputableInPolyTime (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ q.1.2)
          encQ encNat := hiP_b.comp hpQ
      have hrQ : ComputableInPolyTime (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ chainRepeats q.1.1)
          encQ encNat := (hr_b.comp hxP).comp hpQ
      have htQ : ComputableInPolyTime (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ q.2)
          encQ encNat := unary_to_binary.comp (snd _ _)
      have h8c : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦ 8 * (q.1.2 * chainRepeats q.1.1 + q.2))
          encQ encNat :=
        binary_mul' (const 8) (binary_add' (binary_mul' hiQ hrQ) htQ)
      have hx1Q := binary_add' h8c (const 1)
      have hx2Q := binary_add' h8c (const 2)
      have hx3Q := binary_add' h8c (const 3)
      have hy1Q := binary_add' h8c (const 4)
      have hy2Q := binary_add' h8c (const 5)
      have hy3Q := binary_add' h8c (const 6)
      have hprev_alt : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦
            8 * (q.1.2 * chainRepeats q.1.1 + (q.2 - 1)) + 3)
          encQ encNat :=
        binary_add'
          (binary_mul' (const 8)
            (binary_add' (binary_mul' hiQ hrQ) (binary_sub' htQ (const 1))))
          (const 3)
      have hprev : ComputableInPolyTime
          (fun q : (ForcingGPMInstance × ℕ) × ℕ ↦
            if decide (q.2 = 0) then origV (q.1.1.graph.edgeList.getD q.1.2 (0, 0)).1
            else 8 * (q.1.2 * chainRepeats q.1.1 + (q.2 - 1)) + 3)
          encQ encNat := by
        refine of_enc_eq (ite' (decide_eq' htQ (const 0)) (he1P.comp hpQ) hprev_alt)
          fun q ↦ congrArg encNat ?_
        exact bool_ite_eq_ite _ _ _ _ _
      exact (hprev.prod hy1Q).cons'
        ((hx1Q.prod hy1Q).cons'
        ((hx1Q.prod hy2Q).cons'
        ((hx1Q.prod hy3Q).cons'
        ((hx2Q.prod hy2Q).cons'
        ((hx2Q.prod hy3Q).cons'
        ((hx3Q.prod hy3Q).cons' (const [])))))))
    have hlast : ComputableInPolyTime
        (fun p : ForcingGPMInstance × ℕ ↦
          [(gx3 (p.2 * chainRepeats p.1 + (List.range (chainRepeats p.1)).tail.length),
            origV (p.1.graph.edgeList.getD p.2 (0, 0)).2)])
        encP (encList (encPair encNat encNat)) := by
      dsimp only [gx3]
      have hgx3_last := binary_add'
        (binary_mul' (const 8)
          (binary_add' (binary_mul' hiP_b (hr_b.comp hxP)) (hrm1_b.comp hxP)))
        (const 3)
      exact (hgx3_last.prod he2P).cons' (const [])
    have hchainBr := (listAppend (encPair encNat encNat)).comp (hblocks.prod hlast)
    refine of_enc_eq (ite' hcondP hmatchBr hchainBr)
      fun p ↦ congrArg (encList (encPair encNat encNat)) ?_
    exact bool_ite_eq_ite _ _ _ _ _
  exact encGraph_mk_polyTime hverts hedges

/-- Polynomial-time transformation from `ForcingGPMBipartiteMaxDeg 3` to
`ForcingPMBipartiteMaxDeg 5`. -/
def fgpm3ToFpm5 (x : ForcingGPMInstance) : ForcingPMInstance :=
  if decideValidPerfectMatching x.graph x.matching && decideMaxDegreeLe 3 x.graph then
    if decide (x.graph.distinctVertices.length ≤ x.bound) then
      ⟨x.graph, x.bound⟩
    else
      ⟨chainGraph x.graph x.matching (chainRepeats x), x.bound⟩
  else
    ⟨⟨[0], []⟩, 0⟩

/-- Unfolding equation for `fgpm3ToFpm5`. -/
theorem fgpm3ToFpm5_eq (x : ForcingGPMInstance) :
    fgpm3ToFpm5 x =
      if decideValidPerfectMatching x.graph x.matching && decideMaxDegreeLe 3 x.graph then
        if decide (x.graph.distinctVertices.length ≤ x.bound) then
          ⟨x.graph, x.bound⟩
        else
          ⟨chainGraph x.graph x.matching (chainRepeats x), x.bound⟩
      else
        ⟨⟨[0], []⟩, 0⟩ := by
  rfl

/-- `fgpm3ToFpm5` is computable in polynomial time. -/
theorem computableInPolyTime_fgpm3ToFpm5 :
    ComputableInPolyTime fgpm3ToFpm5 encForcingGPMInstance encForcingPMInstance := by
  have hG : ComputableInPolyTime ForcingGPMInstance.graph encForcingGPMInstance encGraph :=
    encForcingGPMInstance_graph_polyTime id'
  have hgm : ComputableInPolyTime (fun x : ForcingGPMInstance ↦ (x.graph, x.matching))
      encForcingGPMInstance (encPair encGraph Graph.encMatching) :=
    hG.prod (encForcingGPMInstance_matching_polyTime id')
  have hvalid : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦
        decideValidPerfectMatching x.graph x.matching && decideMaxDegreeLe 3 x.graph)
      encForcingGPMInstance encBool :=
    bool_and.comp ((computableInPolyTime_decideValidPerfectMatching.comp hgm).prod
      ((computableInPolyTime_decideMaxDegreeLe 3).comp hG))
  have hlen_le : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ decide (x.graph.distinctVertices.length ≤ x.bound))
      encForcingGPMInstance encBool :=
    binary_le'
      (unary_to_binary.comp ((length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hG)))
      (encForcingGPMInstance_bound_polyTime id')
  have hkeep : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦ ForcingPMInstance.mk x.graph x.bound)
      encForcingGPMInstance encForcingPMInstance :=
    encForcingPMInstance_mk_polyTime hG (encForcingGPMInstance_bound_polyTime id')
  have hchain : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦
        ForcingPMInstance.mk (chainGraph x.graph x.matching (chainRepeats x)) x.bound)
      encForcingGPMInstance encForcingPMInstance :=
    encForcingPMInstance_mk_polyTime computableInPolyTime_chainGraph_comp
      (encForcingGPMInstance_bound_polyTime id')
  have hinner : ComputableInPolyTime
      (fun x : ForcingGPMInstance ↦
        if decide (x.graph.distinctVertices.length ≤ x.bound) then
          ForcingPMInstance.mk x.graph x.bound
        else
          ForcingPMInstance.mk (chainGraph x.graph x.matching (chainRepeats x)) x.bound)
      encForcingGPMInstance encForcingPMInstance := by
    refine of_enc_eq (ite' hlen_le hkeep hchain) fun x ↦ congrArg encForcingPMInstance ?_
    exact bool_ite_eq_ite _ _ _ _ _
  have hreject : ComputableInPolyTime
      (fun _ : ForcingGPMInstance ↦ ForcingPMInstance.mk (Graph.mk [0] []) 0)
      encForcingGPMInstance encForcingPMInstance :=
    encForcingPMInstance_mk_polyTime
      (encGraph_mk_polyTime
        ((const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance) (encOut :=
          encNat) 0).cons'
          (const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance)
            (encOut := encList encNat) []))
        (const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance)
          (encOut := encList (encPair encNat encNat)) []))
      (const (α := ForcingGPMInstance) (encIn := encForcingGPMInstance) (encOut := encNat) 0)
  refine of_enc_eq (ite' hvalid hinner hreject) fun x ↦ congrArg encForcingPMInstance ?_
  unfold fgpm3ToFpm5
  exact bool_ite_eq_ite _ _ _ _ _

/-! ### Combinatorial structure of `chainGraph G edges r` -/

theorem chainRepeats_eq_succ {x : ForcingGPMInstance}
    (hlt : x.bound < x.graph.distinctVertices.length) :
    chainRepeats x = x.bound + 1 := by
  unfold chainRepeats
  have hnd : ((List.range x.graph.distinctVertices.length).filter
      fun t ↦ decide (t ≤ x.bound)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((List.range x.graph.distinctVertices.length).filter
      fun t ↦ decide (t ≤ x.bound)).toFinset = Finset.range (x.bound + 1) := by
    ext t
    simp only [List.toFinset_filter, List.toFinset_range, Finset.mem_filter, Finset.mem_range,
      decide_eq_true_eq]
    omega
  rw [hset, Finset.card_range]

theorem mem_chainGraph_vertices {G : Graph} {edges : List (ℕ × ℕ)} {r w : ℕ} :
    w ∈ (chainGraph G edges r).vertices ↔
      (∃ v ∈ G.vertices, w = origV v) ∨
        ∃ i < G.edgeList.length,
          inMatchingBool edges (G.edgeList.getD i (0, 0)) = false ∧
          ∃ t < r,
            let c := i * r + t
            w = gx1 c ∨ w = gx2 c ∨ w = gx3 c ∨ w = gy1 c ∨ w = gy2 c ∨ w = gy3 c := by
  simp only [chainGraph, List.mem_append, List.mem_map, Graph.mem_distinctVertices,
    List.mem_flatMap, List.mem_range]
  refine or_congr (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)
    (exists_congr fun i ↦ and_congr_right fun _ ↦ ?_)
  cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0)) <;> simp

theorem mem_chainGraph_edges {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ}
    {p : ℕ × ℕ} :
    p ∈ (chainGraph G edges r).edges ↔
      ∃ i < G.edgeList.length,
        let e := G.edgeList.getD i (0, 0)
        (inMatchingBool edges e = true ∧ p = (origV e.1, origV e.2)) ∨
        (inMatchingBool edges e = false ∧
          ((∃ t < r,
              let c := i * r + t
              let prev := if t = 0 then origV e.1 else gx3 (i * r + (t - 1))
              p = (prev, gy1 c) ∨ p = (gx1 c, gy1 c) ∨ p = (gx1 c, gy2 c) ∨
                p = (gx1 c, gy3 c) ∨ p = (gx2 c, gy2 c) ∨ p = (gx2 c, gy3 c) ∨
                p = (gx3 c, gy3 c)) ∨
            p = (gx3 (i * r + (r - 1)), origV e.2))) := by
  have hrm1 : (List.range r).tail.length = r - 1 := by simp
  simp only [chainGraph, hrm1, List.mem_flatMap, List.mem_range]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  cases hm : inMatchingBool edges (G.edgeList.getD i (0, 0))
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or, List.mem_append,
      List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    refine or_congr (exists_congr fun t ↦ and_congr_right fun _ ↦ ?_) Iff.rfl
    by_cases ht0 : t = 0 <;> simp [ht0]
  · simp

theorem chain_coord_div {r : ℕ} (i : ℕ) {t : ℕ} (ht : t < r) :
    (i * r + t) / r = i ∧ (i * r + t) % r = t := by
  have hr : 0 < r := Nat.zero_lt_of_lt ht
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt ht, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem chainGraph_isBipartite_iff {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ}
    (hr : 0 < r) :
    (chainGraph G edges r).induced.IsBipartite ↔ G.induced.IsBipartite := by
  let G' := chainGraph G edges r
  constructor
  · rintro ⟨C'⟩
    have hv_mem : ∀ {v : ℕ}, v ∈ G.vertices → origV v ∈ G'.vertices := fun hv ↦
      mem_chainGraph_vertices.mpr (Or.inl ⟨_, hv, rfl⟩)
    refine ⟨Coloring.mk (fun u ↦ C' ⟨origV u.val, hv_mem u.2⟩) ?_⟩
    intro u v huv
    obtain ⟨i, hi, hget⟩ := Graph.exists_getD_edgeList_of_adj huv
    let e := G.edgeList.getD i (0, 0)
    have he1 : e.1 ∈ G.vertices := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1
    have he2 : e.2 ∈ G.vertices := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.2
    have hne_color : C' ⟨origV e.1, hv_mem he1⟩ ≠ C' ⟨origV e.2, hv_mem he2⟩ := by
      cases hm : inMatchingBool edges e
      · have hgx_mem : ∀ t < r, gx1 (i * r + t) ∈ G'.vertices ∧
            gx3 (i * r + t) ∈ G'.vertices ∧ gy1 (i * r + t) ∈ G'.vertices ∧
            gy3 (i * r + t) ∈ G'.vertices := fun t ht ↦
          ⟨mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht, Or.inl rfl⟩),
            mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht, Or.inr (Or.inr (Or.inl rfl))⟩),
            mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht,
              Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
            mem_chainGraph_vertices.mpr (Or.inr ⟨i, hi, hm, t, ht,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)⟩
        have hadj_G' : ∀ {a b : ℕ} (ha : a ∈ G'.vertices) (hb : b ∈ G'.vertices),
            a ≠ b → (a, b) ∈ G'.edges → (C' ⟨a, ha⟩).val ≠ (C' ⟨b, hb⟩).val :=
          fun ha hb hne hed heq ↦
            C'.valid (Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl hed⟩))
              (Fin.ext heq)
        have hcol_gx3 : ∀ t : ℕ, (ht : t < r) →
            C' ⟨gx3 (i * r + t), (hgx_mem t ht).2.1⟩ = C' ⟨origV e.1, hv_mem he1⟩ := by
          intro t
          induction t with
          | zero =>
            intro ht
            have h1 := hadj_G' (hv_mem he1) (hgx_mem 0 ht).2.2.1
              (by dsimp [origV, gy1]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨0, ht, Or.inl rfl⟩⟩⟩)
            have h2 := hadj_G' (hgx_mem 0 ht).1 (hgx_mem 0 ht).2.2.1
              (by dsimp [gx1, gy1]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨0, ht,
                Or.inr (Or.inl rfl)⟩⟩⟩)
            have h3 := hadj_G' (hgx_mem 0 ht).1 (hgx_mem 0 ht).2.2.2
              (by dsimp [gx1, gy3]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨0, ht,
                Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩⟩)
            have h4 := hadj_G' (hgx_mem 0 ht).2.1 (hgx_mem 0 ht).2.2.2
              (by dsimp [gx3, gy3]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨0, ht,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩⟩⟩)
            exact Fin.ext (by omega)
          | succ t ih =>
            intro hts
            have iht := ih (by omega)
            have h1 := hadj_G' (hgx_mem t (by omega)).2.1 (hgx_mem (t + 1) hts).2.2.1
              (by dsimp [gx3, gy1]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t + 1, hts,
                Or.inl (by simp)⟩⟩⟩)
            have h2 := hadj_G' (hgx_mem (t + 1) hts).1 (hgx_mem (t + 1) hts).2.2.1
              (by dsimp [gx1, gy1]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t + 1, hts,
                Or.inr (Or.inl rfl)⟩⟩⟩)
            have h3 := hadj_G' (hgx_mem (t + 1) hts).1 (hgx_mem (t + 1) hts).2.2.2
              (by dsimp [gx1, gy3]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t + 1, hts,
                Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩⟩⟩)
            have h4 := hadj_G' (hgx_mem (t + 1) hts).2.1 (hgx_mem (t + 1) hts).2.2.2
              (by dsimp [gx3, gy3]; omega)
              (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inl ⟨t + 1, hts,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩⟩⟩)
            exact (Fin.ext (by omega)).trans iht
        have hlast : C' ⟨gx3 (i * r + (r - 1)), (hgx_mem (r - 1) (by omega)).2.1⟩ ≠
            C' ⟨origV e.2, hv_mem he2⟩ :=
          C'.valid (Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr
            ⟨by dsimp [gx3, origV]; omega,
              Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inr ⟨hm, Or.inr rfl⟩⟩)⟩))
        rwa [hcol_gx3 (r - 1) (by omega)] at hlast
      · have hne_v : origV e.1 ≠ origV e.2 := by
          have hne_e := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.1
          dsimp [origV, e]; omega
        exact C'.valid (Graph.induced_adj.mpr (Graph.toSimpleGraph_adj.mpr
          ⟨hne_v, Or.inl (mem_chainGraph_edges.mpr ⟨i, hi, Or.inl ⟨hm, rfl⟩⟩)⟩))
    rcases hget with h_uv | h_vu
    · have hu : (⟨origV u.val, hv_mem u.2⟩ : { w // w ∈ G'.vertices }) =
          ⟨origV e.1, hv_mem he1⟩ :=
        Subtype.ext (congrArg origV (congrArg Prod.fst h_uv).symm)
      have hv : (⟨origV v.val, hv_mem v.2⟩ : { w // w ∈ G'.vertices }) =
          ⟨origV e.2, hv_mem he2⟩ :=
        Subtype.ext (congrArg origV (congrArg Prod.snd h_uv).symm)
      rw [hu, hv]; exact hne_color
    · have hu : (⟨origV u.val, hv_mem u.2⟩ : { w // w ∈ G'.vertices }) =
          ⟨origV e.2, hv_mem he2⟩ :=
        Subtype.ext (congrArg origV (congrArg Prod.snd h_vu).symm)
      have hv : (⟨origV v.val, hv_mem v.2⟩ : { w // w ∈ G'.vertices }) =
          ⟨origV e.1, hv_mem he1⟩ :=
        Subtype.ext (congrArg origV (congrArg Prod.fst h_vu).symm)
      rw [hu, hv]; exact hne_color.symm
  · rintro ⟨C⟩
    have horig_mem : ∀ {w : ℕ}, w ∈ G'.vertices → w % 8 = 0 → w / 8 ∈ G.vertices := by
      intro w hw h0
      rcases mem_chainGraph_vertices.mp hw with ⟨v, hv, rfl⟩ | ⟨i, _, _, t, _, htag⟩
      · dsimp [origV] at *
        have hdiv : 8 * v / 8 = v := by omega
        rwa [hdiv]
      · rcases htag with rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp [gx1, gx2, gx3, gy1, gy2, gy3] at h0 <;> omega
    have hcode_lt : ∀ {w : ℕ}, w ∈ G'.vertices → w % 8 ≠ 0 → (w / 8) / r < G.edgeList.length := by
      intro w hw hne0
      rcases mem_chainGraph_vertices.mp hw with ⟨v, _, rfl⟩ | ⟨i, hi, _, t, ht, htag⟩
      · dsimp [origV] at hne0; omega
      · have hdiv : w / 8 = i * r + t := by
          rcases htag with rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp [gx1, gx2, gx3, gy1, gy2, gy3] <;> omega
        rw [hdiv, (chain_coord_div i ht).1]
        exact hi
    let col : { w // w ∈ G'.vertices } → Fin 2 := fun w ↦
      if h0 : w.val % 8 = 0 then
        C ⟨w.val / 8, horig_mem w.2 h0⟩
      else
        let i := (w.val / 8) / r
        have hi : i < G.edgeList.length := hcode_lt w.2 h0
        let c1 := C ⟨(G.edgeList.getD i (0, 0)).1,
          (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩
        if w.val % 8 ≤ 3 then c1 else ⟨1 - c1.val, by omega⟩
    have hcol_orig : ∀ (v : ℕ) (hv : v ∈ G.vertices) (hw : origV v ∈ G'.vertices),
        col ⟨origV v, hw⟩ = C ⟨v, hv⟩ := by
      intro v hv hw
      have h0 : (origV v) % 8 = 0 := by dsimp [origV]; omega
      have hdiv : (origV v) / 8 = v := by dsimp [origV]; omega
      dsimp only [col]
      rw [dite_eq_left h0]
      congr 1; exact Subtype.ext hdiv
    have hcol_gx : ∀ {i t w : ℕ} (hi : i < G.edgeList.length) (ht : t < r) (hw : w ∈ G'.vertices),
        (w = gx1 (i * r + t) ∨ w = gx2 (i * r + t) ∨ w = gx3 (i * r + t)) →
        col ⟨w, hw⟩ = C ⟨(G.edgeList.getD i (0, 0)).1,
          (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ := by
      intro i t w hi ht hw hgx
      have hne0 : w % 8 ≠ 0 := by
        rcases hgx with rfl | rfl | rfl <;> dsimp [gx1, gx2, gx3] <;> omega
      have hle3 : w % 8 ≤ 3 := by
        rcases hgx with rfl | rfl | rfl <;> dsimp [gx1, gx2, gx3] <;> omega
      have hdiv : (w / 8) / r = i := by
        have hw8 : w / 8 = i * r + t := by
          rcases hgx with rfl | rfl | rfl <;> dsimp [gx1, gx2, gx3] <;> omega
        rw [hw8, (chain_coord_div i ht).1]
      dsimp only [col]
      rw [dite_eq_right hne0, ite_eq_left hle3]
      congr 1; exact Subtype.ext (by simp [hdiv])
    have hcol_gy : ∀ {i t w : ℕ} (hi : i < G.edgeList.length) (ht : t < r) (hw : w ∈ G'.vertices),
        (w = gy1 (i * r + t) ∨ w = gy2 (i * r + t) ∨ w = gy3 (i * r + t)) →
        col ⟨w, hw⟩ = ⟨1 - (C ⟨(G.edgeList.getD i (0, 0)).1,
          (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩).val, by omega⟩ := by
      intro i t w hi ht hw hgy
      have hne0 : w % 8 ≠ 0 := by
        rcases hgy with rfl | rfl | rfl <;> dsimp [gy1, gy2, gy3] <;> omega
      have hnle3 : ¬ w % 8 ≤ 3 := by
        rcases hgy with rfl | rfl | rfl <;> dsimp [gy1, gy2, gy3] <;> omega
      have hdiv : (w / 8) / r = i := by
        have hw8 : w / 8 = i * r + t := by
          rcases hgy with rfl | rfl | rfl <;> dsimp [gy1, gy2, gy3] <;> omega
        rw [hw8, (chain_coord_div i ht).1]
      dsimp only [col]
      rw [dite_eq_right hne0, ite_eq_right hnle3]
      apply Fin.ext
      dsimp only
      have heq_sub : (⟨(G.edgeList.getD ((w / 8) / r) (0, 0)).1,
          (Graph.of_mem_edgeList (Graph.getD_edgeList_mem (hcode_lt hw hne0))).2.2.1⟩ :
          { v // v ∈ G.vertices }) =
          ⟨(G.edgeList.getD i (0, 0)).1,
          (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)).2.2.1⟩ :=
        Subtype.ext (by simp [hdiv])
      rw [heq_sub]
    have hedge_diff : ∀ {a b : ℕ} (ha : a ∈ G'.vertices) (hb : b ∈ G'.vertices),
        (a, b) ∈ G'.edges → col ⟨a, ha⟩ ≠ col ⟨b, hb⟩ := by
      intro a b ha hb hed
      obtain ⟨i, hi, ⟨_, hpair⟩ | ⟨_, ⟨t, ht, hcase⟩ | hlast⟩⟩ := mem_chainGraph_edges.mp hed
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨he_mem, hne_e, he1, he2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
        rw [hcol_orig _ he1 ha, hcol_orig _ he2 hb]
        exact C.valid ((Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨hne_e, Or.inl he_mem⟩)
      · obtain ⟨_, _, he1, _⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
        rcases hcase with hprev | hp | hp | hp | hp | hp | hp
        · obtain ⟨hap, hbp⟩ := Prod.mk.inj hprev
          subst hbp
          rw [hcol_gy hi ht hb (Or.inl rfl)]
          by_cases ht0 : t = 0
          · rw [ite_eq_left ht0] at hap
            subst hap
            rw [hcol_orig _ he1 ha]
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          · rw [ite_eq_right ht0] at hap
            subst hap
            rw [hcol_gx hi (by omega : t - 1 < r) ha (Or.inr (Or.inr rfl))]
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [hcol_gx hi ht ha (Or.inl rfl), hcol_gy hi ht hb (Or.inl rfl)]
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [hcol_gx hi ht ha (Or.inl rfl), hcol_gy hi ht hb (Or.inr (Or.inl rfl))]
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [hcol_gx hi ht ha (Or.inl rfl), hcol_gy hi ht hb (Or.inr (Or.inr rfl))]
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [hcol_gx hi ht ha (Or.inr (Or.inl rfl)), hcol_gy hi ht hb (Or.inr (Or.inl rfl))]
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [hcol_gx hi ht ha (Or.inr (Or.inl rfl)), hcol_gy hi ht hb (Or.inr (Or.inr rfl))]
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rw [hcol_gx hi ht ha (Or.inr (Or.inr rfl)), hcol_gy hi ht hb (Or.inr (Or.inr rfl))]
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlast
        obtain ⟨he_mem, hne_e, _, he2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hi)
        rw [hcol_gx hi (by omega : r - 1 < r) ha (Or.inr (Or.inr rfl)), hcol_orig _ he2 hb]
        exact C.valid ((Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨hne_e, Or.inl he_mem⟩)
    refine ⟨Coloring.mk col ?_⟩
    intro x y hxy
    rcases (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hxy)).2 with hed | hed
    · exact hedge_diff x.2 y.2 hed
    · exact (hedge_diff y.2 x.2 hed).symm

theorem chainGraph_maxDegree_le_five {G : Graph} {edges : List (ℕ × ℕ)} {r : ℕ}
    (hr : 0 < r) (hdeg : G.induced.maxDegree ≤ 3) :
    (chainGraph G edges r).induced.maxDegree ≤ 5 := by
  let G' := chainGraph G edges r
  apply G'.induced.maxDegree_le_of_forall_degree_le
  intro w
  have hcard_le_of_subset : ∀ S : Finset ℕ,
      (∀ y : { v // v ∈ G'.vertices }, G'.induced.Adj w y → y.val ∈ S) →
      G'.induced.degree w ≤ S.card := by
    intro S hsub
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun y hy ↦ hsub y ((mem_neighborFinset G'.induced w y).mp hy))
      (fun _ _ _ _ h ↦ Subtype.ext h)
  rcases mem_chainGraph_vertices.mp w.2 with
    ⟨v, hv, hw_orig⟩ | ⟨i, hi, hm_i, t, ht, hw_gad⟩
  · let partner : ℕ → ℕ := fun j ↦
      let e := G.edgeList.getD j (0, 0)
      if inMatchingBool edges e then
        if e.1 = v then origV e.2 else origV e.1
      else
        if e.1 = v then gy1 (j * r + 0) else gx3 (j * r + (r - 1))
    let incIdx : Finset ℕ := (Finset.range G.edgeList.length).filter fun j ↦
      (G.edgeList.getD j (0, 0)).1 = v ∨ (G.edgeList.getD j (0, 0)).2 = v
    have hdeg_le_inc : G'.induced.degree w ≤ incIdx.card := by
      refine (hcard_le_of_subset (incIdx.image partner) fun y hwy ↦ ?_).trans Finset.card_image_le
      have hcheck : ∀ {a b : ℕ}, (a, b) ∈ G'.edges → (a = w.val ∧ b = y.val) ∨
          (b = w.val ∧ a = y.val) → y.val ∈ incIdx.image partner := by
        intro a b hed hpair
        obtain ⟨j, hj, ⟨hm_j, hp⟩ | ⟨hm_j, ⟨t', _, hcase⟩ | hlast⟩⟩ :=
          mem_chainGraph_edges.mp hed
        · obtain ⟨ha, hb⟩ := Prod.mk.inj hp
          subst ha hb
          have hne_j := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.1
          rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, hy1⟩
          · have he1 : (G.edgeList.getD j (0, 0)).1 = v := by
              rw [hw_orig] at hw1; dsimp [origV] at hw1; omega
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hj, Or.inl he1⟩, ?_⟩
            dsimp [partner]; rw [ite_eq_left hm_j, ite_eq_left he1, hy2]
          · have he2 : (G.edgeList.getD j (0, 0)).2 = v := by
              rw [hw_orig] at hw2; dsimp [origV] at hw2; omega
            have hne1 : (G.edgeList.getD j (0, 0)).1 ≠ v := he2 ▸ hne_j
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hj, Or.inr he2⟩, ?_⟩
            dsimp [partner]; rw [ite_eq_left hm_j, ite_eq_right hne1, hy1]
        · rcases hcase with hp | hp | hp | hp | hp | hp | hp
          · obtain ⟨ha, hb⟩ := Prod.mk.inj hp
            subst hb
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · by_cases ht'0 : t' = 0
              · subst ht'0
                rw [ite_eq_left rfl] at ha
                have he1 : (G.edgeList.getD j (0, 0)).1 = v := by
                  rw [ha, hw_orig] at hw1; dsimp [origV] at hw1; omega
                refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr hj, Or.inl he1⟩, ?_⟩
                dsimp [partner]
                rw [hm_j]
                simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_left he1]
                exact hy2
              · rw [ite_eq_right ht'0] at ha
                rw [ha, hw_orig] at hw1; dsimp [origV, gx3] at hw1; omega
            · rw [hw_orig] at hw2; dsimp [origV, gy1] at hw2; omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw_orig] at h <;>
              dsimp [origV, gx1, gy1] at h <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw_orig] at h <;>
              dsimp [origV, gx1, gy2] at h <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw_orig] at h <;>
              dsimp [origV, gx1, gy3] at h <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw_orig] at h <;>
              dsimp [origV, gx2, gy2] at h <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw_orig] at h <;>
              dsimp [origV, gx2, gy3] at h <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw_orig] at h <;>
              dsimp [origV, gx3, gy3] at h <;> omega
        · obtain ⟨ha, hb⟩ := Prod.mk.inj hlast
          subst ha hb
          have hne_j := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj)).2.1
          rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
          · rw [hw_orig] at hw1; dsimp [origV, gx3] at hw1; omega
          · have he2 : (G.edgeList.getD j (0, 0)).2 = v := by
              rw [hw_orig] at hw2; dsimp [origV] at hw2; omega
            have hne1 : (G.edgeList.getD j (0, 0)).1 ≠ v := he2 ▸ hne_j
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hj, Or.inr he2⟩, ?_⟩
            dsimp [partner]
            rw [hm_j]; simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right hne1, hy1]
      rcases (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hwy)).2 with hed | hed
      · exact hcheck hed (Or.inl ⟨rfl, rfl⟩)
      · exact hcheck hed (Or.inr ⟨rfl, rfl⟩)
    have hinc_le_deg : incIdx.card ≤ G.induced.degree ⟨v, hv⟩ := by
      rw [← card_neighborFinset_eq_degree]
      let toNbr : ℕ → ℕ := fun j ↦
        let e := G.edgeList.getD j (0, 0)
        if e.1 = v then e.2 else e.1
      have hmaps : ∀ j ∈ incIdx, ∃ hn : toNbr j ∈ G.vertices,
          ⟨toNbr j, hn⟩ ∈ G.induced.neighborFinset ⟨v, hv⟩ := by
        intro j hj
        obtain ⟨hj_r, hinc⟩ := Finset.mem_filter.mp hj
        have hj_lt : j < G.edgeList.length := Finset.mem_range.mp hj_r
        obtain ⟨he_mem, hne_e, he1, he2⟩ := Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj_lt)
        rcases hinc with h1 | h2
        · refine ⟨by dsimp [toNbr]; rw [ite_eq_left h1]; exact he2, ?_⟩
          rw [mem_neighborFinset, Graph.induced_adj, Graph.toSimpleGraph_adj]
          dsimp [toNbr]; simp only [ite_eq_left h1]
          exact ⟨h1 ▸ hne_e, Or.inl (h1 ▸ he_mem)⟩
        · have hn1 : (G.edgeList.getD j (0, 0)).1 ≠ v := h2 ▸ hne_e
          refine ⟨by dsimp [toNbr]; rw [ite_eq_right hn1]; exact he1, ?_⟩
          rw [mem_neighborFinset, Graph.induced_adj, Graph.toSimpleGraph_adj]
          dsimp [toNbr]; simp only [ite_eq_right hn1]
          exact ⟨(h2 ▸ hne_e).symm, Or.inr (h2 ▸ he_mem)⟩
      have hcard_nbr : incIdx.card ≤
          (G.induced.neighborFinset ⟨v, hv⟩ |>.image Subtype.val).card := by
        refine Finset.card_le_card_of_injOn toNbr (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        · obtain ⟨hn, hmem⟩ := hmaps j hj
          exact Finset.mem_image.mpr ⟨⟨toNbr j, hn⟩, hmem, rfl⟩
        · have hj₁_lt : j₁ < G.edgeList.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
          have hj₂_lt : j₂ < G.edgeList.length := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
          have hne₁ := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj₁_lt)).2.1
          have hne₂ := (Graph.of_mem_edgeList (Graph.getD_edgeList_mem hj₂_lt)).2.1
          have hp : G.edgeList.getD j₁ (0, 0) = G.edgeList.getD j₂ (0, 0) ∨
              G.edgeList.getD j₁ (0, 0) = (G.edgeList.getD j₂ (0, 0)).swap := by
            rcases (Finset.mem_filter.mp hj₁).2 with h1a | h1b <;>
              rcases (Finset.mem_filter.mp hj₂).2 with h2a | h2b
            · dsimp [toNbr] at heq
              rw [ite_eq_left h1a, ite_eq_left h2a] at heq
              exact Or.inl (Prod.ext (h1a.trans h2a.symm) heq)
            · have hn2 : (G.edgeList.getD j₂ (0, 0)).1 ≠ v := h2b ▸ hne₂
              dsimp [toNbr] at heq
              rw [ite_eq_left h1a, ite_eq_right hn2] at heq
              exact Or.inr (Prod.ext (h1a.trans h2b.symm) heq)
            · have hn1 : (G.edgeList.getD j₁ (0, 0)).1 ≠ v := h1b ▸ hne₁
              dsimp [toNbr] at heq
              rw [ite_eq_right hn1, ite_eq_left h2a] at heq
              exact Or.inr (Prod.ext heq (h1b.trans h2a.symm))
            · have hn1 : (G.edgeList.getD j₁ (0, 0)).1 ≠ v := h1b ▸ hne₁
              have hn2 : (G.edgeList.getD j₂ (0, 0)).1 ≠ v := h2b ▸ hne₂
              dsimp [toNbr] at heq
              rw [ite_eq_right hn1, ite_eq_right hn2] at heq
              exact Or.inl (Prod.ext heq (h1b.trans h2b.symm))
          exact Graph.eq_of_getD_edgeList hj₁_lt hj₂_lt hp
      exact hcard_nbr.trans Finset.card_image_le
    exact (hdeg_le_inc.trans hinc_le_deg).trans
      ((G.induced.degree_le_maxDegree ⟨v, hv⟩).trans (by omega))
  · let c := i * r + t
    let e := G.edgeList.getD i (0, 0)
    let prev := if t = 0 then origV e.1 else gx3 (i * r + (t - 1))
    let next := if t + 1 < r then gy1 (i * r + (t + 1)) else origV e.2
    have hgx_or_gy : (w.val = gx1 c ∨ w.val = gx2 c ∨ w.val = gx3 c) ∨
        (w.val = gy1 c ∨ w.val = gy2 c ∨ w.val = gy3 c) := by
      rcases hw_gad with h | h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    rcases hgx_or_gy with hgx | hgy
    · let Sx : Finset ℕ := {gy1 c, gy2 c, gy3 c, next}
      have hcardSx : Sx.card ≤ 5 := by
        have h1 := Finset.card_insert_le (gy1 c) {gy2 c, gy3 c, next}
        have h2 := Finset.card_insert_le (gy2 c) {gy3 c, next}
        have h3 := Finset.card_insert_le (gy3 c) {next}
        simp only [Finset.card_singleton] at h3
        dsimp [Sx]; omega
      refine (hcard_le_of_subset Sx fun y hwy ↦ ?_).trans hcardSx
      simp only [Sx, Finset.mem_insert, Finset.mem_singleton]
      have hedge_gx : ∀ {a b : ℕ}, (a, b) ∈ G'.edges →
          ((a = w.val ∧ b = y.val) ∨ (b = w.val ∧ a = y.val)) →
          y.val = gy1 c ∨ y.val = gy2 c ∨ y.val = gy3 c ∨ y.val = next := by
        intro a b hed hpair
        obtain ⟨j, hj, ⟨_, hp⟩ | ⟨_, ⟨t', ht', hcase⟩ | hlast⟩⟩ :=
          (mem_chainGraph_edges).mp hed
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rcases hgx with hw | hw | hw <;> rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;>
            rw [hw] at h <;> dsimp [origV, gx1, gx2, gx3] at h <;> omega
        · rcases hcase with hp | hp | hp | hp | hp | hp | hp
          · obtain ⟨ha, hb⟩ := Prod.mk.inj hp
            subst hb
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · by_cases ht'0 : t' = 0
              · rw [ite_eq_left ht'0] at ha
                rcases hgx with hw | hw | hw <;> rw [ha, hw] at hw1 <;>
                  dsimp [origV, gx1, gx2, gx3] at hw1 <;> omega
              · rw [ite_eq_right ht'0] at ha
                rcases hgx with hw | hw | hw
                · rw [ha, hw] at hw1; dsimp [gx1, gx3] at hw1; omega
                · rw [ha, hw] at hw1; dsimp [gx2, gx3] at hw1; omega
                · rw [ha, hw] at hw1; dsimp [gx3, c] at hw1
                  have hmul : j * r + (t' - 1) = i * r + t := by omega
                  have hj_eq : j = i :=
                    (chain_coord_div j (by omega : t' - 1 < r)).1.symm.trans
                      (hmul ▸ (chain_coord_div i ht).1)
                  have ht'_eq : t' = t + 1 := by subst hj_eq; omega
                  subst hj_eq ht'_eq
                  have hlt_r : t + 1 < r := ht'
                  exact Or.inr (Or.inr (Or.inr (by
                    dsimp [next]; rw [ite_eq_left hlt_r]; exact hy2.symm)))
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy1] at hw2 <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gx2, gx3, c] at hw1
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inl (by rw [← hy2, hc_eq])
              · omega
              · omega
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy1] at hw2 <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gx2, gx3, c] at hw1
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inl (by rw [← hy2, hc_eq]))
              · omega
              · omega
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy2] at hw2 <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gx2, gx3, c] at hw1
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inr (Or.inl (by rw [← hy2, hc_eq])))
              · omega
              · omega
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy3] at hw2 <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gx2, gx3, c] at hw1
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inl (by rw [← hy2, hc_eq]))
              · omega
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy2] at hw2 <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gx2, gx3, c] at hw1
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inr (Or.inl (by rw [← hy2, hc_eq])))
              · omega
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy3] at hw2 <;> omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gx2, gx3, c] at hw1
              · omega
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inr (Or.inl (by rw [← hy2, hc_eq])))
            · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gx1, gx2, gx3, gy3] at hw2 <;> omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlast
          rcases hpair with ⟨hw1, hy2⟩ | ⟨hw2, _⟩
          · rcases hgx with hw | hw | hw
            · rw [hw] at hw1; dsimp [gx1, gx3] at hw1; omega
            · rw [hw] at hw1; dsimp [gx2, gx3] at hw1; omega
            · rw [hw] at hw1; dsimp [gx3, c] at hw1
              have hmul : j * r + (r - 1) = i * r + t := by omega
              have hj_eq : j = i :=
                (chain_coord_div j (by omega : r - 1 < r)).1.symm.trans
                  (hmul ▸ (chain_coord_div i ht).1)
              subst hj_eq
              have hnlt : ¬ t + 1 < r := by omega
              exact Or.inr (Or.inr (Or.inr (by
                dsimp [next, e]; rw [ite_eq_right hnlt]; exact hy2.symm)))
          · rcases hgx with hw | hw | hw <;> rw [hw] at hw2 <;>
              dsimp [origV, gx1, gx2, gx3] at hw2 <;> omega
      rcases (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hwy)).2 with hed | hed
      · exact hedge_gx hed (Or.inl ⟨rfl, rfl⟩)
      · exact hedge_gx hed (Or.inr ⟨rfl, rfl⟩)
    · let Sy : Finset ℕ := {prev, gx1 c, gx2 c, gx3 c}
      have hcardSy : Sy.card ≤ 5 := by
        have h1 := Finset.card_insert_le prev {gx1 c, gx2 c, gx3 c}
        have h2 := Finset.card_insert_le (gx1 c) {gx2 c, gx3 c}
        have h3 := Finset.card_insert_le (gx2 c) {gx3 c}
        simp only [Finset.card_singleton] at h3
        dsimp [Sy]; omega
      refine (hcard_le_of_subset Sy fun y hwy ↦ ?_).trans hcardSy
      simp only [Sy, Finset.mem_insert, Finset.mem_singleton]
      have hedge_gy : ∀ {a b : ℕ}, (a, b) ∈ G'.edges →
          ((a = w.val ∧ b = y.val) ∨ (b = w.val ∧ a = y.val)) →
          y.val = prev ∨ y.val = gx1 c ∨ y.val = gx2 c ∨ y.val = gx3 c := by
        intro a b hed hpair
        obtain ⟨j, _, ⟨_, hp⟩ | ⟨_, ⟨t', ht', hcase⟩ | hlast⟩⟩ :=
          (mem_chainGraph_edges).mp hed
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          rcases hgy with hw | hw | hw <;> rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;>
            rw [hw] at h <;> dsimp [origV, gy1, gy2, gy3] at h <;> omega
        · rcases hcase with hp | hp | hp | hp | hp | hp | hp
          · obtain ⟨ha, hb⟩ := Prod.mk.inj hp
            subst hb
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · by_cases ht'0 : t' = 0
              · rw [ite_eq_left ht'0] at ha
                rcases hgy with hw | hw | hw <;> rw [ha, hw] at hw1 <;>
                  dsimp [origV, gy1, gy2, gy3] at hw1 <;> omega
              · rw [ite_eq_right ht'0] at ha
                rcases hgy with hw | hw | hw <;> rw [ha, hw] at hw1 <;>
                  dsimp [gx3, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw
              · rw [hw] at hw2; dsimp [gy1, c] at hw2
                have hmul : j * r + t' = i * r + t := by omega
                have hj_eq : j = i :=
                  (chain_coord_div j ht').1.symm.trans (hmul ▸ (chain_coord_div i ht).1)
                have ht'_eq : t' = t := by subst hj_eq; omega
                subst hj_eq ht'_eq
                exact Or.inl (hy1.symm.trans ha)
              · rw [hw] at hw2; dsimp [gy1, gy2] at hw2; omega
              · rw [hw] at hw2; dsimp [gy1, gy3] at hw2; omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gy1, gy2, gy3, c] at hw2
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inl (by rw [← hy1, hc_eq]))
              · omega
              · omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gy1, gy2, gy3, c] at hw2
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inl (by rw [← hy1, hc_eq]))
              · omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx1, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gy1, gy2, gy3, c] at hw2
              · omega
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inl (by rw [← hy1, hc_eq]))
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx2, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gy1, gy2, gy3, c] at hw2
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inr (Or.inl (by rw [← hy1, hc_eq])))
              · omega
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx2, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gy1, gy2, gy3, c] at hw2
              · omega
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inr (Or.inl (by rw [← hy1, hc_eq])))
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
            rcases hpair with ⟨hw1, _⟩ | ⟨hw2, hy1⟩
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw1 <;>
                dsimp [gx3, gy1, gy2, gy3] at hw1 <;> omega
            · rcases hgy with hw | hw | hw <;> rw [hw] at hw2 <;>
                dsimp [gy1, gy2, gy3, c] at hw2
              · omega
              · omega
              · have hc_eq : j * r + t' = c := by dsimp [c]; omega
                exact Or.inr (Or.inr (Or.inr (by rw [← hy1, hc_eq])))
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlast
          rcases hgy with hw | hw | hw <;> rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;>
            rw [hw] at h <;> dsimp [origV, gx3, gy1, gy2, gy3] at h <;> omega
      rcases (Graph.toSimpleGraph_adj.mp (Graph.induced_adj.mp hwy)).2 with hed | hed
      · exact hedge_gy hed (Or.inl ⟨rfl, rfl⟩)
      · exact hedge_gy hed (Or.inr ⟨rfl, rfl⟩)

end AfshaniGadget

end Papers.arxiv_2608_18617
