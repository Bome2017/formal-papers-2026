module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Michel Habib, Fabien de
   Montgolfier, Renaud Torfs, "On the power of standard DFS and BFS", arXiv:2605.02387v1,
   https://arxiv.org/abs/2605.02387v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02387.DfsSearch
public import Papers.arxiv_2605_02387.UnitIntervalOrderings

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Section 4.2: Two-Pass BFS Recognition Algorithm for Unit Interval Graphs

This module formalizes Section 4.2 (`main.tex:839-940`) of Bui-Xuan–Habib–de Montgolfier–Torfs:

- **Eligible set & Invariant `\ref{maininv}`** (`main.tex:872-878`): `eligibleSet` and
  `SatisfiesMainInvariant`.
- **Lemma `\ref{inv}` repaired for `minBFS`** (`main.tex:882-902`):
  `mainInvariant_of_minBFS_from_anchor` (and its Hamiltonian-path corollary
  `hamiltonian_step_of_satisfiesMainInvariant`).
- **Counterexample for `minDFS` in Lemma `\ref{inv}` (`main.tex:880-902, 1492`)**:
  `uigMinDFSCounterexample`, `not_mainInvariant_minDFS_from_anchor`, and
  `forall_minDFS_from_anchor_zero_violates` showing that on a 6-vertex connected prime UIG, every
  `minDFS` starting at anchor `0` violates Invariant `\ref{maininv}`, Indifference, and Left-Right.
- **Lemma `\ref{indifference}`** (`main.tex:904-917`):
  `isIndifferenceOrdering_of_minBFS_from_anchor` and
  `isUnitIntervalGraph_iff_twoPassBFS_indifference`.
- **Theorem `\ref{BFSintervalpropre}`** (`main.tex:919-925`):
  `isLeftRightOrdering_of_minBFS_from_anchor` and `isUnitIntervalGraph_iff_twoPassBFS_leftRight`.
- **Algorithm `\ref{alg:IUG}` & Corollary (`main.tex:845-869, 926-935`)**: computable two-pass
  algorithm `uigTwoPassBFS`, linear-time CNO/Left-Right verifier `uigCheckLeftRight`, certifying
  driver `uigRecognize`, linear work bound `uigRecognizeSteps_le`, plus
  `witness_cycleGraph5_cno_fail` clarifying the 4-obstruction remark at `main.tex:932`.
- **Corollary (`main.tex:936-938`)**: repaired anchored version
  `isSimplicialEliminationOrdering_of_minBFS_from_anchor` plus counterexample
  `not_simplicialEliminationOrdering_unanchored_minBFS` for general unanchored `minBFS`.
-/

public section

namespace Papers.arxiv_2605_02387

open SimpleGraph

section EligibleSetAndMainInvariant

variable {V : Type*}

/-- The set `Eli(i)` of eligible vertices at step `i` of a vertex ordering `σ` (`main.tex:873`):
unvisited vertices (`σ.symm u > i`) adjacent to at least one visited vertex (`σ k` with `k ≤ i`).
-/
@[expose] def eligibleSet [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : Finset V :=
  Finset.univ.filter fun u ↦ i < σ.symm u ∧ ∃ k : Fin (Fintype.card V), k ≤ i ∧ G.Adj (σ k) u

theorem mem_eligibleSet_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)} {u : V} :
    u ∈ eligibleSet G σ i ↔ i < σ.symm u ∧ ∃ k : Fin (Fintype.card V), k ≤ i ∧ G.Adj (σ k) u := by
  simp [eligibleSet]

/-- **Invariant `\ref{maininv}`** (`main.tex:876-878`): at every step `i`, `Eli(i) ∪ {σ i}` is a
clique of `G`. -/
def SatisfiesMainInvariant [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i : Fin (Fintype.card V), G.IsClique ((insert (σ i) (eligibleSet G σ i) : Finset V) : Set V)

theorem satisfiesMainInvariant_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : Fin (Fintype.card V) ≃ V} :
    SatisfiesMainInvariant G σ ↔
      ∀ i : Fin (Fintype.card V),
        G.IsClique ((insert (σ i) (eligibleSet G σ i) : Finset V) : Set V) :=
  Iff.rfl

/-- Helper: in any BFS ordering from `r` on a connected graph `G`, every non-initial vertex
`σ (i + 1)` is already eligible at step `i`. -/
private lemma next_mem_eligibleSet_of_bfsFrom [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (π : Fin (Fintype.card V) ≃ V) (r : V)
    {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    bfsFromEquiv G π r ⟨i.val + 1, hi⟩ ∈ eligibleSet G (bfsFromEquiv G π r) i := by
  let σ := bfsFromEquiv G π r
  let bFin : Fin (Fintype.card V) := ⟨i.val + 1, hi⟩
  have hlt : i < bFin := Fin.lt_def.mpr (by dsimp [bFin]; omega)
  rw [mem_eligibleSet_iff]
  refine ⟨by simpa [σ] using hlt, ?_⟩
  have hr0 : σ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩ = r := bfsFromEquiv_zero G π r _
  obtain ⟨p⟩ := hconn r (σ bFin)
  have hstep : ∀ {x y : V} (q : G.Walk x y),
      σ.symm x ≤ i → bFin ≤ σ.symm y → ∃ k ≤ i, G.Adj (σ k) (σ bFin) := by
    intro x y q
    induction q with
    | nil => intro h1 h2; exact (not_lt_of_ge (le_trans h2 h1) hlt).elim
    | @cons a b c hab w ihw =>
      intro ha hc
      by_cases hb : σ.symm b ≤ i
      · exact ihw hb hc
      · push Not at hb
        have hle_b : bFin ≤ σ.symm b := Fin.le_def.mpr (by
          change i.val < (σ.symm b).val at hb; change i.val + 1 ≤ (σ.symm b).val; omega)
        rcases eq_or_lt_of_le hle_b with heq | hgt
        · have hb_eq : b = σ bFin := by simpa using congrArg σ heq.symm
          exact ⟨σ.symm a, ha, by simpa [hb_eq] using hab⟩
        · by_cases hab_fin : G.Adj a (σ bFin)
          · exact ⟨σ.symm a, ha, by simpa using hab_fin⟩
          · obtain ⟨d, hd, hdb⟩ := bfsFromEquiv_fourPoint G π r (lt_of_le_of_lt ha hlt) hgt
              (by simpa [σ] using hab) (by simpa [σ] using hab_fin)
            exact ⟨d, le_trans (le_of_lt hd) ha, hdb⟩
  exact hstep p (by
    have : σ.symm r = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hi⟩ := by
      simpa using congrArg σ.symm hr0.symm
    rw [this]; exact Fin.le_def.mpr (Nat.zero_le _)) (by simp)

/-- Consequence noted in `main.tex:888`: when a BFS ordering `σ` on a connected graph satisfies
Invariant `\ref{maininv}`, consecutive vertices in `σ` are adjacent (so `σ` traces a Hamiltonian
path). -/
theorem hamiltonian_step_of_satisfiesMainInvariant [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) {r : V} {σ : Fin (Fintype.card V) ≃ V}
    (hBFS : ∃ π : Fin (Fintype.card V) ≃ V, σ = bfsFromEquiv G π r)
    (hinv : SatisfiesMainInvariant G σ)
    {i : Fin (Fintype.card V)} (hi : i.val + 1 < Fintype.card V) :
    G.Adj (σ i) (σ ⟨i.val + 1, hi⟩) := by
  rcases hBFS with ⟨π, rfl⟩
  have hmem := next_mem_eligibleSet_of_bfsFrom G hconn π r hi
  have hcl := satisfiesMainInvariant_iff.mp hinv i
  exact hcl (by simp) (by simp [hmem])
    ((bfsFromEquiv G π r).injective.ne (fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega))

/-- Nose of an induced bull can never be an anchor of a UIG (`main.tex:901`). -/
theorem not_isAnchor_nose_of_bull {G : SimpleGraph V} {x b v u w : V}
    (hxb : G.Adj x b) (hxv : G.Adj x v) (hub : G.Adj u b) (hwv : G.Adj w v)
    (hnxu : ¬ G.Adj x u) (hnxw : ¬ G.Adj x w) (hnuv : ¬ G.Adj u v) (hnwb : ¬ G.Adj w b)
    (hx_anc : IsAnchor G x) : False := by
  obtain ⟨pos, hpos, hmin⟩ := isAnchor_iff.mp hx_anc
  have h1 := abs_le.mp ((hpos x b hxb.ne).mp hxb)
  have h2 := abs_le.mp ((hpos x v hxv.ne).mp hxv)
  have h3 := abs_le.mp ((hpos u b hub.ne).mp hub)
  have h4 := abs_le.mp ((hpos w v hwv.ne).mp hwv)
  have hnxu' : ¬ |pos x - pos u| ≤ 1 := fun h ↦
    hnxu ((hpos x u (fun e ↦ hnuv (e ▸ hxv))).mpr h)
  have hnxw' : ¬ |pos x - pos w| ≤ 1 := fun h ↦
    hnxw ((hpos x w (fun e ↦ hnwb (e ▸ hxb))).mpr h)
  have hnuv' : ¬ |pos u - pos v| ≤ 1 := fun h ↦
    hnuv ((hpos u v (fun e ↦ hnxu (e ▸ hxv))).mpr h)
  have hnwb' : ¬ |pos w - pos b| ≤ 1 := fun h ↦
    hnwb ((hpos w b (fun e ↦ hnxw (e ▸ hxb))).mpr h)
  have hmb : pos x ≤ pos b := hmin b
  have hmv : pos x ≤ pos v := hmin v
  have hmu : pos x ≤ pos u := hmin u
  have hmw : pos x ≤ pos w := hmin w
  have hu_gt : pos x + 1 < pos u := by
    by_contra hle; push Not at hle
    exact hnxu' (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hw_gt : pos x + 1 < pos w := by
    by_contra hle; push Not at hle
    exact hnxw' (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hvb : pos v < pos b := by
    by_contra hle; push Not at hle
    exact hnuv' (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hbv : pos b < pos v := by
    by_contra hle; push Not at hle
    exact hnwb' (abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith

/-- **Lemma `\ref{inv}` (repaired for `minBFS`)** (`main.tex:882-902`): on any connected finite UIG
`G`, every `minBFS` execution starting at an anchor `r` maintains Invariant `\ref{maininv}`
(`Eli(i) ∪ {σ i}` is a clique at every step `i`).

Note: as formally disproved in `not_mainInvariant_minDFS_from_anchor` below, the paper's claim that
`minDFS` also maintains Invariant `\ref{maininv}` is false on a 6-vertex prime UIG; FIFO queue
ordering (`minBFS`) is essential to rule out Case 2 with `firstNbr(v) < firstNbr(b)`. -/
theorem mainInvariant_of_minBFS_from_anchor [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) {r : V}
    (hr : IsAnchor G r) {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMinBFSOrderingFrom G r σ) :
    SatisfiesMainInvariant G σ := by
  classical
  obtain ⟨π, hπ, rfl⟩ := isMinBFSOrderingFrom_iff.mp hσ
  let σ := bfsFromEquiv G π r
  have h25 := (tfae_isUnitIntervalGraph G).out 2 5
  obtain ⟨hchord, hClaw, _, hNet⟩ := h25.mp hUIG
  have hC4 : IsEmpty (cycleGraph 4 ↪g G) :=
    (SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hchord) 4 le_rfl
  have hstep_ind : ∀ (m : ℕ) (hm : m < Fintype.card V),
      G.IsClique ((insert (σ ⟨m, hm⟩) (eligibleSet G σ ⟨m, hm⟩) : Finset V) : Set V) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hr0 : σ ⟨0, hm⟩ = r := bfsFromEquiv_zero G π r hm
        have hsimp : G.IsSimplicial r := hr.isSimplicial
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_eligibleSet_iff,
          hr0] at hx hy
        rcases hx with rfl | ⟨_, kx, hkx, hrx⟩ <;> rcases hy with rfl | ⟨_, ky, hky, hry⟩
        · exact (hxy rfl).elim
        · have hky0 : ky = ⟨0, hm⟩ := le_antisymm hky (Fin.le_def.mpr (Nat.zero_le _))
          rw [hky0, hr0] at hry; exact hry
        · have hkx0 : kx = ⟨0, hm⟩ := le_antisymm hkx (Fin.le_def.mpr (Nat.zero_le _))
          rw [hkx0, hr0] at hrx; exact hrx.symm
        · have hkx0 : kx = ⟨0, hm⟩ := le_antisymm hkx (Fin.le_def.mpr (Nat.zero_le _))
          have hky0 : ky = ⟨0, hm⟩ := le_antisymm hky (Fin.le_def.mpr (Nat.zero_le _))
          rw [hkx0, hr0] at hrx
          rw [hky0, hr0] at hry
          exact hsimp hrx hry hxy
      · have hi_lt : m - 1 < Fintype.card V := by omega
        let iFin : Fin (Fintype.card V) := ⟨m - 1, hi_lt⟩
        let bFin : Fin (Fintype.card V) := ⟨m, hm⟩
        have hiFin_lt_bFin : iFin < bFin := Fin.lt_def.mpr (by dsimp [iFin, bFin]; omega)
        have hih_all : ∀ k : Fin (Fintype.card V), k ≤ iFin →
            G.IsClique ((insert (σ k) (eligibleSet G σ k) : Finset V) : Set V) := fun k hk ↦
          ih k.val (by change k.val ≤ m - 1 at hk; omega) k.isLt
        have hih : G.IsClique ((insert (σ iFin) (eligibleSet G σ iFin) : Finset V) : Set V) :=
          hih_all iFin le_rfl
        let a := σ iFin
        let b := σ bFin
        have hb_eli : b ∈ eligibleSet G σ iFin := by
          have := next_mem_eligibleSet_of_bfsFrom G hconn π r (i := iFin)
            (by dsimp [iFin]; omega)
          convert this using 2; exact Fin.ext (by dsimp [iFin, bFin]; omega)
        have hab : G.Adj a b := hih (by simp [a]) (by simp [hb_eli])
          (σ.injective.ne (ne_of_lt hiFin_lt_bFin))
        have hb_adj_eli : ∀ z ∈ eligibleSet G σ bFin, G.Adj b z := by
          intro z hz
          obtain ⟨hz_gt, kz, hkz, hkz_adj⟩ := mem_eligibleSet_iff.mp hz
          rcases eq_or_lt_of_le hkz with rfl | hkz_lt
          · exact hkz_adj
          · have hz_old : z ∈ eligibleSet G σ iFin := mem_eligibleSet_iff.mpr
              ⟨lt_trans hiFin_lt_bFin hz_gt, kz,
                Fin.le_def.mpr (by change kz.val < m at hkz_lt; dsimp [iFin]; omega), hkz_adj⟩
            exact hih (by simp [hb_eli]) (by simp [hz_old])
              (fun heq ↦ by
                have := congrArg σ.symm heq
                simp only [b, Equiv.symm_apply_apply] at this
                exact ne_of_lt hz_gt this)
        intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with rfl | hu_eli
        · rcases hv with rfl | hv_eli
          · exact (huv rfl).elim
          · exact hb_adj_eli v hv_eli
        · rcases hv with rfl | hv_eli
          · exact (hb_adj_eli u hu_eli).symm
          · by_contra hnuv
            have hbu : G.Adj b u := hb_adj_eli u hu_eli
            have hbv : G.Adj b v := hb_adj_eli v hv_eli
            have hnot_both_old : ¬ (u ∈ eligibleSet G σ iFin ∧ v ∈ eligibleSet G σ iFin) :=
              fun ⟨h1, h2⟩ ↦ hnuv (hih (by simp [h1]) (by simp [h2]) huv)
            have hcase2 : ∀ x y : V, x ∈ eligibleSet G σ bFin → y ∈ eligibleSet G σ bFin →
                x ∉ eligibleSet G σ iFin → y ∈ eligibleSet G σ iFin →
                x ≠ y → ¬ G.Adj x y → G.Adj b x → G.Adj b y → False := by
              intro x y hx_b hy_b hx_ni hy_i hxy hnxy hbx hby
              have hx_no_old : ∀ k : Fin (Fintype.card V), k ≤ iFin → ¬ G.Adj (σ k) x := by
                intro k hk hkx
                exact hx_ni (mem_eligibleSet_iff.mpr
                  ⟨lt_trans hiFin_lt_bFin (mem_eligibleSet_iff.mp hx_b).1, k, hk, hkx⟩)
              let Pb := Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ k ≤ iFin ∧ G.Adj (σ k) b)
              let Py := Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ k ≤ iFin ∧ G.Adj (σ k) y)
              have hPb_ne : Pb.Nonempty := by
                obtain ⟨k, hk1, hk2⟩ := (mem_eligibleSet_iff.mp hb_eli).2
                exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩⟩
              have hPy_ne : Py.Nonempty := by
                obtain ⟨k, hk1, hk2⟩ := (mem_eligibleSet_iff.mp hy_i).2
                exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hk2⟩⟩
              let pb := Pb.min' hPb_ne
              let py := Py.min' hPy_ne
              have hpb_mem := Finset.mem_filter.mp (Finset.min'_mem Pb hPb_ne)
              have hpy_mem := Finset.mem_filter.mp (Finset.min'_mem Py hPy_ne)
              have hpb_le : pb ≤ iFin := hpb_mem.2.1
              have hpb_adj : G.Adj (σ pb) b := hpb_mem.2.2
              have hpy_le : py ≤ iFin := hpy_mem.2.1
              have hpy_adj : G.Adj (σ py) y := hpy_mem.2.2
              have hpb_first : ∀ d < pb, ¬ G.Adj (σ d) b := fun d hd hdb ↦
                not_le_of_gt hd (Finset.min'_le Pb d (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, le_trans (le_of_lt hd) hpb_le, hdb⟩))
              have hpy_first : ∀ d < py, ¬ G.Adj (σ d) y := fun d hd hdy ↦
                not_le_of_gt hd (Finset.min'_le Py d (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, le_trans (le_of_lt hd) hpy_le, hdy⟩))
              have hpb_le_py : pb ≤ py := by
                by_contra hgt; push Not at hgt
                have hpy_lt_b : py < bFin := lt_of_le_of_lt hpy_le hiFin_lt_bFin
                have hb_lt_y : bFin < σ.symm y := (mem_eligibleSet_iff.mp hy_b).1
                have hn_py_b : ¬ G.Adj (σ py) b := hpb_first py hgt
                obtain ⟨c, hc, hcb⟩ := bfsFromEquiv_fourPoint G π r hpy_lt_b hb_lt_y
                  (by simpa [σ] using hpy_adj) hn_py_b
                exact hpb_first c (lt_trans hc hgt) hcb
              rcases lt_or_eq_of_le hpb_le_py with hpb_lt_py | hpb_eq_py
              · have hnp_x : ¬ G.Adj (σ pb) x := hx_no_old pb hpb_le
                have hnp_y : ¬ G.Adj (σ pb) y := hpy_first pb hpb_lt_py
                have hne_px : σ pb ≠ x := fun h ↦ by
                  have h1 := congrArg σ.symm h
                  simp only [Equiv.symm_apply_apply] at h1
                  have h2 := (mem_eligibleSet_iff.mp hx_b).1
                  exact not_lt_of_ge (le_trans hpb_le (le_of_lt hiFin_lt_bFin)) (h1 ▸ h2)
                have hne_py : σ pb ≠ y := fun h ↦ by
                  have h1 := congrArg σ.symm h
                  simp only [Equiv.symm_apply_apply] at h1
                  have h2 := (mem_eligibleSet_iff.mp hy_b).1
                  exact not_lt_of_ge (le_trans hpb_le (le_of_lt hiFin_lt_bFin)) (h1 ▸ h2)
                exact hClaw.false (clawEmbeddingOf hpb_adj.symm hbx hby hnp_x hnp_y hnxy
                  hne_px hne_py hxy)
              · have hpb_lt_b : pb < bFin := lt_of_le_of_lt hpb_le hiFin_lt_bFin
                have hb_lt_y : bFin < σ.symm y := (mem_eligibleSet_iff.mp hy_b).1
                have hpri := bfsFromEquiv_tiebreak G π r hpb_lt_b hb_lt_y
                  (by simpa [σ] using hpb_adj) (by simpa [σ] using hpb_eq_py ▸ hpy_adj)
                  (fun d hd hdb ↦ hpb_first d hd (by simpa [σ] using hdb))
                  (fun d hd hdy ↦ hpy_first d (hpb_eq_py ▸ hd) (by simpa [σ] using hdy))
                have hdeg_le : G.degree b ≤ G.degree y := by
                  have h := hπ.mono (le_of_lt hpri)
                  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
                    Equiv.apply_symm_apply] at h
                  exact h
                have hvis_b : ∀ k : Fin (Fintype.card V), k ≤ iFin → (G.Adj (σ k) b ↔ pb ≤ k) := by
                  intro k hk
                  constructor
                  · intro hkb
                    by_contra hlt; push Not at hlt; exact hpb_first k hlt hkb
                  · intro hpbk
                    have hb_ek : b ∈ eligibleSet G σ k := mem_eligibleSet_iff.mpr
                      ⟨by simpa [b] using lt_of_le_of_lt hk hiFin_lt_bFin, pb, hpbk, hpb_adj⟩
                    exact (hih_all k hk) (by simp) (by simp [hb_ek])
                      (σ.injective.ne (ne_of_lt (lt_of_le_of_lt hk hiFin_lt_bFin)))
                have hvis_y : ∀ k : Fin (Fintype.card V), k ≤ iFin → (G.Adj (σ k) y ↔ pb ≤ k) := by
                  intro k hk
                  constructor
                  · intro hky
                    by_contra hlt; push Not at hlt; exact hpy_first k (hpb_eq_py ▸ hlt) hky
                  · intro hpbk
                    have hy_ek : y ∈ eligibleSet G σ k := mem_eligibleSet_iff.mpr
                      ⟨lt_trans (lt_of_le_of_lt hk hiFin_lt_bFin) hb_lt_y,
                        pb, hpbk, hpb_eq_py ▸ hpy_adj⟩
                    exact (hih_all k hk) (by simp) (by simp [hy_ek])
                      (fun h ↦ by
                        have h1 := congrArg σ.symm h
                        simp only [Equiv.symm_apply_apply] at h1
                        exact not_lt_of_ge (le_trans hk (le_of_lt hiFin_lt_bFin)) (h1 ▸ hb_lt_y))
                have hex_w : ∃ w : V, G.Adj y w ∧ ¬ G.Adj b w ∧ w ≠ b := by
                  by_contra hall; push Not at hall
                  have hsub : (G.neighborFinset y).erase b ⊆ (G.neighborFinset b).erase y := by
                    intro w hw
                    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw ⊢
                    refine ⟨fun h ↦ G.loopless.irrefl y (h ▸ hw.2), ?_⟩
                    by_contra hna
                    exact hw.1 (hall w hw.2 hna)
                  have hx_in : x ∈ (G.neighborFinset b).erase y :=
                    Finset.mem_erase.mpr ⟨hxy, (SimpleGraph.mem_neighborFinset G b x).mpr hbx⟩
                  have hx_out : x ∉ (G.neighborFinset y).erase b := fun h ↦
                    hnxy ((SimpleGraph.mem_neighborFinset G y x).mp (Finset.mem_erase.mp h).2).symm
                  have hssub : (G.neighborFinset y).erase b ⊂ (G.neighborFinset b).erase y :=
                    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hx_out (h ▸ hx_in)⟩
                  have hlt := Finset.card_lt_card hssub
                  rw [Finset.card_erase_of_mem
                        ((SimpleGraph.mem_neighborFinset G y b).mpr hby.symm),
                    Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G b y).mpr hby),
                    G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hlt
                  have hy_pos : 1 ≤ G.degree y :=
                    Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G y b).mpr hby.symm⟩
                  omega
                obtain ⟨w, hyw, hnbw, hwb⟩ := hex_w
                have hw_gt_i : iFin < σ.symm w := by
                  by_contra hle; push Not at hle
                  have h1 := (hvis_y (σ.symm w) hle).mp (by simpa using hyw.symm)
                  have h2 := (hvis_b (σ.symm w) hle).mpr h1
                  exact hnbw (by simpa using h2.symm)
                have hw_no_old : ∀ k : Fin (Fintype.card V), k ≤ iFin → ¬ G.Adj (σ k) w := by
                  intro k hk hkw
                  have hw_eli : w ∈ eligibleSet G σ iFin :=
                    mem_eligibleSet_iff.mpr ⟨hw_gt_i, k, hk, hkw⟩
                  exact hnbw (hih (by simp [hb_eli]) (by simp [hw_eli]) hwb.symm)
                by_cases hxw : G.Adj x w
                · exact hC4.false
                    { toFun := fun | 0 => b | 1 => x | 2 => w | 3 => y
                      inj' := by
                        intro i1 i2 h12
                        fin_cases i1 <;> fin_cases i2 <;> dsimp only at h12
                        all_goals first | rfl | exact (hbx.ne h12).elim |
                          exact (hbx.ne h12.symm).elim | exact (hwb h12.symm).elim |
                          exact (hwb h12).elim | exact (hby.ne h12).elim |
                          exact (hby.ne h12.symm).elim | exact (hxw.ne h12).elim |
                          exact (hxw.ne h12.symm).elim | exact (hxy h12).elim |
                          exact (hxy h12.symm).elim | exact (hyw.ne h12.symm).elim |
                          exact (hyw.ne h12).elim
                      map_rel_iff' := by
                        have hnyx : ¬ G.Adj y x := fun h ↦ hnxy h.symm
                        have hnwb : ¬ G.Adj w b := fun h ↦ hnbw h.symm
                        intro i1 i2
                        fin_cases i1 <;> fin_cases i2
                        all_goals first
                          | exact iff_of_false (G.loopless.irrefl _) (by decide)
                          | exact iff_of_true hbx (by decide)
                          | exact iff_of_true hbx.symm (by decide)
                          | exact iff_of_true hxw (by decide)
                          | exact iff_of_true hxw.symm (by decide)
                          | exact iff_of_true hyw (by decide)
                          | exact iff_of_true hyw.symm (by decide)
                          | exact iff_of_true hby (by decide)
                          | exact iff_of_true hby.symm (by decide)
                          | exact iff_of_false hnxy (by decide)
                          | exact iff_of_false hnyx (by decide)
                          | exact iff_of_false hnbw (by decide)
                          | exact iff_of_false hnwb (by decide) }
                · have hpb_x : ¬ G.Adj (σ pb) x := hx_no_old pb hpb_le
                  have hpb_w : ¬ G.Adj (σ pb) w := hw_no_old pb hpb_le
                  have hpb_y : G.Adj (σ pb) y := hpb_eq_py ▸ hpy_adj
                  by_cases hpb0 : pb.val = 0
                  · have heq_r : σ pb = r := by
                      have : pb = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hm⟩ := Fin.ext hpb0
                      rw [this]; exact bfsFromEquiv_zero G π r _
                    rw [heq_r] at hpb_adj hpb_y hpb_x hpb_w
                    exact not_isAnchor_nose_of_bull hpb_adj hpb_y hbx.symm hyw.symm
                      hpb_x hpb_w hnxy (fun h ↦ hnbw h.symm) hr
                  · let qFin : Fin (Fintype.card V) := ⟨pb.val - 1, by omega⟩
                    have hq_lt_pb : qFin < pb :=
                      Fin.lt_def.mpr (by dsimp [qFin]; omega)
                    have hq_le_i : qFin ≤ iFin := le_trans (le_of_lt hq_lt_pb) hpb_le
                    have hpb_eli_q : σ pb ∈ eligibleSet G σ qFin := by
                      have := next_mem_eligibleSet_of_bfsFrom G hconn π r (i := qFin)
                        (by dsimp [qFin]; have := pb.isLt; omega)
                      convert this using 2; exact Fin.ext (by dsimp [qFin]; omega)
                    have hq_pb : G.Adj (σ qFin) (σ pb) :=
                      (hih_all qFin hq_le_i) (by simp) (by simp [hpb_eli_q])
                        (σ.injective.ne (ne_of_lt hq_lt_pb))
                    have hnq_b : ¬ G.Adj (σ qFin) b := hpb_first qFin hq_lt_pb
                    have hnq_y : ¬ G.Adj (σ qFin) y := hpy_first qFin (hpb_eq_py ▸ hq_lt_pb)
                    have hnq_x : ¬ G.Adj (σ qFin) x := hx_no_old qFin hq_le_i
                    have hnq_w : ¬ G.Adj (σ qFin) w := hw_no_old qFin hq_le_i
                    exact hNet.false (netEmbeddingOf hpb_adj hpb_y hby hq_pb hbx.symm hyw.symm
                      hnq_b hnq_y hnq_x hnq_w hpb_x hpb_w hnbw
                      (fun h ↦ hnxy h.symm) hxw)
            by_cases hu_i : u ∈ eligibleSet G σ iFin
            · have hv_ni : v ∉ eligibleSet G σ iFin := fun hv_i ↦ hnot_both_old ⟨hu_i, hv_i⟩
              exact hcase2 v u hv_eli hu_eli hv_ni hu_i huv.symm (fun h ↦ hnuv h.symm) hbv hbu
            · by_cases hv_i : v ∈ eligibleSet G σ iFin
              · exact hcase2 u v hu_eli hv_eli hu_i hv_i huv hnuv hbu hbv
              · have hnau : ¬ G.Adj a u := fun h ↦ hu_i (mem_eligibleSet_iff.mpr
                  ⟨lt_trans hiFin_lt_bFin (mem_eligibleSet_iff.mp hu_eli).1, iFin, le_rfl, h⟩)
                have hnav : ¬ G.Adj a v := fun h ↦ hv_i (mem_eligibleSet_iff.mpr
                  ⟨lt_trans hiFin_lt_bFin (mem_eligibleSet_iff.mp hv_eli).1, iFin, le_rfl, h⟩)
                have hne_au : a ≠ u := fun h ↦ by
                  have h1 := congrArg σ.symm h; simp only [a, Equiv.symm_apply_apply] at h1
                  have h2 := (mem_eligibleSet_iff.mp hu_eli).1
                  exact not_lt_of_ge (le_of_lt hiFin_lt_bFin) (h1 ▸ h2)
                have hne_av : a ≠ v := fun h ↦ by
                  have h1 := congrArg σ.symm h; simp only [a, Equiv.symm_apply_apply] at h1
                  have h2 := (mem_eligibleSet_iff.mp hv_eli).1
                  exact not_lt_of_ge (le_of_lt hiFin_lt_bFin) (h1 ▸ h2)
                exact hClaw.false (clawEmbeddingOf hab.symm hbu hbv
                  hnau hnav hnuv hne_au hne_av huv)
  exact satisfiesMainInvariant_iff.mpr fun i ↦ hstep_ind i.val i.isLt

end EligibleSetAndMainInvariant

section LemmaIndifferenceAndTheoremBFS

variable {V : Type*}

/-- **Lemma `\ref{indifference}` (forward direction)** (`main.tex:904-917`): any BFS ordering
satisfying Invariant `\ref{maininv}` (in particular, `minBFS` starting at an anchor of a connected
UIG) is an Indifference ordering. -/
theorem isIndifferenceOrdering_of_bfs_mainInvariant [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : V} {σ : Fin (Fintype.card V) ≃ V}
    (hBFS : ∃ π : Fin (Fintype.card V) ≃ V, σ = bfsFromEquiv G π r)
    (hinv : SatisfiesMainInvariant G σ) :
    IsIndifferenceOrdering G σ := by
  rcases hBFS with ⟨π, rfl⟩
  set σ := bfsFromEquiv G π r
  have hinv' := satisfiesMainInvariant_iff.mp hinv
  rw [isIndifferenceOrdering_iff]
  intro u c v huc hcv hnuv huv
  have hne_uc : σ.symm u ≠ σ.symm c := σ.symm.injective.ne huc.ne
  have hne_cv : σ.symm c ≠ σ.symm v := σ.symm.injective.ne hcv.ne
  have hne_uv : σ.symm u ≠ σ.symm v := σ.symm.injective.ne huv
  rcases lt_or_gt_of_ne hne_uc with h1 | h1 <;> rcases lt_or_gt_of_ne hne_cv with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exfalso
    have hcase : ∀ a b : V, σ.symm a < σ.symm b → σ.symm b < σ.symm c →
        G.Adj a c → G.Adj b c → ¬ G.Adj a b → False := by
      intro a b hab hbc hac _ hnab
      obtain ⟨p, hpa, hpb⟩ := bfsFromEquiv_fourPoint G π r hab hbc (by simpa [σ] using hac)
        (by simpa [σ] using hnab)
      have hb_eli_a : b ∈ eligibleSet G σ (σ.symm a) :=
        mem_eligibleSet_iff.mpr ⟨hab, p, le_of_lt hpa, by simpa [σ] using hpb⟩
      have ha_self : a = σ (σ.symm a) := (σ.apply_symm_apply a).symm
      exact hnab ((hinv' (σ.symm a))
        (Finset.mem_coe.mpr (ha_self ▸ Finset.mem_insert_self ..))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb_eli_a))
        (fun h ↦ ne_of_lt hab (congrArg σ.symm h)))
    rcases lt_or_gt_of_ne hne_uv with huv_lt | hvu_lt
    · exact hcase u v huv_lt h2 huc hcv.symm hnuv
    · exact hcase v u hvu_lt h1 hcv.symm huc (fun h ↦ hnuv h.symm)
  · exfalso
    have hu_eli : u ∈ eligibleSet G σ (σ.symm c) :=
      mem_eligibleSet_iff.mpr ⟨h1, σ.symm c, le_rfl, by simpa [σ] using huc.symm⟩
    have hv_eli : v ∈ eligibleSet G σ (σ.symm c) :=
      mem_eligibleSet_iff.mpr ⟨h2, σ.symm c, le_rfl, by simpa [σ] using hcv⟩
    exact hnuv ((hinv' (σ.symm c))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu_eli))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hv_eli)) huv)
  · exact Or.inr ⟨h2, h1⟩

/-- **Theorem `\ref{BFSintervalpropre}` (forward direction)** (`main.tex:919-925`): on any connected
finite UIG `G`, every `minBFS` ordering `σ` starting at an anchor `r` is a Left-Right ordering. -/
theorem isLeftRightOrdering_of_minBFS_from_anchor [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G) {r : V}
    (hr : IsAnchor G r) {σ : Fin (Fintype.card V) ≃ V} (hσ : IsMinBFSOrderingFrom G r σ) :
    IsLeftRightOrdering G σ := by
  have hinv := mainInvariant_of_minBFS_from_anchor G hconn hUIG hr hσ
  obtain ⟨π, _, rfl⟩ := isMinBFSOrderingFrom_iff.mp hσ
  have hind := isIndifferenceOrdering_of_bfs_mainInvariant G ⟨π, rfl⟩ hinv
  have hcc : AvoidsCocomp G (bfsFromEquiv G π r) := by
    rw [avoidsCocomp_iff]
    intro i j k hij hjk hik
    have hk_eli : bfsFromEquiv G π r k ∈ eligibleSet G (bfsFromEquiv G π r) j :=
      mem_eligibleSet_iff.mpr ⟨by simpa using hjk, i, le_of_lt hij, hik⟩
    exact Or.inr ((satisfiesMainInvariant_iff.mp hinv j) (by simp) (by simp [hk_eli])
      ((bfsFromEquiv G π r).injective.ne (ne_of_lt hjk)))
  exact isLeftRightOrdering_of_indifference_and_cocomp hind hcc

/-- **Lemma `\ref{indifference}`** (`main.tex:904-917`): for any connected finite graph `G` and any
two-pass ordering `σ` produced by Pass 1 `maxBFS` → last vertex `r` → Pass 2 `minBFS(r)`,
`G` is a unit interval graph iff `σ` is an Indifference ordering. -/
theorem isUnitIntervalGraph_iff_twoPassBFS_indifference [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {τ σ : Fin (Fintype.card V) ≃ V} (hτ : IsMaxBFSOrdering G τ)
    (hσ : IsMinBFSOrderingFrom G
      (τ ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hconn.nonempty) Nat.one_pos⟩)
      σ) :
    IsUnitIntervalGraph G ↔ IsIndifferenceOrdering G σ := by
  constructor
  · intro hUIG
    have hr := isAnchor_last_of_maxBFS G hconn hUIG hτ
    have hLR := isLeftRightOrdering_of_minBFS_from_anchor G hconn hUIG hr hσ
    have ⟨h1, h2, _⟩ := isLeftRightOrdering_iff_patterns.mp hLR
    exact isIndifferenceOrdering_iff_isBisimplicialEliminationOrdering.mpr
      (isBisimplicialEliminationOrdering_iff_patterns.mpr ⟨h1, h2⟩)
  · intro hind
    have h41 := (tfae_uig_orderings G).out 4 1
    exact h41.mp ⟨σ, hind⟩

/-- **Theorem `\ref{BFSintervalpropre}`** (`main.tex:919-925`): for any connected finite graph `G`
and any two-pass ordering `σ` produced by Pass 1 `maxBFS` → last vertex `r` → Pass 2 `minBFS(r)`,
`G` is a unit interval graph iff `σ` is a Left-Right ordering. -/
theorem isUnitIntervalGraph_iff_twoPassBFS_leftRight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {τ σ : Fin (Fintype.card V) ≃ V} (hτ : IsMaxBFSOrdering G τ)
    (hσ : IsMinBFSOrderingFrom G
      (τ ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hconn.nonempty) Nat.one_pos⟩)
      σ) :
    IsUnitIntervalGraph G ↔ IsLeftRightOrdering G σ := by
  constructor
  · intro hUIG
    have hr := isAnchor_last_of_maxBFS G hconn hUIG hτ
    exact isLeftRightOrdering_of_minBFS_from_anchor G hconn hUIG hr hσ
  · intro hLR
    have h31 := (tfae_uig_orderings G).out 3 1
    exact h31.mp ⟨σ, hLR⟩

/-- **Corollary (repaired anchored version, `main.tex:936-938`)**: every `minBFS` ordering starting
at an anchor of a connected UIG is a simplicial elimination ordering (in fact, bisimplicial). -/
theorem isSimplicialEliminationOrdering_of_minBFS_from_anchor [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hUIG : IsUnitIntervalGraph G)
    {r : V} (hr : IsAnchor G r) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : IsMinBFSOrderingFrom G r σ) :
    IsSimplicialEliminationOrdering G σ ∧ IsBisimplicialEliminationOrdering G σ := by
  have hLR := isLeftRightOrdering_of_minBFS_from_anchor G hconn hUIG hr hσ
  have ⟨h1, h2, _⟩ := isLeftRightOrdering_iff_patterns.mp hLR
  have hbi := isBisimplicialEliminationOrdering_iff_patterns.mpr ⟨h1, h2⟩
  exact ⟨(isBisimplicialEliminationOrdering_iff.mp hbi).1, hbi⟩

end LemmaIndifferenceAndTheoremBFS

section AlgorithmFourAndLinearCertification

variable {V : Type*}

/-- Pass 1 + Pass 2 of **Algorithm `\ref{alg:IUG}`** (`main.tex:845-869`): given a non-increasing
degree ordering `π` of a nonempty graph `G`, runs `maxBFS` (`bfsEquiv G π`), extracts its last
vertex `r`, reverses `π` to a non-decreasing ordering `mirrorOrder π`, and runs `minBFS` from `r`.
-/
@[expose] def uigTwoPassBFS [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin (Fintype.card V) ≃ V) : Fin (Fintype.card V) ≃ V :=
  let τ := bfsEquiv G π
  let r := τ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  bfsFromEquiv G (mirrorOrder π) r

/-- Linear-time CNO / Left-Right verifier: checks for every vertex `v` that
`max_{w ∈ N[v]} (σ⁻¹ w) - min_{w ∈ N[v]} (σ⁻¹ w) = deg(v)`, scanning each adjacency list once. -/
@[expose] def uigCheckLeftRight [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : Fin (Fintype.card V) ≃ V) (σ : Fin (Fintype.card V) ≃ V) : Bool :=
  (priorityList π).all fun v ↦
    let idx0 := (σ.symm v).val
    let (mn, mx) := (adjList G π v).foldl
      (fun (acc : ℕ × ℕ) w ↦ (min acc.1 (σ.symm w).val, max acc.2 (σ.symm w).val)) (idx0, idx0)
    decide (mx - mn = (adjList G π v).length)

/-- Work counter for `uigTwoPassBFS` + `uigCheckLeftRight` (**Corollary**, `main.tex:926-935`):
sums the two BFS work counts plus the single linear scan of all adjacency lists. -/
@[expose] def uigRecognizeSteps [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin (Fintype.card V) ≃ V) : ℕ :=
  let τ := bfsEquiv G π
  let r := τ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  bfsSteps G π + bfsFromSteps G (mirrorOrder π) r +
    ((priorityList π).map (fun v ↦ 1 + (adjList G π v).length)).sum

/-- Output of **Algorithm `\ref{alg:IUG}`**: either `some σ` (certified Left-Right ordering of `G`)
or `none` (certifying `¬ IsUnitIntervalGraph G`). -/
@[expose] def uigRecognize [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin (Fintype.card V) ≃ V) : Option (Fin (Fintype.card V) ≃ V) :=
  let σ := uigTwoPassBFS G π
  if uigCheckLeftRight G π σ then some σ else none

private lemma foldl_min_max_spec (f : V → ℕ) :
    ∀ (l : List V) (a b : ℕ), a ≤ b →
      let res := l.foldl (fun (acc : ℕ × ℕ) w ↦ (min acc.1 (f w), max acc.2 (f w))) (a, b)
      res.1 ≤ a ∧ b ≤ res.2 ∧
      (∀ w ∈ l, res.1 ≤ f w ∧ f w ≤ res.2) ∧
      (res.1 = a ∨ ∃ w ∈ l, res.1 = f w) ∧
      (res.2 = b ∨ ∃ w ∈ l, res.2 = f w) := by
  intro l
  induction l with
  | nil => intro a b _; exact ⟨le_rfl, le_rfl, (fun _ h ↦ nomatch h), Or.inl rfl, Or.inl rfl⟩
  | cons x xs ih =>
    intro a b hab
    dsimp only [List.foldl_cons]
    have hle : min a (f x) ≤ max b (f x) :=
      le_trans (min_le_left _ _) (le_trans hab (le_max_left _ _))
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (min a (f x)) (max b (f x)) hle
    refine ⟨le_trans h1 (min_le_left _ _), le_trans (le_max_left _ _) h2, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hws
      · exact ⟨le_trans h1 (min_le_right _ _), le_trans (le_max_right _ _) h2⟩
      · exact h3 w hws
    · rcases h4 with hmin | ⟨w, hw, hres⟩
      · rcases min_choice a (f x) with h | h
        · left; rw [hmin, h]
        · right; exact ⟨x, List.mem_cons_self .., by rw [hmin, h]⟩
      · right; exact ⟨w, List.mem_cons_of_mem x hw, hres⟩
    · rcases h5 with hmax | ⟨w, hw, hres⟩
      · rcases max_choice b (f x) with h | h
        · left; rw [hmax, h]
        · right; exact ⟨x, List.mem_cons_self .., by rw [hmax, h]⟩
      · right; exact ⟨w, List.mem_cons_of_mem x hw, hres⟩

/-- Exact correctness of the linear-time verifier `uigCheckLeftRight`: it returns `true` iff `σ`
is a Left-Right ordering (equivalently Consecutive Neighborhood Ordering) of `G`. -/
theorem uigCheckLeftRight_eq_true_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π σ : Fin (Fintype.card V) ≃ V) :
    uigCheckLeftRight G π σ = true ↔ IsLeftRightOrdering G σ := by
  classical
  rw [← isConsecutiveNeighborhoodOrdering_iff_isLeftRightOrdering,
    isConsecutiveNeighborhoodOrdering_iff]
  unfold uigCheckLeftRight
  rw [List.all_eq_true]
  constructor
  · intro hall v i j k hij hjk hi hk
    have hv := hall v (mem_priorityList π v)
    simp only [decide_eq_true_eq] at hv
    let res := (adjList G π v).foldl
      (fun (acc : ℕ × ℕ) w ↦ (min acc.1 (σ.symm w).val, max acc.2 (σ.symm w).val))
      ((σ.symm v).val, (σ.symm v).val)
    obtain ⟨hmn_v, hmx_v, hbounds, hmn_ex, hmx_ex⟩ :=
      foldl_min_max_spec (fun w ↦ (σ.symm w).val) (adjList G π v)
        (σ.symm v).val (σ.symm v).val le_rfl
    change res.2 - res.1 = (adjList G π v).length at hv
    let S : Finset ℕ := (insert v (G.neighborFinset v)).image (fun w ↦ (σ.symm w).val)
    have hS_sub : S ⊆ Finset.Icc res.1 res.2 := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hw with rfl | hwn
      · exact ⟨hmn_v, hmx_v⟩
      · exact hbounds w ((mem_adjList_iff G π).mpr ((G.mem_neighborFinset v w).mp hwn))
    have hlen_adj : (adjList G π v).length = G.degree v := by
      have hnd : (adjList G π v).Nodup := (nodup_priorityList π).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [mem_adjList_iff, SimpleGraph.mem_neighborFinset]
    have hS_card : S.card = (adjList G π v).length + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ σ.symm.injective (Fin.ext h)),
        Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hlen_adj]
    have hIcc_card : (Finset.Icc res.1 res.2).card = (adjList G π v).length + 1 := by
      have hle : res.1 ≤ res.2 := le_trans hmn_v hmx_v
      rw [Nat.card_Icc]; omega
    have hS_eq : S = Finset.Icc res.1 res.2 :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hi_in : i.val ∈ S := by
      refine Finset.mem_image.mpr ⟨σ i, ?_, by simp⟩
      rcases hi with rfl | hvi
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hvi)
    have hk_in : k.val ∈ S := by
      refine Finset.mem_image.mpr ⟨σ k, ?_, by simp⟩
      rcases hk with rfl | hvk
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v _).mpr hvk)
    rw [hS_eq, Finset.mem_Icc] at hi_in hk_in
    have hj_in : j.val ∈ S := by
      rw [hS_eq, Finset.mem_Icc]
      exact ⟨le_trans hi_in.1 hij, le_trans hjk hk_in.2⟩
    obtain ⟨w, hw, hwij⟩ := Finset.mem_image.mp hj_in
    have hw_eq : w = σ j := by
      have : σ.symm w = j := Fin.ext hwij
      simpa using congrArg σ this
    rw [hw_eq] at hw
    rcases Finset.mem_insert.mp hw with heq | hadj
    · exact Or.inl heq
    · exact Or.inr ((G.mem_neighborFinset v _).mp hadj)
  · intro hCNO v _
    simp only [decide_eq_true_eq]
    let res := (adjList G π v).foldl
      (fun (acc : ℕ × ℕ) w ↦ (min acc.1 (σ.symm w).val, max acc.2 (σ.symm w).val))
      ((σ.symm v).val, (σ.symm v).val)
    obtain ⟨hmn_v, hmx_v, hbounds, hmn_ex, hmx_ex⟩ :=
      foldl_min_max_spec (fun w ↦ (σ.symm w).val) (adjList G π v)
        (σ.symm v).val (σ.symm v).val le_rfl
    change res.2 - res.1 = (adjList G π v).length
    let S : Finset ℕ := (insert v (G.neighborFinset v)).image (fun w ↦ (σ.symm w).val)
    have hS_sub : S ⊆ Finset.Icc res.1 res.2 := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_Icc]
      rcases Finset.mem_insert.mp hw with rfl | hwn
      · exact ⟨hmn_v, hmx_v⟩
      · exact hbounds w ((mem_adjList_iff G π).mpr ((G.mem_neighborFinset v w).mp hwn))
    have hIcc_sub : Finset.Icc res.1 res.2 ⊆ S := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      obtain ⟨i, hi_val, hi_mem⟩ : ∃ i : Fin (Fintype.card V), i.val = res.1 ∧
          (σ i = v ∨ G.Adj v (σ i)) := by
        rcases hmn_ex with heq | ⟨w, hw, heq⟩
        · exact ⟨σ.symm v, heq.symm, Or.inl (σ.apply_symm_apply v)⟩
        · exact ⟨σ.symm w, heq.symm, Or.inr (by simpa using (mem_adjList_iff G π).mp hw)⟩
      obtain ⟨k, hk_val, hk_mem⟩ : ∃ k : Fin (Fintype.card V), k.val = res.2 ∧
          (σ k = v ∨ G.Adj v (σ k)) := by
        rcases hmx_ex with heq | ⟨w, hw, heq⟩
        · exact ⟨σ.symm v, heq.symm, Or.inl (σ.apply_symm_apply v)⟩
        · exact ⟨σ.symm w, heq.symm, Or.inr (by simpa using (mem_adjList_iff G π).mp hw)⟩
      have hx_lt : x < Fintype.card V := lt_of_le_of_lt (hk_val ▸ hx.2) k.isLt
      let j : Fin (Fintype.card V) := ⟨x, hx_lt⟩
      have hij : i ≤ j := Fin.le_def.mpr (by dsimp [j]; omega)
      have hjk : j ≤ k := Fin.le_def.mpr (by dsimp [j]; omega)
      have hj_mem := hCNO v hij hjk hi_mem hk_mem
      refine Finset.mem_image.mpr ⟨σ j, ?_, by simp [j]⟩
      rcases hj_mem with h1 | h2
      · rw [h1]; exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v _).mpr h2)
    have hS_eq : S = Finset.Icc res.1 res.2 := Finset.Subset.antisymm hS_sub hIcc_sub
    have hlen_adj : (adjList G π v).length = G.degree v := by
      have hnd : (adjList G π v).Nodup := (nodup_priorityList π).filter _
      rw [← List.toFinset_card_of_nodup hnd, ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [mem_adjList_iff, SimpleGraph.mem_neighborFinset]
    have hS_card : S.card = (adjList G π v).length + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ σ.symm.injective (Fin.ext h)),
        Finset.card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree, hlen_adj]
    have hIcc_card : (Finset.Icc res.1 res.2).card = res.2 + 1 - res.1 := Nat.card_Icc res.1 res.2
    have hmn_le_mx : res.1 ≤ res.2 := le_trans hmn_v hmx_v
    rw [hS_eq, hIcc_card] at hS_card
    omega

/-- **Corollary (Linear-time bound)** (`main.tex:926-935`): `uigRecognize` runs in `O(|V| + |E|)`
elementary operations. -/
theorem uigRecognizeSteps_le [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Fin (Fintype.card V) ≃ V) :
    uigRecognizeSteps G π ≤ 5 * Fintype.card V + 6 * G.edgeFinset.card + 2 := by
  have h1 := bfsSteps_le G π
  have h2 := bfsFromSteps_le G (mirrorOrder π)
    (bfsEquiv G π ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
  have h3 : ((priorityList π).map (fun v ↦ 1 + (adjList G π v).length)).sum =
      Fintype.card V + 2 * G.edgeFinset.card := by
    have hnd := nodup_priorityList π
    have hto : (priorityList π).toFinset = Finset.univ := by
      ext v; simp [mem_priorityList]
    have hsum_list : ((priorityList π).map (fun v ↦ 1 + (adjList G π v).length)).sum =
        Finset.univ.sum (fun v ↦ 1 + (adjList G π v).length) := by
      rw [← hto, List.sum_toFinset _ hnd]
    rw [hsum_list, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one]
    congr 1
    have hlen : ∀ v : V, (adjList G π v).length = G.degree v := fun v ↦ by
      have hnd' : (adjList G π v).Nodup := (nodup_priorityList π).filter _
      rw [← List.toFinset_card_of_nodup hnd', ← G.card_neighborFinset_eq_degree]
      congr 1; ext w; simp [mem_adjList_iff, SimpleGraph.mem_neighborFinset]
    simpa [hlen] using G.sum_degrees_eq_twice_card_edges
  dsimp only [uigRecognizeSteps]
  omega

/-- **Corollary (Correctness of Algorithm `\ref{alg:IUG}`)** (`main.tex:845-869, 926-935`):
for any connected finite graph `G` and any non-increasing degree ordering `π`:
- `uigRecognize G π = some σ` iff `IsUnitIntervalGraph G`, in which case `σ = uigTwoPassBFS G π`
  is a certified Left-Right ordering (and Consecutive Neighborhood Ordering) of `G`;
- `uigRecognize G π = none` iff `¬ IsUnitIntervalGraph G`. -/
theorem uigRecognize_correct [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (π : Fin (Fintype.card V) ≃ V)
    (hπ : IsNonIncreasingDegree G π) :
    match uigRecognize G π with
    | some σ => IsUnitIntervalGraph G ∧ IsLeftRightOrdering G σ ∧ σ = uigTwoPassBFS G π
    | none => ¬ IsUnitIntervalGraph G := by
  have hτ : IsMaxBFSOrdering G (bfsEquiv G π) := isMaxBFSOrdering_iff.mpr ⟨π, hπ, rfl⟩
  have hσ : IsMinBFSOrderingFrom G
      (bfsEquiv G π ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
      (uigTwoPassBFS G π) :=
    isMinBFSOrderingFrom_iff.mpr
      ⟨mirrorOrder π, (isNonDecreasingDegree_mirrorOrder_iff G π).mpr hπ, rfl⟩
  have hiff := isUnitIntervalGraph_iff_twoPassBFS_leftRight G hconn hτ hσ
  dsimp only [uigRecognize]
  split_ifs with hchk
  · have hLR := (uigCheckLeftRight_eq_true_iff G π (uigTwoPassBFS G π)).mp hchk
    exact ⟨hiff.mpr hLR, hLR, rfl⟩
  · intro hUIG
    exact hchk ((uigCheckLeftRight_eq_true_iff G π (uigTwoPassBFS G π)).mpr (hiff.mp hUIG))

/-- Clarification witness for the remark at `main.tex:932`: `cycleGraph 5` is a connected non-UIG
graph containing NO induced `Claw`, `C₄`, `3-Sun`, or `Net` (so long induced cycles `C_k`, `k ≥ 5`,
are additional obstructions beyond the 4 listed at `main.tex:932`). -/
theorem witness_cycleGraph5_cno_fail :
    (cycleGraph 5).Connected ∧
    ¬ IsUnitIntervalGraph (cycleGraph 5) ∧
    IsEmpty (clawGraph3 ↪g cycleGraph 5) ∧
    IsEmpty (cycleGraph 4 ↪g cycleGraph 5) ∧
    IsEmpty (threeSunGraph ↪g cycleGraph 5) ∧
    IsEmpty (netGraph ↪g cycleGraph 5) := by
  refine ⟨?_, ?_, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have h01 : (cycleGraph 5).Adj 0 1 := by decide
    have h12 : (cycleGraph 5).Adj 1 2 := by decide
    have h23 : (cycleGraph 5).Adj 2 3 := by decide
    have h34 : (cycleGraph 5).Adj 3 4 := by decide
    refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩
    have hto : ∀ x : Fin 5, (cycleGraph 5).Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
    exact (hto a).symm.trans (hto b)
  · intro hUIG
    have h25 := (tfae_isUnitIntervalGraph (cycleGraph 5)).out 2 5
    have hch := (h25.mp hUIG).1
    exact ((SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp hch) 5
      (by omega)).false Embedding.refl
  · have hdeg : (cycleGraph 5).degree (f none) = 2 := by
      have : ∀ v : Fin 5, (cycleGraph 5).degree v = 2 := by decide
      exact this (f none)
    have h3 : 3 ≤ (cycleGraph 5).degree (f none) := by
      rw [← (cycleGraph 5).card_neighborFinset_eq_degree]
      have hcard : ({f (some 0), f (some 1), f (some 2)} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
          simp [f.injective.ne (by decide : (some 0 : Option (Fin 3)) ≠ some 1),
            f.injective.ne (by decide : (some 0 : Option (Fin 3)) ≠ some 2)]),
          Finset.card_pair (f.injective.ne (by decide : (some 1 : Option (Fin 3)) ≠ some 2))]
      calc 3 = ({f (some 0), f (some 1), f (some 2)} : Finset (Fin 5)).card := hcard.symm
        _ ≤ ((cycleGraph 5).neighborFinset (f none)).card := by
          refine Finset.card_le_card fun w hw ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ((cycleGraph 5).mem_neighborFinset _ _).mpr (f.map_adj_iff.mpr (by decide))
          · exact ((cycleGraph 5).mem_neighborFinset _ _).mpr (f.map_adj_iff.mpr (by decide))
          · exact ((cycleGraph 5).mem_neighborFinset _ _).mpr (f.map_adj_iff.mpr (by decide))
    omega
  · have h01 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 0 1)
    have h12 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 1 2)
    have h23 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 2 3)
    have h30 := f.map_adj_iff.mpr (by decide : (cycleGraph 4).Adj 3 0)
    have hne02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have hne13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have hno : ∀ a0 a1 a2 a3 : Fin 5,
        (cycleGraph 5).Adj a0 a1 → (cycleGraph 5).Adj a1 a2 →
        (cycleGraph 5).Adj a2 a3 → (cycleGraph 5).Adj a3 a0 →
        a0 ≠ a2 → a1 ≠ a3 → False := by decide
    exact hno (f 0) (f 1) (f 2) (f 3) h01 h12 h23 h30 hne02 hne13
  · exact absurd (Fintype.card_le_of_injective f f.injective) (by decide)
  · exact absurd (Fintype.card_le_of_injective f f.injective) (by decide)

end AlgorithmFourAndLinearCertification

section Counterexamples

/-- 6-vertex connected prime UIG counterexample refuting **Lemma `\ref{inv}`** (`main.tex:880-902,
1492`) for `minDFS`: unit-interval positions `![0, 2/5, 4/5, 6/5, 17/10, 13/5]`, edges
`0~{1,2}, 1~{0,2,3}, 2~{0,1,3,4}, 3~{1,2,4}, 4~{2,3,5}, 5~{4}`, degrees `[2, 3, 4, 3, 3, 1]`. -/
@[expose] def uigMinDFSCounterexampleAdj (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 | 0, 2 | 2, 0 => true
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 => true
  | 2, 3 | 3, 2 | 2, 4 | 4, 2 => true
  | 3, 4 | 4, 3 | 4, 5 | 5, 4 => true
  | _, _ => false

/-- The 6-vertex connected prime unit interval graph defined by `uigMinDFSCounterexampleAdj`,
refuting **Lemma `\ref{inv}`** (`main.tex:880-902, 1492`) for `minDFS`. -/
@[expose] def uigMinDFSCounterexample : SimpleGraph (Fin 6) where
  Adj u v := uigMinDFSCounterexampleAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelUigMinDFSCounterexample : DecidableRel uigMinDFSCounterexample.Adj :=
  fun u v ↦ by change Decidable (uigMinDFSCounterexampleAdj u v = true); infer_instance

private lemma uigMinDFSCounterexample_pos_spec :
    let pos : Fin 6 → ℝ := ![0, (2 : ℝ) / 5, (4 : ℝ) / 5, (6 : ℝ) / 5, (17 : ℝ) / 10, (13 : ℝ) / 5]
    (∀ u v : Fin 6, u ≠ v → (uigMinDFSCounterexample.Adj u v ↔ |pos u - pos v| ≤ 1)) ∧
    ∀ v : Fin 6, pos 0 ≤ pos v := by
  intro pos
  refine ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · fin_cases u <;> fin_cases v
    all_goals first
      | exact (huv rfl).elim
      | (simp only [uigMinDFSCounterexample, uigMinDFSCounterexampleAdj, pos]; norm_num)
  · fin_cases v <;> simp only [pos] <;> norm_num

theorem uigMinDFSCounterexample_isUIG_and_anchor :
    uigMinDFSCounterexample.Connected ∧
    IsUnitIntervalGraph uigMinDFSCounterexample ∧
    IsAnchor uigMinDFSCounterexample 0 := by
  obtain ⟨hpos, hmin⟩ := uigMinDFSCounterexample_pos_spec
  refine ⟨?_, isUnitIntervalGraph_iff_isIndifferenceGraph.mpr (isIndifferenceGraph_iff.mpr ⟨_,
    hpos⟩),
    isAnchor_iff.mpr ⟨_, hpos, hmin⟩⟩
  have h01 : uigMinDFSCounterexample.Adj 0 1 := by decide
  have h12 : uigMinDFSCounterexample.Adj 1 2 := by decide
  have h23 : uigMinDFSCounterexample.Adj 2 3 := by decide
  have h34 : uigMinDFSCounterexample.Adj 3 4 := by decide
  have h45 : uigMinDFSCounterexample.Adj 4 5 := by decide
  refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩
  have hto : ∀ x : Fin 6, uigMinDFSCounterexample.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    · exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
    · exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable).trans
        h45.reachable
  exact (hto a).symm.trans (hto b)

/-- **Counterexample (strong universal form)** refuting **Lemma `\ref{inv}`** (`main.tex:880-902,
1492`) for `minDFS`: on the 6-vertex connected UIG `uigMinDFSCounterexample`, EVERY `minDFS`
ordering starting at the left anchor `0` visits `(0, 1, 3, 4, 5, 2)`, violating Invariant
`\ref{maininv}` at step `3` (`Eli(3) = {2, 5}`, `2 ≁ 5`), Indifference, and Left-Right. -/
theorem forall_minDFS_from_anchor_zero_violates (σ : Fin (Fintype.card (Fin 6)) ≃ Fin 6)
    (hσ : IsMinDFSOrderingFrom uigMinDFSCounterexample 0 σ) :
    ¬ SatisfiesMainInvariant uigMinDFSCounterexample σ ∧
    ¬ IsIndifferenceOrdering uigMinDFSCounterexample σ ∧
    ¬ IsLeftRightOrdering uigMinDFSCounterexample σ := by
  obtain ⟨π, hπ, rfl⟩ := isMinDFSOrderingFrom_iff.mp hσ
  let e6 : Fin 6 ≃ Fin (Fintype.card (Fin 6)) := finCongr (Fintype.card_fin 6).symm
  have he6_val : ∀ k : Fin 6, (e6 k).val = k.val := fun _ ↦ rfl
  have hdeg1 : uigMinDFSCounterexample.degree 1 = 3 := by decide
  have hdeg2 : uigMinDFSCounterexample.degree 2 = 4 := by decide
  have hdeg3 : uigMinDFSCounterexample.degree 3 = 3 := by decide
  have hdeg4 : uigMinDFSCounterexample.degree 4 = 3 := by decide
  have hlt_12 : π.symm 1 < π.symm 2 := by
    by_contra hge; push Not at hge
    have h := hπ.mono hge
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hdeg2, hdeg1] at h; omega
  have hlt_32 : π.symm 3 < π.symm 2 := by
    by_contra hge; push Not at hge
    have h := hπ.mono hge
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hdeg2, hdeg3] at h; omega
  have hlt_42 : π.symm 4 < π.symm 2 := by
    by_contra hge; push Not at hge
    have h := hπ.mono hge
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hdeg2, hdeg4] at h; omega
  set τ := dfsFromEquiv uigMinDFSCounterexample π 0
  have h0 : τ (e6 0) = 0 := dfsFromEquiv_zero uigMinDFSCounterexample π 0 (by decide)
  have h0_symm : τ.symm 0 = e6 0 := by simpa [h0] using Equiv.symm_apply_apply τ (e6 0)
  have hnbr0 : ∀ x : Fin 6, uigMinDFSCounterexample.Adj 0 x → x = 1 ∨ x = 2 := by decide
  have hnbr1 : ∀ x : Fin 6, uigMinDFSCounterexample.Adj 1 x → x ≠ 0 → x = 2 ∨ x = 3 := by decide
  have hnbr3 : ∀ x : Fin 6, uigMinDFSCounterexample.Adj 3 x → x ≠ 1 → x = 2 ∨ x = 4 := by decide
  have hpos_of_ne0 : ∀ v : Fin 6, v ≠ 0 → e6 0 < τ.symm v := fun v hv ↦
    lt_of_le_of_ne (Fin.le_def.mpr (by rw [he6_val]; exact Nat.zero_le _)) fun h ↦
      hv (by have h' := congrArg τ h; rw [h0, Equiv.apply_symm_apply] at h'; exact h'.symm)
  have h1 : τ (e6 1) = 1 := by
    have h_adj : uigMinDFSCounterexample.Adj 0 (τ (e6 1)) := by
      by_contra hna
      have h1_lt : e6 1 < τ.symm 1 := by
        have hpos := hpos_of_ne0 1 (by decide)
        have hne1 : τ.symm 1 ≠ e6 1 := fun h ↦ hna (by rw [← h, Equiv.apply_symm_apply]; decide)
        exact Fin.lt_def.mpr (by
          have h1' : (e6 0).val < (τ.symm 1).val := hpos
          have h2' : (τ.symm 1).val ≠ (e6 1).val := fun h ↦ hne1 (Fin.ext h)
          rw [he6_val] at h1' h2' ⊢; omega)
      obtain ⟨d, hd0, hd1, _⟩ := dfsFromEquiv_fourPoint uigMinDFSCounterexample π 0
        (show e6 0 < e6 1 by exact Fin.lt_def.mpr (by simp [he6_val])) h1_lt
        (show uigMinDFSCounterexample.Adj (τ (e6 0)) (τ (τ.symm 1)) by
          rw [h0, Equiv.apply_symm_apply]; decide)
        (show ¬ uigMinDFSCounterexample.Adj (τ (e6 0)) (τ (e6 1)) by rw [h0]; exact hna)
      have h1' : (e6 0).val < d.val := hd0
      have h2' : d.val < (e6 1).val := hd1
      rw [he6_val] at h1' h2'; omega
    rcases hnbr0 (τ (e6 1)) h_adj with h | h
    · exact h
    · exfalso
      have h1_gt1 : e6 1 < τ.symm 1 := by
        have hpos := hpos_of_ne0 1 (by decide)
        have hne1 : τ.symm 1 ≠ e6 1 := fun e ↦ by
          have := congrArg τ e; rw [Equiv.apply_symm_apply,
            h] at this; exact absurd this (by decide)
        exact Fin.lt_def.mpr (by
          have h1' : (e6 0).val < (τ.symm 1).val := hpos
          have h2' : (τ.symm 1).val ≠ (e6 1).val := fun e ↦ hne1 (Fin.ext e)
          rw [he6_val] at h1' h2' ⊢; omega)
      have hpri := dfsFromEquiv_parent_priority uigMinDFSCounterexample π 0 (b := e6 0) (i := e6 1)
        (j := τ.symm 1) (Fin.lt_def.mpr (by simp [he6_val]))
        (show uigMinDFSCounterexample.Adj (τ (e6 0)) (τ (e6 1)) by rw [h0, h]; decide)
        (fun d hd0 hd1 ↦ by
          have h1' : (e6 0).val < d.val := hd0; have h2' : d.val < (e6 1).val := hd1
          rw [he6_val] at h1' h2'; omega)
        h1_gt1 (show uigMinDFSCounterexample.Adj (τ (e6 0)) (τ (τ.symm 1)) by
          rw [h0, Equiv.apply_symm_apply]; decide)
      change π.symm (τ (e6 1)) ≤ π.symm (τ (τ.symm 1)) at hpri
      rw [h, Equiv.apply_symm_apply] at hpri
      exact not_lt_of_ge hpri hlt_12
  have h2 : τ (e6 2) = 3 := by
    have h3_gt1 : e6 1 < τ.symm 3 := by
      have hpos := hpos_of_ne0 3 (by decide)
      have hne1 : τ.symm 3 ≠ e6 1 := fun e ↦ by
        have := congrArg τ e; rw [Equiv.apply_symm_apply, h1] at this; exact absurd this (by decide)
      exact Fin.lt_def.mpr (by
        have h1' : (e6 0).val < (τ.symm 3).val := hpos
        have h2' : (τ.symm 3).val ≠ (e6 1).val := fun e ↦ hne1 (Fin.ext e)
        rw [he6_val] at h1' h2' ⊢; omega)
    have h_adj1 : uigMinDFSCounterexample.Adj 1 (τ (e6 2)) := by
      by_contra hna
      have h2_lt3 : e6 2 < τ.symm 3 := by
        have hne2 : τ.symm 3 ≠ e6 2 := fun e ↦ hna (by rw [← e, Equiv.apply_symm_apply]; decide)
        exact Fin.lt_def.mpr (by
          have h1' : (e6 1).val < (τ.symm 3).val := h3_gt1
          have h2' : (τ.symm 3).val ≠ (e6 2).val := fun e ↦ hne2 (Fin.ext e)
          rw [he6_val] at h1' h2' ⊢; omega)
      obtain ⟨d, hd1, hd2, _⟩ := dfsFromEquiv_fourPoint uigMinDFSCounterexample π 0
        (Fin.lt_def.mpr (by simp [he6_val]) : e6 1 < e6 2) h2_lt3
        (show uigMinDFSCounterexample.Adj (τ (e6 1)) (τ (τ.symm 3)) by
          rw [h1, Equiv.apply_symm_apply]; decide)
        (show ¬ uigMinDFSCounterexample.Adj (τ (e6 1)) (τ (e6 2)) by rw [h1]; exact hna)
      have h1' : (e6 1).val < d.val := hd1; have h2' : d.val < (e6 2).val := hd2
      rw [he6_val] at h1' h2'; omega
    have hne20 : τ (e6 2) ≠ 0 := fun e ↦ absurd (e6.injective (τ.injective (e.trans h0.symm)))
      (by decide)
    rcases hnbr1 (τ (e6 2)) h_adj1 hne20 with h | h
    · exfalso
      have h3_gt2 : e6 2 < τ.symm 3 := by
        have hne2 : τ.symm 3 ≠ e6 2 := fun e ↦ by
          have := congrArg τ e; rw [Equiv.apply_symm_apply,
            h] at this; exact absurd this (by decide)
        exact Fin.lt_def.mpr (by
          have h1' : (e6 1).val < (τ.symm 3).val := h3_gt1
          have h2' : (τ.symm 3).val ≠ (e6 2).val := fun e ↦ hne2 (Fin.ext e)
          rw [he6_val] at h1' h2' ⊢; omega)
      have hpri := dfsFromEquiv_parent_priority uigMinDFSCounterexample π 0 (b := e6 1) (i := e6 2)
        (j := τ.symm 3) (Fin.lt_def.mpr (by simp [he6_val]))
        (show uigMinDFSCounterexample.Adj (τ (e6 1)) (τ (e6 2)) by rw [h1, h]; decide)
        (fun d hd1 hd2 ↦ by
          have h1' : (e6 1).val < d.val := hd1; have h2' : d.val < (e6 2).val := hd2
          rw [he6_val] at h1' h2'; omega)
        h3_gt2 (show uigMinDFSCounterexample.Adj (τ (e6 1)) (τ (τ.symm 3)) by
          rw [h1, Equiv.apply_symm_apply]; decide)
      change π.symm (τ (e6 2)) ≤ π.symm (τ (τ.symm 3)) at hpri
      rw [h, Equiv.apply_symm_apply] at hpri
      exact not_lt_of_ge hpri hlt_32
    · exact h
  have h3 : τ (e6 3) = 4 := by
    have h4_gt2 : e6 2 < τ.symm 4 := by
      have hpos := hpos_of_ne0 4 (by decide)
      have hne1 : τ.symm 4 ≠ e6 1 := fun e ↦ by
        have := congrArg τ e; rw [Equiv.apply_symm_apply, h1] at this; exact absurd this (by decide)
      have hne2 : τ.symm 4 ≠ e6 2 := fun e ↦ by
        have := congrArg τ e; rw [Equiv.apply_symm_apply, h2] at this; exact absurd this (by decide)
      exact Fin.lt_def.mpr (by
        have h0' : (e6 0).val < (τ.symm 4).val := hpos
        have h1' : (τ.symm 4).val ≠ (e6 1).val := fun e ↦ hne1 (Fin.ext e)
        have h2' : (τ.symm 4).val ≠ (e6 2).val := fun e ↦ hne2 (Fin.ext e)
        rw [he6_val] at h0' h1' h2' ⊢; omega)
    have h_adj3 : uigMinDFSCounterexample.Adj 3 (τ (e6 3)) := by
      by_contra hna
      have h3_lt4 : e6 3 < τ.symm 4 := by
        have hne3 : τ.symm 4 ≠ e6 3 := fun e ↦ hna (by rw [← e, Equiv.apply_symm_apply]; decide)
        exact Fin.lt_def.mpr (by
          have h1' : (e6 2).val < (τ.symm 4).val := h4_gt2
          have h2' : (τ.symm 4).val ≠ (e6 3).val := fun e ↦ hne3 (Fin.ext e)
          rw [he6_val] at h1' h2' ⊢; omega)
      obtain ⟨d, hd2, hd3, _⟩ := dfsFromEquiv_fourPoint uigMinDFSCounterexample π 0
        (Fin.lt_def.mpr (by simp [he6_val]) : e6 2 < e6 3) h3_lt4
        (show uigMinDFSCounterexample.Adj (τ (e6 2)) (τ (τ.symm 4)) by
          rw [h2, Equiv.apply_symm_apply]; decide)
        (show ¬ uigMinDFSCounterexample.Adj (τ (e6 2)) (τ (e6 3)) by rw [h2]; exact hna)
      have h1' : (e6 2).val < d.val := hd2; have h2' : d.val < (e6 3).val := hd3
      rw [he6_val] at h1' h2'; omega
    have hne31 : τ (e6 3) ≠ 1 := fun e ↦ absurd (e6.injective (τ.injective (e.trans h1.symm)))
      (by decide)
    rcases hnbr3 (τ (e6 3)) h_adj3 hne31 with h | h
    · exfalso
      have h4_gt3 : e6 3 < τ.symm 4 := by
        have hne3 : τ.symm 4 ≠ e6 3 := fun e ↦ by
          have := congrArg τ e; rw [Equiv.apply_symm_apply,
            h] at this; exact absurd this (by decide)
        exact Fin.lt_def.mpr (by
          have h1' : (e6 2).val < (τ.symm 4).val := h4_gt2
          have h2' : (τ.symm 4).val ≠ (e6 3).val := fun e ↦ hne3 (Fin.ext e)
          rw [he6_val] at h1' h2' ⊢; omega)
      have hpri := dfsFromEquiv_parent_priority uigMinDFSCounterexample π 0 (b := e6 2) (i := e6 3)
        (j := τ.symm 4) (Fin.lt_def.mpr (by simp [he6_val]))
        (show uigMinDFSCounterexample.Adj (τ (e6 2)) (τ (e6 3)) by rw [h2, h]; decide)
        (fun d hd2 hd3 ↦ by
          have h1' : (e6 2).val < d.val := hd2; have h2' : d.val < (e6 3).val := hd3
          rw [he6_val] at h1' h2'; omega)
        h4_gt3 (show uigMinDFSCounterexample.Adj (τ (e6 2)) (τ (τ.symm 4)) by
          rw [h2, Equiv.apply_symm_apply]; decide)
      change π.symm (τ (e6 3)) ≤ π.symm (τ (τ.symm 4)) at hpri
      rw [h, Equiv.apply_symm_apply] at hpri
      exact not_lt_of_ge hpri hlt_42
    · exact h
  have hgt3 : ∀ v : Fin 6, v ≠ 0 → v ≠ 1 → v ≠ 3 → v ≠ 4 → e6 3 < τ.symm v := by
    intro v hv0 hv1 hv3 hv4
    have hpos := hpos_of_ne0 v hv0
    have hne1 : τ.symm v ≠ e6 1 := fun e ↦ hv1 (by
      have := congrArg τ e; rw [Equiv.apply_symm_apply, h1] at this; exact this)
    have hne2 : τ.symm v ≠ e6 2 := fun e ↦ hv3 (by
      have := congrArg τ e; rw [Equiv.apply_symm_apply, h2] at this; exact this)
    have hne3 : τ.symm v ≠ e6 3 := fun e ↦ hv4 (by
      have := congrArg τ e; rw [Equiv.apply_symm_apply, h3] at this; exact this)
    exact Fin.lt_def.mpr (by
      have h0' : (e6 0).val < (τ.symm v).val := hpos
      have h1' : (τ.symm v).val ≠ (e6 1).val := fun e ↦ hne1 (Fin.ext e)
      have h2' : (τ.symm v).val ≠ (e6 2).val := fun e ↦ hne2 (Fin.ext e)
      have h3' : (τ.symm v).val ≠ (e6 3).val := fun e ↦ hne3 (Fin.ext e)
      rw [he6_val] at h0' h1' h2' h3' ⊢; omega)
  have h2_gt3 : e6 3 < τ.symm 2 := hgt3 2 (by decide) (by decide) (by decide) (by decide)
  have h5_gt3 : e6 3 < τ.symm 5 := hgt3 5 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro hinv
    have h2_eli : (2 : Fin 6) ∈ eligibleSet uigMinDFSCounterexample τ (e6 3) :=
      mem_eligibleSet_iff.mpr ⟨h2_gt3, e6 0, Fin.le_def.mpr (by simp [he6_val]),
        by rw [h0]; decide⟩
    have h5_eli : (5 : Fin 6) ∈ eligibleSet uigMinDFSCounterexample τ (e6 3) :=
      mem_eligibleSet_iff.mpr ⟨h5_gt3, e6 3, le_rfl, by rw [h3]; decide⟩
    have hcl := satisfiesMainInvariant_iff.mp hinv (e6 3)
    have h25 := hcl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h2_eli))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h5_eli)) (by decide : (2 : Fin 6) ≠ 5)
    exact absurd h25 (by decide)
  · intro hind
    have h4_idx : τ.symm 4 = e6 3 := by simpa [h3] using Equiv.symm_apply_apply τ (e6 3)
    rcases (isIndifferenceOrdering_iff.mp hind) (a := (0 : Fin 6)) (b := (2 : Fin 6))
        (c := (4 : Fin 6)) (by decide) (by decide) (by decide) (by decide) with
      ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h4_idx] at h2'; exact not_lt_of_gt h2_gt3 h2'
    · rw [h0_symm] at h2'
      exact not_lt_of_gt h2_gt3
        (lt_trans h2' (Fin.lt_def.mpr (by simp [he6_val])))
  · intro hLR
    have h02 : uigMinDFSCounterexample.Adj (τ (e6 0)) (τ (τ.symm 2)) := by
      rw [h0, Equiv.apply_symm_apply]; decide
    have h04 := ((isLeftRightOrdering_iff.mp hLR)
      (Fin.lt_def.mpr (by simp [he6_val]) : e6 0 < e6 3) h2_gt3 h02).1
    rw [h0, h3] at h04
    exact absurd h04 (by decide)

/-- **Counterexample (existential form)** refuting **Lemma `\ref{inv}`** (`main.tex:880-902,
1492`) for `minDFS`. -/
theorem not_mainInvariant_minDFS_from_anchor :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (r : Fin 6),
      G.Connected ∧ IsUnitIntervalGraph G ∧ IsAnchor G r ∧
      ∃ σ : Fin (Fintype.card (Fin 6)) ≃ Fin 6,
        IsMinDFSOrderingFrom G r σ ∧
        ¬ SatisfiesMainInvariant G σ ∧
        ¬ IsIndifferenceOrdering G σ ∧
        ¬ IsLeftRightOrdering G σ := by
  obtain ⟨hconn, hUIG, hanc⟩ := uigMinDFSCounterexample_isUIG_and_anchor
  obtain ⟨π, hπ⟩ := exists_isNonDecreasingDegree uigMinDFSCounterexample
  let σ := dfsFromEquiv uigMinDFSCounterexample π 0
  have hσ : IsMinDFSOrderingFrom uigMinDFSCounterexample 0 σ :=
    isMinDFSOrderingFrom_iff.mpr ⟨π, hπ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := forall_minDFS_from_anchor_zero_violates σ hσ
  exact ⟨uigMinDFSCounterexample, inferInstance, 0, hconn, hUIG, hanc, σ, hσ, h1, h2, h3⟩

/-- 9-vertex connected UIG counterexample refuting the unanchored **Corollary**
(`main.tex:936-938`): positions `![60/100, 66/100, 72/100, 123/100, 181/100, 209/100, 249/100,
288/100, 296/100]`, degrees `[3, 3, 3, 5, 3, 5, 4, 3, 3]`. Starting unanchored `minBFS` at
minimum-degree vertex `4` visits `(4, 6, 3, 5, 7, 8, 0, 1, 2)`, where `5` has earlier non-adjacent
neighbors `6` and `3`. -/
@[expose] def uigUnanchoredMinBFSAdj (u v : Fin 9) : Bool :=
  let p : Fin 9 → ℤ := ![60, 66, 72, 123, 181, 209, 249, 288, 296]
  decide (u ≠ v ∧ |p u - p v| ≤ 100)

/-- The 9-vertex connected unit interval graph defined by `uigUnanchoredMinBFSAdj`, refuting the
unanchored **Corollary (`main.tex:936-938`)**. -/
@[expose] def uigUnanchoredMinBFSGraph : SimpleGraph (Fin 9) where
  Adj u v := uigUnanchoredMinBFSAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelUigUnanchoredMinBFSGraph :
    DecidableRel uigUnanchoredMinBFSGraph.Adj := fun u v ↦ by
  change Decidable (uigUnanchoredMinBFSAdj u v = true); infer_instance

/-- **Counterexample** refuting the unanchored **Corollary (`main.tex:936-938`)**: a general
unanchored `minBFS` ordering (starting at a minimum-degree vertex that is not an anchor) of a
connected UIG need NOT be a simplicial elimination ordering. -/
theorem not_simplicialEliminationOrdering_unanchored_minBFS :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj),
      G.Connected ∧ IsUnitIntervalGraph G ∧
      ∃ σ : Fin (Fintype.card (Fin 9)) ≃ Fin 9,
        IsMinBFSOrdering G σ ∧ ¬ IsSimplicialEliminationOrdering G σ := by
  let G := uigUnanchoredMinBFSGraph
  have hconn : G.Connected := by
    have h03 : G.Adj 0 3 := by decide
    have h13 : G.Adj 1 3 := by decide
    have h23 : G.Adj 2 3 := by decide
    have h34 : G.Adj 3 4 := by decide
    have h45 : G.Adj 4 5 := by decide
    have h56 : G.Adj 5 6 := by decide
    have h67 : G.Adj 6 7 := by decide
    have h68 : G.Adj 6 8 := by decide
    refine (SimpleGraph.connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨4⟩⟩
    have hto : ∀ x : Fin 9, G.Reachable 4 x := fun x ↦ by
      fin_cases x
      · exact h34.symm.reachable.trans h03.symm.reachable
      · exact h34.symm.reachable.trans h13.symm.reachable
      · exact h34.symm.reachable.trans h23.symm.reachable
      · exact h34.symm.reachable
      · exact Reachable.rfl
      · exact h45.reachable
      · exact h45.reachable.trans h56.reachable
      · exact (h45.reachable.trans h56.reachable).trans h67.reachable
      · exact (h45.reachable.trans h56.reachable).trans h68.reachable
    exact (hto a).symm.trans (hto b)
  have hUIG : IsUnitIntervalGraph G := by
    rw [isUnitIntervalGraph_iff_isIndifferenceGraph, isIndifferenceGraph_iff]
    let pos : Fin 9 → ℝ :=
      ![(60 : ℝ) / 100, 66 / 100, 72 / 100, 123 / 100, 181 / 100, 209 / 100, 249 / 100,
        288 / 100, 296 / 100]
    refine ⟨pos, fun u v huv ↦ ?_⟩
    fin_cases u <;> fin_cases v
    all_goals first
      | exact (huv rfl).elim
      | (simp only [G, uigUnanchoredMinBFSGraph, uigUnanchoredMinBFSAdj, pos]; norm_num)
  let e9 : Fin 9 ≃ Fin (Fintype.card (Fin 9)) := finCongr (Fintype.card_fin 9).symm
  let πFun : Fin 9 → Fin 9 := ![4, 0, 1, 2, 7, 8, 6, 3, 5]
  let πInv : Fin 9 → Fin 9 := ![1, 2, 3, 7, 0, 8, 6, 4, 5]
  let π : Fin (Fintype.card (Fin 9)) ≃ Fin 9 :=
    { toFun := fun i ↦ πFun (e9.symm i)
      invFun := fun v ↦ e9 (πInv v)
      left_inv := fun i ↦ by
        have h : ∀ k : Fin 9, πInv (πFun k) = k := by decide
        simp [h]
      right_inv := by decide }
  have hdegG : ∀ v : Fin 9, G.degree v =
      match v.val with
      | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 5 | 4 => 3 | 5 => 5 | 6 => 4 | 7 => 3 | _ => 3 := by
    decide
  have hπ : IsNonDecreasingDegree G π := by
    rw [isNonDecreasingDegree_iff]
    intro i j hij
    have hij' : e9.symm i ≤ e9.symm j := hij
    have hcheck : ∀ a b : Fin 9, a ≤ b → G.degree (πFun a) ≤ G.degree (πFun b) := by
      intro a b hab
      rw [hdegG (πFun a), hdegG (πFun b)]
      revert a b hab; decide
    exact hcheck (e9.symm i) (e9.symm j) hij'
  set σ := bfsEquiv G π
  refine ⟨G, inferInstance, hconn, hUIG, σ, isMinBFSOrdering_iff.mpr ⟨π, hπ, rfl⟩, ?_⟩
  have hσ0 : σ (e9 0) = 4 := by
    have hroot := bfsEquiv_root_priority G π (i := e9 0) (j := σ.symm 4)
      (Fin.le_def.mpr (Nat.zero_le _))
      (fun d hd ↦ by change d.val < 0 at hd; omega)
    change π.symm (σ (e9 0)) ≤ π.symm (σ (σ.symm 4)) at hroot
    rw [Equiv.apply_symm_apply] at hroot
    have hle : (π.symm (σ (e9 0))).val ≤ (e9 0).val := hroot
    have heq : π.symm (σ (e9 0)) = π.symm 4 := Fin.ext (by
      change (π.symm (σ (e9 0))).val = (e9 0).val
      have h0v : (e9 0).val = 0 := rfl
      omega)
    exact π.symm.injective heq
  have hlt_0 : ∀ v : Fin 9, v ≠ 4 → e9 0 < σ.symm v := fun v hv ↦
    lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _)) fun h ↦
      hv (by have h' := congrArg σ h; rw [hσ0, Equiv.apply_symm_apply] at h'; exact h'.symm)
  have htie_lt : ∀ u v : Fin 9, G.Adj 4 u → G.Adj 4 v → π.symm u < π.symm v →
      σ.symm u < σ.symm v := by
    intro u v h4u h4v hπuv
    by_contra hge; push Not at hge
    have hvu : σ.symm v < σ.symm u := lt_of_le_of_ne hge (σ.symm.injective.ne
      (fun h ↦ lt_irrefl _ (h ▸ hπuv)))
    have hpri := bfsEquiv_tiebreak G π (hlt_0 v h4v.ne.symm) hvu
      (show G.Adj (σ (e9 0)) (σ (σ.symm v)) by rw [hσ0, Equiv.apply_symm_apply]; exact h4v)
      (show G.Adj (σ (e9 0)) (σ (σ.symm u)) by rw [hσ0, Equiv.apply_symm_apply]; exact h4u)
      (fun d hd ↦ by change d.val < 0 at hd; omega)
      (fun d hd ↦ by change d.val < 0 at hd; omega)
    change π.symm (σ (σ.symm v)) < π.symm (σ (σ.symm u)) at hpri
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hpri
    exact lt_asymm hπuv hpri
  have h6_lt_5 : σ.symm 6 < σ.symm 5 :=
    htie_lt 6 5 (by decide) (by decide) (Fin.lt_def.mpr (by decide))
  have h3_lt_5 : σ.symm 3 < σ.symm 5 :=
    htie_lt 3 5 (by decide) (by decide) (Fin.lt_def.mpr (by decide))
  intro hSEO
  have h63 := isSimplicialEliminationOrdering_iff.mp hSEO h6_lt_5 h3_lt_5
    (σ.symm.injective.ne (by decide))
    (show G.Adj (σ (σ.symm 6)) (σ (σ.symm 5)) by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; decide)
    (show G.Adj (σ (σ.symm 3)) (σ (σ.symm 5)) by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; decide)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h63
  exact absurd h63 (by decide)

end Counterexamples

end Papers.arxiv_2605_02387
