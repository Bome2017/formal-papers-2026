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

public import Papers.arxiv_2602_01262.TreeOps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimizer Families $TT^*_{\mathrm{opt}}(k)$, Forward Soundness, and Realizations

Subsection 4.2 and Section 4 realizations of Milan Bašić, *Trees
with maximum $\sigma$-irregularity under a prescribed maximum degree 6* (`arXiv:2602.01262`):
the derived minimizing families (`InTT6Opt`, `InTT6OptExt`, `InTT5Opt`, `InTT2Opt`, `InTT4Opt`,
`InTT3iOpt`, `tt3iiGraph`, `InTT3iiOpt`), forward soundness (Lemmas 4.8–4.13), and `Fin n`
realizations for Theorems 4.1–4.6 under standard Lean axioms.

## Source correspondence & errata

* Lemmas 4.8–4.13 (`\label{lem:TT6opt-delta6}`–`\label{lem:TT3iiopt-delta6}`).
* Lemma 4.8 (`arXiv:2602.01262v1`): $3 \le i \le 2k - 1$ is empty at $k = 1$ ($n = 12$);
  `InTT6OptExt` extends odd $i$ to $1 \le i \le 2k - 1$.
* Theorem 4.6(ii) / Lemma 4.13 (`arXiv:2602.01262v1`): $3 \le i < j \le 2k - 1$ is empty at
  $k = 2$ ($n = 15$); `InTT3iiOpt k` is nonempty iff $k \ge 3$ ($n \ge 21$).
-/

public section

open scoped Finset Papers.arxiv_2602_01262
open SimpleGraph

namespace Papers.arxiv_2602_01262

/-! ### 3. Derived Subsection 4.2 Families (`InTT*Opt`) and Forward Soundness -/

section Families
variable {V W : Type*}

private def GoodSixTree [Fintype V] (c : ℚ) (T : SimpleGraph V) [DecidableRel T.Adj] : Prop :=
  IsMaxDegSixTree T ∧ penalty T = c ∧ T.degreeCount 3 = 0 ∧
    ∀ x y : V, T.Adj x y → T.degree x = 6 ∨ T.degree y = 6

private theorem goodSixTree_tt1Opt {k : ℕ} (hk : 1 ≤ k) : GoodSixTree 0 (tt1Opt k) :=
  ⟨isMaxDegSixTree_tt1Opt hk, penalty_tt1Opt hk, degreeCount_three_tt1Opt hk,
    fun _ _ ↦ adj_deg_six_tt1Opt hk⟩

private theorem iso_goodSixTree [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {c : ℚ} (hH : GoodSixTree c H) :
    GoodSixTree c G :=
  ⟨(Iso.isMaxDegSixTree_iff e).mpr hH.1, (Iso.penalty_eq e).trans hH.2.1,
    (e.degreeCount_eq 3).trans hH.2.2.1, fun x y hxy ↦ by
      rw [← e.degree_eq x, ← e.degree_eq y]; exact hH.2.2.2 (e x) (e y) (e.map_adj_iff.mpr hxy)⟩

private theorem goodSixTree_step4_iso [Fintype V] [Fintype W] {T : SimpleGraph V}
    [DecidableRel T.Adj] {G : SimpleGraph W} [DecidableRel G.Adj] {u v : W} {c : ℚ}
    (hG : GoodSixTree c G) (hadj : G.Adj u v) (e : T ≃g subdivideAndAttachFour G u v) :
    Fintype.card V = Fintype.card W + 5 ∧ GoodSixTree (c + 10) T := by
  classical
  refine ⟨(Fintype.card_congr e.toEquiv).trans card_subdivideAndAttachFour_verts,
    iso_goodSixTree e ⟨isMaxDegSixTree_subdivideAndAttachFour hG.1 hadj,
      (penalty_subdivideAndAttachFour_of_deg_six hG.1 hadj (hG.2.2.2 u v hadj)).trans
        (hG.2.1 ▸ rfl), ?_, ?_⟩⟩
  · have h3 := hG.2.2.1
    rw [SimpleGraph.degreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h3 ⊢
    rintro ((x | ⟨⟩) | p) _ hd
    · rw [degree_subdivideAndAttachFour_inl_inl hadj x] at hd; exact h3 (Finset.mem_univ x) hd
    · rw [degree_subdivideAndAttachFour_inl_inr hadj] at hd; omega
    · rw [degree_subdivideAndAttachFour_inr] at hd; omega
  · rintro ((a | ⟨⟩) | p) ((b | ⟨⟩) | q) hxy
    · rw [subdivideAndAttachFour_adj_inl_inl, SimpleGraph.subdivideEdge_adj_inl_inl] at hxy
      rcases hG.2.2.2 a b hxy.1 with ha | hb <;>
        [left; right] <;> rw [degree_subdivideAndAttachFour_inl_inl hadj] <;> assumption
    · right; rw [degree_subdivideAndAttachFour_inl_inr hadj]
    · simp only [subdivideAndAttachFour_adj_inl_inr] at hxy; cases hxy
    · left; rw [degree_subdivideAndAttachFour_inl_inr hadj]
    · left; rw [degree_subdivideAndAttachFour_inl_inr hadj]
    · left; rw [degree_subdivideAndAttachFour_inl_inr hadj]
    · simp only [subdivideAndAttachFour_adj_inr_inl] at hxy; cases hxy
    · right; rw [degree_subdivideAndAttachFour_inl_inr hadj]
    · rw [subdivideAndAttachFour_adj_inr_inr] at hxy; exact hxy.elim

private theorem exists_fin_step4 {m n : ℕ} (hn : m + 5 = n)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (hG : IsMaxDegSixTree G) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj) (u v : Fin m),
      G.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour G u v) := by
  have hne : Nonempty (Fin m) := hG.isTree.connected.nonempty
  let u : Fin m := Classical.arbitrary (Fin m)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp
    (show 0 < #(G.neighborFinset u) by
      rw [card_neighborFinset_eq_degree]; exact (hG.degree_mem_Icc u).1)
  obtain ⟨T, inst, he⟩ := exists_iso_fin (subdivideAndAttachFour G u v)
    (by rw [card_subdivideAndAttachFour_verts, Fintype.card_fin, hn])
  exact ⟨T, inst, u, v, (G.mem_neighborFinset u v).mp hv, he⟩

private theorem stepFour_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {m : ℕ}
    {P : SimpleGraph (Fin m) → Prop} :
    (∃ (B : SimpleGraph (Fin m)) (_ : DecidableRel B.Adj) (u v : Fin m),
      P B ∧ B.Adj u v ∧ Nonempty (G ≃g subdivideAndAttachFour B u v)) ↔
    ∃ (B : SimpleGraph (Fin m)) (_ : DecidableRel B.Adj) (u v : Fin m),
      P B ∧ B.Adj u v ∧ Nonempty (H ≃g subdivideAndAttachFour B u v) :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

private theorem stepFour_univ_iff.{u, w} {A : Type u} {m : ℕ}
    (Prev₀ : SimpleGraph (Fin m) → Prop) (PrevW : ∀ {B : Type w}, SimpleGraph B → Prop)
    (hiso : ∀ {B : Type w} {G₀ : SimpleGraph (Fin m)} {GW : SimpleGraph B} (_ : G₀ ≃g GW),
      Prev₀ G₀ ↔ PrevW GW)
    (hcard : ∀ {B : Type w} [Fintype B] {GW : SimpleGraph B} [DecidableRel GW.Adj],
      PrevW GW → Fintype.card B = m) {T : SimpleGraph A} :
    (∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj) (u v : Fin m),
      Prev₀ G ∧ G.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour G u v)) ↔
    ∃ (B : Type w) (_ : Fintype B) (G : SimpleGraph B) (_ : DecidableRel G.Adj) (u v : B),
      PrevW G ∧ G.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour G u v) := by
  refine ⟨fun ⟨G, _, u, v, hG, hadj, ⟨e⟩⟩ ↦ ?_, fun ⟨B, _, G, _, u, v, hG, hadj, ⟨e⟩⟩ ↦ ?_⟩
  · classical
    let iso := SimpleGraph.Iso.map Equiv.ulift.{w}.symm G
    exact ⟨ULift.{w} (Fin m), inferInstance, _, inferInstance, iso u, iso v,
      (hiso iso).mp hG, iso.map_adj_iff.mpr hadj, ⟨e.trans (subdivideAndAttachFourCongr iso u v)⟩⟩
  · classical
    let iso := SimpleGraph.Iso.map ((Fintype.equivFin B).trans (finCongr (hcard hG))) G
    exact ⟨_, inferInstance, iso u, iso v, (hiso iso.symm).mpr hG,
      iso.map_adj_iff.mpr hadj, ⟨e.trans (subdivideAndAttachFourCongr iso u v)⟩⟩

private theorem stepFour_good [Fintype V] {m n : ℕ} {c : ℚ} {P : SimpleGraph (Fin m) → Prop}
    {T : SimpleGraph V} [DecidableRel T.Adj] (hn : m + 5 = n)
    (hgood : ∀ (B : SimpleGraph (Fin m)) [DecidableRel B.Adj], P B → GoodSixTree c B)
    (h : ∃ (B : SimpleGraph (Fin m)) (_ : DecidableRel B.Adj) (u v : Fin m),
      P B ∧ B.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour B u v)) :
    Fintype.card V = n ∧ GoodSixTree (c + 10) T := by
  rcases h with ⟨B, _, u, v, hB, hadj, ⟨e⟩⟩
  have hf := goodSixTree_step4_iso (hgood B hB) hadj e
  rw [Fintype.card_fin, hn] at hf; exact hf

private theorem stepFour_exists {m n : ℕ} {P : SimpleGraph (Fin m) → Prop} (hn : m + 5 = n)
    (hex : ∃ (B : SimpleGraph (Fin m)) (_ : DecidableRel B.Adj), P B ∧ IsMaxDegSixTree B) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj) (B : SimpleGraph (Fin m))
      (_ : DecidableRel B.Adj) (u v : Fin m),
      P B ∧ B.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour B u v) := by
  obtain ⟨B, iB, hP, hTree⟩ := hex
  obtain ⟨T, iT, u, v, hadj, he⟩ := exists_fin_step4 hn B hTree
  exact ⟨T, iT, B, iB, u, v, hP, hadj, he⟩

/-- Membership in $TT^6_{\mathrm{opt}}(k)$ (`\label{lem:TT6opt-delta6}`, $3 \le i \le 2k - 1$). -/
def InTT6Opt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (i : ℕ) (_ : 3 ≤ i ∧ i ≤ 2 * k - 1), Odd i ∧ Nonempty (T ≃g subdivideAndAttachFour (tt1Opt k)
    (tt1PathVert k i ⟨by omega, by omega⟩) (tt1PathVert k (i + 1) ⟨by omega, by omega⟩))
theorem inTT6Opt_def (k : ℕ) (T : SimpleGraph V) : InTT6Opt k T =
    ∃ (i : ℕ) (_ : 3 ≤ i ∧ i ≤ 2 * k - 1), Odd i ∧
      Nonempty (T ≃g subdivideAndAttachFour (tt1Opt k)
        (tt1PathVert k i ⟨by omega, by omega⟩) (tt1PathVert k (i + 1) ⟨by omega, by omega⟩)) := by
  rfl

/-- Extended family $TT^{6,\mathrm{ext}}_{\mathrm{opt}}(k)$ ($1 \le i \le 2k - 1$). -/
def InTT6OptExt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ 2 * k - 1), Odd i ∧ Nonempty (T ≃g subdivideAndAttachFour (tt1Opt k)
    (tt1PathVert k i ⟨by omega, by omega⟩) (tt1PathVert k (i + 1) ⟨by omega, by omega⟩))
theorem inTT6OptExt_def (k : ℕ) (T : SimpleGraph V) : InTT6OptExt k T =
    ∃ (i : ℕ) (_ : 1 ≤ i ∧ i ≤ 2 * k - 1), Odd i ∧
      Nonempty (T ≃g subdivideAndAttachFour (tt1Opt k)
        (tt1PathVert k i ⟨by omega, by omega⟩) (tt1PathVert k (i + 1) ⟨by omega, by omega⟩)) := by
  rfl

theorem Iso.inTT6Opt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT6Opt k G ↔ InTT6Opt k H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
theorem Iso.inTT6OptExt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT6OptExt k G ↔ InTT6OptExt k H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
theorem InTT6Opt.to_inTT6OptExt {k : ℕ} {T : SimpleGraph V} (h : InTT6Opt k T) :
    InTT6OptExt k T := let ⟨i, hi, hodd, ⟨e⟩⟩ := h; ⟨i, ⟨by omega, hi.2⟩, hodd, ⟨e⟩⟩
private theorem InTT6OptExt.good [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT6OptExt k T) :
    Fintype.card V = 6 * k + 6 ∧ GoodSixTree 10 T := by
  rcases h with ⟨i, hi, _, ⟨e⟩⟩
  have hf := goodSixTree_step4_iso (goodSixTree_tt1Opt hk)
    (adj_tt1Opt_tt1PathVert (k := k) (i := i) ⟨hi.1, by omega⟩) e
  rw [card_tt1Vert, zero_add] at hf; exact ⟨by omega, hf.2⟩
theorem InTT6OptExt.forward [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT6OptExt k T) :
    Fintype.card V = 6 * k + 6 ∧ IsMaxDegSixTree T ∧ penalty T = 10 :=
  let hf := h.good hk; ⟨hf.1, hf.2.1, hf.2.2.1⟩
theorem InTT6Opt.forward [Fintype V] {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT6Opt k T) :
    Fintype.card V = 6 * k + 6 ∧ IsMaxDegSixTree T ∧ penalty T = 10 :=
  h.to_inTT6OptExt.forward hk
theorem exists_inTT6OptExt_fin {k : ℕ} (hk : 1 ≤ k) :
    ∃ (T : SimpleGraph (Fin (6 * k + 6))) (_ : DecidableRel T.Adj), InTT6OptExt k T := by
  obtain ⟨T, i, he⟩ := exists_iso_fin (subdivideAndAttachFour (tt1Opt k)
    (tt1PathVert k 1 ⟨by omega, by omega⟩) (tt1PathVert k 2 ⟨by omega, by omega⟩))
    (by rw [card_subdivideAndAttachFour_verts, card_tt1Vert])
  exact ⟨T, i, 1, ⟨by omega, by omega⟩, ⟨0, rfl⟩, he⟩
theorem exists_inTT6Opt_fin_iff {k : ℕ} :
    (∃ (T : SimpleGraph (Fin (6 * k + 6))) (_ : DecidableRel T.Adj), InTT6Opt k T) ↔ 2 ≤ k := by
  refine ⟨fun ⟨_, _, i, hi, _, _⟩ ↦ by omega, fun hk ↦ ?_⟩
  obtain ⟨T, i, he⟩ := exists_iso_fin (subdivideAndAttachFour (tt1Opt k)
    (tt1PathVert k 3 ⟨by omega, by omega⟩) (tt1PathVert k 4 ⟨by omega, by omega⟩))
    (by rw [card_subdivideAndAttachFour_verts, card_tt1Vert])
  exact ⟨T, i, 3, ⟨by omega, by omega⟩, ⟨1, rfl⟩, he⟩

/-- Membership in $TT^5_{\mathrm{opt}}(k)$. -/
def InTT5Opt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (T₆ : SimpleGraph (Fin (6 * (k - 1) + 6))) (_ : DecidableRel T₆.Adj) (u v : _),
    InTT6Opt (k - 1) T₆ ∧ T₆.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₆ u v)
theorem inTT5Opt_def (k : ℕ) (T : SimpleGraph V) : InTT5Opt k T =
    ∃ (T₆ : SimpleGraph (Fin (6 * (k - 1) + 6))) (_ : DecidableRel T₆.Adj) (u v : _),
      InTT6Opt (k - 1) T₆ ∧ T₆.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₆ u v) := by rfl
theorem Iso.inTT5Opt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT5Opt k G ↔ InTT5Opt k H := stepFour_iso e
theorem inTT5Opt_iff.{w} {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V} : InTT5Opt k T ↔
    ∃ (V₆ : Type w) (_ : Fintype V₆) (T₆ : SimpleGraph V₆) (_ : DecidableRel T₆.Adj) (u v : V₆),
      InTT6Opt (k - 1) T₆ ∧ T₆.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₆ u v) :=
  stepFour_univ_iff (InTT6Opt (k - 1)) (InTT6Opt (k - 1)) (fun e ↦ Iso.inTT6Opt_iff e)
    fun h ↦ (h.forward (by omega)).1
private theorem InTT5Opt.good [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT5Opt k T) : Fintype.card V = 6 * k + 5 ∧ GoodSixTree 20 T := by
  have hf := stepFour_good (n := 6 * k + 5) (by omega)
    (fun _ _ hB ↦ (hB.to_inTT6OptExt.good (by omega)).2) h
  norm_num at hf; exact hf
theorem InTT5Opt.forward [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT5Opt k T) :
    Fintype.card V = 6 * k + 5 ∧ IsMaxDegSixTree T ∧ penalty T = 20 :=
  let hf := h.good hk; ⟨hf.1, hf.2.1, hf.2.2.1⟩
theorem exists_inTT5Opt_fin_iff {k : ℕ} :
    (∃ (T : SimpleGraph (Fin (6 * k + 5))) (_ : DecidableRel T.Adj), InTT5Opt k T) ↔ 3 ≤ k :=
  ⟨fun ⟨_, _, _, _, _, _, ⟨_, _, _, _⟩, _, _⟩ ↦ by omega, fun hk ↦
    stepFour_exists (by omega) <|
      let ⟨B, i, hB⟩ := exists_inTT6Opt_fin_iff.mpr (show 2 ≤ k - 1 by omega)
      ⟨B, i, hB, (hB.forward (by omega)).2.1⟩⟩

/-- Membership in $TT^2_{\mathrm{opt}}(k)$. -/
def InTT2Opt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (i : ℕ) (_ : 3 ≤ i ∧ i ≤ 2 * k - 1), Odd i ∧ Nonempty (T ≃g (tt1Opt k).subdivideEdge
    s(tt1PathVert k i ⟨by omega, by omega⟩, tt1PathVert k (i + 1) ⟨by omega, by omega⟩))
theorem inTT2Opt_def (k : ℕ) (T : SimpleGraph V) : InTT2Opt k T =
    ∃ (i : ℕ) (_ : 3 ≤ i ∧ i ≤ 2 * k - 1), Odd i ∧ Nonempty (T ≃g (tt1Opt k).subdivideEdge
      s(tt1PathVert k i ⟨by omega, by omega⟩, tt1PathVert k (i + 1) ⟨by omega, by omega⟩)) := by
  rfl
theorem Iso.inTT2Opt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT2Opt k G ↔ InTT2Opt k H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
theorem InTT2Opt.forward [Fintype V] {k : ℕ} (hk : 2 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT2Opt k T) :
    Fintype.card V = 6 * k + 2 ∧ IsMaxDegSixTree T ∧ penalty T = 22 := by
  rcases h with ⟨i, hi, hodd, ⟨e⟩⟩; have hk1 : 1 ≤ k := by omega
  have hadj := adj_tt1Opt_tt1PathVert (k := k) (i := i) ⟨by omega, by omega⟩
  have hdu := degree_tt1PathVert_odd_internal hk1 ⟨by omega, by omega⟩ hodd hi.1 hi.2
  have hdv : (tt1Opt k).degree (tt1PathVert k (i + 1) ⟨by omega, by omega⟩) = 6 := by
    rcases hodd with ⟨r, rfl⟩; exact degree_tt1PathVert_even hk1 _ ⟨r + 1, by omega⟩
  have hS := isMaxDegSixTree_subdivideEdge (isMaxDegSixTree_tt1Opt hk1) hadj
  refine ⟨(Fintype.card_congr e.toEquiv).trans
      (by rw [Fintype.card_sum, Fintype.card_unit, card_tt1Vert]),
    (Iso.isMaxDegSixTree_iff e).mpr hS, (Iso.penalty_eq e).trans ?_⟩
  rw [penalty_subdivideEdge_of_deg_two_six (isMaxDegSixTree_tt1Opt hk1) hadj (Or.inl ⟨hdu, hdv⟩),
    penalty_tt1Opt hk1, zero_add]
theorem exists_inTT2Opt_fin_iff {k : ℕ} :
    (∃ (T : SimpleGraph (Fin (6 * k + 2))) (_ : DecidableRel T.Adj), InTT2Opt k T) ↔ 2 ≤ k := by
  refine ⟨fun ⟨_, _, i, hi, _, _⟩ ↦ by omega, fun hk ↦ ?_⟩
  obtain ⟨T, i, he⟩ := exists_iso_fin ((tt1Opt k).subdivideEdge
    s(tt1PathVert k 3 ⟨by omega, by omega⟩, tt1PathVert k 4 ⟨by omega, by omega⟩))
    (by rw [Fintype.card_sum, Fintype.card_unit, card_tt1Vert])
  exact ⟨T, i, 3, ⟨by omega, by omega⟩, ⟨1, rfl⟩, he⟩

/-- Membership in $TT^4_{\mathrm{opt}}(k)$. -/
def InTT4Opt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (T₅ : SimpleGraph (Fin (6 * (k - 1) + 5))) (_ : DecidableRel T₅.Adj) (u v : _),
    InTT5Opt (k - 1) T₅ ∧ T₅.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₅ u v)
theorem inTT4Opt_def (k : ℕ) (T : SimpleGraph V) : InTT4Opt k T =
    ∃ (T₅ : SimpleGraph (Fin (6 * (k - 1) + 5))) (_ : DecidableRel T₅.Adj) (u v : _),
      InTT5Opt (k - 1) T₅ ∧ T₅.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₅ u v) := by rfl
theorem Iso.inTT4Opt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT4Opt k G ↔ InTT4Opt k H := stepFour_iso e
theorem inTT4Opt_iff.{w} {k : ℕ} (hk : 3 ≤ k) {T : SimpleGraph V} : InTT4Opt k T ↔
    ∃ (V₅ : Type w) (_ : Fintype V₅) (T₅ : SimpleGraph V₅) (_ : DecidableRel T₅.Adj) (u v : V₅),
      InTT5Opt (k - 1) T₅ ∧ T₅.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₅ u v) :=
  stepFour_univ_iff (InTT5Opt (k - 1)) (InTT5Opt (k - 1)) (fun e ↦ Iso.inTT5Opt_iff e)
    fun h ↦ (h.forward (by omega)).1
private theorem InTT4Opt.good [Fintype V] {k : ℕ} (hk : 3 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT4Opt k T) : Fintype.card V = 6 * k + 4 ∧ GoodSixTree 30 T := by
  have hf := stepFour_good (n := 6 * k + 4) (by omega) (fun _ _ hB ↦ (hB.good (by omega)).2) h
  norm_num at hf; exact hf
theorem InTT4Opt.forward [Fintype V] {k : ℕ} (hk : 4 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT4Opt k T) :
    Fintype.card V = 6 * k + 4 ∧ IsMaxDegSixTree T ∧ penalty T = 30 :=
  let hf := h.good (by omega); ⟨hf.1, hf.2.1, hf.2.2.1⟩
theorem exists_inTT4Opt_fin_iff {k : ℕ} :
    (∃ (T : SimpleGraph (Fin (6 * k + 4))) (_ : DecidableRel T.Adj), InTT4Opt k T) ↔ 4 ≤ k :=
  ⟨fun ⟨_, _, _, _, _, _, ⟨_, _, _, _, ⟨_, _, _, _⟩, _, _⟩, _, _⟩ ↦ by omega, fun hk ↦
    stepFour_exists (by omega) <|
      let ⟨B, i, hB⟩ := exists_inTT5Opt_fin_iff.mpr (show 3 ≤ k - 1 by omega)
      ⟨B, i, hB, (hB.forward (by omega)).2.1⟩⟩

/-- Membership in $TT^3_{(i)}(k)$. -/
def InTT3iOpt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (T₄ : SimpleGraph (Fin (6 * (k - 1) + 4))) (_ : DecidableRel T₄.Adj) (u v : _),
    InTT4Opt (k - 1) T₄ ∧ T₄.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₄ u v)
theorem inTT3iOpt_def (k : ℕ) (T : SimpleGraph V) : InTT3iOpt k T =
    ∃ (T₄ : SimpleGraph (Fin (6 * (k - 1) + 4))) (_ : DecidableRel T₄.Adj) (u v : _),
      InTT4Opt (k - 1) T₄ ∧ T₄.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₄ u v) := by rfl
theorem Iso.inTT3iOpt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT3iOpt k G ↔ InTT3iOpt k H := stepFour_iso e
theorem inTT3iOpt_iff.{w} {k : ℕ} (hk : 5 ≤ k) {T : SimpleGraph V} : InTT3iOpt k T ↔
    ∃ (V₄ : Type w) (_ : Fintype V₄) (T₄ : SimpleGraph V₄) (_ : DecidableRel T₄.Adj) (u v : V₄),
      InTT4Opt (k - 1) T₄ ∧ T₄.Adj u v ∧ Nonempty (T ≃g subdivideAndAttachFour T₄ u v) :=
  stepFour_univ_iff (InTT4Opt (k - 1)) (InTT4Opt (k - 1)) (fun e ↦ Iso.inTT4Opt_iff e)
    fun h ↦ (h.forward (by omega)).1
theorem InTT3iOpt.forward [Fintype V] {k : ℕ} (hk : 5 ≤ k) {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : InTT3iOpt k T) :
    Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ penalty T = 40 ∧ T.degreeCount 3 = 0 := by
  have hf := stepFour_good (n := 6 * k + 3) (by omega) (fun _ _ hB ↦ (hB.good (by omega)).2) h
  norm_num at hf; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1⟩
theorem exists_inTT3iOpt_fin_iff {k : ℕ} :
    (∃ (T : SimpleGraph (Fin (6 * k + 3))) (_ : DecidableRel T.Adj), InTT3iOpt k T) ↔ 5 ≤ k :=
  ⟨fun ⟨_, _, _, _, _, _, ⟨_, _, _, _, ⟨_, _, _, _, ⟨_, _, _, _⟩, _, _⟩, _, _⟩, _, _⟩ ↦ by omega,
    fun hk ↦ stepFour_exists (by omega) <|
      let ⟨B, i, hB⟩ := exists_inTT4Opt_fin_iff.mpr (show 4 ≤ k - 1 by omega)
      ⟨B, i, hB, (hB.forward (by omega)).2.1⟩⟩

/-! #### Family $TT^3_{(ii)}(k)$ (`tt3iiGraph` and `InTT3iiOpt`) -/

/-- Adjacency relation of $TT^3_{(ii)}(k)$ on `Tt1Vert k ⊕ Bool`. -/
abbrev tt3iiAdj (k i j : ℕ) (_ : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1) :
    (Tt1Vert k ⊕ Bool) → (Tt1Vert k ⊕ Bool) → Prop := fun x y ↦ match x, y with
  | Sum.inl a, Sum.inl b => (tt1Opt k).Adj a b ∧
      s(a, b) ≠ s(tt1PathVert k (i - 1) ⟨by omega, by omega⟩,
        tt1PathVert k i ⟨by omega, by omega⟩) ∧
      s(a, b) ≠ s(tt1PathVert k (j - 1) ⟨by omega, by omega⟩,
        tt1PathVert k j ⟨by omega, by omega⟩)
  | Sum.inl a, Sum.inr false | Sum.inr false, Sum.inl a =>
      a = tt1PathVert k (i - 1) ⟨by omega, by omega⟩ ∨
        a = tt1PathVert k i ⟨by omega, by omega⟩ ∨ a = tt1PathVert k j ⟨by omega, by omega⟩
  | Sum.inl a, Sum.inr true | Sum.inr true, Sum.inl a =>
      a = tt1PathVert k (j - 1) ⟨by omega, by omega⟩
  | Sum.inr _, Sum.inr _ => False

/-- Explicit graph of $TT^3_{(ii)}(k)$ on `Tt1Vert k ⊕ Bool`. -/
def tt3iiGraph (k i j : ℕ) (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1) :
    SimpleGraph (Tt1Vert k ⊕ Bool) where
  Adj := tt3iiAdj k i j h
  symm := ⟨fun x y hxy ↦ by
    rcases x with a | (_ | _) <;> rcases y with b | (_ | _)
    · exact ⟨hxy.1.symm, Sym2.eq_swap ▸ hxy.2.1, Sym2.eq_swap ▸ hxy.2.2⟩
    all_goals exact hxy⟩
  loopless := ⟨fun x hx ↦ by
    rcases x with a | (_ | _) <;> [exact (tt1Opt k).loopless.irrefl a hx.1; exact hx; exact hx]⟩

theorem tt3iiGraph_def (k i j : ℕ) (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1) :
    (tt3iiGraph k i j h).Adj = tt3iiAdj k i j h := by rfl
@[simp] theorem tt3iiGraph_adj (k i j : ℕ) (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1)
    (x y : Tt1Vert k ⊕ Bool) : (tt3iiGraph k i j h).Adj x y ↔ tt3iiAdj k i j h x y := Iff.rfl

/-- Decidable adjacency for `tt3iiGraph`. -/
instance instDecidableRelTt3iiGraph (k i j : ℕ) (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1) :
    DecidableRel (tt3iiGraph k i j h).Adj
  | Sum.inl a, Sum.inl b =>
      decidable_of_iff' _ (tt3iiGraph_adj k i j h (Sum.inl a) (Sum.inl b))
  | Sum.inl a, Sum.inr false =>
      decidable_of_iff' _ (tt3iiGraph_adj k i j h (Sum.inl a) (Sum.inr false))
  | Sum.inr false, Sum.inl b =>
      decidable_of_iff' _ (tt3iiGraph_adj k i j h (Sum.inr false) (Sum.inl b))
  | Sum.inl a, Sum.inr true =>
      decidable_of_iff' _ (tt3iiGraph_adj k i j h (Sum.inl a) (Sum.inr true))
  | Sum.inr true, Sum.inl b =>
      decidable_of_iff' _ (tt3iiGraph_adj k i j h (Sum.inr true) (Sum.inl b))
  | Sum.inr b₁, Sum.inr b₂ => isFalse (by cases b₁ <;> cases b₂ <;> simp [tt3iiAdj])

private theorem sum_adj_ne_two [Fintype V] [DecidableEq V] {α : Type*} [CommRing α]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u₁ w₁ u₂ w₂ : V} (h₁ : G.Adj u₁ w₁) (h₂ : G.Adj u₂ w₂)
    (hne : s(u₁, w₁) ≠ s(u₂, w₂)) (g : V → V → α) (z : V) :
    (∑ y : V, if G.Adj z y ∧ s(z, y) ≠ s(u₁, w₁) ∧ s(z, y) ≠ s(u₂, w₂) then g z y else 0) =
      (∑ y : V, if G.Adj z y then g z y else 0) -
        (if z = u₁ then g u₁ w₁ else 0) - (if z = w₁ then g w₁ u₁ else 0) -
        (if z = u₂ then g u₂ w₂ else 0) - (if z = w₂ then g w₂ u₂ else 0) := by
  have hpt : ∀ y : V,
      (if G.Adj z y ∧ s(z, y) ≠ s(u₁, w₁) ∧ s(z, y) ≠ s(u₂, w₂) then g z y else 0) =
      (if G.Adj z y ∧ s(z, y) ≠ s(u₁, w₁) then g z y else 0) +
      (if G.Adj z y ∧ s(z, y) ≠ s(u₂, w₂) then g z y else 0) -
      (if G.Adj z y then g z y else 0) := fun y ↦ by
    by_cases hA : G.Adj z y <;> by_cases ha : s(z, y) = s(u₁, w₁) <;>
      by_cases hb : s(z, y) = s(u₂, w₂)
    · exact False.elim (hne (ha.symm.trans hb))
    · rw [ite_eq_right (fun h ↦ h.2.1 ha), ite_eq_right (fun h ↦ h.2 ha),
        ite_eq_left ⟨hA, hb⟩, ite_eq_left hA]; ring
    · rw [ite_eq_right (fun h ↦ h.2.2 hb), ite_eq_left ⟨hA, ha⟩,
        ite_eq_right (fun h ↦ h.2 hb), ite_eq_left hA]; ring
    · rw [ite_eq_left ⟨hA, ha, hb⟩, ite_eq_left ⟨hA, ha⟩,
        ite_eq_left ⟨hA, hb⟩, ite_eq_left hA]; ring
    all_goals simp only [hA, false_and, ↓reduceIte, add_zero, sub_self]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_adj_ne h₁ g z, sum_adj_ne h₂ g z]; ring

private theorem sum_ite_or3 [Fintype V] [DecidableEq V] {α : Type*} [AddCommMonoid α] {a b c : V}
    (h12 : a ≠ b) (h13 : a ≠ c) (h23 : b ≠ c) (f : V → α) :
    (∑ z : V, if z = a ∨ z = b ∨ z = c then f z else 0) = f a + f b + f c := by
  have h : ∀ z : V, (if z = a ∨ z = b ∨ z = c then f z else 0) =
      (if z = a then f a else 0) + (if z = b then f b else 0) + (if z = c then f c else 0) :=
    fun z ↦ by by_cases ha : z = a <;> by_cases hb : z = b <;> by_cases hc : z = c <;> simp_all
  simp [h, Finset.sum_add_distrib]

private theorem edgeDegreeCount_unique [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s₀ : V} {c : ℕ} (hc : ∀ v, G.degree v = c ↔ v = s₀) (d : ℕ) :
    G.edgeDegreeCount d c = #((G.neighborFinset s₀).filter fun y ↦ G.degree y = d) := by
  classical
  rw [SimpleGraph.edgeDegreeCount_def]
  have hinj : Function.Injective (fun y : V ↦ s(s₀, y)) := fun y₁ y₂ h ↦ by
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩ <;> [exact h2; exact h2.trans h1]
  rw [← Finset.card_image_of_injective _ hinj]; congr 1; ext e
  simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_image, mem_neighborFinset]
  refine ⟨fun ⟨he, hm⟩ ↦ ?_, fun ⟨y, ⟨hadj, hy⟩, heq⟩ ↦ ?_⟩
  · induction e using Sym2.ind with | _ x y =>
    have hm' : s(G.degree x, G.degree y) = s(d, c) := hm
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hm'
    rcases hm' with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hys := (hc y).mp hy
      refine ⟨x, ⟨?_, hx⟩, ?_⟩ <;> [exact hys ▸ he.symm; rw [hys, Sym2.eq_swap]]
    · have hxs := (hc x).mp hx; refine ⟨y, ⟨?_, hy⟩, ?_⟩ <;> [exact hxs ▸ he; rw [hxs]]
  · subst heq; refine ⟨hadj, ?_⟩
    change s(G.degree s₀, G.degree y) = s(d, c); rw [(hc s₀).mpr rfl, hy, Sym2.eq_swap]

theorem degree_tt3iiGraph_inr_false {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1) :
    (tt3iiGraph k i j h).degree (Sum.inr false) = 3 := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [deg_rat_sum, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [tt3iiGraph_adj, tt3iiAdj, ↓reduceIte, add_zero]
  rw [sum_ite_or3 (by simp; omega) (by simp; omega) (by simp; omega)]; norm_num

theorem degree_tt3iiGraph_inr_true {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1) :
    (tt3iiGraph k i j h).degree (Sum.inr true) = 1 := by
  refine Nat.cast_injective (R := ℚ) ?_
  rw [deg_rat_sum, Fintype.sum_sum_type, Fintype.sum_bool]; simp [tt3iiAdj]

private theorem adj_tt1_prev {k m : ℕ} (h1 : 2 ≤ m) (h2 : m ≤ 2 * k + 1) :
    (tt1Opt k).Adj (tt1PathVert k (m - 1) ⟨by omega, by omega⟩)
      (tt1PathVert k m ⟨by omega, by omega⟩) := by
  rw [tt1Opt_def, tt1PathVert_def, tt1PathVert_def, attachPendants_adj_inl_inl, pathGraph_adj]
  left; dsimp only; omega

theorem degree_tt3iiGraph_inl {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1)
    (hi : Odd i) (hj : Odd j) (z : Tt1Vert k) :
    (tt3iiGraph k i j h).degree (Sum.inl z) = (tt1Opt k).degree z := by
  have hij2 : i + 2 ≤ j := by rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; omega
  refine Nat.cast_injective (R := ℚ) ?_
  rw [deg_rat_sum, deg_rat_sum, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [tt3iiGraph_adj, tt3iiAdj]
  rw [sum_adj_ne_two (adj_tt1_prev (m := i) (by omega) (by omega))
      (adj_tt1_prev (m := j) (by omega) (by omega))
      (by simp only [ne_eq, Sym2.eq_iff, tt1PathVert_inj]; omega) (fun _ _ ↦ 1) z]
  let u₁ := tt1PathVert k (i - 1) ⟨by omega, by omega⟩
  let w₁ := tt1PathVert k i ⟨by omega, by omega⟩
  let w₂ := tt1PathVert k j ⟨by omega, by omega⟩
  have h12 : u₁ ≠ w₁ := by simp [u₁, w₁]; omega
  have h14 : u₁ ≠ w₂ := by simp [u₁, w₂]; omega
  have h24 : w₁ ≠ w₂ := by simp [w₁, w₂]; omega
  have hb : (if z = u₁ ∨ z = w₁ ∨ z = w₂ then (1 : ℚ) else 0) =
      (if z = u₁ then 1 else 0) + (if z = w₁ then 1 else 0) + (if z = w₂ then 1 else 0) := by
    by_cases hz1 : z = u₁ <;> by_cases hz2 : z = w₁ <;> by_cases hz3 : z = w₂ <;> simp_all
  dsimp only [u₁, w₁, w₂] at hb; linarith

theorem isMaxDegSixTree_tt3iiGraph {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1)
    (hi : Odd i) (hj : Odd j) : IsMaxDegSixTree (tt3iiGraph k i j h) := by
  have hk1 : 1 ≤ k := by omega
  have hij2 : i + 2 ≤ j := by rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; omega
  let G' := tt3iiGraph k i j h
  let u₁ := tt1PathVert k (i - 1) ⟨by omega, by omega⟩
  let w₁ := tt1PathVert k i ⟨by omega, by omega⟩
  let u₂ := tt1PathVert k (j - 1) ⟨by omega, by omega⟩
  let w₂ := tt1PathVert k j ⟨by omega, by omega⟩
  have hseg : ∀ d : ℕ, (hd : d ≤ j - 1 - i) →
      G'.Reachable (Sum.inl w₁) (Sum.inl (tt1PathVert k (i + d) ⟨by omega, by omega⟩)) := by
    intro d hd; induction d with
    | zero => simp [w₁]
    | succ m ih =>
      refine (ih (by omega)).trans
        (Adj.reachable ⟨adj_tt1Opt_tt1PathVert ⟨by omega, by omega⟩, ?_, ?_⟩) <;>
        (simp only [ne_eq, Sym2.eq_iff, tt1PathVert_inj]; omega)
  have hr_w1_u2 : G'.Reachable (Sum.inl w₁) (Sum.inl u₂) := by
    simpa [u₂, show i + (j - 1 - i) = j - 1 by omega] using hseg (j - 1 - i) le_rfl
  have hr_u1_w1 : G'.Reachable (Sum.inl u₁) (Sum.inl w₁) :=
    (Adj.reachable (v := Sum.inr false) (Or.inl rfl)).trans (Adj.reachable (Or.inr (Or.inl rfl)))
  have hr_u2_w2 : G'.Reachable (Sum.inl u₂) (Sum.inl w₂) :=
    hr_w1_u2.symm.trans ((Adj.reachable (v := Sum.inr false) (Or.inr (Or.inl rfl))).trans
      (Adj.reachable (Or.inr (Or.inr rfl))))
  have hstep : ∀ {a b : Tt1Vert k}, (tt1Opt k).Adj a b →
      G'.Reachable (Sum.inl a) (Sum.inl b) := by
    intro a b hab; by_cases he1 : s(a, b) = s(u₁, w₁)
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he1
      rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hr_u1_w1; exact hr_u1_w1.symm]
    · by_cases he2 : s(a, b) = s(u₂, w₂)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he2
        rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hr_u2_w2; exact hr_u2_w2.symm]
      · exact Adj.reachable ⟨hab, he1, he2⟩
  have hconn : G'.Connected := by
    have hne : Nonempty (Tt1Vert k ⊕ Bool) := ⟨Sum.inr false⟩; refine ⟨fun x y ↦ ?_⟩
    suffices h0 : ∀ z, G'.Reachable (Sum.inl u₁) z from (h0 x).symm.trans (h0 y)
    rintro (z | (_ | _))
    · exact reach_map Sum.inl hstep ((isTree_tt1Opt k).connected u₁ z).some
    · exact Adj.reachable (Or.inl rfl)
    · exact (reach_map Sum.inl hstep ((isTree_tt1Opt k).connected u₁ u₂).some).trans
        (Adj.reachable rfl)
  have htree : G'.IsTree := by
    refine isTree_of_conn_deg hconn ?_
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.card_sum, Fintype.card_bool]
    change (∑ x, (tt3iiGraph k i j h).degree (Sum.inl x) +
      ((tt3iiGraph k i j h).degree (Sum.inr true) +
       (tt3iiGraph k i j h).degree (Sum.inr false))) + 2 = _
    rw [degree_tt3iiGraph_inr_true h, degree_tt3iiGraph_inr_false h]
    simp_rw [degree_tt3iiGraph_inl h hi hj]
    have hdeg := (tt1Opt k).sum_degrees_eq_twice_card_edges
    have hcard := (isTree_tt1Opt k).card_edgeFinset
    have hne : Nonempty (Tt1Vert k) := ⟨u₁⟩; have hpos := Fintype.card_pos (α := Tt1Vert k); omega
  refine isMaxDegSixTree_mk htree ?_ ⟨Sum.inl u₁, ?_⟩
  · rintro (z | (_ | _))
    · rw [degree_tt3iiGraph_inl h hi hj z]
      exact ((isMaxDegSixTree_tt1Opt hk1).degree_mem_Icc z).2
    · rw [degree_tt3iiGraph_inr_false h]; omega
    · rw [degree_tt3iiGraph_inr_true h]; omega
  · rw [degree_tt3iiGraph_inl h hi hj u₁]; rcases hi with ⟨a, rfl⟩
    exact degree_tt1PathVert_even hk1 _ ⟨a, by omega⟩

theorem counts_and_penalty_tt3iiGraph {k i j : ℕ} (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1)
    (hi : Odd i) (hj : Odd j) :
    (tt3iiGraph k i j h).degreeCount 3 = 1 ∧
      (tt3iiGraph k i j h).edgeDegreeCount 2 3 = 2 ∧
      (tt3iiGraph k i j h).edgeDegreeCount 3 6 = 1 ∧
      penalty (tt3iiGraph k i j h) = 40 := by
  have hk1 : 1 ≤ k := by omega
  have hij2 : i + 2 ≤ j := by rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; omega
  let u₁ := tt1PathVert k (i - 1) ⟨by omega, by omega⟩
  let w₁ := tt1PathVert k i ⟨by omega, by omega⟩
  let u₂ := tt1PathVert k (j - 1) ⟨by omega, by omega⟩
  let w₂ := tt1PathVert k j ⟨by omega, by omega⟩
  have du1 : (tt1Opt k).degree u₁ = 6 := by
    rcases hi with ⟨a, rfl⟩; exact degree_tt1PathVert_even hk1 _ ⟨a, by omega⟩
  have du2 : (tt1Opt k).degree u₂ = 6 := by
    rcases hj with ⟨b, rfl⟩; exact degree_tt1PathVert_even hk1 _ ⟨b, by omega⟩
  have dw1 : (tt1Opt k).degree w₁ = 2 := degree_tt1PathVert_odd_internal hk1 _ hi h.1 (by omega)
  have dw2 : (tt1Opt k).degree w₂ = 2 :=
    degree_tt1PathVert_odd_internal hk1 _ hj (by omega) h.2.2
  have hn3_iff : ∀ v, (tt3iiGraph k i j h).degree v = 3 ↔ v = Sum.inr false := by
    rintro (z | (_ | _))
    · simp only [degree_tt3iiGraph_inl h hi hj z, reduceCtorEq, iff_false]
      rcases degree_tt1Opt_mem_one_two_six hk1 z with hd | hd | hd <;> omega
    · simp [degree_tt3iiGraph_inr_false]
    · simp [degree_tt3iiGraph_inr_true]
  have hn3 : (tt3iiGraph k i j h).degreeCount 3 = 1 := by
    rw [SimpleGraph.degreeCount_def,
      show (Finset.univ.filter fun v ↦ (tt3iiGraph k i j h).degree v = 3) = {Sum.inr false} by
        ext v; simp [hn3_iff], Finset.card_singleton]
  have hnb : (tt3iiGraph k i j h).neighborFinset (Sum.inr false) =
      {Sum.inl u₁, Sum.inl w₁, Sum.inl w₂} := by
    ext (z | (_ | _)) <;> simp [mem_neighborFinset, tt3iiAdj, u₁, w₁, w₂]
  have hdw2' : (tt3iiGraph k i j h).degree (Sum.inl w₂) = 2 := by
    rw [degree_tt3iiGraph_inl h hi hj, dw2]
  have hm23 : (tt3iiGraph k i j h).edgeDegreeCount 2 3 = 2 := by
    rw [edgeDegreeCount_unique hn3_iff, hnb, Finset.filter_insert, Finset.filter_insert,
      Finset.filter_singleton, hdw2']
    simp [degree_tt3iiGraph_inl h hi hj, du1, dw1,
      show (Sum.inl w₁ : Tt1Vert k ⊕ Bool) ≠ Sum.inl w₂ by simp [w₁, w₂]; omega]
  have hm36 : (tt3iiGraph k i j h).edgeDegreeCount 3 6 = 1 := by
    have hc : (tt3iiGraph k i j h).edgeDegreeCount 3 6 =
        (tt3iiGraph k i j h).edgeDegreeCount 6 3 := by
      simp only [SimpleGraph.edgeDegreeCount_def, Sym2.eq_swap]
    rw [hc, edgeDegreeCount_unique hn3_iff, hnb, Finset.filter_insert, Finset.filter_insert,
      Finset.filter_singleton, hdw2']
    simp [degree_tt3iiGraph_inl h hi hj, du1, dw1]
  refine ⟨hn3, hm23, hm36, ?_⟩
  have hS := two_mul_sigma_real (tt3iiGraph k i j h)
  have hsum_split : ∀ f : Tt1Vert k ⊕ Bool → ℝ,
      (∑ y : Tt1Vert k ⊕ Bool, f y) =
        (∑ y : Tt1Vert k, f (Sum.inl y)) + f (Sum.inr true) + f (Sum.inr false) :=
    fun f ↦ by rw [Fintype.sum_sum_type, Fintype.sum_bool, add_assoc]
  simp_rw [hsum_split] at hS
  simp only [degree_tt3iiGraph_inl h hi hj, degree_tt3iiGraph_inr_false h,
    degree_tt3iiGraph_inr_true h, Nat.cast_ofNat, Nat.cast_one, tt3iiGraph_adj, tt3iiAdj,
    ↓reduceIte, add_zero] at hS
  simp_rw [Finset.sum_add_distrib] at hS
  have hsum_eq : (∑ x : Tt1Vert k, ∑ y : Tt1Vert k,
      if (tt1Opt k).Adj x y ∧ s(x, y) ≠ s(u₁, w₁) ∧ s(x, y) ≠ s(u₂, w₂)
      then (((tt1Opt k).degree x : ℝ) - ((tt1Opt k).degree y : ℝ)) ^ 2 else 0) =
      ∑ x : Tt1Vert k, ((∑ y : Tt1Vert k, if (tt1Opt k).Adj x y
        then (((tt1Opt k).degree x : ℝ) - ((tt1Opt k).degree y : ℝ)) ^ 2 else 0) -
        (if x = u₁ then (((tt1Opt k).degree u₁ : ℝ) - ((tt1Opt k).degree w₁ : ℝ)) ^ 2 else 0) -
        (if x = w₁ then (((tt1Opt k).degree w₁ : ℝ) - ((tt1Opt k).degree u₁ : ℝ)) ^ 2 else 0) -
        (if x = u₂ then (((tt1Opt k).degree u₂ : ℝ) - ((tt1Opt k).degree w₂ : ℝ)) ^ 2 else 0) -
        (if x = w₂ then (((tt1Opt k).degree w₂ : ℝ) - ((tt1Opt k).degree u₂ : ℝ)) ^ 2 else 0)) :=
    Finset.sum_congr rfl fun z _ ↦ sum_adj_ne_two (adj_tt1_prev (m := i) (by omega) (by omega))
      (adj_tt1_prev (m := j) (by omega) (by omega))
      (by simp only [ne_eq, Sym2.eq_iff, tt1PathVert_inj]; omega)
      (fun x y ↦ (((tt1Opt k).degree x : ℝ) - ((tt1Opt k).degree y : ℝ)) ^ 2) z
  rw [hsum_eq] at hS
  simp only [Finset.sum_sub_distrib, ← two_mul_sigma_real (tt1Opt k)] at hS
  have h12 : u₁ ≠ w₁ := by simp [u₁, w₁]; omega
  have h14 : u₁ ≠ w₂ := by simp [u₁, w₂]; omega
  have h24 : w₁ ≠ w₂ := by simp [w₁, w₂]; omega
  dsimp only [u₁, w₁, w₂] at h12 h14 h24
  rw [sum_ite_or3 h12 h14 h24, sum_ite_or3 h12 h14 h24] at hS
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hS
  dsimp only [u₁, w₁, u₂, w₂] at du1 du2 dw1 dw2
  rw [du1, du2, dw1, dw2] at hS; norm_num at hS
  have hp1 := (isMaxDegSixTree_tt1Opt hk1).cast_sigmaIrregularity_eq_baseConst_sub_penalty
  have hp2 := (isMaxDegSixTree_tt3iiGraph h hi hj).cast_sigmaIrregularity_eq_baseConst_sub_penalty
  rw [penalty_tt1Opt hk1, baseConst_apply] at hp1
  rw [Fintype.card_sum, Fintype.card_bool, baseConst_apply] at hp2
  push_cast at hp1 hp2
  exact_mod_cast (show (penalty (tt3iiGraph k i j h) : ℝ) = (40 : ℝ) by linarith)

/-- Membership in $TT^3_{(ii)}(k)$. -/
def InTT3iiOpt (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ (i j : ℕ) (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1),
    Odd i ∧ Odd j ∧ Nonempty (T ≃g tt3iiGraph k i j h)
theorem inTT3iiOpt_def (k : ℕ) (T : SimpleGraph V) : InTT3iiOpt k T =
    ∃ (i j : ℕ) (h : 3 ≤ i ∧ i < j ∧ j ≤ 2 * k - 1),
      Odd i ∧ Odd j ∧ Nonempty (T ≃g tt3iiGraph k i j h) := by rfl
theorem Iso.inTT3iiOpt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    InTT3iiOpt k G ↔ InTT3iiOpt k H :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩
theorem InTT3iiOpt.forward [Fintype V] {k : ℕ} {T : SimpleGraph V} [DecidableRel T.Adj]
    (h : InTT3iiOpt k T) :
    3 ≤ k ∧ Fintype.card V = 6 * k + 3 ∧ IsMaxDegSixTree T ∧ penalty T = 40 ∧
      T.degreeCount 3 = 1 ∧ T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 := by
  rcases h with ⟨i, j, hij, hi, hj, ⟨e⟩⟩
  have hk3 : 3 ≤ k := by rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; omega
  obtain ⟨hn3, hm23, hm36, hp⟩ := counts_and_penalty_tt3iiGraph hij hi hj
  refine ⟨hk3, (Fintype.card_congr e.toEquiv).trans ?_,
    (Iso.isMaxDegSixTree_iff e).mpr (isMaxDegSixTree_tt3iiGraph hij hi hj),
    (Iso.penalty_eq e).trans hp, (e.degreeCount_eq 3).trans hn3,
    (e.edgeDegreeCount_eq 2 3).trans hm23, (e.edgeDegreeCount_eq 3 6).trans hm36⟩
  rw [Fintype.card_sum, card_tt1Vert, Fintype.card_bool]
theorem exists_inTT3iiOpt_fin_iff {k : ℕ} :
    (∃ (T : SimpleGraph (Fin (6 * k + 3))) (_ : DecidableRel T.Adj), InTT3iiOpt k T) ↔ 3 ≤ k := by
  refine ⟨fun ⟨_, _, i, j, hij, ⟨a, ha⟩, ⟨b, hb⟩, _⟩ ↦ by omega, fun hk ↦ ?_⟩
  obtain ⟨T, i, he⟩ := exists_iso_fin (tt3iiGraph k 3 5 ⟨by omega, by omega, by omega⟩)
    (by rw [Fintype.card_sum, card_tt1Vert, Fintype.card_bool])
  exact ⟨T, i, 3, 5, ⟨by omega, by omega, by omega⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, he⟩

end Families

/-! ### 4. Concrete Realizations on `Fin n` for Theorems 4.1–4.6 -/

private theorem exists_fin_good_zero {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 1) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), GoodSixTree 0 T := by
  obtain ⟨T, i, ⟨iso⟩⟩ := exists_iso_fin (n := n) (tt1Opt ((n - 1) / 6))
    (by rw [card_tt1Vert]; omega)
  exact ⟨T, i, iso_goodSixTree iso (goodSixTree_tt1Opt (by omega))⟩

private theorem exists_fin_good_mul_ten (r : ℕ) {n : ℕ} (hn : 7 + 5 * r ≤ n)
    (hmod : n % 6 = (1 + 5 * r) % 6) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), GoodSixTree (10 * r) T := by
  induction r generalizing n with
  | zero => simpa using exists_fin_good_zero hn hmod
  | succ r ih =>
    obtain ⟨G, _, hG⟩ := ih (n := n - 5) (by omega) (by omega)
    obtain ⟨T, i, u, v, hadj, ⟨iso⟩⟩ := exists_fin_step4 (n := n) (by omega) G hG.1
    refine ⟨T, i, ?_⟩; push_cast; rw [show 10 * ((r : ℚ) + 1) = 10 * r + 10 by ring]
    exact (goodSixTree_step4_iso hG hadj iso).2

/-- Realization for Theorem 4.1: $P(T) = 0$ ($n \ge 7$). -/
theorem exists_tree_penalty_zero {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 1) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = 0 := by
  obtain ⟨T, i, hT⟩ := exists_fin_good_zero hn hmod; exact ⟨T, i, hT.1, hT.2.1⟩

/-- Realization for Theorem 4.2: $P(T) = 10$ ($n \ge 12$). -/
theorem exists_tree_penalty_ten {n : ℕ} (hn : 12 ≤ n) (hmod : n % 6 = 0) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = 10 := by
  obtain ⟨T, i, hT⟩ := exists_fin_good_mul_ten 1 (n := n) (by omega) (by omega)
  have hp := hT.2.1; norm_num at hp; exact ⟨T, i, hT.1, hp⟩

/-- Realization for Theorem 4.3: $P(T) = 20$ ($n \ge 17$). -/
theorem exists_tree_penalty_twenty {n : ℕ} (hn : 17 ≤ n) (hmod : n % 6 = 5) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = 20 := by
  obtain ⟨T, i, hT⟩ := exists_fin_good_mul_ten 2 (n := n) (by omega) (by omega)
  have hp := hT.2.1; norm_num at hp; exact ⟨T, i, hT.1, hp⟩

/-- Realization for Theorem 4.4: $P(T) = 22$ ($n \ge 14$). -/
theorem exists_tree_penalty_twentyTwo {n : ℕ} (hn : 14 ≤ n) (hmod : n % 6 = 2) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = 22 := by
  obtain ⟨T₀, _, hT₀⟩ := exists_inTT2Opt_fin_iff (k := (n - 2) / 6).mpr (by omega)
  obtain ⟨T, i, ⟨iso⟩⟩ := exists_iso_fin (n := n) T₀ (by rw [Fintype.card_fin]; omega)
  have hf := ((Iso.inTT2Opt_iff iso).mpr hT₀).forward (by omega); exact ⟨T, i, hf.2.1, hf.2.2⟩

/-- Realization for Theorem 4.5: $P(T) = 30$ ($n \ge 22$). -/
theorem exists_tree_penalty_thirty {n : ℕ} (hn : 22 ≤ n) (hmod : n % 6 = 4) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj), IsMaxDegSixTree T ∧ penalty T = 30 := by
  obtain ⟨T, i, hT⟩ := exists_fin_good_mul_ten 3 (n := n) (by omega) (by omega)
  have hp := hT.2.1; norm_num at hp; exact ⟨T, i, hT.1, hp⟩

/-- Realization for Theorem 4.6(i): $P(T) = 40$, $n_3 = 0$
($n \ge 27$). -/
theorem exists_tree_penalty_forty_family_i {n : ℕ} (hn : 27 ≤ n) (hmod : n % 6 = 3) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 40 ∧ T.degreeCount 3 = 0 := by
  obtain ⟨T, i, hT⟩ := exists_fin_good_mul_ten 4 (n := n) (by omega) (by omega)
  have hp := hT.2.1; norm_num at hp; exact ⟨T, i, hT.1, hp, hT.2.2.1⟩

/-- Realization for Theorem 4.6(ii): $P(T) = 40$, $n_3 = 1$,
$m_{2,3} = 2$, $m_{3,6} = 1$ ($n \ge 21$, $n \equiv 3 \pmod 6$). -/
theorem exists_tree_penalty_forty_family_ii {n : ℕ} (hn : 21 ≤ n) (hmod : n % 6 = 3) :
    ∃ (T : SimpleGraph (Fin n)) (_ : DecidableRel T.Adj),
      IsMaxDegSixTree T ∧ penalty T = 40 ∧ T.degreeCount 3 = 1 ∧
        T.edgeDegreeCount 2 3 = 2 ∧ T.edgeDegreeCount 3 6 = 1 := by
  obtain ⟨T₀, _, hT₀⟩ := exists_inTT3iiOpt_fin_iff (k := (n - 3) / 6).mpr (by omega)
  obtain ⟨T, i, ⟨iso⟩⟩ := exists_iso_fin (n := n) T₀ (by rw [Fintype.card_fin]; omega)
  have hf := ((Iso.inTT3iiOpt_iff iso).mpr hT₀).forward
  exact ⟨T, i, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2⟩

end Papers.arxiv_2602_01262
