module

public import PaperLib.Algebra.Semiring.LimitVariety
public import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Antichain
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2610_23478.SyntacticQuotients

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Pairing
import Papers.arxiv_2610_23478.LinearWordEmbeddings
import Papers.arxiv_2610_23478.MirrorWordChains

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Graph Separation and Consecutive Continuum Subvariety Intervals (`§4.2`)

This module formalizes the separation and consecutive-interval theorems of Section 4.2 of
`arXiv:2610.23478`:

1. **Graph separation (`lem:adjacent-graph`)**: for `n ≥ 1` and finite simple graphs `G, H` (with
   `H` having at least one edge and no isolated vertices), the identity `graphSepEq n hn H hH`
   (`β_{n,H}`) holds in `W_n` (`varietyW_satisfies_graphSepEq`), and holds in `T_{n,G}` if and
   only if there is no graph homomorphism `H →g G` (`graphSemiring_satisfies_graphSepEq_iff`).
2. **Consecutive continuum intervals (`thm:adjacent-cardinality`)**: restricting Erdős's high-girth
   high-chromatic graphs to non-isolated vertices builds a graph homomorphism antichain, yielding
   an order embedding `(Set ℕ, ⊆) ↪o [W_n, W_{n+1}]` and cardinality `2^{ℵ₀}` for all `n ≥ 1`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Separating Identities `β_{n,H}` and Homomorphism Separation (`lem:adjacent-graph`) -/

section GraphSeparation

/-- Outer-flipped position letter of the query word `q_H` (`n = k + 2`) in `β_{n,H}`. -/
def graphSepQueryPos {W : Type} (k : ℕ) (u₀ v₀ : W)
    (t : Fin (2 * (k + 2))) : GraphVar (k + 2) W :=
  if t.1 = 0 then .inl (true, ⟨0, Nat.succ_pos k⟩)
  else if t.1 = 2 * k + 3 then .inl (false, ⟨0, Nat.succ_pos k⟩)
  else graphPos k (fun _ ↦ false) u₀ v₀ t

/-- Query word `q_H` obtained by flipping the outer anchor pair (or placing `u₀` before `a` when
`n = 1`) in a chosen edge word of `P_{n,H}`. -/
noncomputable def graphSepQueryWord {W : Type} (n : ℕ) (hn : 1 ≤ n)
    (H : SimpleGraph W) (hH : ∃ u v, H.Adj u v) : FreeSemigroup (GraphVar n W) :=
  let u₀ := Classical.choose hH
  let v₀ := Classical.choose (Classical.choose_spec hH)
  match n with
  | 0 => False.elim (by omega)
  | 1 => FreeSemigroup.ofList [.inr u₀, .inl (), .inr v₀] (by simp)
  | k + 2 => FreeSemigroup.ofList (List.ofFn (graphSepQueryPos k u₀ v₀)) (by simp)

/-- Separating identity `β_{n,H} : u_{n,H} ≈ u_{n,H} + q_H` over `Fin |GraphVar n W|`
(`lem:adjacent-graph`). -/
noncomputable def graphSepEq {W : Type} [DecidableEq W] [Fintype W] (n : ℕ) (hn : 1 ≤ n)
    (H : SimpleGraph W) (hH : ∃ u v, H.Adj u v) : addIdempSemiring.FinEquation :=
  let lhs := graphTerm n hn H hH
  let rhs := addTerm lhs (graphSepQueryWord n hn H hH).toTerm
  let e := Fintype.equivFin (GraphVar n W)
  ⟨Fintype.card (GraphVar n W), lhs.relabel e, rhs.relabel e⟩

private lemma graphSepQueryWord_one_vars {W : Type} [DecidableEq W] (H : SimpleGraph W)
    (hH : ∃ u v, H.Adj u v) :
    let u₀ := Classical.choose hH
    let v₀ := Classical.choose (Classical.choose_spec hH)
    (graphSepQueryWord 1 (le_refl 1) H hH).vars = (graphWordOne u₀ v₀).vars := by
  ext z
  simp only [graphSepQueryWord, toList_graphWordOne, FreeSemigroup.mem_vars,
    FreeSemigroup.toList_ofList, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private lemma graphSepQueryWord_succ_vars {W : Type} [DecidableEq W] (k : ℕ) (H : SimpleGraph W)
    (hH : ∃ u v, H.Adj u v) :
    let u₀ := Classical.choose hH
    let v₀ := Classical.choose (Classical.choose_spec hH)
    (graphSepQueryWord (k + 2) (by omega) H hH).vars =
      (graphWordSucc k (fun _ ↦ false) u₀ v₀).vars := by
  dsimp only
  ext z
  simp only [graphSepQueryWord, toList_graphWordSucc, FreeSemigroup.mem_vars,
    FreeSemigroup.toList_ofList, List.mem_ofFn]
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩
    dsimp only [graphSepQueryPos]
    split_ifs with h0 hlast
    · refine ⟨⟨2 * k + 3, by omega⟩, ?_⟩; rw [graphPos_last]
    · refine ⟨⟨0, by omega⟩, ?_⟩; rw [graphPos_zero]
    · exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨⟨t, ht⟩, rfl⟩
    by_cases h0 : t = 0
    · subst h0
      exact ⟨⟨2 * k + 3, by omega⟩, by
        rw [show (⟨0, ht⟩ : Fin (2 * (k + 2))) = ⟨0, by omega⟩ from rfl, graphPos_zero]
        simp [graphSepQueryPos]⟩
    · by_cases hlast : t = 2 * k + 3
      · subst hlast
        exact ⟨⟨0, by omega⟩, by
          rw [show (⟨2 * k + 3, ht⟩ : Fin (2 * (k + 2))) = ⟨2 * k + 3, by omega⟩ from rfl,
            graphPos_last]
          simp [graphSepQueryPos]⟩
      · exact ⟨⟨t, ht⟩, by simp [graphSepQueryPos, h0, hlast]⟩

private lemma mirrorWordFlat_prod_props {n : ℕ} (m : List (MirrorWordFlatSemiring n)) (hm : m ≠ [])
    {u : FreeSemigroup ℕ} {hu : u ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
    (hprod : listProd m hm = FlatWordSemiring.word u hu) :
    m.length ≤ u.toList.length ∧
      (∀ (hlen : m.length = u.toList.length) (i : ℕ) (hi : i < m.length),
        ∃ (c : ℕ) (hc : FreeSemigroup.of c ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))),
          m[i] = FlatWordSemiring.word (FreeSemigroup.of c) hc ∧
          u.toList[i]'(by omega) = c) := by
  induction m generalizing u with
  | nil => exact (hm rfl).elim
  | cons x t ih =>
    cases t with
    | nil =>
      rw [listProd_singleton] at hprod
      refine ⟨Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr u.toList_ne_nil),
        fun hlen i hi ↦ ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have hu1 : u.toList.length = 1 := by simpa using hlen.symm
      obtain ⟨c, hc_eq⟩ := List.length_eq_one_iff.mp hu1
      have huc : u = FreeSemigroup.of c := FreeSemigroup.toList_injective (by simp [hc_eq])
      subst huc
      exact ⟨c, hu, hprod, by simp⟩
    | cons y t' =>
      rw [listProd_cons_cons] at hprod
      cases x with
      | zero =>
        rw [FlatWordSemiring.zero_eq, zero_mul] at hprod
        exact absurd hprod (FlatWordSemiring.word_ne_zero u hu).symm
      | word ux hux =>
        cases hlt : listProd (y :: t') (List.cons_ne_nil y t') with
        | zero =>
          rw [hlt, FlatWordSemiring.zero_eq, mul_zero] at hprod
          exact absurd hprod (FlatWordSemiring.word_ne_zero u hu).symm
        | word ut hut =>
          rw [hlt] at hprod
          by_cases huprod : ux * ut ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))
          · rw [FlatWordSemiring.mul_word_word_of_mem hux hut huprod,
              FlatWordSemiring.word_inj] at hprod
            subst hprod
            obtain ⟨ih_len, ih_eq⟩ := ih (List.cons_ne_nil y t') hlt
            simp only [List.length_cons] at ih_len
            have hux_pos : 1 ≤ ux.toList.length :=
              List.length_pos_iff_ne_nil.mpr ux.toList_ne_nil
            refine ⟨?_, fun hlen i hi ↦ ?_⟩
            · simp only [List.length_cons, FreeSemigroup.toList_mul, List.length_append]
              omega
            simp only [List.length_cons, FreeSemigroup.toList_mul, List.length_append] at hlen
            have hux1 : ux.toList.length = 1 := by omega
            have hut_eq : (y :: t').length = ut.toList.length := by
              simp only [List.length_cons]; omega
            obtain ⟨c, hc_eq⟩ := List.length_eq_one_iff.mp hux1
            have huc : ux = FreeSemigroup.of c := FreeSemigroup.toList_injective (by simp [hc_eq])
            subst huc
            rcases i with _ | j
            · exact ⟨c, hux, rfl, by simp⟩
            · obtain ⟨d, hd, hmj, hdj⟩ :=
                ih_eq hut_eq j (by simp only [List.length_cons] at hi ⊢; omega)
              exact ⟨d, hd, hmj, by simpa using hdj⟩
          · rw [FlatWordSemiring.mul_word_word_of_notMem hux hut huprod] at hprod
            exact absurd hprod (FlatWordSemiring.word_ne_zero u hu).symm

private lemma mirrorWordFlat_prod_length_gt_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {l : List (MirrorWordFlatSemiring n)} (hl : l ≠ []) (hlen : 2 * n < l.length) :
    listProd l hl = FlatWordSemiring.zero := by
  cases hp : listProd l hl with
  | zero => rfl
  | word u hu =>
    exfalso
    have h1 := (mirrorWordFlat_prod_props l hl hp).1
    rcases hu with ⟨w, hw, hsub⟩
    rw [Set.mem_singleton_iff] at hw; subst hw
    rw [FreeSemigroup.isSubword_iff, toList_mirrorWord] at hsub
    have h2 := hsub.length_le
    rw [length_mirrorWordList hn] at h2
    omega

private lemma mirrorWordFlat_length_prod_eq_mirrorWord {n : ℕ} (hn : 1 ≤ n)
    {l : List (MirrorWordFlatSemiring n)} (hl : l ≠ []) (hlen : l.length = 2 * n)
    {w : FreeSemigroup ℕ} {hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ))}
    (hprod : listProd l hl = FlatWordSemiring.word w hw) :
    l[0]'(by omega) = l[2 * n - 1]'(by omega) := by
  obtain ⟨_, heq_at⟩ := mirrorWordFlat_prod_props l hl hprod
  rcases hw with ⟨mw, hmw, hsub⟩
  rw [Set.mem_singleton_iff] at hmw; subst hmw
  rw [FreeSemigroup.isSubword_iff, toList_mirrorWord] at hsub
  have hsub_len := hsub.length_le
  rw [length_mirrorWordList hn] at hsub_len
  have h1 := (mirrorWordFlat_prod_props l hl hprod).1
  have hwlen : w.toList.length = 2 * n := by omega
  have hw_eq : w.toList = mirrorWordList n :=
    hsub.eq_of_length (hwlen.trans (length_mirrorWordList hn).symm)
  obtain ⟨c0, hc0, hl0, hw0⟩ := heq_at (hlen.trans hwlen.symm) 0 (by omega)
  obtain ⟨cl, hcl, hll, hwl⟩ := heq_at (hlen.trans hwlen.symm) (2 * n - 1) (by omega)
  have hc0_val : c0 = 0 := by
    have hval := mirrorWordList_getElem_val hn (by omega : 0 < 2 * n)
    simp only [Nat.pos_of_ne_zero (by omega : n ≠ 0), ↓reduceIte] at hval
    rw [← hw0]; simpa [hw_eq] using hval
  have hcl_val : cl = 0 := by
    have hval := mirrorWordList_getElem_val hn (by omega : 2 * n - 1 < 2 * n)
    have hnot : ¬ (2 * n - 1 < n) := by omega
    simp only [hnot, ↓reduceIte] at hval
    rw [← hwl]
    have h2n0 : 2 * n - 1 - (2 * n - 1) = 0 := Nat.sub_self _
    simpa [hw_eq, h2n0] using hval
  subst hc0_val; subst hcl_val
  rw [hl0, hll]

private lemma listProd_map_lift {S α : Type*} [Semigroup S] (g : α → S) (w : FreeSemigroup α) :
    listProd (w.toList.map g) (by simp) = FreeSemigroup.lift g w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp
  | @ih2 a q _ ih =>
    have hcons : (FreeSemigroup.of a * q).toList.map g = [g a] ++ q.toList.map g := by simp
    refine (listProd_eq_of_eq hcons (by simp) (by simp)).trans ?_
    rw [listProd_append _ _ (List.cons_ne_nil _ _) (by simp), listProd_singleton, ih, map_mul,
      FreeSemigroup.lift_of]

private lemma hatMirrorWord_absorb_of_word_eq {n : ℕ} {α : Type*} [DecidableEq α]
    (P : Finset (FreeSemigroup α)) (hP : P.Nonempty) (tH : FreeSemigroup α)
    (htH : tH ∈ P) (qH : FreeSemigroup α) (hvars : qH.vars = tH.vars)
    (v : α → HatMirrorWordSemiring n) :
    (finsetToTerm P hP).realize v + qH.toTerm.realize v = (finsetToTerm P hP).realize v ∨
      ∃ (w : FreeSemigroup ℕ)
        (hw : w ∈ wordSubwords ({mirrorWord n} : Set (FreeSemigroup ℕ)))
        (g : α → MirrorWordFlatSemiring n),
        (∀ a ∈ tH.toList, v a = ZeroAdjunction.of (g a)) ∧
        listProd (tH.toList.map g) (by simp) = FlatWordSemiring.word w hw ∧
        (finsetToTerm P hP).realize v = ZeroAdjunction.of (FlatWordSemiring.word w hw) := by
  rw [realize_finsetToTerm, FreeSemigroup.realize_toTerm]
  have hvanish : FreeSemigroup.lift v tH = ZeroAdjunction.zero →
      FreeSemigroup.lift v qH = ZeroAdjunction.zero := fun htz ↦ by
    obtain ⟨a, ha, hva⟩ := (zeroAdjunction_lift_eq_zero_iff v tH).mp htz
    have ha' : a ∈ qH.toList := by
      rw [← FreeSemigroup.mem_vars, hvars, FreeSemigroup.mem_vars]; exact ha
    exact (zeroAdjunction_lift_eq_zero_iff v qH).mpr ⟨a, ha', hva⟩
  cases hf : finsetSum P hP (FreeSemigroup.lift v) with
  | zero =>
    left
    have ht_le : natLE (FreeSemigroup.lift v tH) ZeroAdjunction.zero := by
      rw [← hf]; exact natLE_finsetSum hP _ htH
    rw [zeroExtension_natLE_zero_iff] at ht_le
    rw [hvanish ht_le, ZeroAdjunction.zero_add]
  | of x =>
    cases x with
    | zero =>
      left
      let _ : IsFlatSemiring (MirrorWordFlatSemiring n) := mirrorWordFlat_isFlatSemiring n
      exact zeroExtension_of_zero_add (FlatWordSemiring.zero_eq.trans
        (FlatWordSemiring.flatZero_eq ⟨mirrorWord n, Set.mem_singleton _⟩).symm) _
    | word w hw =>
      have ht_le : natLE (FreeSemigroup.lift v tH)
          (ZeroAdjunction.of (FlatWordSemiring.word w hw)) := by
        rw [← hf]; exact natLE_finsetSum hP _ htH
      rcases hatMirrorWord_natLE_of_word ht_le with htz | htw
      · left; rw [hvanish htz, ZeroAdjunction.add_zero]
      · right
        have hg : ∀ a ∈ tH.toList, ∃ xa : MirrorWordFlatSemiring n,
            v a = ZeroAdjunction.of xa := fun a ha ↦ by
          cases h : v a with
          | zero =>
            have h0 := (zeroAdjunction_lift_eq_zero_iff v tH).mpr ⟨a, ha, h⟩
            rw [htw] at h0; cases h0
          | of xa => exact ⟨xa, rfl⟩
        let g : α → MirrorWordFlatSemiring n := fun a ↦
          match v a with | .zero => .zero | .of xa => xa
        have hg_eq : ∀ a ∈ tH.toList, v a = ZeroAdjunction.of (g a) := fun a ha ↦ by
          obtain ⟨xa, hxa⟩ := hg a ha; simp [g, hxa]
        rw [zeroAdjunction_lift_eq_of hg_eq, ZeroAdjunction.of_inj, ← listProd_map_lift] at htw
        exact ⟨w, hw, g, hg_eq, htw, rfl⟩

/-- **Proposition `lem:adjacent-graph` (validity in `W_n`)**: for every `n ≥ 1` and every
finite simple graph `H` with at least one edge, `W_n ⊨ β_{n,H}`. -/
theorem varietyW_satisfies_graphSepEq {W : Type} [DecidableEq W] [Fintype W]
    {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph W) (hH : ∃ u v, H.Adj u v) :
    ∀ A ∈ varietyW n,
      SatisfiesEquation A (graphSepEq n hn H hH).2.1 (graphSepEq n hn H hH).2.2 := by
  intro A hA
  rw [varietyW_def', mem_variety_iff] at hA
  apply hA (graphSepEq n hn H hH)
  dsimp only [graphSepEq]
  rw [satisfiesEquation_relabel_equiv]
  let u₀ := Classical.choose hH
  let v₀ := Classical.choose (Classical.choose_spec hH)
  have huv₀ : H.Adj u₀ v₀ := Classical.choose_spec (Classical.choose_spec hH)
  intro v
  rw [realize_addTerm, graphTerm_def]
  rcases n with _ | _ | k
  · omega
  · let tH : FreeSemigroup (GraphVar 1 W) := graphWordOne u₀ v₀
    have htH_mem : tH ∈ graphLang 1 H := mem_graphLang_one.mpr ⟨u₀, v₀, huv₀, rfl⟩
    rcases hatMirrorWord_absorb_of_word_eq (graphLang 1 H) (graphLang_nonempty (le_refl 1) hH)
        tH htH_mem (graphSepQueryWord 1 (le_refl 1) H hH)
        (graphSepQueryWord_one_vars H hH) v with habs | ⟨w, hw, g, _, hprod, _⟩
    · exact habs.symm
    · exfalso
      have hz := mirrorWordFlat_prod_length_gt_eq_zero (le_refl 1)
        (l := tH.toList.map g) (by simp) (by simp [tH, toList_graphWordOne])
      rw [hz] at hprod
      exact FlatWordSemiring.word_ne_zero w hw hprod.symm
  · let tH : FreeSemigroup (GraphVar (k + 2) W) := graphWordSucc k (fun _ ↦ false) u₀ v₀
    have htH_mem : tH ∈ graphLang (k + 2) H :=
      mem_graphLang_succ.mpr ⟨fun _ ↦ false, u₀, v₀, huv₀, rfl⟩
    rcases hatMirrorWord_absorb_of_word_eq (graphLang (k + 2) H)
        (graphLang_nonempty (by omega) hH) tH htH_mem (graphSepQueryWord (k + 2) (by omega) H hH)
        (graphSepQueryWord_succ_vars k H hH) v with habs | ⟨w, hw, g, hg_eq, hprod, hterm⟩
    · exact habs.symm
    · have hq_eq : ∀ a ∈ (graphSepQueryWord (k + 2) (by omega) H hH).toList,
          v a = ZeroAdjunction.of (g a) := fun a ha ↦ by
        have ha' : a ∈ tH.toList := by
          rw [← FreeSemigroup.mem_vars, ← graphSepQueryWord_succ_vars k H hH,
            FreeSemigroup.mem_vars]
          exact ha
        exact hg_eq a ha'
      have hout := mirrorWordFlat_length_prod_eq_mirrorWord (by omega : 1 ≤ k + 2)
        (l := tH.toList.map g) (by simp) (by simp [tH, toList_graphWordSucc]; omega) hprod
      have hout' : g (.inl (false, ⟨0, Nat.succ_pos k⟩)) =
          g (.inl (true, ⟨0, Nat.succ_pos k⟩)) := by
        have h0' : (tH.toList.map g)[0]'(by simp [tH, toList_graphWordSucc]) =
            g (.inl (false, ⟨0, Nat.succ_pos k⟩)) := by
          simp only [tH, toList_graphWordSucc, List.getElem_map, List.getElem_ofFn]
          rw [graphPos_zero]
        have hl' : (tH.toList.map g)[2 * (k + 2) - 1]'(by
              simp [tH, toList_graphWordSucc]; omega) =
            g (.inl (true, ⟨0, Nat.succ_pos k⟩)) := by
          simp only [tH, toList_graphWordSucc, List.getElem_map, List.getElem_ofFn]
          rw [show (⟨2 * (k + 2) - 1, by omega⟩ : Fin (2 * (k + 2))) =
              ⟨2 * k + 3, by omega⟩ from Fin.ext (show 2 * (k + 2) - 1 = 2 * k + 3 by omega),
            graphPos_last]
        exact h0'.symm.trans (hout.trans hl')
      have hmap_eq : (graphSepQueryWord (k + 2) (by omega) H hH).toList.map g =
          tH.toList.map g := by
        refine List.ext_getElem (by
          simp [tH, toList_graphWordSucc, graphSepQueryWord]) fun t h1 h2 ↦ ?_
        simp only [List.length_map, graphSepQueryWord, FreeSemigroup.toList_ofList,
          List.length_ofFn] at h1
        simp only [List.getElem_map, graphSepQueryWord, FreeSemigroup.toList_ofList,
          List.getElem_ofFn, graphSepQueryPos, tH, toList_graphWordSucc]
        split_ifs with h0 hlast
        · subst h0; rw [graphPos_zero]; exact hout'.symm
        · subst hlast; rw [graphPos_last]; exact hout'
        · rfl
      have hqlift : (graphSepQueryWord (k + 2) (by omega) H hH).toTerm.realize v =
          ZeroAdjunction.of (FlatWordSemiring.word w hw) := by
        rw [FreeSemigroup.realize_toTerm, zeroAdjunction_lift_eq_of hq_eq, ZeroAdjunction.of_inj,
          ← listProd_map_lift]
        exact (listProd_eq_of_eq hmap_eq _ _).trans hprod
      rw [hterm, hqlift, ZeroAdjunction.of_add_of, add_self]

private lemma mem_lift_nonemptyFinLang_of_mem {α β : Type*} [DecidableEq β]
    (σ : α → NonemptyFinLang β) (g : α → FreeSemigroup β) (p : FreeSemigroup α)
    (hg : ∀ a ∈ p.toList, g a ∈ (σ a).1) :
    FreeSemigroup.lift g p ∈ (FreeSemigroup.lift σ p).1 := by
  induction p using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    exact hg a (by simp)
  | @ih2 a q _ ih =>
    rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, NonemptyFinLang.coe_mul,
      mem_mulFinset]
    exact ⟨g a, hg a (by simp), FreeSemigroup.lift g q,
      ih fun b hb ↦ hg b (by simp [hb]), rfl⟩

private lemma length_lift_word_ge {α β : Type*} (g : α → FreeSemigroup β) (p : FreeSemigroup α) :
    p.toList.length ≤ (FreeSemigroup.lift g p).toList.length := by
  induction p using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of, FreeSemigroup.toList_of, List.length_singleton]
    exact List.length_pos_iff_ne_nil.mpr (g a).toList_ne_nil
  | @ih2 a q _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, List.singleton_append, List.length_cons, List.length_append]
    have ha : 1 ≤ (g a).toList.length := List.length_pos_iff_ne_nil.mpr (g a).toList_ne_nil
    omega

private lemma lift_word_eq_map_head_of_length_eq {α β : Type*} (g : α → FreeSemigroup β)
    (p : FreeSemigroup α) (hlen : (FreeSemigroup.lift g p).toList.length = p.toList.length) :
    (FreeSemigroup.lift g p).toList = p.toList.map (fun a ↦ (g a).head) := by
  induction p using FreeSemigroup.recOnMul with
  | ih1 a =>
    rw [FreeSemigroup.lift_of] at hlen ⊢
    rw [FreeSemigroup.toList_of, List.length_singleton] at hlen
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
    have hhd : (g a).head = c := by
      have h0 := congrArg List.head? hc
      rw [FreeSemigroup.toList_def] at h0
      simp only [List.head?_cons, Option.some.injEq] at h0
      exact h0
    rw [hc, FreeSemigroup.toList_of, List.map_singleton, hhd]
  | @ih2 a q _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, List.singleton_append, List.length_cons, List.length_append] at hlen
    have ha : 1 ≤ (g a).toList.length := List.length_pos_iff_ne_nil.mpr (g a).toList_ne_nil
    have hq : q.toList.length ≤ (FreeSemigroup.lift g q).toList.length := length_lift_word_ge g q
    have ha1 : (g a).toList.length = 1 := by omega
    have hq1 : (FreeSemigroup.lift g q).toList.length = q.toList.length := by omega
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp ha1
    have hhd : (g a).head = c := by
      have h0 := congrArg List.head? hc
      rw [FreeSemigroup.toList_def] at h0
      simp only [List.head?_cons, Option.some.injEq] at h0
      exact h0
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, List.singleton_append, List.map_cons, hc, hhd,
      List.singleton_append, ih hq1]

private lemma lift_single_comp {α β : Type*} [DecidableEq β] (f : α → β) (w : FreeSemigroup α) :
    FreeSemigroup.lift (fun z ↦ NonemptyFinLang.single (f z)) w =
      NonemptyFinLang.singleWord (FreeSemigroup.ofList (w.toList.map f) (by simp)) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    have h : FreeSemigroup.ofList ((FreeSemigroup.of a).toList.map f) (by simp) =
        FreeSemigroup.of (f a) := FreeSemigroup.toList_injective (by simp)
    rw [FreeSemigroup.lift_of, h]; rfl
  | @ih2 a q _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, ih]
    refine Subtype.ext (Finset.ext fun x ↦ ?_)
    simp only [NonemptyFinLang.coe_mul, NonemptyFinLang.coe_single,
      NonemptyFinLang.coe_singleWord, mem_mulFinset, Finset.mem_singleton, exists_eq_left]
    rw [show FreeSemigroup.of (f a) * FreeSemigroup.ofList (q.toList.map f) (by simp) =
        FreeSemigroup.ofList ((FreeSemigroup.of a * q).toList.map f) (by simp)
      from FreeSemigroup.toList_injective (by simp)]
    exact eq_comm

/-- **Proposition `lem:adjacent-graph` (homomorphism separation)**: for every `n ≥ 1`, finite
simple graph `G`, and finite simple graph `H` without isolated vertices and with at least one edge,
`T_{n,G} ⊨ β_{n,H}` if and only if there is no graph homomorphism `H →g G`. -/
theorem graphSemiring_satisfies_graphSepEq_iff {V W : Type} [DecidableEq V] [Fintype V]
    [DecidableEq W] [Fintype W] {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph V) (H : SimpleGraph W)
    (hH : ∃ u v, H.Adj u v) (hH_noIso : ∀ w : W, ∃ w' : W, H.Adj w w') :
    SatisfiesEquation (graphSemiring n G) (graphSepEq n hn H hH).2.1
        (graphSepEq n hn H hH).2.2 ↔ IsEmpty (H →g G) := by
  rw [← not_nonempty_iff, iff_not_comm]
  dsimp only [graphSepEq]
  rw [satisfiesEquation_relabel_equiv]
  constructor
  · rintro ⟨ψ⟩ hsat
    let f : GraphVar n W → GraphVar n V := fun
      | .inl a => .inl a
      | .inr w => .inr (ψ w)
    let σ : GraphVar n W → NonemptyFinLang (GraphVar n V) := fun z ↦
      NonemptyFinLang.single (f z)
    have hG_ne : (graphLang n G).Nonempty := by
      obtain ⟨u₀, v₀, huv₀⟩ := hH
      exact graphLang_nonempty hn ⟨ψ u₀, ψ v₀, ψ.map_rel huv₀⟩
    have hv := hsat (SyntacticQuotient.mk (graphLang n G : Set (FreeSemigroup (GraphVar n V))) ∘ σ)
    rw [HomClass.realize_term (SyntacticQuotient.mk _),
      HomClass.realize_term (SyntacticQuotient.mk _), SyntacticQuotient.mk_eq_iff,
      syntacticCongruence_rel] at hv
    have hF_sub : ∀ p ∈ ((graphTerm n hn H hH).realize σ).1,
        p ∈ (graphLang n G : Set (FreeSemigroup (GraphVar n V))) := by
      intro p hp
      have hle : natLE ((graphTerm n hn H hH).realize σ)
          (⟨graphLang n G, hG_ne⟩ : NonemptyFinLang (GraphVar n V)) := by
        rw [graphTerm_def, realize_finsetToTerm, finsetSum_natLE_iff]
        intro r hr
        rw [show σ = fun z ↦ NonemptyFinLang.single (f z) from rfl, lift_single_comp, natLE_iff]
        refine Subtype.ext (Finset.ext fun x ↦ ?_)
        simp only [NonemptyFinLang.coe_add, NonemptyFinLang.coe_singleWord, Finset.mem_union,
          Finset.mem_singleton]
        refine ⟨fun hx ↦ hx.elim (fun hx ↦ hx ▸ ?_) id, Or.inr⟩
        rcases n with _ | _ | k
        · omega
        · obtain ⟨u, v, huv, rfl⟩ := mem_graphLang_one.mp hr
          exact mem_graphLang_one.mpr ⟨ψ u, ψ v, ψ.map_rel huv,
            FreeSemigroup.toList_injective (by simp [toList_graphWordOne, f])⟩
        · obtain ⟨s, u, v, huv, rfl⟩ := mem_graphLang_succ.mp hr
          refine mem_graphLang_succ.mpr ⟨s, ψ u, ψ v, ψ.map_rel huv,
            FreeSemigroup.toList_injective (List.ext_getElem (by simp [toList_graphWordSucc])
              fun t ht1 ht2 ↦ ?_)⟩
          simp only [FreeSemigroup.toList_ofList, List.getElem_map, toList_graphWordSucc,
            List.getElem_ofFn, graphPos_def]
          split_ifs <;> rfl
      have hsub := natLE_iff.mp hle
      have hmem : p ∈ ((graphTerm n hn H hH).realize σ).1 ∪ graphLang n G :=
        Finset.mem_union_left _ hp
      change p ∈ ((graphTerm n hn H hH).realize σ + ⟨graphLang n G, hG_ne⟩).1 at hmem
      rw [hsub] at hmem
      exact Finset.mem_coe.mp hmem
    have hq_not :
        FreeSemigroup.ofList ((graphSepQueryWord n hn H hH).toList.map f) (by simp) ∉
          (graphLang n G : Set (FreeSemigroup (GraphVar n V))) := by
      intro hmem
      rcases n with _ | _ | k
      · omega
      · obtain ⟨u, v, _, heq⟩ := mem_graphLang_one.mp hmem
        have h0 := congrArg (fun x ↦ x.toList[0]?) heq
        simp [graphSepQueryWord, toList_graphWordOne, f] at h0
      · obtain ⟨s, u, v, _, heq⟩ := mem_graphLang_succ.mp hmem
        have h0 := congrArg (fun x ↦ x.toList[0]?) heq
        simp only [graphSepQueryWord, toList_graphWordSucc, FreeSemigroup.toList_ofList,
          List.getElem?_map, List.getElem?_ofFn, show 0 < 2 * (k + 2) by omega, ↓reduceDIte,
          Option.map_some, Option.some.injEq, graphSepQueryPos, ↓reduceIte, graphPos_zero,
          f] at h0
        cases h0
    have hmem_rhs :
        FreeSemigroup.ofList ((graphSepQueryWord n hn H hH).toList.map f) (by simp) ∈
          ((addTerm (graphTerm n hn H hH) (graphSepQueryWord n hn H hH).toTerm).realize σ).1 := by
      rw [realize_addTerm, FreeSemigroup.realize_toTerm, NonemptyFinLang.coe_add,
        Finset.mem_union]
      right
      rw [show σ = fun z ↦ NonemptyFinLang.single (f z) from rfl, lift_single_comp,
        NonemptyFinLang.coe_singleWord, Finset.mem_singleton]
    have hcontra := (hv [] []).mp (fun w hw ↦ by simpa using hF_sub w hw) _ hmem_rhs
    exact hq_not (by simpa using hcontra)
  · intro hnot
    classical
    obtain ⟨v, hv⟩ := not_forall.mp hnot
    choose σ hσ using fun z ↦ SyntacticQuotient.mk_surjective
      (graphLang n G : Set (FreeSemigroup (GraphVar n V))) (v z)
    have hv' : SyntacticQuotient.mk _ ∘ σ = v := funext hσ
    rw [← hv', HomClass.realize_term (SyntacticQuotient.mk _),
      HomClass.realize_term (SyntacticQuotient.mk _), SyntacticQuotient.mk_eq_iff,
      syntacticCongruence_rel] at hv
    let F := (graphTerm n hn H hH).realize σ
    let Q := (graphSepQueryWord n hn H hH).toTerm.realize σ
    have hctx : ∃ (l r : List (GraphVar n V)),
        (∀ w ∈ F.1, FreeSemigroup.wrapList l w r ∈
          (graphLang n G : Set (FreeSemigroup (GraphVar n V)))) := by
      by_contra hnone
      push Not at hnone
      apply hv
      intro l r
      constructor
      · intro hF; obtain ⟨w, hw, hnw⟩ := hnone l r; exact False.elim (hnw (hF w hw))
      · intro hFQ w hw
        exact hFQ w (by
          change w ∈ (F + Q).1
          rw [NonemptyFinLang.coe_add, Finset.mem_union]
          exact Or.inl hw)
    obtain ⟨l, r, hFr⟩ := hctx
    have hsub_F : ∀ p ∈ graphLang n H, ∀ w ∈ (FreeSemigroup.lift σ p).1, w ∈ F.1 := by
      intro p hp w hw
      have hle : natLE (FreeSemigroup.lift σ p) F := by
        dsimp only [F]; rw [graphTerm_def, realize_finsetToTerm]
        exact natLE_finsetSum (graphLang_nonempty hn hH) (FreeSemigroup.lift σ) hp
      have hmem : w ∈ (FreeSemigroup.lift σ p).1 ∪ F.1 := Finset.mem_union_left _ hw
      change w ∈ (FreeSemigroup.lift σ p + F).1 at hmem
      rwa [natLE_iff.mp hle] at hmem
    choose pick hpick using fun z : GraphVar n W ↦ (σ z).2
    have hlen_G : ∀ w ∈ graphLang n G, w.toList.length = if n = 1 then 3 else 2 * n := by
      intro w hw
      rcases n with _ | _ | k
      · omega
      · obtain ⟨u, v, _, rfl⟩ := mem_graphLang_one.mp hw; simp [toList_graphWordOne]
      · obtain ⟨s, u, v, _, rfl⟩ := mem_graphLang_succ.mp hw; simp [toList_graphWordSucc]; omega
    have hlen_H : ∀ p ∈ graphLang n H, p.toList.length = if n = 1 then 3 else 2 * n := by
      intro p hp
      rcases n with _ | _ | k
      · omega
      · obtain ⟨u, v, _, rfl⟩ := mem_graphLang_one.mp hp; simp [toList_graphWordOne]
      · obtain ⟨s, u, v, _, rfl⟩ := mem_graphLang_succ.mp hp; simp [toList_graphWordSucc]; omega
    have hwrap_eq : ∀ (p : FreeSemigroup (GraphVar n W)), p ∈ graphLang n H →
        ∀ (g : GraphVar n W → FreeSemigroup (GraphVar n V)), (∀ a, g a ∈ (σ a).1) →
        ∃ w' ∈ graphLang n G, p.toList.map (fun a ↦ (g a).head) = w'.toList := by
      intro p hp g hg_mem
      have hlift_in := hFr (FreeSemigroup.lift g p)
        (hsub_F p hp _ (mem_lift_nonemptyFinLang_of_mem σ g p fun a _ ↦ hg_mem a))
      have hl1 := hlen_G _ hlift_in
      have hl2 := length_lift_word_ge g p
      rw [FreeSemigroup.toList_wrapList, List.length_append, List.length_append] at hl1
      rw [hlen_H p hp] at hl2
      have hlr0 : l = [] ∧ r = [] := ⟨List.length_eq_zero_iff.mp (by omega),
        List.length_eq_zero_iff.mp (by omega)⟩
      have hlen_eq : (FreeSemigroup.lift g p).toList.length = p.toList.length := by
        rw [hlen_H p hp]; omega
      rw [hlr0.1, hlr0.2, FreeSemigroup.wrapList_nil] at hlift_in
      exact ⟨_, hlift_in, (lift_word_eq_map_head_of_length_eq g p hlen_eq).symm⟩
    have hedge_img : ∀ (w w' : W) (xw : FreeSemigroup (GraphVar n V))
        (xw' : FreeSemigroup (GraphVar n V)),
        H.Adj w w' → xw ∈ (σ (.inr w)).1 → xw' ∈ (σ (.inr w')).1 →
        ∃ (b b' : V), G.Adj b b' ∧ xw.head = .inr b ∧ xw'.head = .inr b' := by
      intro w w' xw xw' hadj hxw hxw'
      have hne : w ≠ w' := hadj.ne
      let g : GraphVar n W → FreeSemigroup (GraphVar n V) := fun a ↦
        if a = .inr w then xw else if a = .inr w' then xw' else pick a
      have hg_mem : ∀ a, g a ∈ (σ a).1 := fun a ↦ by
        dsimp only [g]
        split_ifs with h1 h2
        · exact h1 ▸ hxw
        · exact h2 ▸ hxw'
        · exact hpick a
      rcases n with _ | _ | k
      · omega
      · let p := graphWordOne w w'
        obtain ⟨u', hw', hl_eq⟩ :=
          hwrap_eq p (mem_graphLang_one.mpr ⟨w, w', hadj, rfl⟩) g hg_mem
        obtain ⟨b, b', hGbb, rfl⟩ := mem_graphLang_one.mp hw'
        dsimp only [p] at hl_eq
        rw [toList_graphWordOne, toList_graphWordOne] at hl_eq
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl_eq
        refine ⟨b, b', hGbb, ?_, ?_⟩
        · simpa [g] using hl_eq.2.1
        · simpa [g, hne.symm] using hl_eq.2.2
      · let p := graphWordSucc k (fun _ ↦ false) w w'
        obtain ⟨u', hw', hl_eq⟩ :=
          hwrap_eq p (mem_graphLang_succ.mpr ⟨fun _ ↦ false, w, w', hadj, rfl⟩) g hg_mem
        obtain ⟨s', b, b', hGbb, rfl⟩ := mem_graphLang_succ.mp hw'
        have hidx1 := congrArg (·[k + 1]?) hl_eq
        have hidx2 := congrArg (·[k + 2]?) hl_eq
        simp only [p, toList_graphWordSucc, List.getElem?_map,
          List.getElem?_ofFn, show k + 1 < 2 * (k + 2) by omega,
          show k + 2 < 2 * (k + 2) by omega, ↓reduceDIte, Option.map_some, Option.some.injEq,
          graphPos_mid_fst, graphPos_mid_snd] at hidx1 hidx2
        refine ⟨b, b', hGbb, ?_, ?_⟩
        · simpa [g] using hidx1
        · simpa [g, hne.symm] using hidx2
    have hψ : ∀ w : W, ∃ b : V, (pick (.inr w)).head = .inr b := fun w ↦ by
      obtain ⟨w', hadj⟩ := hH_noIso w
      obtain ⟨b, _, _, hbw, _⟩ := hedge_img w w' (pick (.inr w)) (pick (.inr w')) hadj
        (hpick (.inr w)) (hpick (.inr w'))
      exact ⟨b, hbw⟩
    choose ψ hψ_eq using hψ
    refine ⟨⟨ψ, fun {w w'} hadj ↦ ?_⟩⟩
    obtain ⟨b, b', hGbb, hbw, hbw'⟩ := hedge_img w w' (pick (.inr w)) (pick (.inr w')) hadj
      (hpick (.inr w)) (hpick (.inr w'))
    have h1 : ψ w = b := Sum.inr.inj ((hψ_eq w).symm.trans hbw)
    have h2 : ψ w' = b' := Sum.inr.inj ((hψ_eq w').symm.trans hbw')
    rwa [h1, h2]

end GraphSeparation

/-! ### Consecutive Continuum Intervals `thm:adjacent-cardinality` -/

section AdjacentIntervals

private lemma isCycle_of_odd_length_of_nodup_tail {α : Type*} {G : SimpleGraph α} {u : α}
    {w : G.Walk u u} (hodd : Odd w.length) (hnodup : w.support.tail.Nodup) : w.IsCycle := by
  cases w with
  | nil => simp at hodd
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa using hnodup)
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil =>
        simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hodd
        exact Nat.not_odd_iff.mpr rfl hodd
      | @cons _ z _ h₃ q'' =>
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with heq | hmem'
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · have hnodup' : (SimpleGraph.Walk.cons h₃ q'').support.Nodup := by
              have h := hqpath.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at h
              exact h.2
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup'
            exact hnodup'.1 (huy ▸ q''.end_mem_support)
        · have hx_in : x ∈ (SimpleGraph.Walk.cons h₃ q'').support :=
            SimpleGraph.Walk.snd_mem_support_of_mem_edges (SimpleGraph.Walk.cons h₃ q'') hmem'
          have h := hqpath.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at h
          exact h.1 hx_in

private lemma exists_closed_subwalk_of_not_nodup_support {α : Type*} {G : SimpleGraph α}
    {a b : α} (q : G.Walk a b) (hnodup : ¬ q.support.Nodup) :
    ∃ (z : α) (q₁ : G.Walk a z) (q₂ : G.Walk z z) (q₃ : G.Walk z b),
      0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
  classical
  induction q with
  | nil => simp at hnodup
  | @cons x y c h r ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    by_cases hxr : x ∈ r.support
    · refine ⟨x, .nil, .cons h (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
      simp
    · have hrnot : ¬ r.support.Nodup := fun hr ↦ hnodup ⟨hxr, hr⟩
      obtain ⟨z, r₁, r₂, r₃, hr₂, rfl⟩ := ih hrnot
      exact ⟨z, .cons h r₁, r₂, r₃, hr₂, by simp⟩

private lemma exists_isCycle_odd_length_le {α : Type*} {G : SimpleGraph α} {u : α}
    {w : G.Walk u u} (hodd : Odd w.length) :
    ∃ (v : α) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length := by
  suffices ∀ n, ∀ {u : α} (w : G.Walk u u), w.length = n → Odd w.length →
      ∃ (v : α) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ c.length ≤ w.length from
    this w.length w rfl hodd
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u w hlen hodd
    by_cases hnodup : w.support.tail.Nodup
    · exact ⟨u, w, isCycle_of_odd_length_of_nodup_tail hodd hnodup, hodd, le_rfl⟩
    · cases w with
      | nil => simp at hodd
      | @cons _ x _ h₁ q =>
        have hqnot : ¬ q.support.Nodup := by simpa using hnodup
        obtain ⟨z, q₁, q₂, q₃, hq₂pos, rfl⟩ := exists_closed_subwalk_of_not_nodup_support q hqnot
        let w' : G.Walk u u := SimpleGraph.Walk.cons h₁ (q₁.append q₃)
        have hsum : w'.length + q₂.length = n := by
          subst hlen
          simp only [w', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
          omega
        have hw'pos : 0 < w'.length := by simp [w']
        have hlt₁ : w'.length < n := by omega
        have hlt₂ : q₂.length < n := by omega
        have hodd_or : Odd w'.length ∨ Odd q₂.length := by
          by_contra! hneven
          exact (Nat.not_even_iff_odd.mpr (hlen ▸ hodd)) (hsum ▸ hneven.1.add hneven.2)
        rcases hodd_or with hoddw' | hoddq₂
        · obtain ⟨v, c, hc, hcodd, hcle⟩ := ih w'.length hlt₁ w' rfl hoddw'
          exact ⟨v, c, hc, hcodd, hcle.trans (by omega)⟩
        · obtain ⟨v, c, hc, hcodd, hcle⟩ := ih q₂.length hlt₂ q₂ rfl hoddq₂
          exact ⟨v, c, hc, hcodd, hcle.trans (by omega)⟩

/-- Finite non-isolated graphs of arbitrarily high odd-walk girth and chromatic number, obtained
by restricting Erdős's high-girth high-chromatic graphs to vertices of positive degree. -/
theorem exists_nonIso_erdos_graph (g k : ℕ) (hk : 3 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsBipartite ∧ (∀ (u : Fin n) (w : G.Walk u u), Odd w.length → g ≤ w.length) ∧
      (k : ℕ∞) ≤ G.chromaticNumber ∧
      (∀ v : Fin n, ∃ w : Fin n, G.Adj v w) ∧ (∃ u v : Fin n, G.Adj u v) := by
  classical
  obtain ⟨n₀, G₀, _, hgirth₀, hχ₀⟩ :=
    SimpleGraph.exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge g k
  have hχ₀3 : (3 : ℕ∞) ≤ G₀.chromaticNumber := le_trans (by exact_mod_cast hk) hχ₀
  let S : Set (Fin n₀) := { v | ∃ w, G₀.Adj v w }
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc1 : G₀.Colorable 1 := ⟨⟨fun _ ↦ 0, fun {u v} huv ↦ by
      have hu : u ∈ S := ⟨v, huv⟩
      rw [hemp] at hu
      exact hu.elim⟩⟩
    have hle : (3 : ℕ∞) ≤ (1 : ℕ∞) := hχ₀3.trans hc1.chromaticNumber_le
    exact absurd hle (by decide)
  let n : ℕ := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let G : SimpleGraph (Fin n) := (G₀.induce S).comap e.symm
  let φ : G ≃g G₀.induce S := SimpleGraph.Iso.comap e.symm (G₀.induce S)
  have hχ_ind : G₀.chromaticNumber ≤ (G₀.induce S).chromaticNumber := by
    refine SimpleGraph.chromaticNumber_le_of_forall_imp fun c hc ↦ ?_
    rcases c with _ | m
    · rw [SimpleGraph.colorable_zero_iff] at hc
      obtain ⟨u, hu⟩ := hS_ne
      exact False.elim (hc.false ⟨u, hu⟩)
    · obtain ⟨col⟩ := hc
      refine ⟨⟨fun v ↦ if hv : v ∈ S then col ⟨v, hv⟩ else 0, fun {u v} huv ↦ ?_⟩⟩
      have hu : u ∈ S := ⟨v, huv⟩
      have hv : v ∈ S := ⟨u, huv.symm⟩
      simp only [hu, hv, ↓reduceDIte]
      exact col.valid huv
  have hχ_eq : G.chromaticNumber = (G₀.induce S).chromaticNumber :=
    le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom φ.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom φ.symm.toHom)
  have hχG : (k : ℕ∞) ≤ G.chromaticNumber := hχ₀.trans (hχ_ind.trans_eq hχ_eq.symm)
  have hG_nb : ¬ G.IsBipartite := fun hb ↦ by
    have hχ3 : (3 : ℕ∞) ≤ G.chromaticNumber := le_trans (by exact_mod_cast hk) hχG
    have hle : (3 : ℕ∞) ≤ (2 : ℕ∞) := hχ3.trans hb.chromaticNumber_le
    exact absurd hle (by decide)
  let ψ₀ : G →g G₀ := ⟨fun v ↦ (e.symm v).1, fun hadj ↦ hadj⟩
  have hoddG : ∀ (u : Fin n) (w : G.Walk u u), Odd w.length → g ≤ w.length := fun u w hodd ↦ by
    have hodd' : Odd (w.map ψ₀).length := by simpa using hodd
    obtain ⟨_, c, hc, _, hcle⟩ := exists_isCycle_odd_length_le hodd'
    exact hgirth₀.trans (hc.girth_le_length.trans (hcle.trans_eq (w.length_map ψ₀)))
  have hnoIso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w := fun v ↦ by
    obtain ⟨w₀, hw₀⟩ := (e.symm v).2
    have hw₀S : w₀ ∈ S := ⟨(e.symm v).1, hw₀.symm⟩
    refine ⟨e ⟨w₀, hw₀S⟩, ?_⟩
    simpa [G] using hw₀
  have hpos : 0 < n := Fintype.card_pos_iff.mpr hS_ne.to_subtype
  obtain ⟨v₀, hv₀⟩ := hnoIso ⟨0, hpos⟩
  exact ⟨n, G, hG_nb, hoddG, hχG, hnoIso, ⟨0, hpos⟩, v₀, hv₀⟩

/-- A sequence of finite simple graphs `(m_j, G_j)` without isolated vertices whose vertex counts,
chromatic numbers, and odd-walk girths strictly increase (`≥ 3` and `≥ 5`). -/
noncomputable def erdosAntichainGraph : ℕ → Σ m : ℕ, SimpleGraph (Fin m)
  | 0 =>
    let ex := exists_nonIso_erdos_graph 5 3 (le_refl 3)
    ⟨ex.choose, ex.choose_spec.choose⟩
  | k + 1 =>
    let prev := erdosAntichainGraph k
    let ex := exists_nonIso_erdos_graph (max (prev.1 + 1) 5) (prev.1 + 3) (by omega)
    ⟨ex.choose, ex.choose_spec.choose⟩

private lemma erdosAntichainGraph_props (j : ℕ) :
    ¬ (erdosAntichainGraph j).2.IsBipartite ∧
    (∀ (u : Fin (erdosAntichainGraph j).1) (w : (erdosAntichainGraph j).2.Walk u u),
      Odd w.length → 5 ≤ w.length) ∧
    (3 : ℕ∞) ≤ (erdosAntichainGraph j).2.chromaticNumber ∧
    (∀ v : Fin (erdosAntichainGraph j).1, ∃ w, (erdosAntichainGraph j).2.Adj v w) ∧
    (∃ u v : Fin (erdosAntichainGraph j).1, (erdosAntichainGraph j).2.Adj u v) := by
  cases j with
  | zero =>
    let ex := exists_nonIso_erdos_graph 5 3 (le_refl 3)
    have hs := ex.choose_spec.choose_spec
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  | succ k =>
    let prev := erdosAntichainGraph k
    let ex := exists_nonIso_erdos_graph (max (prev.1 + 1) 5) (prev.1 + 3) (by omega)
    have hs := ex.choose_spec.choose_spec
    exact ⟨hs.1, fun u w hodd ↦ le_trans (le_max_right _ _) (hs.2.1 u w hodd),
      le_trans (by exact_mod_cast (by omega : 3 ≤ prev.1 + 3)) hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩

private lemma erdosAntichainGraph_odd_walk_ge (k : ℕ)
    {u : Fin (erdosAntichainGraph (k + 1)).1} (w : (erdosAntichainGraph (k + 1)).2.Walk u u)
    (hodd : Odd w.length) : max ((erdosAntichainGraph k).1 + 1) 5 ≤ w.length := by
  let prev := erdosAntichainGraph k
  let ex := exists_nonIso_erdos_graph (max (prev.1 + 1) 5) (prev.1 + 3) (by omega)
  exact ex.choose_spec.choose_spec.2.1 u w hodd

private lemma erdosAntichainGraph_hom_isEmpty {i j : ℕ} (hij : i ≠ j) :
    IsEmpty ((erdosAntichainGraph i).2 →g (erdosAntichainGraph j).2) := by
  have hstep_card : ∀ k, (erdosAntichainGraph k).1 < (erdosAntichainGraph (k + 1)).1 :=
    fun k ↦ by
      let prev := erdosAntichainGraph k
      let ex := exists_nonIso_erdos_graph (max (prev.1 + 1) 5) (prev.1 + 3) (by omega)
      have hs := ex.choose_spec.choose_spec
      have hle_card : ex.choose_spec.choose.chromaticNumber ≤ (ex.choose : ℕ∞) := by
        simpa using ex.choose_spec.choose.chromaticNumber_le_card
      have hge : ((prev.1 + 3 : ℕ) : ℕ∞) ≤ (ex.choose : ℕ∞) := hs.2.2.1.trans hle_card
      have hge' : prev.1 + 3 ≤ ex.choose := Nat.cast_le.mp hge
      change prev.1 < ex.choose
      omega
  have hstep_chi : ∀ k, (erdosAntichainGraph k).2.chromaticNumber <
      (erdosAntichainGraph (k + 1)).2.chromaticNumber := fun k ↦ by
    let prev := erdosAntichainGraph k
    let ex := exists_nonIso_erdos_graph (max (prev.1 + 1) 5) (prev.1 + 3) (by omega)
    have hs := ex.choose_spec.choose_spec
    have hle1 : prev.2.chromaticNumber ≤ (prev.1 : ℕ∞) := by
      simpa using prev.2.chromaticNumber_le_card
    have hlt : (prev.1 : ℕ∞) < ((prev.1 + 3 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : prev.1 < prev.1 + 3)
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hlt hs.2.2.1)
  have hmono_card : StrictMono (fun k ↦ (erdosAntichainGraph k).1) :=
    strictMono_nat_of_lt_succ hstep_card
  have hmono_chi : StrictMono (fun k ↦ (erdosAntichainGraph k).2.chromaticNumber) :=
    strictMono_nat_of_lt_succ hstep_chi
  refine ⟨fun ψ ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hnb := (erdosAntichainGraph_props i).1
    rw [SimpleGraph.isBipartite_iff_forall_walk_even_length] at hnb
    push Not at hnb
    obtain ⟨u, w, heven⟩ := hnb
    obtain ⟨v, c, hc, hodd, _⟩ := exists_isCycle_odd_length_le heven
    have hclen : c.length ≤ (erdosAntichainGraph i).1 := by
      have htail : c.support.tail.length = c.length := by
        rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
      simpa [htail, Fintype.card_fin] using hc.support_nodup.length_le_card
    cases j with
    | zero => omega
    | succ j' =>
      have hi_le : (erdosAntichainGraph i).1 ≤ (erdosAntichainGraph j').1 :=
        hmono_card.monotone (by omega : i ≤ j')
      have hmin := erdosAntichainGraph_odd_walk_ge j' (c.map ψ)
        (by rw [SimpleGraph.Walk.length_map]; exact hodd)
      rw [SimpleGraph.Walk.length_map] at hmin
      have hlt' : c.length < max ((erdosAntichainGraph j').1 + 1) 5 := by omega
      exact not_lt_of_ge hmin hlt'
  · have hle : (erdosAntichainGraph i).2.chromaticNumber ≤
        (erdosAntichainGraph j).2.chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom ψ
    exact not_lt_of_ge hle (hmono_chi hgt)

/-- Closed equational-variety interval `[K₁, K₂]` of equational varieties satisfying
`K₁ ⊆ K ⊆ K₂`. -/
def varietyInterval (K₁ K₂ : Set (Bundled.{0} addIdempSemiring.Structure)) :
    Set (Set (Bundled.{0} addIdempSemiring.Structure)) :=
  { K | IsEquationalVariety K ∧ K₁ ⊆ K ∧ K ⊆ K₂ }

private def termToNat {n : ℕ} : addIdempSemiring.Term (Fin n) → ℕ
  | .var i => Nat.pair 0 i.1
  | .func .add ts => Nat.pair 1 (Nat.pair (termToNat (ts 0)) (termToNat (ts 1)))
  | .func .mul ts => Nat.pair 2 (Nat.pair (termToNat (ts 0)) (termToNat (ts 1)))

private lemma termToNat_injective (n : ℕ) :
    Function.Injective (termToNat (n := n)) := by
  intro t₁
  induction t₁ using term_ind with
  | var i =>
    intro t₂ h
    rcases t₂ with j | ⟨f, _⟩
    · simp only [termToNat, Nat.pair_eq_pair] at h; exact congrArg Term.var (Fin.ext h.2)
    · cases f <;> simp [termToNat] at h
  | add s₁ s₂ ih₁ ih₂ =>
    intro t₂ h
    rcases t₂ with _ | ⟨f, rs⟩
    · simp [termToNat, addTerm_def] at h
    · cases f
      · simp only [termToNat, Nat.pair_eq_pair, addTerm_def, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        rw [addTerm_def]
        exact congrArg (Term.func addIdempAddFunc) (funext fun i ↦ by
          fin_cases i
          · exact ih₁ h.2.1
          · exact ih₂ h.2.2)
      · simp [termToNat, addTerm_def] at h
  | mul s₁ s₂ ih₁ ih₂ =>
    intro t₂ h
    rcases t₂ with _ | ⟨f, rs⟩
    · simp [termToNat, mulTerm_def] at h
    · cases f
      · simp [termToNat, mulTerm_def] at h
      · simp only [termToNat, Nat.pair_eq_pair, mulTerm_def, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        rw [mulTerm_def]
        exact congrArg (Term.func addIdempMulFunc) (funext fun i ↦ by
          fin_cases i
          · exact ih₁ h.2.1
          · exact ih₂ h.2.2)

private lemma countable_finEquation : Countable addIdempSemiring.FinEquation := by
  let enc : addIdempSemiring.FinEquation → ℕ × ℕ × ℕ := fun e ↦
    (e.1, termToNat e.2.1, termToNat e.2.2)
  refine Function.Injective.countable (f := enc) fun a b hab ↦ ?_
  rcases a with ⟨m, s₁, s₂⟩
  rcases b with ⟨n, t₁, t₂⟩
  simp only [enc, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, h1, h2⟩
  rw [termToNat_injective m h1, termToNat_injective m h2]

/-- Any collection of equational varieties in the ai-semiring signature has cardinality at most
`2^{ℵ₀}`. -/
theorem card_subvarieties_le_continuum
    (P : Set (Bundled.{0} addIdempSemiring.Structure) → Prop)
    (hvar : ∀ K, P K → IsEquationalVariety K) :
    Cardinal.mk { K // P K } ≤ Cardinal.continuum := by
  obtain ⟨e, he⟩ := @Countable.exists_injective_nat _ countable_finEquation
  have hfin : Cardinal.mk (Set addIdempSemiring.FinEquation) ≤ Cardinal.continuum.{0} := by
    rw [← Cardinal.mk_set_nat]
    exact Cardinal.mk_le_of_injective (Set.image_injective.mpr he)
  have hthy : Function.Injective (fun K : { K // P K } ↦ finEquationalTheory K.1) := by
    intro K₁ K₂ h
    dsimp only at h
    apply Subtype.ext
    have h₁ := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp (hvar K₁.1 K₁.2)
    have h₂ := isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp (hvar K₂.1 K₂.2)
    rw [h₁, h₂, h]
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective hthy
  simpa using hle.trans (Cardinal.lift_le.mpr hfin |>.trans_eq Cardinal.lift_continuum)

/-- **Theorem `thm:adjacent-cardinality` (order embedding)**: for every `n ≥ 1`, there is an
order embedding `(Set ℕ, ⊆) ↪o [W_n, W_{n+1}]`. -/
noncomputable def adjacent_varietyInterval_orderEmbedding {n : ℕ} (hn : 1 ≤ n) :
    Set ℕ ↪o varietyInterval (varietyW n) (varietyW (n + 1)) := by
  let G : ∀ j : ℕ, SimpleGraph (Fin (erdosAntichainGraph j).1) := fun j ↦ (erdosAntichainGraph j).2
  let K : Set ℕ → Set (Bundled.{0} addIdempSemiring.Structure) := fun J ↦
    varietyJoin (varietyW n)
      (varietyiSup fun j : J ↦ AddIdempSemiring.variety (graphSemiring n (G j.1)))
  have hmem : ∀ J, K J ∈ varietyInterval (varietyW n) (varietyW (n + 1)) := fun J ↦ by
    refine ⟨isEquationalVariety_varietyJoin _ _, subset_varietyJoin_left _ _, ?_⟩
    rw [varietyJoin_subset_iff (isEquationalVariety_varietyW (n + 1))]
    refine ⟨varietyW_subset_of_le hn (Nat.le_succ n), ?_⟩
    rw [varietyiSup_subset_iff (isEquationalVariety_varietyW (n + 1))]
    intro j
    exact variety_subset_of_mem (isEquationalVariety_varietyW (n + 1))
      (graphSemiring_mem_varietyW_succ hn (erdosAntichainGraph_props j.1).2.2.2.2)
  have hsub_imp : ∀ A B, K A ⊆ K B → A ⊆ B := fun A B hAB i hiA ↦ by
    by_contra hiB
    let H := G i
    have hH := (erdosAntichainGraph_props i).2.2.2.2
    have hH_noIso := (erdosAntichainGraph_props i).2.2.2.1
    let β := graphSepEq n hn H hH
    have hB_sat : ∀ S ∈ K B, SatisfiesEquation S β.2.1 β.2.2 := by
      rw [satisfiesEquation_varietyJoin_iff, satisfiesEquation_varietyiSup_iff]
      refine ⟨varietyW_satisfies_graphSepEq hn H hH, fun ⟨j, hjB⟩ S hS ↦ ?_⟩
      have hij : H →g G j → False := fun ψ ↦
        (@erdosAntichainGraph_hom_isEmpty i j (fun heq ↦ by subst heq; exact hiB hjB)).false ψ
      have hTsat : SatisfiesEquation (graphSemiring n (G j)) β.2.1 β.2.2 :=
        (graphSemiring_satisfies_graphSepEq_iff hn (G j) H hH hH_noIso).mpr ⟨hij⟩
      exact (mem_variety_iff.mp hS) β ((satisfiesEquation_iff_of_compatible
        (s₁ := @toStructure (graphSemiring n (G j)) _)
        (s₂ := instStructureSyntacticQuotient _)).mpr hTsat)
    have hTi_mem : bundled (graphSemiring n H) ∈ K A :=
      subset_varietyJoin_right _ _
        (subset_varietyiSup _ ⟨i, hiA⟩ (bundled_mem_variety _))
    have hTi_sat : SatisfiesEquation (graphSemiring n H) β.2.1 β.2.2 :=
      satisfiesEquation_bundled_iff.mp (hB_sat _ (hAB hTi_mem))
    have hnone := (graphSemiring_satisfies_graphSepEq_iff hn H H hH hH_noIso).mp hTi_sat
    exact hnone.false SimpleGraph.Hom.id
  refine ⟨⟨fun J ↦ ⟨K J, hmem J⟩, fun J₁ J₂ h ↦ ?_⟩, ?_⟩
  · have heq : K J₁ = K J₂ := congrArg Subtype.val h
    exact le_antisymm (hsub_imp J₁ J₂ heq.subset) (hsub_imp J₂ J₁ heq.symm.subset)
  · intro J₁ J₂
    change K J₁ ⊆ K J₂ ↔ J₁ ⊆ J₂
    refine ⟨hsub_imp J₁ J₂, fun hsub ↦ ?_⟩
    rw [varietyJoin_subset_iff (isEquationalVariety_varietyJoin _ _)]
    refine ⟨subset_varietyJoin_left _ _, ?_⟩
    rw [varietyiSup_subset_iff (isEquationalVariety_varietyJoin _ _)]
    intro ⟨j, hj⟩
    exact (subset_varietyiSup
      (fun x : J₂ ↦ AddIdempSemiring.variety (graphSemiring n (G x.1)))
      ⟨j, hsub hj⟩).trans (subset_varietyJoin_right _ _)

/-- **Theorem `thm:adjacent-cardinality`**: for every `n ≥ 1`, the interval `[W_n, W_{n+1}]`
has cardinality `2^{ℵ₀}`. -/
theorem card_adjacent_varietyInterval_eq_continuum {n : ℕ} (hn : 1 ≤ n) :
    Cardinal.mk (varietyInterval (varietyW n) (varietyW (n + 1))) = Cardinal.continuum := by
  refine le_antisymm (card_subvarieties_le_continuum _ fun _ h ↦ h.1) ?_
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective
    (adjacent_varietyInterval_orderEmbedding hn).injective
  simpa [Cardinal.mk_set_nat] using hle

end AdjacentIntervals

end Papers.arxiv_2610_23478
