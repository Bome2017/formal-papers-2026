module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Goncharov, Alexander S. Kulikov, and
   Georgie Levtsov, "Smaller Circuits for Bit Addition", lipics-stacs-2026-46, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2026.46. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2026_46.Layers
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `4.5n - 2m` Upper Bound (Theorem 1)

Formalizes Section 3 (Theorem 1):
- Paired/unpaired bit representation and Step 1 initial pairing (`pairUp`).
- Step 2 inductive column reduction using `pairedCarry`, `FA_paired`, `MDFA'`, and `MDFA`
  (`reducePairedCol`, `synthesis_upper_aux`).
- `bitAdd_size_mul_two_le` (`2 * size(BA_n^s) ≤ 9n - 4m`) and `bitAdd_size_le`
  (`size(BA_n^s) ≤ 4.5n - 2m`).
-/

public section

namespace Papers.lipics_stacs_2026_46

open Cslib Cslib.Circuits

private theorem synKeepAvail {n : ℕ} {s t : Set ((Fin n → Bool) → Bool)} {c : ℕ}
    (h : Synthesis fullBoolInterpretation s t c) :
    Synthesis fullBoolInterpretation s (s ∪ t) c :=
  (h.comp (Synthesis.of_subset Set.Subset.rfl)).mono Set.Subset.rfl
    (fun _ hx => by simp_all) (by omega)

private theorem perm_app_swap4 {α : Type*} (A B C D : List α) :
    ((A ++ B) ++ (C ++ D)).Perm ((A ++ C) ++ (B ++ D)) := by
  have h1 : (A ++ B ++ (C ++ D)).Perm (A ++ (B ++ (C ++ D))) := by
    simp only [List.append_assoc]; exact .refl _
  have h2 : (B ++ (C ++ D)).Perm (C ++ (B ++ D)) := List.perm_append_comm_assoc B C D
  exact h1.trans ((List.Perm.append_left A h2).trans (by
    simp only [List.append_assoc]; exact .refl _))

private theorem list_eq_map_pair_fst_const {α : Type*} (k : ℕ) :
    ∀ L : List (ℕ × α), (∀ p ∈ L, p.1 = k) → L = (L.map Prod.snd).map (k, ·)
  | [], _ => rfl
  | p :: ps, hp => by
    have hp0 := hp p (by simp)
    have hps := list_eq_map_pair_fst_const k ps (fun q hq => hp q (by simp [hq]))
    simp only [List.map_cons]
    rw [← hps]
    congr 1
    exact Prod.ext hp0 rfl

/-! ### Paired/Unpaired Bit Representation and Step 1 (Initial Pairing) -/

/-- A paired pair of bits `(v ⊕ u, v)` at significance `layer`, where `v` and `u` are available. -/
abbrev PairedItem (n : ℕ) := ℕ × ((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)

/-- An unpaired bit `b` at significance `layer`. -/
abbrev SingleItem (n : ℕ) := ℕ × ((Fin n → Bool) → Bool)

private def optSingle {n : ℕ} (k : ℕ) :
    Option ((Fin n → Bool) → Bool) → List (SingleItem n)
  | none => []
  | some c => [(k + 1, c)]

private def pairedToLayers {n : ℕ} (paired : List (PairedItem n)) :
    List (ℕ × ((Fin n → Bool) → Bool)) :=
  paired.flatMap fun p => [(p.1, fun x => xor (p.2.1 x) (p.2.2 x)), (p.1, p.2.1)]

private def pairedLayers {n : ℕ} (paired : List (PairedItem n)) : List ℕ :=
  paired.flatMap fun p => [p.1, p.1]

private def allLayers {n : ℕ} (paired : List (PairedItem n)) (singles : List (SingleItem n)) :
    List ℕ :=
  pairedLayers paired ++ singles.map Prod.fst

private def availOf {n : ℕ} (paired : List (PairedItem n)) (singles : List (SingleItem n)) :
    Set ((Fin n → Bool) → Bool) :=
  {g | ∃ p ∈ paired, g = p.2.1 ∨ g = p.2.2} ∪ {g | ∃ s ∈ singles, s.2 = g}

private theorem pairedToLayers_map_fst {n : ℕ} (paired : List (PairedItem n)) :
    (pairedToLayers paired).map Prod.fst = pairedLayers paired := by
  induction paired with
  | nil => simp [pairedToLayers, pairedLayers]
  | cons p ps ih =>
    simp only [pairedToLayers, pairedLayers, List.flatMap_cons, List.map_append, List.map_cons,
      List.cons_append] at ih ⊢
    rw [ih]
    rfl

private theorem pairedLayers_length {n : ℕ} (paired : List (PairedItem n)) :
    (pairedLayers paired).length = 2 * paired.length := by
  induction paired with
  | nil => simp [pairedLayers]
  | cons p ps ih =>
    simp only [pairedLayers, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem allLayers_length {n : ℕ} (paired : List (PairedItem n))
    (singles : List (SingleItem n)) :
    (allLayers paired singles).length = 2 * paired.length + singles.length := by
  simp [allLayers, pairedLayers_length]

private theorem evalLayerList_pairedToLayers_cons {n : ℕ} (p : PairedItem n)
    (ps : List (PairedItem n)) (x : Fin n → Bool) :
    evalLayerList (pairedToLayers (p :: ps)) x =
      ((xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat) * 2 ^ p.1 +
        evalLayerList (pairedToLayers ps) x := by
  simp only [pairedToLayers, List.flatMap_cons, evalLayerList_append]
  simp only [evalLayerList_cons, evalLayerList_nil, add_zero]
  ring

private theorem pairCol {n : ℕ} (k : ℕ) :
    ∀ (bits : List ((Fin n → Bool) → Bool)) (avail : Set ((Fin n → Bool) → Bool)),
      (∀ f ∈ bits, f ∈ avail) →
      ∃ (pCol : List (PairedItem n)) (sCol : List (SingleItem n)) (cost : ℕ),
        pCol.length = bits.length / 2 ∧
        sCol.length = bits.length % 2 ∧
        cost = pCol.length ∧
        (∀ p ∈ pCol, p.1 = k) ∧
        (∀ s ∈ sCol, s.1 = k) ∧
        (∀ x, evalLayerList (pairedToLayers pCol ++ sCol) x =
          evalLayerList (bits.map (k, ·)) x) ∧
        Synthesis fullBoolInterpretation avail (availOf pCol sCol) cost
  | [], avail, _ =>
    ⟨[], [], 0, by simp, by simp, rfl, fun _ h => by simp at h, fun _ h => by simp at h,
      fun _ => rfl, Synthesis.of_subset fun _ h => by simp [availOf] at h⟩
  | [a], avail, hav =>
    ⟨[], [(k, a)], 0, by simp, by simp, rfl, fun _ h => by simp at h,
      fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl,
      fun x => by simp [pairedToLayers, evalLayerList_singleton],
      Synthesis.of_subset fun g hg => by
        rcases hg with ⟨_, hp, _⟩ | ⟨s, hs, rfl⟩
        · simp at hp
        · simp only [List.mem_singleton] at hs; subst hs; exact hav a (by simp)⟩
  | a :: b :: rest, avail, hav => by
    obtain ⟨pCol, sCol, cost, hpL, hsL, hcL, hpK, hsK, har, hsyn⟩ :=
      pairCol k rest avail (fun f hf => hav f (by simp [hf]))
    let u : (Fin n → Bool) → Bool := fun x => xor (a x) (b x)
    have hxor : Synthesis fullBoolInterpretation avail {u} 1 :=
      Synthesis.full_op2 xor (hav a (by simp)) (hav b (by simp))
    have hcomp := hxor.comp (synKeepAvail (hsyn.mono Set.subset_union_left Set.Subset.rfl le_rfl))
    refine ⟨(k, b, u) :: pCol, sCol, 1 + cost, ?_, ?_, ?_, ?_, hsK, ?_, ?_⟩
    · simp [hpL]; omega
    · simp [hsL]; omega
    · simp [hcL]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hpK p hp'
    · intro x
      rw [evalLayerList_append, evalLayerList_pairedToLayers_cons]
      have harx := har x
      rw [evalLayerList_append] at harx
      have hxb : (xor (b x) (u x)).toNat + (b x).toNat = (a x).toNat + (b x).toNat := by
        dsimp only [u]; cases a x <;> cases b x <;> rfl
      have hr : evalLayerList ((a :: b :: rest).map (k, ·)) x =
          ((a x).toNat + (b x).toNat) * 2 ^ k + evalLayerList (rest.map (k, ·)) x := by
        simp only [List.map_cons, evalLayerList_cons]; ring
      rw [hr, ← harx, hxb]
      ring
    · refine hcomp.mono Set.Subset.rfl ?_ le_rfl
      intro g hg
      rcases hg with ⟨p, hp, hgp⟩ | ⟨s, hs, rfl⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rcases hgp with rfl | rfl
          · exact Or.inr (Or.inl (Or.inl (hav _ (by simp))))
          · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl ⟨p, hp', hgp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨s, hs, rfl⟩))

private theorem pairUp {n : ℕ} :
    ∀ (N : ℕ) (rem : List (SingleItem n)) (avail : Set ((Fin n → Bool) → Bool)),
      rem.length ≤ N →
      (∀ s ∈ rem, s.2 ∈ avail) →
      ∃ (paired : List (PairedItem n)) (singles : List (SingleItem n)) (cost : ℕ),
        2 * paired.length + singles.length = rem.length ∧
        cost = paired.length ∧
        (singles.map Prod.fst).Nodup ∧
        (allLayers paired singles).Perm (rem.map Prod.fst) ∧
        (∀ x, evalLayerList (pairedToLayers paired ++ singles) x = evalLayerList rem x) ∧
        Synthesis fullBoolInterpretation avail (availOf paired singles) cost
  | 0, rem, avail, hlen, _ => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨[], [], 0, rfl, rfl, List.nodup_nil, .refl _, fun _ => rfl,
      Synthesis.of_subset fun _ h => by simp [availOf] at h⟩
  | N + 1, rem, avail, hlen, hav => by
    by_cases hnil : rem = []
    · subst hnil
      exact ⟨[], [], 0, rfl, rfl, List.nodup_nil, .refl _, fun _ => rfl,
        Synthesis.of_subset fun _ h => by simp [availOf] at h⟩
    · have hne_keys : rem.map Prod.fst ≠ [] := by simp [hnil]
      let k := listMin (rem.map Prod.fst) hne_keys
      let atK := rem.filter (fun p => decide (p.1 = k))
      let gtK := rem.filter (fun p => decide (p.1 ≠ k))
      have hk_in : k ∈ rem.map Prod.fst := listMin_mem _ hne_keys
      have hatK_ne : atK ≠ [] := by
        intro h0
        rw [List.filter_eq_nil_iff] at h0
        rw [List.mem_map] at hk_in
        rcases hk_in with ⟨p, hp, hpk⟩
        exact absurd (by simp [hpk]) (h0 p hp)
      have hatK_len : 1 ≤ atK.length := List.length_pos_of_ne_nil hatK_ne
      have hatK_eq : ∀ p ∈ atK, p.1 = k := fun p hp => by
        simpa [atK] using (List.mem_filter.mp hp).2
      have hgtK_gt : ∀ p ∈ gtK, k < p.1 := fun p hp => by
        have hmem := (List.mem_filter.mp hp).1
        have hne : p.1 ≠ k := by simpa [gtK] using (List.mem_filter.mp hp).2
        have hle := listMin_le (rem.map Prod.fst) hne_keys (List.mem_map_of_mem hmem)
        omega
      have hperm_rem : rem.Perm (atK ++ gtK) := perm_filter_eq_append_ne Prod.fst k rem
      have hav_atK : ∀ f ∈ atK.map Prod.snd, f ∈ avail := by
        intro f hf
        rw [List.mem_map] at hf
        rcases hf with ⟨p, hp, rfl⟩
        exact hav p (List.mem_filter.mp hp).1
      obtain ⟨pCol, sCol, cCol, hpColL, hsColL, hcCol, hpColK, hsColK, harCol, hsynCol⟩ :=
        pairCol k (atK.map Prod.snd) avail hav_atK
      have hlen_rem : rem.length = atK.length + gtK.length := by
        simpa [List.length_append] using hperm_rem.length_eq
      have hgtK_len : gtK.length ≤ N := by omega
      obtain ⟨pRest, sRest, cRest, hlenR, hcR, hndR, hpermR, harR, hsynR⟩ :=
        pairUp N gtK avail hgtK_len (fun s hs => hav s (List.mem_filter.mp hs).1)
      have hsCol_nd : (sCol.map Prod.fst).Nodup := by
        have hle1 : (sCol.map Prod.fst).length ≤ 1 := by
          rw [List.length_map, hsColL]; omega
        rcases hlist : sCol.map Prod.fst with _ | ⟨a, rest⟩
        · exact List.nodup_nil
        · rw [hlist, List.length_cons] at hle1
          have hnil' : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil'
          simp
      have hsCol_disj : ∀ a ∈ sCol.map Prod.fst, a ∉ sRest.map Prod.fst := by
        intro a ha hm
        have hat : a = k := by
          rw [List.mem_map] at ha
          rcases ha with ⟨s, hs, rfl⟩
          exact hsColK s hs
        have hmem_gt : a ∈ gtK.map Prod.fst := by
          have : a ∈ allLayers pRest sRest := by simp [allLayers, hm]
          exact hpermR.mem_iff.mp this
        rw [List.mem_map] at hmem_gt
        rcases hmem_gt with ⟨p, hp, rfl⟩
        have := hgtK_gt p hp
        omega
      have hnd_all : ((sCol ++ sRest).map Prod.fst).Nodup := by
        rw [List.map_append]
        exact List.nodup_append.mpr ⟨hsCol_nd, hndR, fun a ha b hb => by
          rintro rfl; exact hsCol_disj a ha hb⟩
      have hperm_atK : atK.Perm ((atK.map Prod.snd).map (k, ·)) := by
        have heq : atK = (atK.map Prod.snd).map (k, ·) :=
          list_eq_map_pair_fst_const k atK hatK_eq
        rw [← heq]
      have hperm_layers :
          (allLayers (pCol ++ pRest) (sCol ++ sRest)).Perm (rem.map Prod.fst) := by
        have h1 : (allLayers (pCol ++ pRest) (sCol ++ sRest)).Perm
            ((allLayers pCol sCol) ++ (allLayers pRest sRest)) := by
          simp only [allLayers, pairedLayers, List.flatMap_append, List.map_append]
          exact perm_app_swap4 _ _ _ _
        have hcol_perm : (allLayers pCol sCol).Perm (atK.map Prod.fst) := by
          have hps : ((pairedToLayers pCol ++ sCol).map Prod.fst).Perm
              (((atK.map Prod.snd).map (k, ·)).map Prod.fst) := by
            have hall_k1 : ∀ a ∈ pairedToLayers pCol ++ sCol, a.1 = k := by
              intro a ha
              rcases List.mem_append.mp ha with ha1 | ha2
              · simp only [pairedToLayers, List.mem_flatMap] at ha1
                rcases ha1 with ⟨p, hp, hmem⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with rfl | rfl <;> exact hpColK p hp
              · exact hsColK a ha2
            have hlen1 : ((pairedToLayers pCol ++ sCol).map Prod.fst).length = atK.length := by
              simp only [List.length_map, List.length_append]
              have hpt : (pairedToLayers pCol).length = 2 * pCol.length := by
                rw [← List.length_map Prod.fst, pairedToLayers_map_fst, pairedLayers_length]
              rw [hpt, hpColL, hsColL]
              simp only [List.length_map]
              have hdm := Nat.div_add_mod atK.length 2
              omega
            have hrep1 : (pairedToLayers pCol ++ sCol).map Prod.fst =
                List.replicate atK.length k :=
              List.eq_replicate_iff.mpr ⟨hlen1, fun a ha => by
                rw [List.mem_map] at ha; rcases ha with ⟨b, hb, rfl⟩; exact hall_k1 b hb⟩
            have hrep2 : (((atK.map Prod.snd).map (k, ·)).map Prod.fst) =
                List.replicate atK.length k :=
              List.eq_replicate_iff.mpr ⟨by simp, fun a ha => by
                rw [List.mem_map] at ha; rcases ha with ⟨b, hb, rfl⟩
                rw [List.mem_map] at hb; rcases hb with ⟨y, _, rfl⟩; rfl⟩
            rw [hrep1, hrep2]
          have heq_map : (pairedToLayers pCol ++ sCol).map Prod.fst = allLayers pCol sCol := by
            rw [List.map_append, pairedToLayers_map_fst]; rfl
          rw [heq_map] at hps
          exact hps.trans (hperm_atK.map Prod.fst).symm
        exact h1.trans ((hcol_perm.append hpermR).trans
          (by simpa [List.map_append] using (hperm_rem.map Prod.fst).symm))
      have hcomp :=
        hsynCol.comp (synKeepAvail (hsynR.mono Set.subset_union_left Set.Subset.rfl le_rfl))
      refine ⟨pCol ++ pRest, sCol ++ sRest, cCol + cRest, ?_, ?_, hnd_all, hperm_layers, ?_, ?_⟩
      · simp only [List.length_append]
        have hdm := Nat.div_add_mod atK.length 2
        simp only [List.length_map] at hpColL hsColL
        omega
      · simp [hcCol, hcR]
      · intro x
        have h1 : evalLayerList (pairedToLayers (pCol ++ pRest) ++ (sCol ++ sRest)) x =
            evalLayerList (pairedToLayers pCol ++ sCol) x +
              evalLayerList (pairedToLayers pRest ++ sRest) x := by
          simp only [pairedToLayers, List.flatMap_append, evalLayerList_append]
          ring
        rw [h1, harCol x, harR x, evalLayerList_perm hperm_rem x, evalLayerList_append,
          evalLayerList_perm hperm_atK x]
      · refine hcomp.mono Set.Subset.rfl ?_ le_rfl
        intro g hg
        simp only [availOf, Set.mem_union, Set.mem_ofPred_eq] at hg ⊢
        rcases hg with ⟨p, hp, hgp⟩ | ⟨s, hs, hgs⟩
        · rcases List.mem_append.mp hp with hp1 | hp2
          · exact Or.inl (Or.inl ⟨p, hp1, hgp⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨p, hp2, hgp⟩))
        · rcases List.mem_append.mp hs with hs1 | hs2
          · exact Or.inl (Or.inr ⟨s, hs1, hgs⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨s, hs2, hgs⟩))

/-! ### Step 2: Carry Insertion, MDFA Chain, and Column Reduction -/

private def popAtLayer {n : ℕ} :
    List (SingleItem n) → ℕ → Option ((Fin n → Bool) → Bool) × List (SingleItem n)
  | [], _ => (none, [])
  | (l, b) :: rest, t =>
    if l = t then (some b, rest)
    else
      let r := popAtLayer rest t
      (r.1, (l, b) :: r.2)

private theorem popAtLayer_none {n : ℕ} {L L' : List (SingleItem n)} {t : ℕ}
    (h : popAtLayer L t = (none, L')) : L' = L ∧ ∀ p ∈ L, p.1 ≠ t := by
  induction L generalizing L' with
  | nil => simp only [popAtLayer, Prod.mk.injEq] at h; exact ⟨h.2.symm, fun _ hm => by simp at hm⟩
  | cons p ps ih =>
    rcases p with ⟨l, b⟩
    dsimp only [popAtLayer] at h
    split_ifs at h with hlt
    · simp at h
    · cases hps : popAtLayer ps t with
      | mk ob L0 =>
        rw [hps] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨h1, h2⟩ := ih hps
        refine ⟨by rw [h1], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hlt
        · exact h2 q hq'

private theorem popAtLayer_some {n : ℕ} {L L' : List (SingleItem n)} {t : ℕ}
    {b : (Fin n → Bool) → Bool} (h : popAtLayer L t = (some b, L')) :
    L.Perm ((t, b) :: L') ∧
    ((L.map Prod.fst).Nodup → (L'.map Prod.fst).Nodup ∧ ∀ p ∈ L', p.1 ≠ t) := by
  induction L generalizing L' with
  | nil => simp [popAtLayer] at h
  | cons p ps ih =>
    rcases p with ⟨l, c⟩
    dsimp only [popAtLayer] at h
    split_ifs at h with hlt
    · subst hlt
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨.refl _, fun hnd => ?_⟩
      rw [List.map_cons, List.nodup_cons] at hnd
      refine ⟨hnd.2, fun q hq heq => ?_⟩
      exact hnd.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
    · cases hps : popAtLayer ps t with
      | mk ob L0 =>
        rw [hps] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hperm, hnd_ih⟩ := ih hps
        refine ⟨(hperm.cons (l, c)).trans (List.Perm.swap ..), fun hnd => ?_⟩
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hnd2, hne2⟩ := hnd_ih hnd.2
        refine ⟨?_, fun q hq => ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => hnd.1 ((hperm.map Prod.fst).mem_iff.mpr (List.mem_cons_of_mem _ hm)),
            hnd2⟩
        · rcases List.mem_cons.mp hq with rfl | hq'
          · exact hlt
          · exact hne2 q hq'

private theorem insertSingleAt {n : ℕ} (k : ℕ) (c : (Fin n → Bool) → Bool)
    (gtPairs : List (PairedItem n)) (gtSingles : List (SingleItem n))
    (hgt_nd : (gtSingles.map Prod.fst).Nodup)
    (avail : Set ((Fin n → Bool) → Bool)) (hc : c ∈ avail)
    (havP : ∀ p ∈ gtPairs, p.2.1 ∈ avail ∧ p.2.2 ∈ avail)
    (havS : ∀ s ∈ gtSingles, s.2 ∈ avail) :
    ∃ (pOut : List (PairedItem n)) (sOut : List (SingleItem n)) (cost : ℕ),
      cost ≤ 1 ∧
      2 * pOut.length + sOut.length = 2 * gtPairs.length + gtSingles.length + 1 ∧
      (sOut.map Prod.fst).Nodup ∧
      (allLayers pOut sOut).Perm ((k + 1) :: allLayers gtPairs gtSingles) ∧
      (∀ x, evalLayerList (pairedToLayers pOut ++ sOut) x =
        (c x).toNat * 2 ^ (k + 1) + evalLayerList (pairedToLayers gtPairs ++ gtSingles) x) ∧
      Synthesis fullBoolInterpretation avail (availOf pOut sOut) cost := by
  cases hpop : popAtLayer gtSingles (k + 1) with
  | mk ob sRest =>
    cases ob with
    | none =>
      obtain ⟨rfl, hne⟩ := popAtLayer_none hpop
      refine ⟨gtPairs, (k + 1, c) :: sRest, 0, by omega, by simp; omega, ?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hgt_nd⟩
        rw [List.mem_map] at hm
        rcases hm with ⟨p, hp, hpk⟩
        exact hne p hp hpk
      · simp only [allLayers, List.map_cons]
        exact List.perm_middle
      · intro x
        simp only [evalLayerList_append]
        have hev : evalLayerList ((k + 1, c) :: sRest) x =
            (c x).toNat * 2 ^ (k + 1) + evalLayerList sRest x := by
          simp [evalLayerList_cons]
        rw [hev]
        ring
      · refine Synthesis.of_subset ?_
        intro g hg
        rcases hg with ⟨p, hp, hgp⟩ | ⟨s, hs, rfl⟩
        · rcases hgp with rfl | rfl
          · exact (havP p hp).1
          · exact (havP p hp).2
        · rcases List.mem_cons.mp hs with rfl | hs'
          · exact hc
          · exact havS s hs'
    | some b =>
      obtain ⟨hperm, hnd_res⟩ := popAtLayer_some hpop
      obtain ⟨hnd_sRest, _⟩ := hnd_res hgt_nd
      have hb_av : b ∈ avail := havS (k + 1, b) (hperm.mem_iff.mpr (List.mem_cons_self ..))
      let u : (Fin n → Bool) → Bool := fun x => xor (b x) (c x)
      have hsyn := synKeepAvail (Synthesis.full_op2 xor hb_av hc)
      refine ⟨(k + 1, b, u) :: gtPairs, sRest, 1, le_rfl, ?_, hnd_sRest, ?_, ?_, ?_⟩
      · have hlen := hperm.length_eq
        simp only [List.length_cons] at hlen ⊢
        omega
      · simp only [allLayers, pairedLayers, List.flatMap_cons, List.cons_append, List.nil_append]
        have hp1 : ((gtSingles.map Prod.fst)).Perm ((k + 1) :: sRest.map Prod.fst) :=
          hperm.map Prod.fst
        have hp2 : ((k + 1) :: ((k + 1) :: (pairedLayers gtPairs ++ sRest.map Prod.fst))).Perm
            ((k + 1) :: (pairedLayers gtPairs ++ ((k + 1) :: sRest.map Prod.fst))) :=
          List.Perm.cons (k + 1) List.perm_middle.symm
        exact hp2.trans ((List.Perm.append_left _ hp1.symm).cons (k + 1))
      · intro x
        rw [evalLayerList_append, evalLayerList_pairedToLayers_cons, evalLayerList_append,
          evalLayerList_perm hperm x]
        have hxb : (xor (b x) (u x)).toNat + (b x).toNat = (c x).toNat + (b x).toNat := by
          dsimp only [u]; cases b x <;> cases c x <;> rfl
        have hcons : evalLayerList ((k + 1, b) :: sRest) x =
            (b x).toNat * 2 ^ (k + 1) + evalLayerList sRest x := by
          simp [evalLayerList_cons]
        rw [hcons,
          show ((xor (b x) (u x)).toNat + (b x).toNat) = (c x).toNat + (b x).toNat from hxb]
        ring
      · refine hsyn.mono Set.Subset.rfl ?_ le_rfl
        intro g hg
        rcases hg with ⟨p, hp, hgp⟩ | ⟨s, hs, rfl⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · rcases hgp with rfl | rfl
            · exact Or.inl hb_av
            · exact Or.inr rfl
          · rcases hgp with rfl | rfl
            · exact Or.inl (havP p hp').1
            · exact Or.inl (havP p hp').2
        · exact Or.inl (havS s (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hs)))

private theorem mdfaChain {n : ℕ} (k : ℕ) :
    ∀ (ps : List (((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)))
      (u0 : (Fin n → Bool) → Bool) (avail : Set ((Fin n → Bool) → Bool)),
      ps.length % 2 = 0 →
      u0 ∈ avail →
      (∀ p ∈ ps, p.1 ∈ avail ∧ p.2 ∈ avail) →
      ∃ (sumBit : (Fin n → Bool) → Bool) (carries : List (PairedItem n)) (cost : ℕ),
        carries.length = ps.length / 2 ∧
        cost = 8 * (ps.length / 2) ∧
        (∀ p ∈ carries, p.1 = k + 1) ∧
        (∀ x, (u0 x).toNat +
            (ps.map fun p => (xor (p.1 x) (p.2 x)).toNat + (p.1 x).toNat).sum =
          (sumBit x).toNat +
            2 * (carries.map fun p => (xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat).sum) ∧
        Synthesis fullBoolInterpretation avail (insert sumBit (availOf carries [])) cost
  | [], u0, avail, _, hu0, _ =>
    ⟨u0, [], 0, by simp, by simp, fun _ h => by simp at h, fun _ => by simp,
      Synthesis.of_subset fun g hg => by
        rcases hg with rfl | hg'
        · exact hu0
        · simp [availOf] at hg'⟩
  | [p], _, _, hmod, _, _ => by simp at hmod
  | p1 :: p2 :: rest, u0, avail, hmod, hu0, hav => by
    let s1 : (Fin n → Bool) → Bool := fun x => mdfaSum (p1.2 x) (u0 x) (p2.2 x)
    let a1 : (Fin n → Bool) → Bool := fun x => mdfaCarryFst (p1.1 x) (p1.2 x) (u0 x)
    let b1 : (Fin n → Bool) → Bool :=
      fun x => mdfaCarryXor (p1.1 x) (p1.2 x) (u0 x) (p2.1 x) (p2.2 x)
    have hp1 := hav p1 (by simp)
    have hp2 := hav p2 (by simp)
    have hmdfa := synthesis_mdfa hp1.1 hp1.2 hu0 hp2.1 hp2.2
    let avail' := avail ∪ {s1, a1, b1}
    have hmod' : rest.length % 2 = 0 := by simp at hmod; omega
    obtain ⟨sumBit, carries, cost, hclen, hccost, hck, harith, hsyn⟩ :=
      mdfaChain k rest s1 avail' hmod' (by simp [avail', s1])
        (fun p hp => ⟨Or.inl (hav p (by simp [hp])).1, Or.inl (hav p (by simp [hp])).2⟩)
    have hcomp := hmdfa.comp (synKeepAvail hsyn)
    refine ⟨sumBit, (k + 1, a1, b1) :: carries, 8 + cost, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hclen]; omega
    · simp [hccost]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · rfl
      · exact hck p hp'
    · intro x
      have hm_x := mdfa_arith (p1.1 x) (p1.2 x) (u0 x) (p2.1 x) (p2.2 x)
      have hr_x := harith x
      simp only [List.map_cons, List.sum_cons] at hr_x ⊢
      dsimp only [s1, a1, b1] at hm_x hr_x ⊢
      linarith
    · refine hcomp.mono Set.Subset.rfl ?_ le_rfl
      intro g hg
      simp only [availOf, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hg ⊢
      rcases hg with rfl | ⟨p, hp, hgp⟩ | ⟨s, hs, _⟩
      · tauto
      · rcases List.mem_cons.mp hp with rfl | hp'
        · rcases hgp with rfl | rfl <;> tauto
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp', hgp⟩)))
      · simp at hs

private theorem reducePairedCol {n : ℕ} (k : ℕ)
    (atKPairs : List (((Fin n → Bool) → Bool) × ((Fin n → Bool) → Bool)))
    (atKSingle : Option ((Fin n → Bool) → Bool))
    (hle : 1 ≤ 2 * atKPairs.length + (if atKSingle.isSome then 1 else 0))
    (avail : Set ((Fin n → Bool) → Bool))
    (havP : ∀ p ∈ atKPairs, p.1 ∈ avail ∧ p.2 ∈ avail)
    (havS : ∀ s, atKSingle = some s → s ∈ avail) :
    ∃ (sumBit : (Fin n → Bool) → Bool)
      (carryPairs : List (PairedItem n))
      (carrySingle : Option ((Fin n → Bool) → Bool))
      (cost : ℕ),
      2 * carryPairs.length + (if carrySingle.isSome then 1 else 0) =
        (2 * atKPairs.length + (if atKSingle.isSome then 1 else 0)) / 2 ∧
      cost + (if carrySingle.isSome then 1 else 0) ≤
        4 * ((2 * atKPairs.length + (if atKSingle.isSome then 1 else 0)) -
          (2 * atKPairs.length + (if atKSingle.isSome then 1 else 0)) / 2) - 2 ∧
      (∀ p ∈ carryPairs, p.1 = k + 1) ∧
      (∀ x, (atKPairs.map fun p => (xor (p.1 x) (p.2 x)).toNat + (p.1 x).toNat).sum +
          Option.elim atKSingle 0 (fun s => (s x).toNat) =
        (sumBit x).toNat +
          2 * ((carryPairs.map fun p =>
              (xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat).sum +
            Option.elim carrySingle 0 (fun c => (c x).toNat))) ∧
      Synthesis fullBoolInterpretation avail
        (insert sumBit (availOf carryPairs (optSingle k carrySingle)))
        cost := by
  rcases atKPairs with _ | ⟨p0, rest⟩
  · cases hs_opt : atKSingle with
    | none => simp [hs_opt] at hle
    | some s =>
      refine ⟨s, [], none, 0, by simp, by simp, fun _ h => by simp at h,
        fun _ => by simp, ?_⟩
      exact Synthesis.of_subset fun g hg => by
        rcases hg with rfl | hg'
        · exact havS g hs_opt
        · simp [availOf, optSingle] at hg'
  · cases rest with
    | nil =>
      have hp0 := havP p0 (by simp)
      cases hs_opt : atKSingle with
      | none =>
        let c : (Fin n → Bool) → Bool := fun x => pairedCarry (p0.1 x) (p0.2 x)
        have hsyn := synKeepAvail (synthesis_pairedCarry hp0.1 hp0.2)
        refine ⟨p0.2, [], some c, 1, by simp, by simp, fun _ h => by simp at h,
          fun x => by simp [pairedCarry_arith, c], ?_⟩
        refine hsyn.mono Set.Subset.rfl ?_ le_rfl
        intro g hg
        rcases hg with rfl | hg'
        · exact Or.inl hp0.2
        · rcases hg' with ⟨_, hp, _⟩ | ⟨s, hs, rfl⟩
          · simp at hp
          · rw [optSingle, List.mem_singleton] at hs; subst hs; exact Or.inr rfl
      | some s =>
        have hs := havS s hs_opt
        let sb : (Fin n → Bool) → Bool := fun x => pfaSum (p0.2 x) (s x)
        let cb : (Fin n → Bool) → Bool := fun x => pfaCarry (p0.1 x) (p0.2 x) (s x)
        have hsyn := synKeepAvail (synthesis_pairedFullAdder hp0.1 hp0.2 hs)
        refine ⟨sb, [], some cb, 4, by simp, by simp, fun _ h => by simp at h,
          fun x => by simp [pfa_arith, sb, cb], ?_⟩
        refine hsyn.mono Set.Subset.rfl ?_ le_rfl
        intro g hg
        rcases hg with rfl | hg'
        · exact Or.inr (Or.inl rfl)
        · rcases hg' with ⟨_, hp, _⟩ | ⟨s', hs', rfl⟩
          · simp at hp
          · rw [optSingle, List.mem_singleton] at hs'; subst hs'; exact Or.inr (Or.inr rfl)
    | cons p1 rest2 =>
      rcases Nat.mod_two_eq_zero_or_one (p0 :: p1 :: rest2).length with hmod | hmod
      · have hev : rest2.length % 2 = 0 := by
          simp only [List.length_cons] at hmod; omega
        cases hs_opt : atKSingle with
        | none =>
          have hp0 := havP p0 (by simp)
          have hp1 := havP p1 (by simp)
          let u' : (Fin n → Bool) → Bool := fun x => mdfa'Sum (p0.2 x) (p1.2 x)
          let a' : (Fin n → Bool) → Bool := fun x => mdfa'CarryFst (p0.1 x) (p0.2 x)
          let b' : (Fin n → Bool) → Bool :=
            fun x => mdfa'CarryXor (p0.1 x) (p0.2 x) (p1.1 x) (p1.2 x)
          have hmdfa' := synthesis_mdfa' hp0.1 hp0.2 hp1.1 hp1.2
          let avail' := avail ∪ {u', a', b'}
          obtain ⟨sumBit, carries, cost, hclen, hccost, hck, harith, hsyn⟩ :=
            mdfaChain k rest2 u' avail' hev (by simp [avail', u'])
              (fun p hp => ⟨Or.inl (havP p (by simp [hp])).1, Or.inl (havP p (by simp [hp])).2⟩)
          have hcomp := hmdfa'.comp (synKeepAvail hsyn)
          refine ⟨sumBit, (k + 1, a', b') :: carries, none, 6 + cost, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, hclen,
              List.length_cons]
            have hdm := Nat.div_add_mod rest2.length 2
            omega
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero, hccost,
              List.length_cons]
            have hdm := Nat.div_add_mod rest2.length 2
            omega
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · rfl
            · exact hck p hp'
          · intro x
            have hm' := mdfa'_arith (p0.1 x) (p0.2 x) (p1.1 x) (p1.2 x)
            have hr := harith x
            simp only [List.map_cons, List.sum_cons, Option.elim_none, add_zero] at hr ⊢
            dsimp only [u', a', b'] at hm' hr ⊢
            linarith
          · refine hcomp.mono Set.Subset.rfl ?_ le_rfl
            intro g hg
            simp only [availOf, optSingle, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff, Set.mem_ofPred_eq] at hg ⊢
            rcases hg with rfl | ⟨p, hp, hgp⟩ | ⟨s, hs, _⟩
            · tauto
            · rcases List.mem_cons.mp hp with rfl | hp'
              · rcases hgp with rfl | rfl <;> tauto
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp', hgp⟩)))
            · simp at hs
        | some s =>
          have hs := havS s hs_opt
          obtain ⟨sumBit, carries, cost, hclen, hccost, hck, harith, hsyn⟩ :=
            mdfaChain k (p0 :: p1 :: rest2) s avail hmod hs havP
          refine ⟨sumBit, carries, none, cost, ?_, ?_, hck, ?_, ?_⟩
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero,
              Option.isSome_some, hclen]
            have hdm := Nat.div_add_mod (p0 :: p1 :: rest2).length 2
            omega
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero,
              Option.isSome_some, hccost]
            have hdm := Nat.div_add_mod (p0 :: p1 :: rest2).length 2
            omega
          · intro x
            have hr := harith x
            simp only [List.map_cons, List.sum_cons, Option.elim_some, Option.elim_none,
              add_zero] at hr ⊢
            linarith
          · simpa [availOf, optSingle] using hsyn
      · have hev : (p1 :: rest2).length % 2 = 0 := by
          simp only [List.length_cons] at hmod ⊢; omega
        have hp0 := havP p0 (by simp)
        cases hs_opt : atKSingle with
        | none =>
          let c0 : (Fin n → Bool) → Bool := fun x => pairedCarry (p0.1 x) (p0.2 x)
          have hc_syn := synthesis_pairedCarry hp0.1 hp0.2
          let avail' := avail ∪ {c0}
          obtain ⟨sumBit, carries, cost, hclen, hccost, hck, harith, hsyn⟩ :=
            mdfaChain k (p1 :: rest2) p0.2 avail' hev (Or.inl hp0.2)
              (fun p hp => ⟨Or.inl (havP p (by simp [hp])).1, Or.inl (havP p (by simp [hp])).2⟩)
          have hcomp := hc_syn.comp (synKeepAvail hsyn)
          refine ⟨sumBit, carries, some c0, 1 + cost, ?_, ?_, hck, ?_, ?_⟩
          · simp only [Option.isSome_some, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
              add_zero, hclen, List.length_cons]
            have hdiv0 : 2 * (rest2.length + 1 + 1) / 2 = rest2.length + 2 :=
              Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hdiv0]
            have hdm := Nat.div_add_mod (rest2.length + 1) 2
            have hev' : (rest2.length + 1) % 2 = 0 := hev
            omega
          · simp only [Option.isSome_some, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
              add_zero, hccost, List.length_cons]
            have hdiv0 : 2 * (rest2.length + 1 + 1) / 2 = rest2.length + 2 :=
              Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hdiv0]
            have hdm := Nat.div_add_mod (rest2.length + 1) 2
            have hev' : (rest2.length + 1) % 2 = 0 := hev
            omega
          · intro x
            have hpc := pairedCarry_arith (p0.1 x) (p0.2 x)
            have hr := harith x
            simp only [List.map_cons, List.sum_cons, Option.elim_none, Option.elim_some,
              add_zero] at hr ⊢
            dsimp only [c0] at hr ⊢
            linarith
          · refine hcomp.mono Set.Subset.rfl ?_ le_rfl
            intro g hg
            simp only [availOf, optSingle, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff, Set.mem_ofPred_eq] at hg ⊢
            rcases hg with rfl | ⟨p, hp, hgp⟩ | ⟨s, hs, rfl⟩
            · tauto
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hgp⟩)))
            · rw [List.mem_singleton] at hs; subst hs; exact Or.inl rfl
        | some s =>
          have hs := havS s hs_opt
          let u' : (Fin n → Bool) → Bool := fun x => pfaSum (p0.2 x) (s x)
          let c0 : (Fin n → Bool) → Bool := fun x => pfaCarry (p0.1 x) (p0.2 x) (s x)
          have hpfa := synthesis_pairedFullAdder hp0.1 hp0.2 hs
          let avail' := avail ∪ {u', c0}
          obtain ⟨sumBit, carries, cost, hclen, hccost, hck, harith, hsyn⟩ :=
            mdfaChain k (p1 :: rest2) u' avail' hev (by simp [avail', u'])
              (fun p hp => ⟨Or.inl (havP p (by simp [hp])).1, Or.inl (havP p (by simp [hp])).2⟩)
          have hcomp := hpfa.comp (synKeepAvail hsyn)
          refine ⟨sumBit, carries, some c0, 4 + cost, ?_, ?_, hck, ?_, ?_⟩
          · simp only [Option.isSome_some, ↓reduceIte, hclen, List.length_cons]
            have hdiv1 : (2 * (rest2.length + 1 + 1) + 1) / 2 = rest2.length + 2 :=
              Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hdiv1]
            have hdm := Nat.div_add_mod (rest2.length + 1) 2
            have hev' : (rest2.length + 1) % 2 = 0 := hev
            omega
          · simp only [Option.isSome_some, ↓reduceIte, hccost, List.length_cons]
            have hdiv1 : (2 * (rest2.length + 1 + 1) + 1) / 2 = rest2.length + 2 :=
              Nat.div_eq_of_lt_le (by omega) (by omega)
            rw [hdiv1]
            have hdm := Nat.div_add_mod (rest2.length + 1) 2
            have hev' : (rest2.length + 1) % 2 = 0 := hev
            omega
          · intro x
            have hpfa_x := pfa_arith (p0.1 x) (p0.2 x) (s x)
            have hr := harith x
            simp only [List.map_cons, List.sum_cons, Option.elim_some] at hr ⊢
            dsimp only [u', c0] at hpfa_x hr ⊢
            linarith
          · refine hcomp.mono Set.Subset.rfl ?_ le_rfl
            intro g hg
            simp only [availOf, optSingle, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff, Set.mem_ofPred_eq] at hg ⊢
            rcases hg with rfl | ⟨p, hp, hgp⟩ | ⟨s', hs', rfl⟩
            · tauto
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hgp⟩)))
            · rw [List.mem_singleton] at hs'; subst hs'; tauto

private theorem pairedToLayers_perm {n : ℕ} :
    ∀ {l₁ l₂ : List (PairedItem n)}, l₁.Perm l₂ →
      (pairedToLayers l₁).Perm (pairedToLayers l₂)
  | _, _, .nil => .nil
  | _, _, .cons x h => by
    simp only [pairedToLayers, List.flatMap_cons]
    exact (pairedToLayers_perm h).append_left _
  | _, _, .swap x y l => by
    simp only [pairedToLayers, List.flatMap_cons, ← List.append_assoc]
    exact .append_right _ (List.perm_append_comm ..)
  | _, _, .trans h1 h2 =>
    (pairedToLayers_perm h1).trans (pairedToLayers_perm h2)

private theorem evalLayerList_pairedToLayers_const {n : ℕ} (k : ℕ) :
    ∀ (ps : List (PairedItem n)) (_ : ∀ p ∈ ps, p.1 = k) (x : Fin n → Bool),
      evalLayerList (pairedToLayers ps) x =
        (ps.map fun p => (xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat).sum * 2 ^ k
  | [], _, _ => by simp [pairedToLayers, evalLayerList_nil]
  | q :: qs, hq, x => by
    have h1 := hq q (by simp)
    have ih := evalLayerList_pairedToLayers_const k qs (fun r hr => hq r (by simp [hr])) x
    rw [evalLayerList_pairedToLayers_cons, ih, h1]
    simp only [List.map_cons, List.sum_cons]
    ring

private theorem synthesis_upper_aux {n : ℕ} (s : Fin n → ℕ) :
    ∀ (N : ℕ) (done : List (SingleItem n))
      (paired : List (PairedItem n)) (singles : List (SingleItem n)),
      2 * paired.length + singles.length ≤ N →
      (done.map Prod.fst).Nodup →
      (singles.map Prod.fst).Nodup →
      (∀ d ∈ done, ∀ a ∈ allLayers paired singles, d.1 < a) →
      (done.map Prod.fst).toFinset ∪ activeSet (allLayers paired singles) = activePositions s →
      (∀ x, evalLayerList done x + evalLayerList (pairedToLayers paired ++ singles) x =
        weightedSum s x) →
      Synthesis fullBoolInterpretation
        (inputs n ∪ {g | ∃ d ∈ done, d.2 = g} ∪ availOf paired singles)
        (Set.range fun j : Fin (outCount s) => fun x => bitAdd s x j)
        (4 * (2 * paired.length + singles.length) -
          2 * (activeSet (allLayers paired singles)).card) := by
  intro N
  induction N with
  | zero =>
    intro done paired singles hlen hd hsd hord hact hsum
    have hplen : paired = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hslen : singles = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hplen; subst hslen
    have hnil : allLayers ([] : List (PairedItem n)) [] = [] := rfl
    rw [hnil, activeSet_empty, List.length_nil]
    simp only [mul_zero, Finset.card_empty, tsub_zero]
    have hact0 : (done.map Prod.fst).toFinset = activePositions s := by
      simpa [hnil, activeSet_empty] using hact
    have hsum0 : ∀ x, evalLayerList done x = weightedSum s x := fun x => by
      simpa [pairedToLayers, evalLayerList_nil] using hsum x
    exact Synthesis.of_subset ((bitAdd_subset_done s done hd hact0 hsum0).trans (by
      intro g hg; exact Set.mem_union_left _ (Set.mem_union_right _ hg)))
  | succ N ih =>
    intro done paired singles hlen hd hsd hord hact hsum
    by_cases he : allLayers paired singles = []
    · have hplen : paired = [] := by
        have hlen0 : (allLayers paired singles).length = 0 := by simp [he]
        rw [allLayers_length] at hlen0
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hslen : singles = [] := by
        have hlen0 : (allLayers paired singles).length = 0 := by simp [he]
        rw [allLayers_length] at hlen0
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hplen; subst hslen
      have hact0 : (done.map Prod.fst).toFinset = activePositions s := by
        simpa [he, activeSet_empty] using hact
      have hsum0 : ∀ x, evalLayerList done x = weightedSum s x := fun x => by
        simpa [pairedToLayers, evalLayerList_nil] using hsum x
      rw [he, activeSet_empty, List.length_nil]
      simp only [mul_zero, Finset.card_empty, tsub_zero]
      exact Synthesis.of_subset ((bitAdd_subset_done s done hd hact0 hsum0).trans (by
        intro g hg; exact Set.mem_union_left _ (Set.mem_union_right _ hg)))
    · let k := listMin (allLayers paired singles) he
      have hk_in : k ∈ allLayers paired singles := listMin_mem _ he
      let atKP := paired.filter (fun p => decide (p.1 = k))
      let gtKP := paired.filter (fun p => decide (p.1 ≠ k))
      let atKS := singles.filter (fun p => decide (p.1 = k))
      let gtKS := singles.filter (fun p => decide (p.1 ≠ k))
      have hpermP : paired.Perm (atKP ++ gtKP) := perm_filter_eq_append_ne Prod.fst k paired
      have hpermS : singles.Perm (atKS ++ gtKS) := perm_filter_eq_append_ne Prod.fst k singles
      have hatKP_eq : ∀ p ∈ atKP, p.1 = k := fun p hp => by
        simpa [atKP] using (List.mem_filter.mp hp).2
      have hgtKP_gt : ∀ p ∈ gtKP, k < p.1 := fun p hp => by
        have hmem := (List.mem_filter.mp hp).1
        have hne : p.1 ≠ k := by simpa [gtKP] using (List.mem_filter.mp hp).2
        have hmemL : p.1 ∈ allLayers paired singles := by
          simp only [allLayers, pairedLayers, List.mem_append, List.mem_flatMap]
          exact Or.inl ⟨p, hmem, by simp⟩
        have hle := listMin_le (allLayers paired singles) he hmemL
        omega
      have hatKS_eq : ∀ p ∈ atKS, p.1 = k := fun p hp => by
        simpa [atKS] using (List.mem_filter.mp hp).2
      have hgtKS_gt : ∀ p ∈ gtKS, k < p.1 := fun p hp => by
        have hmem := (List.mem_filter.mp hp).1
        have hne : p.1 ≠ k := by simpa [gtKS] using (List.mem_filter.mp hp).2
        have hmemL : p.1 ∈ allLayers paired singles := by
          simp only [allLayers, List.mem_append, List.mem_map]
          exact Or.inr ⟨p, hmem, rfl⟩
        have hle := listMin_le (allLayers paired singles) he hmemL
        omega
      have hatKS_nd : (atKS.map Prod.fst).Nodup := by
        have hnd_app : ((atKS ++ gtKS).map Prod.fst).Nodup :=
          (hpermS.map Prod.fst).nodup_iff.mp hsd
        rw [List.map_append] at hnd_app
        exact hnd_app.of_append_left
      have hatKS_len_le : atKS.length ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ atKS.length := by omega
        obtain ⟨a, b, t, hat⟩ : ∃ a b t, atKS = a :: b :: t := by
          rcases h_at : atKS with _ | ⟨a, _ | ⟨b, t⟩⟩
          · simp [h_at] at h2
          · simp [h_at] at h2
          · exact ⟨a, b, t, rfl⟩
        have ha := hatKS_eq a (by simp [hat])
        have hb := hatKS_eq b (by simp [hat])
        rw [hat, List.map_cons, List.map_cons, List.nodup_cons] at hatKS_nd
        exact hatKS_nd.1 (by simp [ha, hb])
      let atKS_opt : Option ((Fin n → Bool) → Bool) := atKS.head?.map Prod.snd
      have hatKS_opt_eq : atKS_opt = none ∧ atKS = [] ∨
          ∃ s0, atKS_opt = some s0.2 ∧ atKS = [s0] := by
        rcases hat : atKS with _ | ⟨s0, rest⟩
        · exact Or.inl ⟨by simp [atKS_opt, hat], rfl⟩
        · rw [hat, List.length_cons] at hatKS_len_le
          have hnil' : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hnil'
          exact Or.inr ⟨s0, by simp [atKS_opt, hat], rfl⟩
      have hlen_atKS : atKS.length = (if atKS_opt.isSome then 1 else 0) := by
        rcases hatKS_opt_eq with ⟨h1, h2⟩ | ⟨s0, h1, h2⟩ <;> simp [h1, h2]
      have hl_pos : 1 ≤ 2 * atKP.length + (if atKS_opt.isSome then 1 else 0) := by
        by_contra h0
        have hat0 : atKP = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hso0 : atKS_opt = none := by
          rcases hatKS_opt_eq with ⟨h1, _⟩ | ⟨s0, h1, _⟩
          · exact h1
          · rw [h1] at h0; simp at h0
        have hs0 : atKS = [] := by
          rcases hatKS_opt_eq with ⟨_, h2⟩ | ⟨s0, h1, _⟩
          · exact h2
          · rw [hso0] at h1; cases h1
        rcases List.mem_append.mp hk_in with hkP | hkS
        · simp only [pairedLayers, List.mem_flatMap] at hkP
          rcases hkP with ⟨p, hp, hpk⟩
          have hm : p ∈ atKP ++ gtKP := hpermP.mem_iff.mp hp
          rcases List.mem_append.mp hm with hp1 | hp2
          · simp [hat0] at hp1
          · have := hgtKP_gt p hp2
            simp at hpk
            omega
        · rw [List.mem_map] at hkS
          rcases hkS with ⟨s0, hs0', hsk⟩
          have hm : s0 ∈ atKS ++ gtKS := hpermS.mem_iff.mp hs0'
          rcases List.mem_append.mp hm with hs1 | hs2
          · simp [hs0] at hs1
          · have := hgtKS_gt s0 hs2; omega
      let avail := inputs n ∪ {g | ∃ d ∈ done, d.2 = g} ∪ availOf paired singles
      have havP_atK : ∀ p ∈ atKP.map Prod.snd, p.1 ∈ avail ∧ p.2 ∈ avail := by
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hq' := (List.mem_filter.mp hq).1
        exact ⟨Or.inr (Or.inl ⟨q, hq', Or.inl rfl⟩), Or.inr (Or.inl ⟨q, hq', Or.inr rfl⟩)⟩
      have havS_atK : ∀ s0, atKS_opt = some s0 → s0 ∈ avail := by
        intro s0 hs0
        rcases hatKS_opt_eq with ⟨h1, _⟩ | ⟨q, h1, hq⟩
        · rw [hs0] at h1; cases h1
        · rw [hs0] at h1
          injection h1 with hq2
          subst hq2
          have hq_mem : q ∈ atKS := by rw [hq]; exact List.mem_cons_self
          exact Or.inr (Or.inr ⟨q, (List.mem_filter.mp hq_mem).1, rfl⟩)
      obtain ⟨sumBit, carryPairs, carrySingle, colCost, hclen, hccost, hcK, harith, hcol_syn⟩ :=
        reducePairedCol k (atKP.map Prod.snd) atKS_opt (by simpa using hl_pos) avail
          havP_atK havS_atK
      let done' := (k, sumBit) :: done
      let avail1 := avail ∪ insert sumBit (availOf carryPairs (optSingle k carrySingle))
      have hgtKS_nd : (gtKS.map Prod.fst).Nodup := by
        have hnd_app : ((atKS ++ gtKS).map Prod.fst).Nodup :=
          (hpermS.map Prod.fst).nodup_iff.mp hsd
        rw [List.map_append] at hnd_app
        exact hnd_app.of_append_right
      have hmerge :
          ∃ (paired' : List (PairedItem n)) (singles' : List (SingleItem n)) (mergeCost : ℕ),
            mergeCost ≤ (if carrySingle.isSome then 1 else 0) ∧
            2 * paired'.length + singles'.length =
              2 * (carryPairs ++ gtKP).length +
                ((if carrySingle.isSome then 1 else 0) + gtKS.length) ∧
            (singles'.map Prod.fst).Nodup ∧
            (allLayers paired' singles').Perm
              (List.replicate (2 * carryPairs.length + (if carrySingle.isSome then 1 else 0))
                (k + 1) ++
                (pairedLayers gtKP ++ gtKS.map Prod.fst)) ∧
            (∀ x, evalLayerList (pairedToLayers paired' ++ singles') x =
              evalLayerList (pairedToLayers (carryPairs ++ gtKP) ++
                (optSingle k carrySingle ++ gtKS)) x) ∧
            Synthesis fullBoolInterpretation avail1 (availOf paired' singles') mergeCost := by
        have havP_rem : ∀ p ∈ carryPairs ++ gtKP, p.2.1 ∈ avail1 ∧ p.2.2 ∈ avail1 := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact ⟨Or.inr (Or.inr (Or.inl ⟨p, hp1, Or.inl rfl⟩)),
              Or.inr (Or.inr (Or.inl ⟨p, hp1, Or.inr rfl⟩))⟩
          · have hq := (List.mem_filter.mp hp2).1
            exact ⟨Or.inl (Or.inr (Or.inl ⟨p, hq, Or.inl rfl⟩)),
              Or.inl (Or.inr (Or.inl ⟨p, hq, Or.inr rfl⟩))⟩
        have havS_rem : ∀ s0 ∈ gtKS, s0.2 ∈ avail1 := fun s0 hs0 =>
          Or.inl (Or.inr (Or.inr ⟨s0, (List.mem_filter.mp hs0).1, rfl⟩))
        cases hcSing : carrySingle with
        | none =>
          refine ⟨carryPairs ++ gtKP, gtKS, 0, by simp, by simp, hgtKS_nd, ?_, ?_, ?_⟩
          · have hrep : pairedLayers carryPairs =
                List.replicate (2 * carryPairs.length) (k + 1) := by
              refine List.eq_replicate_iff.mpr ⟨pairedLayers_length carryPairs, fun a ha => ?_⟩
              simp only [pairedLayers, List.mem_flatMap] at ha
              rcases ha with ⟨p, hp, hmem⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> exact hcK p hp
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero,
              allLayers, pairedLayers, List.flatMap_append, List.append_assoc]
            have hrep' : carryPairs.flatMap (fun p => [p.1, p.1]) =
                List.replicate (2 * carryPairs.length) (k + 1) := hrep
            rw [hrep']
          · intro x; simp [optSingle]
          · refine Synthesis.of_subset ?_
            intro g hg
            rcases hg with ⟨p, hp, hgp⟩ | ⟨s0, hs0, rfl⟩
            · rcases hgp with rfl | rfl
              · exact (havP_rem p hp).1
              · exact (havP_rem p hp).2
            · exact havS_rem s0 hs0
        | some c =>
          have hc_av : c ∈ avail1 := by
            refine Or.inr (Or.inr (Or.inr ⟨(k + 1, c), ?_, rfl⟩))
            simp [optSingle, hcSing]
          obtain ⟨pOut, sOut, mCost, hmCost, hmLen, hmNd, hmPerm, hmEval, hmSyn⟩ :=
            insertSingleAt k c (carryPairs ++ gtKP) gtKS hgtKS_nd avail1 hc_av
              havP_rem havS_rem
          refine ⟨pOut, sOut, mCost, by simp [hmCost], ?_, hmNd, ?_, ?_, hmSyn⟩
          · simp only [Option.isSome_some, ↓reduceIte, List.length_append] at hmLen ⊢
            omega
          · have hrep : pairedLayers carryPairs =
                List.replicate (2 * carryPairs.length) (k + 1) := by
              refine List.eq_replicate_iff.mpr ⟨pairedLayers_length carryPairs, fun a ha => ?_⟩
              simp only [pairedLayers, List.mem_flatMap] at ha
              rcases ha with ⟨p, hp, hmem⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> exact hcK p hp
            have hperm_mid : ((k + 1) :: allLayers (carryPairs ++ gtKP) gtKS).Perm
                (List.replicate (2 * carryPairs.length + 1) (k + 1) ++
                  (pairedLayers gtKP ++ gtKS.map Prod.fst)) := by
              have hlen_c : ((k + 1) :: pairedLayers carryPairs).Perm
                  (List.replicate (2 * carryPairs.length + 1) (k + 1)) := by
                rw [hrep, List.replicate_succ]
              have heq_l : ((k + 1) :: allLayers (carryPairs ++ gtKP) gtKS) =
                  ((k + 1) :: pairedLayers carryPairs) ++ (pairedLayers gtKP ++ gtKS.map Prod.fst)
                    := by
                simp only [allLayers, pairedLayers, List.flatMap_append, List.cons_append,
                  List.append_assoc]
              rw [heq_l]
              exact List.Perm.append_right _ hlen_c
            exact hmPerm.trans hperm_mid
          · intro x
            rw [hmEval x]
            simp only [optSingle, pairedToLayers, List.flatMap_append, evalLayerList_append]
            rw [show evalLayerList [(k + 1, c)] x = (c x).toNat * 2 ^ (k + 1) by
              simp [evalLayerList_singleton]]
            ring
      obtain ⟨paired', singles', mergeCost, hmCost, hmLen, hsd', hmPerm, hmEval, hmSyn⟩ := hmerge
      have hd' : (done'.map Prod.fst).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hd⟩
        rw [List.mem_map] at hmem
        rcases hmem with ⟨d, hd0, hdk⟩
        have hlt := hord d hd0 k hk_in
        omega
      let l := 2 * atKP.length + (if atKS_opt.isSome then 1 else 0)
      have hl_pos' : 1 ≤ l := hl_pos
      have hmPerm_old : (allLayers paired singles).Perm
          (List.replicate l k ++ (pairedLayers gtKP ++ gtKS.map Prod.fst)) := by
        have hp1 : (pairedLayers paired).Perm (pairedLayers atKP ++ pairedLayers gtKP) := by
          simpa [pairedLayers] using (hpermP.flatMap (fun _ _ => List.Perm.refl _))
        have hs1 : (singles.map Prod.fst).Perm (atKS.map Prod.fst ++ gtKS.map Prod.fst) := by
          simpa [List.map_append] using hpermS.map Prod.fst
        have hp_atK : pairedLayers atKP = List.replicate (2 * atKP.length) k :=
          List.eq_replicate_iff.mpr ⟨pairedLayers_length atKP, fun a ha => by
            simp only [pairedLayers, List.mem_flatMap] at ha
            rcases ha with ⟨p, hp, hmem⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl <;> exact hatKP_eq p hp⟩
        have hs_atK : atKS.map Prod.fst =
            List.replicate (if atKS_opt.isSome then 1 else 0) k :=
          List.eq_replicate_iff.mpr ⟨by simp [hlen_atKS], fun a ha => by
            rw [List.mem_map] at ha; rcases ha with ⟨s0, hs0, rfl⟩; exact hatKS_eq s0 hs0⟩
        have h1 : (allLayers paired singles).Perm
            ((pairedLayers atKP ++ atKS.map Prod.fst) ++
              (pairedLayers gtKP ++ gtKS.map Prod.fst)) := by
          simp only [allLayers]
          exact (hp1.append hs1).trans (perm_app_swap4 _ _ _ _)
        rw [hp_atK, hs_atK, ← List.replicate_add] at h1
        exact h1
      have hgt_all : ∀ a ∈ pairedLayers gtKP ++ gtKS.map Prod.fst, k < a := by
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · simp only [pairedLayers, List.mem_flatMap] at ha1
          rcases ha1 with ⟨p, hp, hmem⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> exact hgtKP_gt p hp
        · rw [List.mem_map] at ha2
          rcases ha2 with ⟨s0, hs0, rfl⟩
          exact hgtKS_gt s0 hs0
      have hord' : ∀ d ∈ done', ∀ a ∈ allLayers paired' singles', d.1 < a := by
        intro d hd0 a ha
        have ha_gt : k < a := by
          have ha_mem := hmPerm.mem_iff.mp ha
          rcases List.mem_append.mp ha_mem with ha1 | ha2
          · rw [List.mem_replicate] at ha1; omega
          · exact hgt_all a ha2
        rcases List.mem_cons.mp hd0 with rfl | hd0'
        · exact ha_gt
        · have hd_lt := hord d hd0' k hk_in
          omega
      have hred := activeSet_reduce_min k l hl_pos' (pairedLayers gtKP ++ gtKS.map Prod.fst)
        hgt_all
      have hact_old : activeSet (allLayers paired singles) =
          activeSet (List.replicate l k ++ (pairedLayers gtKP ++ gtKS.map Prod.fst)) :=
        activeSet_perm hmPerm_old
      have hact_new : activeSet (allLayers paired' singles') =
          (activeSet (allLayers paired singles)).erase k := by
        have hclen' : 2 * carryPairs.length + (if carrySingle.isSome then 1 else 0) = l / 2 :=
          by simpa [l] using hclen
        have hmPerm' := hmPerm
        rw [hclen'] at hmPerm'
        rw [activeSet_perm hmPerm', hred.2, ← hact_old]
      have hact' :
          (done'.map Prod.fst).toFinset ∪ activeSet (allLayers paired' singles') =
            activePositions s := by
        have hk_old : k ∈ activeSet (allLayers paired singles) := by rw [hact_old]; exact hred.1
        rw [List.map_cons, List.toFinset_cons, hact_new, ← hact]
        ext a
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases ha : a = k <;> simp [ha, hk_old]
      have hsum' : ∀ x, evalLayerList done' x +
          evalLayerList (pairedToLayers paired' ++ singles') x = weightedSum s x := by
        intro x
        rw [← hsum x]
        have hp_perm : (pairedToLayers paired ++ singles).Perm
            ((pairedToLayers atKP ++ atKS) ++ (pairedToLayers gtKP ++ gtKS)) := by
          have hp1 : (pairedToLayers paired).Perm
              (pairedToLayers atKP ++ pairedToLayers gtKP) := by
            simpa [pairedToLayers, List.flatMap_append] using pairedToLayers_perm hpermP
          exact (hp1.append hpermS).trans (perm_app_swap4 _ _ _ _)
        rw [evalLayerList_perm hp_perm x, evalLayerList_append]
        have hev_lhs : evalLayerList (pairedToLayers paired') x + evalLayerList singles' x =
            (evalLayerList (pairedToLayers carryPairs) x +
              evalLayerList (optSingle k carrySingle) x) +
            (evalLayerList (pairedToLayers gtKP) x + evalLayerList gtKS x) := by
          have hm0 := hmEval x
          simp only [pairedToLayers, List.flatMap_append, evalLayerList_append] at hm0 ⊢
          linarith
        have hev_atKP : evalLayerList (pairedToLayers atKP) x =
            ((atKP.map Prod.snd).map fun p =>
              (xor (p.1 x) (p.2 x)).toNat + (p.1 x).toNat).sum * 2 ^ k := by
          simpa [List.map_map, Function.comp_def] using
            evalLayerList_pairedToLayers_const k atKP hatKP_eq x
        have hev_atKS : evalLayerList atKS x =
            (Option.elim atKS_opt 0 fun s0 => (s0 x).toNat) * 2 ^ k := by
          rcases hatKS_opt_eq with ⟨h1, h2⟩ | ⟨s0, h1, h2⟩
          · simp [h1, h2, evalLayerList_nil]
          · have hs0 : s0.1 = k := hatKS_eq s0 (by simp [h2])
            simp [h1, h2, hs0, evalLayerList_cons, evalLayerList_nil]
        have hev_carryP : evalLayerList (pairedToLayers carryPairs) x =
            (carryPairs.map fun p =>
              (xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat).sum * 2 ^ (k + 1) :=
          evalLayerList_pairedToLayers_const (k + 1) carryPairs hcK x
        have hev_carryS : evalLayerList (optSingle k carrySingle) x =
            (Option.elim carrySingle 0 fun c => (c x).toNat) * 2 ^ (k + 1) := by
          cases carrySingle <;> simp [optSingle, evalLayerList_nil, evalLayerList_singleton]
        have hdone' : evalLayerList done' x = (sumBit x).toNat * 2 ^ k + evalLayerList done x := by
          simp [evalLayerList_cons, done']
        have har_x := harith x
        have har_pow :
            ((atKP.map Prod.snd).map fun p =>
              (xor (p.1 x) (p.2 x)).toNat + (p.1 x).toNat).sum * 2 ^ k +
              (Option.elim atKS_opt 0 fun s0 => (s0 x).toNat) * 2 ^ k =
            (sumBit x).toNat * 2 ^ k +
              ((carryPairs.map fun p =>
                  (xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat).sum * 2 ^ (k + 1) +
                (Option.elim carrySingle 0 fun c => (c x).toNat) * 2 ^ (k + 1)) := by
          rw [pow_succ, ← add_mul]
          calc (((atKP.map Prod.snd).map fun p =>
                (xor (p.1 x) (p.2 x)).toNat + (p.1 x).toNat).sum +
              (Option.elim atKS_opt 0 fun s0 => (s0 x).toNat)) * 2 ^ k
              = ((sumBit x).toNat + 2 * ((carryPairs.map fun p =>
                  (xor (p.2.1 x) (p.2.2 x)).toNat + (p.2.1 x).toNat).sum +
                  (Option.elim carrySingle 0 fun c => (c x).toNat))) * 2 ^ k := by
                rw [har_x]
            _ = _ := by ring
        rw [hev_lhs, hdone', evalLayerList_append, evalLayerList_append,
          evalLayerList_append (pairedToLayers gtKP),
          hev_atKP, hev_atKS, hev_carryP, hev_carryS]
        linarith [har_pow]
      have hlen_old : 2 * paired.length + singles.length =
          l + (2 * gtKP.length + gtKS.length) := by
        have hlp := hpermP.length_eq
        have hls := hpermS.length_eq
        simp only [List.length_append] at hlp hls
        omega
      have hlen_new : 2 * paired'.length + singles'.length =
          l / 2 + (2 * gtKP.length + gtKS.length) := by
        have hclen' : 2 * carryPairs.length + (if carrySingle.isSome then 1 else 0) = l / 2 :=
          by simpa [l] using hclen
        simp only [List.length_append] at hmLen
        omega
      have hlt_N : 2 * paired'.length + singles'.length ≤ N := by omega
      have hsyn_ih := ih done' paired' singles' hlt_N hd' hsd' hord' hact' hsum'
      have h12 := hcol_syn.comp (synKeepAvail hmSyn)
      have hcomp := h12.comp (hsyn_ih.mono ?_ Set.Subset.rfl le_rfl)
      · refine hcomp.mono Set.Subset.rfl Set.subset_union_right ?_
        have hm_rel : (activeSet (allLayers paired singles)).card =
            (activeSet (allLayers paired' singles')).card + 1 := by
          rw [hact_new, Finset.card_erase_of_mem (by rw [hact_old]; exact hred.1)]
          have hpos : 0 < (activeSet (allLayers paired singles)).card :=
            Finset.card_pos.mpr ⟨k, by rw [hact_old]; exact hred.1⟩
          omega
        have hcard_le' : (activeSet (allLayers paired' singles')).card ≤
            2 * paired'.length + singles'.length := by
          simpa [allLayers_length] using activeSet_card_le (allLayers paired' singles')
        have hccost' : colCost + (if carrySingle.isSome then 1 else 0) ≤
            4 * (l - l / 2) - 2 := by simpa [l] using hccost
        omega
      · intro g hg
        simp only [avail, Set.mem_union, Set.mem_insert_iff] at hg ⊢
        rcases hg with (hg_in | ⟨d, hd0, rfl⟩) | hgv
        · tauto
        · rcases List.mem_cons.mp hd0 with rfl | hd0'
          · tauto
          · exact Or.inl (Or.inl (Or.inr ⟨d, hd0', rfl⟩))
        · tauto

/-- Theorem 1 (integer form): `2 * size(BA_n^s) ≤ 9n - 4m`. -/
theorem bitAdd_size_mul_two_le {n : ℕ} (s : Fin n → ℕ) :
    2 * fullCircuitSize (bitAdd s) ≤ 9 * n - 4 * outCount s := by
  let rem₀ : List (SingleItem n) := List.ofFn fun i : Fin n => (s i, fun x => x i)
  have hav0 : ∀ a ∈ rem₀, a.2 ∈ inputs n := by
    intro a ha
    simp only [rem₀, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨paired, singles, cost1, hlen1, hc1, hsd, hperm1, hsum1, hsyn1⟩ :=
    pairUp n rem₀ (inputs n) (by simp [rem₀]) hav0
  have hact1 : ( ([] : List (SingleItem n)).map Prod.fst ).toFinset ∪
      activeSet (allLayers paired singles) = activePositions s := by
    have hr : rem₀.map Prod.fst = List.ofFn s := by
      simp [rem₀, List.map_ofFn, Function.comp_def]
    have hact_eq := activeSet_perm hperm1
    rw [hr, activeSet_eq_activePositions s] at hact_eq
    simpa using hact_eq
  have hsum' : ∀ x, evalLayerList ([] : List (SingleItem n)) x +
      evalLayerList (pairedToLayers paired ++ singles) x = weightedSum s x := fun x => by
    rw [hsum1 x]
    simp [evalLayerList_eq, rem₀, weightedSum_eq, List.sum_ofFn]
  have hsyn2 := synthesis_upper_aux s n [] paired singles (by simp [rem₀] at hlen1; omega)
    List.nodup_nil hsd (fun _ ha => by simp at ha) hact1 hsum'
  have hcomp := (synKeepAvail hsyn1).comp (hsyn2.mono ?_ Set.Subset.rfl le_rfl)
  · have hm_eq : (activeSet (allLayers paired singles)).card = outCount s := by
      have hr : rem₀.map Prod.fst = List.ofFn s := by
        simp [rem₀, List.map_ofFn, Function.comp_def]
      rw [activeSet_perm hperm1, hr, activeSet_eq_activePositions s]
      rfl
    have hrem_len : 2 * paired.length + singles.length = n := by simpa [rem₀] using hlen1
    have hcard_le : outCount s ≤ n := outCount_le s
    have hc_le : 2 * cost1 ≤ n := by omega
    have htot : 2 * (cost1 + (4 * (2 * paired.length + singles.length) -
        2 * (activeSet (allLayers paired singles)).card)) ≤ 9 * n - 4 * outCount s := by
      rw [hm_eq, hrem_len]
      omega
    obtain ⟨c, hc, hsize⟩ :=
      (hcomp.mono Set.Subset.rfl Set.subset_union_right le_rfl).exists_circuit_outputs
    have hle_c := Nat.mul_le_mul_left 2 ((complexity_le_of_computes c hc).trans hsize)
    exact hle_c.trans htot
  · intro g hg
    rcases hg with (hg_in | ⟨d, hd0, _⟩) | hgv
    · exact Or.inl hg_in
    · simp at hd0
    · exact Or.inr (Or.inr hgv)

/-- Theorem 1 (real-valued form, Section 3): `size(BA_n^s) ≤ 4.5n - 2m`. -/
theorem bitAdd_size_le {n : ℕ} (s : Fin n → ℕ) :
    (fullCircuitSize (bitAdd s) : ℝ) ≤ 4.5 * n - 2 * outCount s := by
  have h := bitAdd_size_mul_two_le s
  have hle : 4 * outCount s ≤ 9 * n := by
    have := outCount_le s
    omega
  have hr : (2 * fullCircuitSize (bitAdd s) : ℝ) ≤ (9 * n - 4 * outCount s : ℝ) := by
    have hn : 2 * fullCircuitSize (bitAdd s) + 4 * outCount s ≤ 9 * n := by omega
    have hnr : (2 * fullCircuitSize (bitAdd s) + 4 * outCount s : ℝ) ≤ (9 * n : ℝ) := by
      exact_mod_cast hn
    linarith
  linarith

end Papers.lipics_stacs_2026_46
