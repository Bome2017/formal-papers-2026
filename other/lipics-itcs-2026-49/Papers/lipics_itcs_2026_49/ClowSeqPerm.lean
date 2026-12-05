module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.lipics_itcs_2026_49.ClowSeq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.List

/-!
# Cycle-Cover Clow Sequences and the Mahajan–Vinay Determinant Identity

This file establishes the sign- and weight-preserving bijection between cycle-cover clow sequences
of length `t` on `Fin t` and permutations `Equiv.Perm (Fin t)`, proving the Mahajan–Vinay
determinant identity `∑ cs : ClowSeq t, cs.weight Y = Y.det`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset Matrix

/-- Sign of `List.formPerm l` for any nodup nonempty list `l`. -/
private theorem sign_formPerm_of_nodup {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l : List α), l.Nodup → l ≠ [] →
      Equiv.Perm.sign l.formPerm = (-1 : ℤˣ) ^ (l.length - 1)
  | [], _, hne => absurd rfl hne
  | [x], _, _ => by simp
  | x :: y :: rest, hnd, _ => by
    rw [List.formPerm_cons_cons, map_mul]
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    rw [Equiv.Perm.sign_swap hxy,
      sign_formPerm_of_nodup (y :: rest) (List.nodup_cons.1 hnd).2 (List.cons_ne_nil _ _)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [pow_succ']

/-- `List.formPerm c.verts` maps each vertex in `c.verts` along its unique outgoing edge in
`c.edges`. -/
private theorem formPerm_apply_of_mem_cycleEdges {α : Type*} [DecidableEq α]
    {vs : List α} (hnd : vs.Nodup) {u v : α} (huv : (u, v) ∈ cycleEdges vs) :
    vs.formPerm u = v := by
  cases vs with
  | nil => simp [cycleEdges_nil] at huv
  | cons a rest =>
    simp only [cycleEdges_cons] at huv
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 huv
    have hlen : (a :: rest).length = (rest ++ [a]).length := by simp
    have hi1 : i < (a :: rest).length := by
      simpa [List.length_zip, hlen] using hi
    have hi2 : i < (rest ++ [a]).length := hlen ▸ hi1
    rw [List.getElem_zip] at heq
    have hu : (a :: rest)[i]'hi1 = u := congrArg Prod.fst heq
    have hv : (rest ++ [a])[i]'hi2 = v := congrArg Prod.snd heq
    rw [← hu, List.formPerm_apply_getElem (a :: rest) hnd i hi1, ← hv]
    by_cases hlast : i + 1 < (a :: rest).length
    · have hmod : (i + 1) % (a :: rest).length = i + 1 := Nat.mod_eq_of_lt hlast
      have hidx_eq : ((a :: rest)[(i + 1) % (a :: rest).length]'(Nat.mod_lt _ (by simp))) =
          (a :: rest)[i + 1]'hlast := by
        simp only [hmod]
      rw [hidx_eq]
      simp only [List.length_cons] at hlast
      have hi_rest : i < rest.length := by omega
      rw [List.getElem_append_left hi_rest]
      rfl
    · have hi_eq : i = rest.length := by simp only [List.length_cons] at hi1 hlast; omega
      subst hi_eq
      have hmod : (rest.length + 1) % (a :: rest).length = 0 := by simp
      simp only [hmod, List.getElem_cons_zero, List.getElem_append_right le_rfl, Nat.sub_self]

/-- Convert a cycle-cover `ClowSeq t` into its induced permutation `Equiv.Perm (Fin t)` as the
product of the disjoint cycles `c.verts.formPerm`. -/
private def clowSeqToPerm {t : ℕ} (cs : ClowSeq t) : Equiv.Perm (Fin t) :=
  (cs.clows.map fun c ↦ c.verts.formPerm).prod

private theorem clowSeqToPerm_apply_of_mem_edges {t : ℕ} (cs : ClowSeq t)
    (hcc : cs.IsCycleCover) {u v : Fin t} (huv : (u, v) ∈ cs.edges) :
    clowSeqToPerm cs u = v := by
  have hrec : ∀ (l : List (Clow t)), (l.flatMap Clow.verts).Nodup →
      (u, v) ∈ l.flatMap Clow.edges →
      (l.map fun c ↦ c.verts.formPerm).prod u = v := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons c rest ih =>
      intro hnd hmem
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      simp only [List.flatMap_cons, List.mem_append] at hmem
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      have hnotMem_prod : ∀ (x : Fin t) (ls : List (Clow t)),
          x ∉ ls.flatMap Clow.verts → (ls.map fun d ↦ d.verts.formPerm).prod x = x := by
        intro x ls
        induction ls with
        | nil => intro _; rfl
        | cons d ds ihd =>
          intro hx
          simp only [List.flatMap_cons, List.mem_append, not_or] at hx
          simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
          rw [ihd hx.2, List.formPerm_apply_of_notMem hx.1]
      rcases hmem with hc | hrest
      · have hu_c : u ∈ c.verts := by
          have hfst : c.edges.map Prod.fst = c.verts := by
            simp only [Clow.edges_eq, Clow.verts_eq, cycleEdges_cons]
            have hlen : (c.head :: c.tail).length = (c.tail ++ [c.head]).length := by simp
            exact List.map_fst_zip (le_of_eq hlen)
          rw [← hfst]
          exact List.mem_map.2 ⟨(u, v), hc, rfl⟩
        have hu_not_rest : u ∉ rest.flatMap Clow.verts := fun h ↦ hnd.2.2 u hu_c u h rfl
        rw [hnotMem_prod u rest hu_not_rest]
        exact formPerm_apply_of_mem_cycleEdges hnd.1 hc
      · have hv_rest : v ∈ rest.flatMap Clow.verts := by
          obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.1 hrest
          refine List.mem_flatMap.2 ⟨d, hd, ?_⟩
          have hsnd : (d.edges.map Prod.snd).Perm d.verts := by
            simp only [Clow.edges_eq, Clow.verts_eq, cycleEdges_cons]
            have hlen : (d.head :: d.tail).length = (d.tail ++ [d.head]).length := by simp
            rw [List.map_snd_zip (le_of_eq hlen.symm)]
            exact List.perm_append_singleton d.head d.tail
          exact hsnd.mem_iff.1 (List.mem_map.2 ⟨(u, v), hvd, rfl⟩)
        have hv_not_c : v ∉ c.verts := fun h ↦ hnd.2.2 v h v hv_rest rfl
        rw [ih hnd.2.1 hrest, List.formPerm_apply_of_notMem hv_not_c]
  exact hrec cs.clows hcc huv

private theorem sign_clowSeqToPerm {R : Type*} [CommRing R] {t : ℕ} (cs : ClowSeq t)
    (hcc : cs.IsCycleCover) :
    ((Equiv.Perm.sign (clowSeqToPerm cs) : ℤ) : R) = (-1 : R) ^ (t + cs.clows.length) := by
  have hsum_sign : ∀ (l : List (Clow t)), (l.flatMap Clow.verts).Nodup →
      Equiv.Perm.sign (l.map fun c ↦ c.verts.formPerm).prod =
        (-1 : ℤˣ) ^ ((l.map Clow.len).sum - l.length) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons c rest ih =>
      intro hnd
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons, List.length_cons]
      rw [sign_formPerm_of_nodup c.verts hnd.1 (List.cons_ne_nil _ _), ih hnd.2.1, ← pow_add]
      congr 1
      have hle_rest : rest.length ≤ (rest.map Clow.len).sum := by
        clear ih hnd
        induction rest with
        | nil => simp
        | cons d ds ihd =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.len_eq]
          omega
      have hc_len : c.verts.length = c.len := by simp [Clow.verts_eq, Clow.len_eq]
      have hc_pos : 1 ≤ c.len := by simp [Clow.len_eq]
      rw [hc_len]
      omega
  have hsign := hsum_sign cs.clows hcc
  rw [cs.sum_len] at hsign
  have hle : cs.clows.length ≤ t := by
    have hle_sum : ∀ l : List (Clow t), l.length ≤ (l.map Clow.len).sum := by
      intro l
      induction l with
      | nil => simp
      | cons d ds ihd =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.len_eq]
        omega
    exact (hle_sum cs.clows).trans (le_of_eq cs.sum_len)
  have hparity : ((-1 : R) ^ (t - cs.clows.length)) = (-1 : R) ^ (t + cs.clows.length) := by
    have h1 : t + cs.clows.length = (t - cs.clows.length) + 2 * cs.clows.length := by omega
    rw [h1, pow_add, pow_mul]
    norm_num
  rw [clowSeqToPerm, hsign]
  push_cast
  exact hparity

private theorem edgeListProd_eq_prod_perm {R : Type*} [CommRing R] {t : ℕ}
    (Y : Matrix (Fin t) (Fin t) R) (cs : ClowSeq t) (hcc : cs.IsCycleCover) :
    edgeListProd Y cs.edges = ∏ i : Fin t, Y i (clowSeqToPerm cs i) := by
  have hfst : cs.edges.map Prod.fst = cs.verts := by
    simp only [ClowSeqLen.edges_eq, ClowSeqLen.verts_eq, List.map_flatMap]
    congr 1
    funext c
    simp only [Clow.edges_eq, Clow.verts_eq, cycleEdges_cons]
    have hlen : (c.head :: c.tail).length = (c.tail ++ [c.head]).length := by simp
    exact List.map_fst_zip (le_of_eq hlen)
  have hmap : cs.edges = cs.verts.map fun i ↦ (i, clowSeqToPerm cs i) := by
    rw [← hfst, List.map_map]
    conv_lhs => rw [← List.map_id cs.edges]
    refine List.map_congr_left fun e he ↦ ?_
    simp only [id_eq, Function.comp_apply]
    exact Prod.ext rfl (clowSeqToPerm_apply_of_mem_edges cs hcc he).symm
  have hperm_univ : cs.verts.Perm (Finset.univ : Finset (Fin t)).toList := by
    refine (List.perm_ext_iff_of_nodup hcc (Finset.nodup_toList _)).2 fun x ↦ ?_
    simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
    have hcard : cs.verts.toFinset.card = Fintype.card (Fin t) := by
      rw [List.toFinset_card_of_nodup hcc, cs.length_verts, Fintype.card_fin]
    have htop : cs.verts.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    exact List.mem_toFinset.1 (htop ▸ Finset.mem_univ x)
  rw [hmap, edgeListProd_eq, List.map_map]
  have hcomp : ((fun e : Fin t × Fin t ↦ Y e.1 e.2) ∘ fun i ↦ (i, clowSeqToPerm cs i)) =
      fun i ↦ Y i (clowSeqToPerm cs i) := rfl
  rw [hcomp, (hperm_univ.map _).prod_eq]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

/-- Orbit walk starting after `curr` until hitting `h` again, bounded by `fuel`. -/
private def orbitList {t : ℕ} (π : Equiv.Perm (Fin t)) (h : Fin t) :
    ℕ → Fin t → List (Fin t)
  | 0, _ => []
  | fuel + 1, curr =>
    let nxt := π curr
    if nxt = h then [] else nxt :: orbitList π h fuel nxt

private theorem orbitList_mem_imp_pow {t : ℕ} (π : Equiv.Perm (Fin t)) (h : Fin t) :
    ∀ (fuel : ℕ) (curr v : Fin t), v ∈ orbitList π h fuel curr →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ fuel ∧ (π ^ k) curr = v := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hv; simp [orbitList] at hv
  | succ f ih =>
    intro curr v hv
    simp only [orbitList] at hv
    split_ifs at hv with hEq
    · simp at hv
    · simp only [List.mem_cons] at hv
      rcases hv with rfl | htail
      · exact ⟨1, le_rfl, Nat.succ_le_succ (Nat.zero_le _), by simp⟩
      · obtain ⟨k, hk1, hkf, hpow⟩ := ih (π curr) v htail
        refine ⟨k + 1, by omega, by omega, ?_⟩
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact hpow

/-- Minimal positive period of `h` under `π : Equiv.Perm (Fin t)` is at most `t`. -/
private theorem exists_min_period {t : ℕ} (π : Equiv.Perm (Fin t)) (h : Fin t) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ (π ^ m) h = h ∧ ∀ k : ℕ, 1 ≤ k → k < m → (π ^ k) h ≠ h := by
  -- Pigeonhole on Fin (t + 1) → Fin t: k ↦ (π ^ k) h
  have hlt : (Finset.univ : Finset (Fin t)).card < (Finset.univ : Finset (Fin (t + 1))).card := by
    simp
  obtain ⟨a, _, b, _, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    fun k _ ↦ Finset.mem_univ ((π ^ k.val) h)
  have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ (π ^ m) h = h := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
      have h1 : (π ^ a.val) ((π ^ (b.val - a.val)) h) = (π ^ a.val) h := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt'.le, hab]
      exact (π ^ a.val).injective h1
    · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
      have h1 : (π ^ b.val) ((π ^ (a.val - b.val)) h) = (π ^ b.val) h := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt'.le, hab.symm]
      exact (π ^ b.val).injective h1
  classical
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  refine ⟨m, hm.1, hm.2.1, hm.2.2, fun k hk1 hkm hpow ↦ ?_⟩
  exact Nat.find_min hex hkm ⟨hk1, le_trans hkm.le hm.2.1, hpow⟩

private theorem orbitList_of_min_period {t : ℕ} (π : Equiv.Perm (Fin t)) (h : Fin t)
    {m : ℕ} (_hm1 : 1 ≤ m) (hper : (π ^ m) h = h)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < m → (π ^ k) h ≠ h) :
    ∀ (d : ℕ) (fuel : ℕ), d < m → m - 1 - d ≤ fuel →
      orbitList π h fuel ((π ^ d) h) =
        (List.range (m - 1 - d)).map fun i ↦ (π ^ (d + 1 + i)) h := by
  intro d fuel hd hfuel
  induction hrem : m - 1 - d generalizing d fuel with
  | zero =>
    have hd_eq : d + 1 = m := by omega
    cases fuel with
    | zero => rfl
    | succ f =>
      simp only [orbitList]
      have hnxt : π ((π ^ d) h) = h := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', hd_eq, hper]
      simp [hnxt]
  | succ r ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [orbitList]
      have hne : π ((π ^ d) h) ≠ h := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact hmin (d + 1) (by omega) (by omega)
      simp only [hne, ↓reduceIte]
      have hstep : π ((π ^ d) h) = (π ^ (d + 1)) h := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      rw [hstep, ih (d + 1) f (by omega) (by omega) (by omega)]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring_nf

/-- Every permutation `π : Equiv.Perm (Fin t)` arises from a unique cycle-cover `ClowSeq t`. -/
private theorem clowSeqToPerm_bijective (t : ℕ) :
    Function.Bijective (fun x : {cs : ClowSeq t // cs.IsCycleCover} ↦ clowSeqToPerm x.1) := by
  constructor
  · -- Injectivity
    rintro ⟨cs₁, hcc₁⟩ ⟨cs₂, hcc₂⟩ hperm
    apply Subtype.ext
    have hcycle_det : ∀ (cs : ClowSeq t) (hcc : cs.IsCycleCover) (c : Clow t), c ∈ cs.clows →
        (∀ k : ℕ, c.head ≤ ((clowSeqToPerm cs) ^ k) c.head) ∧
        (∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ ((clowSeqToPerm cs) ^ m) c.head = c.head ∧
          (∀ k, 1 ≤ k → k < m → ((clowSeqToPerm cs) ^ k) c.head ≠ c.head) ∧
          c.verts = (List.range m).map fun k ↦ ((clowSeqToPerm cs) ^ k) c.head) := by
      intro cs hcc c hc
      set π := clowSeqToPerm cs
      have hnd_c : c.verts.Nodup := by
        obtain ⟨A, B, hAB⟩ := List.append_of_mem hc
        have hnd : ((A ++ c :: B).flatMap Clow.verts).Nodup := hAB ▸ hcc
        simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
        exact hnd.2.1.1
      have hstep : ∀ i (hi : i < c.verts.length),
          π (c.verts[i]'hi) = c.verts[(i + 1) % c.verts.length]'(Nat.mod_lt _ (by omega)) := by
        intro i hi
        have hedge : (c.verts[i]'hi,
            c.verts[(i + 1) % c.verts.length]'(Nat.mod_lt _ (by omega))) ∈ c.edges := by
          simp only [Clow.edges_eq, Clow.verts_eq, cycleEdges_cons]
          have hlen : (c.head :: c.tail).length = (c.tail ++ [c.head]).length := by simp
          rw [List.mem_iff_getElem]
          refine ⟨i, by simpa [Clow.verts_eq, List.length_zip, hlen] using hi, ?_⟩
          rw [List.getElem_zip]
          by_cases hlast : i + 1 < c.verts.length
          · refine Prod.ext rfl ?_
            have hmod : (i + 1) % c.verts.length = i + 1 := Nat.mod_eq_of_lt hlast
            have hi_tl : i < c.tail.length := by
              simp only [Clow.verts_eq, List.length_cons] at hlast; omega
            have hlhs : (c.tail ++ [c.head])[i]'(hlen ▸ hi) =
                (c.head :: c.tail)[i + 1]'(by simp [hi_tl]) := by
              rw [List.getElem_append_left hi_tl]; rfl
            have hrhs : c.verts[(i + 1) % c.verts.length]'(Nat.mod_lt _ (by omega)) =
                (c.head :: c.tail)[i + 1]'(by simp [hi_tl]) := by
              simp_rw [hmod]
              rfl
            exact hlhs.trans hrhs.symm
          · refine Prod.ext rfl ?_
            have hi_eq : i = c.tail.length := by
              simp only [Clow.verts_eq, List.length_cons] at hi hlast; omega
            subst hi_eq
            have hlhs : (c.tail ++ [c.head])[c.tail.length]'(by simp) = c.head := by
              simp [List.getElem_append_right le_rfl]
            have hmod : (c.tail.length + 1) % c.verts.length = 0 := by
              simp [Clow.verts_eq]
            have hrhs : c.verts[(c.tail.length + 1) % c.verts.length]'(Nat.mod_lt _ (by omega)) =
                c.head := by
              simp_rw [hmod]
              rfl
            exact hlhs.trans hrhs.symm
        exact clowSeqToPerm_apply_of_mem_edges cs hcc (List.mem_flatMap.2 ⟨c, hc, hedge⟩)
      have hpow : ∀ k : ℕ,
          (π ^ k) c.head =
            c.verts[k % c.verts.length]'(Nat.mod_lt _ (by simp [Clow.verts_eq])) := by
        intro k
        induction k with
        | zero => simp [Clow.verts_eq]
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep]
          congr 1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      refine ⟨fun k ↦ ?_, c.verts.length, by simp [Clow.verts_eq], ?_, ?_, ?_, ?_⟩
      · rw [hpow]
        have hmem :
            c.verts[k % c.verts.length]'(Nat.mod_lt _ (by simp [Clow.verts_eq])) ∈ c.verts :=
          List.getElem_mem _
        simp only [Clow.verts_eq, List.mem_cons] at hmem
        rcases hmem with h | h
        · exact le_of_eq h.symm
        · exact (c.head_lt _ h).le
      · have hsub : c.verts.length ≤ cs.verts.length := by
          obtain ⟨A, B, hAB⟩ := List.append_of_mem hc
          simp only [ClowSeqLen.verts_eq, hAB, List.flatMap_append, List.flatMap_cons,
            List.length_append]
          omega
        exact hsub.trans (le_of_eq cs.length_verts)
      · rw [hpow]; simp [Clow.verts_eq]
      · intro k hk1 hkm heq
        rw [hpow] at heq
        have h0 : c.verts[0]'(by simp [Clow.verts_eq]) = c.head := rfl
        rw [← h0] at heq
        have hidx := (List.nodup_iff_injective_getElem.1 hnd_c) (a₁ := ⟨k % c.verts.length,
          Nat.mod_lt _ (by simp [Clow.verts_eq])⟩) (a₂ := ⟨0, by simp [Clow.verts_eq]⟩) heq
        have hk_eq := congrArg Fin.val hidx
        simp only [Nat.mod_eq_of_lt hkm] at hk_eq
        omega
      · apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_range]
        rw [hpow]
        simp only [Nat.mod_eq_of_lt hi₁]
    -- Both cs₁ and cs₂ have the EXACT same set of heads: the cycle minima of π!
    set π := clowSeqToPerm cs₁
    have hhead_iff : ∀ (cs : ClowSeq t) (hcc : cs.IsCycleCover) (h : Fin t),
        clowSeqToPerm cs = π →
        (h ∈ cs.clows.map Clow.head ↔ ∀ k : ℕ, h ≤ (π ^ k) h) := by
      intro cs hcc h hcsπ
      constructor
      · intro hh
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hh
        simpa [hcsπ] using (hcycle_det cs hcc c hc).1
      · intro hmin
        have hh_mem : h ∈ cs.verts := by
          have hcard : cs.verts.toFinset.card = Fintype.card (Fin t) := by
            rw [List.toFinset_card_of_nodup hcc, cs.length_verts, Fintype.card_fin]
          exact List.mem_toFinset.1 (Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ h)
        obtain ⟨c, hc, hhc⟩ := List.mem_flatMap.1 hh_mem
        obtain ⟨hmin_c, m, hm1, _, hper_c, _, hverts_c⟩ := hcycle_det cs hcc c hc
        rw [hverts_c, List.mem_map] at hhc
        obtain ⟨k, hk_lt, hk_eq⟩ := hhc
        rw [List.mem_range] at hk_lt
        rw [hcsπ] at hmin_c hper_c hk_eq
        have hle1 : c.head ≤ h := by
          rw [← hk_eq]; exact hmin_c k
        have hle2 : h ≤ c.head := by
          have hback : (π ^ (m - k)) h = c.head := by
            rw [← hk_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hk_lt.le, hper_c]
          rw [← hback]
          exact hmin (m - k)
        have heq : c.head = h := le_antisymm hle1 hle2
        exact List.mem_map.2 ⟨c, hc, heq⟩
    have hheads_eq : cs₁.clows.map Clow.head = cs₂.clows.map Clow.head := by
      have hpw_eq : ∀ (l₁ l₂ : List (Fin t)),
          l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂ := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ _ _ hiff
          cases l₂ with
          | nil => rfl
          | cons y _ => exact absurd ((hiff y).2 List.mem_cons_self) List.not_mem_nil
        | cons x xs ih =>
          intro l₂ hp₁ hp₂ hiff
          cases l₂ with
          | nil => exact absurd ((hiff x).1 List.mem_cons_self) List.not_mem_nil
          | cons y ys =>
            rw [List.pairwise_cons] at hp₁ hp₂
            have hxy : x = y := by
              have hx_in : x ∈ y :: ys := (hiff x).1 List.mem_cons_self
              have hy_in : y ∈ x :: xs := (hiff y).2 List.mem_cons_self
              rcases List.mem_cons.1 hx_in with h | hxys
              · exact h
              · rcases List.mem_cons.1 hy_in with h' | hyxs
                · exact h'.symm
                · exact absurd (lt_trans (hp₁.1 y hyxs) (hp₂.1 x hxys)) (lt_irrefl x)
            subst hxy
            congr 1
            refine ih ys hp₁.2 hp₂.2 fun z ↦ ?_
            have hz := hiff z
            simp only [List.mem_cons] at hz
            constructor
            · intro hzx
              have hne : z ≠ x := (ne_of_lt (hp₁.1 z hzx)).symm
              exact (hz.1 (Or.inr hzx)).resolve_left hne
            · intro hzy
              have hne : z ≠ x := (ne_of_lt (hp₂.1 z hzy)).symm
              exact (hz.2 (Or.inr hzy)).resolve_left hne
      exact hpw_eq _ _ cs₁.heads_strict cs₂.heads_strict fun h ↦
        (hhead_iff cs₁ hcc₁ h rfl).trans (hhead_iff cs₂ hcc₂ h hperm.symm).symm
    have hclows_eq : cs₁.clows = cs₂.clows := by
      have hlen : cs₁.clows.length = cs₂.clows.length := by
        simpa using congrArg List.length hheads_eq
      apply List.ext_getElem hlen
      intro i hi₁ hi₂
      have hhead_i : (cs₁.clows[i]'hi₁).head = (cs₂.clows[i]'hi₂).head := by
        have := congrArg (fun l : List (Fin t) ↦ l[i]?) hheads_eq
        simpa [hi₁, hi₂] using this
      obtain ⟨_, m₁, hm₁1, _, hper₁, hmin₁, hverts₁⟩ :=
        hcycle_det cs₁ hcc₁ _ (List.getElem_mem hi₁)
      obtain ⟨_, m₂, hm₂1, _, hper₂, hmin₂, hverts₂⟩ :=
        hcycle_det cs₂ hcc₂ _ (List.getElem_mem hi₂)
      dsimp only at hperm
      rw [← hperm, ← hhead_i] at hper₂ hmin₂ hverts₂
      have hm_eq : m₁ = m₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmin₂ m₁ hm₁1 hlt hper₁
        · exact hmin₁ m₂ hm₂1 hgt hper₂
      have hv_eq : (cs₁.clows[i]'hi₁).verts = (cs₂.clows[i]'hi₂).verts := by
        rw [hverts₁, hverts₂, hm_eq]
      cases h1 : cs₁.clows[i]'hi₁ with
      | mk a₁ tl₁ _ =>
        cases h2 : cs₂.clows[i]'hi₂ with
        | mk a₂ tl₂ _ =>
          rw [h1, h2] at hv_eq
          simp only [Clow.verts_eq, List.cons.injEq] at hv_eq
          rcases hv_eq with ⟨rfl, rfl⟩
          rfl
    cases cs₁; cases cs₂
    simp only [ClowSeqLen.mk.injEq]
    exact hclows_eq
  · -- Surjectivity: decompose π into its orbits rooted at cycle minima
    intro π
    classical
    let isMin (h : Fin t) : Prop := ∀ k : ℕ, h ≤ (π ^ k) h
    let headList : List (Fin t) := (Finset.univ.filter isMin).sort (· ≤ ·)
    have hheadList_nodup : headList.Nodup := Finset.sort_nodup _ _
    have hheadList_sorted : headList.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hheadList_strict : headList.Pairwise (· < ·) := by
      have hrec : ∀ (l : List (Fin t)), l.Nodup → l.Pairwise (· ≤ ·) → l.Pairwise (· < ·) := by
        intro l
        induction l with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons a rest ih =>
          intro hnd hpw
          rw [List.nodup_cons] at hnd
          rw [List.pairwise_cons] at hpw ⊢
          refine ⟨fun b hb ↦ lt_of_le_of_ne (hpw.1 b hb) (fun h ↦ hnd.1 (h ▸ hb)),
            ih hnd.2 hpw.2⟩
      exact hrec headList hheadList_nodup hheadList_sorted
    have hmem_headList : ∀ h : Fin t, h ∈ headList ↔ isMin h := by
      intro h; simp [headList]
    let mkClow (h : Fin t) (hmin : isMin h) : Clow t :=
      ⟨h, orbitList π h (t - 1) h, by
        intro v hv
        obtain ⟨m, hm1, hmt, hper, hper_min⟩ := exists_min_period π h
        have horb := orbitList_of_min_period π h hm1 hper hper_min 0 (t - 1) (by omega) (by omega)
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero, Nat.zero_add] at horb
        rw [horb, List.mem_map] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        rw [List.mem_range] at hi
        exact lt_of_le_of_ne (hmin (1 + i)) (hper_min (1 + i) (by omega) (by omega)).symm⟩
    have hmkClow_verts : ∀ (h : Fin t) (hmin : isMin h),
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ t ∧ (π ^ m) h = h ∧
          (∀ k, 1 ≤ k → k < m → (π ^ k) h ≠ h) ∧
          (mkClow h hmin).verts = (List.range m).map fun k ↦ (π ^ k) h := by
      intro h hmin
      obtain ⟨m, hm1, hmt, hper, hper_min⟩ := exists_min_period π h
      have horb := orbitList_of_min_period π h hm1 hper hper_min 0 (t - 1) (by omega) (by omega)
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.sub_zero, Nat.zero_add] at horb
      refine ⟨m, hm1, hmt, hper, hper_min, ?_⟩
      simp only [mkClow, Clow.verts_eq, horb]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp_apply, Nat.succ_eq_add_one, add_comm 1 i]
    let clows : List (Clow t) := headList.pmap mkClow (fun h hh ↦ (hmem_headList h).1 hh)
    have hclows_heads : clows.map Clow.head = headList := by
      apply List.ext_getElem (by simp [clows])
      intro i _ _
      simp [clows, mkClow]
    have hclows_nodup' : (clows.flatMap Clow.verts).Nodup := by
      rw [List.nodup_flatMap]
      constructor
      · intro c hc
        rw [List.mem_pmap] at hc
        obtain ⟨h, hh, rfl⟩ := hc
        obtain ⟨m, hm1, _, _, hper_min, hverts⟩ := hmkClow_verts h ((hmem_headList h).1 hh)
        rw [hverts, List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj hij
        rw [List.mem_range] at hi hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (π ^ i) ((π ^ (j - i)) h) = (π ^ i) h := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hij.symm]
          exact hper_min (j - i) (by omega) (by omega) ((π ^ i).injective h1)
        · have h1 : (π ^ j) ((π ^ (i - j)) h) = (π ^ j) h := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, hij]
          exact hper_min (i - j) (by omega) (by omega) ((π ^ j).injective h1)
      · rw [List.pairwise_pmap]
        refine hheadList_strict.imp_of_mem fun {h₁ h₂} _ _ hlt ↦ ?_
        intro hm₁ hm₂ v hv₁ hv₂
        obtain ⟨m₁, _, _, hper₁, _, hverts₁⟩ := hmkClow_verts h₁ hm₁
        obtain ⟨m₂, _, _, hper₂, _, hverts₂⟩ := hmkClow_verts h₂ hm₂
        rw [hverts₁, List.mem_map] at hv₁
        rw [hverts₂, List.mem_map] at hv₂
        obtain ⟨i, hi, rfl⟩ := hv₁
        obtain ⟨j, hj, heq⟩ := hv₂
        rw [List.mem_range] at hi hj
        have hle₂ : h₂ ≤ h₁ := by
          have h1 : (π ^ (m₁ - i + j)) h₂ = h₁ := by
            rw [pow_add, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply, ← pow_add,
              Nat.sub_add_cancel hi.le, hper₁]
          rw [← h1]; exact hm₂ (m₁ - i + j)
        exact absurd (lt_of_lt_of_le hlt hle₂) (lt_irrefl h₁)
    have hclows_cover : ∀ v : Fin t, v ∈ clows.flatMap Clow.verts := by
      intro v
      obtain ⟨mv, hmv1, _, hper_v, _⟩ := exists_min_period π v
      let orb : Finset (Fin t) := (Finset.range mv).image fun k ↦ (π ^ k) v
      have horb_ne : orb.Nonempty := ⟨v, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hmv1, by simp⟩⟩
      let h := orb.min' horb_ne
      have hh_mem : h ∈ orb := Finset.min'_mem orb horb_ne
      obtain ⟨a, ha_lt, ha_eq⟩ := Finset.mem_image.1 hh_mem
      rw [Finset.mem_range] at ha_lt
      have hh_min : isMin h := by
        intro k
        have hmod : (π ^ k) h = (π ^ ((k + a) % mv)) v := by
          rw [← ha_eq, ← Equiv.Perm.mul_apply, ← pow_add]
          have hdiv : ∀ q r : ℕ, (π ^ (mv * q + r)) v = (π ^ r) v := by
            intro q r
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, add_right_comm, pow_add, Equiv.Perm.mul_apply, hper_v, ih]
          have hdecomp : mv * ((k + a) / mv) + (k + a) % mv = k + a := Nat.div_add_mod (k + a) mv
          conv_lhs => rw [← hdecomp, hdiv]
        rw [hmod]
        exact Finset.min'_le orb _ (Finset.mem_image.2 ⟨(k + a) % mv,
          Finset.mem_range.2 (Nat.mod_lt _ hmv1), rfl⟩)
      have hh_in : h ∈ headList := (hmem_headList h).2 hh_min
      refine List.mem_flatMap.2 ⟨mkClow h hh_min, List.mem_pmap.2 ⟨h, hh_in, rfl⟩, ?_⟩
      obtain ⟨mh, hmh1, _, hper_h, _, hverts_h⟩ := hmkClow_verts h hh_min
      rw [hverts_h, List.mem_map]
      have hv_eq : (π ^ ((mv - a) % mh)) h = v := by
        have hdiv : ∀ q r : ℕ, (π ^ (mh * q + r)) h = (π ^ r) h := by
          intro q r
          induction q with
          | zero => simp
          | succ q ih =>
            rw [Nat.mul_succ, add_right_comm, pow_add, Equiv.Perm.mul_apply, hper_h, ih]
        have hdecomp : mh * ((mv - a) / mh) + (mv - a) % mh = mv - a :=
          Nat.div_add_mod (mv - a) mh
        rw [← hdiv ((mv - a) / mh), hdecomp, ← ha_eq, ← Equiv.Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel ha_lt.le, hper_v]
      exact ⟨(mv - a) % mh, List.mem_range.2 (Nat.mod_lt _ hmh1), hv_eq⟩
    have hsum_len : (clows.map Clow.len).sum = t := by
      have hlen_verts : (clows.flatMap Clow.verts).length = t := by
        have hcard : (clows.flatMap Clow.verts).toFinset.card = Fintype.card (Fin t) := by
          have heq : (clows.flatMap Clow.verts).toFinset = Finset.univ := by
            ext x; simp [hclows_cover x]
          rw [heq, Finset.card_univ]
        rw [← List.toFinset_card_of_nodup hclows_nodup', hcard, Fintype.card_fin]
      have hflat : (clows.flatMap Clow.verts).length =
          (clows.map (fun c ↦ c.verts.length)).sum := List.length_flatMap
      have hfun : (Clow.len : Clow t → ℕ) = fun c ↦ c.verts.length := by
        funext c; simp [Clow.verts_eq, Clow.len_eq]
      rw [hfun, ← hflat, hlen_verts]
    let cs : ClowSeq t := ⟨clows, hclows_heads ▸ hheadList_strict, hsum_len⟩
    refine ⟨⟨cs, hclows_nodup'⟩, ?_⟩
    apply Equiv.ext
    intro u
    have hu_mem : u ∈ cs.verts := hclows_cover u
    obtain ⟨c, hc, huc⟩ := List.mem_flatMap.1 hu_mem
    obtain ⟨h, hh, rfl⟩ := List.mem_pmap.1 hc
    obtain ⟨m, hm1, _, hper, _, hverts⟩ := hmkClow_verts h ((hmem_headList h).1 hh)
    have hedge : (u, π u) ∈ (mkClow h ((hmem_headList h).1 hh)).edges := by
      rw [hverts, List.mem_map] at huc
      obtain ⟨i, hi_lt, rfl⟩ := huc
      rw [List.mem_range] at hi_lt
      simp only [Clow.edges_eq, hverts]
      have hne : m = (m - 1) + 1 := by omega
      cases hvs : (List.range m).map (fun k ↦ (π ^ k) h) with
      | nil =>
        have hlen0 := congrArg List.length hvs
        simp only [List.length_map, List.length_range, List.length_nil] at hlen0
        omega
      | cons a rest =>
        simp only [cycleEdges_cons]
        have hlen : (a :: rest).length = m := by
          have := congrArg List.length hvs; simpa using this.symm
        have hlen_zip : ((a :: rest).zip (rest ++ [a])).length = m := by
          simp only [List.length_zip, List.length_cons, List.length_append]
          simp only [List.length_cons] at hlen
          omega
        rw [List.mem_iff_getElem]
        refine ⟨i, by omega, ?_⟩
        rw [List.getElem_zip]
        have hget : ∀ j (hj : j < (a :: rest).length), (a :: rest)[j]'hj = (π ^ j) h := by
          intro j hj
          have hj' : j < ((List.range m).map fun k ↦ (π ^ k) h).length := by simpa [hvs] using hj
          have := List.getElem_of_eq hvs hj'
          simpa using this.symm
        by_cases hlast : i + 1 < m
        · refine Prod.ext (hget i (by omega)) ?_
          have hi_rest : i < rest.length := by simp only [List.length_cons] at hlen; omega
          rw [List.getElem_append_left hi_rest]
          have hstep := hget (i + 1) (by omega)
          simpa [pow_succ', Equiv.Perm.mul_apply] using hstep
        · have hi_eq : i = rest.length := by simp only [List.length_cons] at hlen; omega
          subst hi_eq
          have hfst' : (a :: rest)[rest.length]'(by omega) = (π ^ rest.length) h :=
            hget rest.length (by omega)
          have hsnd' : (rest ++ [a])[rest.length]'(by simp) = a := by
            simp [List.getElem_append_right le_rfl]
          have ha_eq : a = h := by
            have := hget 0 (by omega)
            simpa using this
          have hlast_eq : a = π ((π ^ rest.length) h) := by
            rw [ha_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
            have hrest_m : rest.length + 1 = m := by simpa using hlen
            rw [hrest_m, hper]
          exact Prod.ext hfst' (hsnd'.trans hlast_eq)
    exact clowSeqToPerm_apply_of_mem_edges cs hclows_nodup' (List.mem_flatMap.2 ⟨_, hc, hedge⟩)

/-- **Mahajan–Vinay determinant identity**: the sum of signed weights of all clow sequences of
length `t` on `Fin t` equals `Y.det`. -/
theorem sum_clowSeq_weight_eq_det {R : Type*} [CommRing R] {t : ℕ}
    (Y : Matrix (Fin t) (Fin t) R) :
    ∑ cs : ClowSeq t, cs.weight Y = Y.det := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun cs : ClowSeq t ↦ cs.IsCycleCover)]
  rw [sum_nonCycleCover_weight_eq_zero Y, add_zero]
  let e : {cs : ClowSeq t // cs.IsCycleCover} ≃ Equiv.Perm (Fin t) :=
    Equiv.ofBijective _ (clowSeqToPerm_bijective t)
  rw [← Finset.sum_subtype_eq_sum_filter, Matrix.det_apply']
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin t)))]
  have hsub_eq :
      ∑ x ∈ Finset.subtype ClowSeq.IsCycleCover (Finset.univ : Finset (ClowSeq t)),
        (x : ClowSeq t).weight Y =
      ∑ x : {cs : ClowSeq t // cs.IsCycleCover}, x.1.weight Y := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ⟨cs, hcc⟩; simp
  rw [hsub_eq]
  refine Fintype.sum_equiv e _ _ fun ⟨cs, hcc⟩ ↦ ?_
  simp only [e, Equiv.ofBijective_apply, Equiv.inv_apply, map_inv]
  have hprod : ∏ i : Fin t, Y ((clowSeqToPerm cs)⁻¹ i) i =
      ∏ i : Fin t, Y i (clowSeqToPerm cs i) := by
    rw [← Equiv.prod_comp (clowSeqToPerm cs)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [ClowSeq.weight_eq, edgeListProd_eq_prod_perm Y cs hcc, ← sign_clowSeqToPerm cs hcc, hprod]
  congr 1
  rcases Int.units_eq_one_or (Equiv.Perm.sign (clowSeqToPerm cs)) with h | h <;> simp [h]


end Papers.lipics_itcs_2026_49
