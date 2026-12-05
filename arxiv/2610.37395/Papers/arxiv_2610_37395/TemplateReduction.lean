module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weining Zhu, "Code uniqueness of 4-cell
   connected disjoint clusters in spatial chromatic model", arXiv:2610.37395 (v1),
   https://arxiv.org/abs/2610.37395v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2610_37395.ClusterFamily
public import Papers.arxiv_2610_37395.ResidueAndBounds

/-!
# Canonical Template Reduction for 4-Cell Connected Clusters

Provides the finite template-level invariants (`moved6`, mandatory `0 ↔ 1` swap occurrence, and
interval-boundary code bounds across all 60 canonical templates), swap-connectivity and jump-free
affine bounds for strictly monotone value embeddings, and the symmetric-difference minimality
elimination (`notMem_moved_image_of_min_symmDiff`) used in Section 3.2 of Weining Zhu,
*"Code uniqueness of 4-cell connected disjoint clusters in spatial chromatic model"*
(`arXiv:2610.37395v1`).

## Main declarations

- `moved6`: the set of subcode values in `Fin 6` actually moved by `canonicalCluster60 idx`.
- `swap01_occurs_canonicalCluster60`: every canonical 4-cc template in `Fin 6` realizes the
  adjacent value swap `0 ↔ 1`.
- `moved6_code_between_of_no_prev_swap`: whenever `r ∈ moved6 idx` with `2 ≤ r` and the preceding
  adjacent swap `(r - 1, r)` does not occur in `canonicalCluster60 idx`, the template code at `r`
  satisfies `4 * r + 1 ≤ clusterCode (canonicalCluster60 idx) r ≤ 4 * r + 3`.
- `affine_of_no_jump_both`: equal cluster chromatic code at a location implies linear alignment
  along swap-connected components of two 4-cc templates.
- `notMem_moved_image_of_min_symmDiff`: any two equal-code 4-cc lifts on `Fin m` with identical
  minimum moved subcode must have identical sets of moved subcode values.

## Source correspondence

- `arXiv:2610.37395v1` (`SCM4CellCode.tex`):
  - Section 3.2, Cases (3-1) and (3-2) (lines 406--436): template alignment and repeated-subcode
    analysis (`moved6`, `affine_of_no_jump_both`, `notMem_moved_image_of_min_symmDiff`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37395

section TemplateInvariants

private def codeList6 (idx : Fin 60) : List ℕ :=
  (List.finRange 6).map fun k : Fin 6 ↦
    ((canonicalCluster60List idx).map fun c ↦ (c k : ℕ)).sum

private lemma codeList6_getElem (idx : Fin 60) (k : Fin 6) :
    (codeList6 idx)[k.val]'(by simp [codeList6]) = clusterCode (canonicalCluster60 idx) k := by
  have hnodup : (canonicalCluster60List idx).Nodup := by
    have hall : (List.finRange 60).all
        (fun i ↦ decide ((canonicalCluster60List i).map permToList6).Nodup) = true := by
      decide
    have hi := List.all_eq_true.mp hall idx (List.mem_finRange idx)
    exact (decide_eq_true_eq.mp hi).of_map permToList6
  have htoFinset : (canonicalCluster60List idx).toFinset = canonicalCluster60 idx := by
    rw [canonicalCluster60_def, canonicalCluster60List_def]
    split_ifs <;> ext c <;> simp [or_left_comm]
  rw [← htoFinset, clusterCode_def, List.sum_toFinset _ hnodup]
  simp [codeList6]

/-- The set of subcode values in `Fin 6` moved by at least one cell in `canonicalCluster60 idx`. -/
def moved6 (idx : Fin 60) : Finset (Fin 6) :=
  Finset.univ.filter fun r : Fin 6 ↦ ∃ π ∈ canonicalCluster60 idx, π r ≠ r

private def isMoved6B (idx : Fin 60) (r : Fin 6) : Bool :=
  (canonicalCluster60List idx).any fun π ↦ decide (π r ≠ r)

private def swapOccursB (idx : Fin 60) (q : Fin 5) : Bool :=
  (canonicalCluster60List idx).any fun π₁ ↦
    (canonicalCluster60List idx).any fun π₂ ↦
      decide (permToList6 π₂ = permToList6 (valueTransition π₁ q.castSucc q.succ))

private lemma mem_canonicalCluster60List_iff (idx : Fin 60) (π : Equiv.Perm (Fin 6)) :
    π ∈ canonicalCluster60List idx ↔ π ∈ canonicalCluster60 idx := by
  rw [canonicalCluster60_def, canonicalCluster60List_def]
  split_ifs <;> simp [or_left_comm]

private lemma isMoved6B_eq_true_iff (idx : Fin 60) (r : Fin 6) :
    isMoved6B idx r = true ↔ r ∈ moved6 idx := by
  simp [isMoved6B, moved6, mem_canonicalCluster60List_iff]

private lemma swapOccursB_eq_true_iff (idx : Fin 60) (q : Fin 5) :
    swapOccursB idx q = true ↔
      ∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
        π₂ = valueTransition π₁ q.castSucc q.succ := by
  simp only [swapOccursB, List.any_eq_true, decide_eq_true_eq, mem_canonicalCluster60List_iff]
  constructor
  · rintro ⟨π₁, hπ₁, π₂, hπ₂, heq⟩
    exact ⟨π₁, hπ₁, π₂, hπ₂, permToList6_injective heq⟩
  · rintro ⟨π₁, hπ₁, π₂, hπ₂, rfl⟩
    exact ⟨π₁, hπ₁, valueTransition π₁ q.castSucc q.succ, hπ₂, rfl⟩

lemma mem_moved6_iff_exists_ne {idx : Fin 60} {r : Fin 6} :
    r ∈ moved6 idx ↔ ∃ π ∈ canonicalCluster60 idx, π r ≠ r := by
  simp [moved6]

lemma notMem_moved6_iff_forall_eq {idx : Fin 60} {r : Fin 6} :
    r ∉ moved6 idx ↔ ∀ π ∈ canonicalCluster60 idx, π r = r := by
  simp [moved6]

lemma zero_mem_moved6 (idx : Fin 60) : (0 : Fin 6) ∈ moved6 idx := by
  have hall : (List.finRange 60).all (fun i ↦ isMoved6B i 0) = true := by decide
  exact (isMoved6B_eq_true_iff idx 0).mp
    (List.all_eq_true.mp hall idx (List.mem_finRange idx))

lemma one_mem_canonicalCluster60 (idx : Fin 60) :
    (1 : Equiv.Perm (Fin 6)) ∈ canonicalCluster60 idx := by
  have hall : (List.finRange 60).all
      (fun i ↦ (canonicalCluster60List i).any fun π ↦ decide (permToList6 π = permToList6 1)) =
      true := by
    decide
  have hi := List.all_eq_true.mp hall idx (List.mem_finRange idx)
  simp only [List.any_eq_true, decide_eq_true_eq] at hi
  rcases hi with ⟨π, hπ, heq⟩
  have h1 : π = 1 := permToList6_injective heq
  subst h1
  exact (mem_canonicalCluster60List_iff idx 1).mp hπ

lemma swap01_occurs_canonicalCluster60 (idx : Fin 60) :
    ∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
      π₂ = valueTransition π₁ (0 : Fin 5).castSucc (0 : Fin 5).succ := by
  have hall : (List.finRange 60).all (fun i ↦ swapOccursB i 0) = true := by decide
  exact (swapOccursB_eq_true_iff idx 0).mp
    (List.all_eq_true.mp hall idx (List.mem_finRange idx))

lemma moved6_code_between_of_no_prev_swap (idx : Fin 60) {r : Fin 6} (hr : r ∈ moved6 idx)
    (hr2 : 2 ≤ r.val)
    (hnoprev : ¬ ∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
      π₂ = valueTransition π₁ (⟨r.val - 1, by omega⟩ : Fin 5).castSucc
        (⟨r.val - 1, by omega⟩ : Fin 5).succ) :
    4 * r.val + 1 ≤ clusterCode (canonicalCluster60 idx) r ∧
      clusterCode (canonicalCluster60 idx) r ≤ 4 * r.val + 3 := by
  have hall : (List.finRange 60).all
      (fun i ↦ (List.finRange 6).all fun r' ↦
        if hr' : 2 ≤ r'.val then
          let q' : Fin 5 := ⟨r'.val - 1, by omega⟩
          !(isMoved6B i r' && !swapOccursB i q') ||
            (decide (4 * r'.val + 1 ≤ (codeList6 i)[r'.val]!) &&
              decide ((codeList6 i)[r'.val]! ≤ 4 * r'.val + 3))
        else true) = true := by
    decide +revert
  have h1 := List.all_eq_true.mp hall idx (List.mem_finRange idx)
  have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
  simp only [hr2, ↓reduceDIte] at h2
  have hrB : isMoved6B idx r = true := (isMoved6B_eq_true_iff idx r).mpr hr
  have hqB : swapOccursB idx ⟨r.val - 1, by omega⟩ = false := by
    cases h : swapOccursB idx ⟨r.val - 1, by omega⟩
    · rfl
    · exact absurd ((swapOccursB_eq_true_iff idx ⟨r.val - 1, by omega⟩).mp h) hnoprev
  have hget : (codeList6 idx)[r.val]! = clusterCode (canonicalCluster60 idx) r := by
    rw [getElem!_pos (codeList6 idx) r.val (by simp [codeList6])]
    exact codeList6_getElem idx r
  simp only [hrB, hqB, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, hget] at h2
  exact h2

lemma swapOccurs_mem_moved6 {idx : Fin 60} {q : Fin 5}
    (h : ∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
      π₂ = valueTransition π₁ q.castSucc q.succ) :
    q.castSucc ∈ moved6 idx ∧ q.succ ∈ moved6 idx := by
  rcases h with ⟨π₁, hπ₁, π₂, hπ₂, heq⟩
  have hne_q : q.castSucc ≠ q.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  refine ⟨(mem_moved6_iff_exists_ne).mpr ?_, (mem_moved6_iff_exists_ne).mpr ?_⟩
  · by_cases h1 : π₁ q.castSucc = q.castSucc
    · refine ⟨π₂, hπ₂, ?_⟩
      rw [heq, valueTransition_apply, h1, Equiv.swap_apply_left]
      exact hne_q.symm
    · exact ⟨π₁, hπ₁, h1⟩
  · by_cases h1 : π₁ q.succ = q.succ
    · refine ⟨π₂, hπ₂, ?_⟩
      rw [heq, valueTransition_apply, h1, Equiv.swap_apply_right]
      exact hne_q
    · exact ⟨π₁, hπ₁, h1⟩

end TemplateInvariants

section SwapConnectivityAndAffine

/-- Reflexive-transitive closure of adjacent value swaps occurring inside a `Fin 6` cluster `Z`. -/
def SwapRel (Z : Finset (Equiv.Perm (Fin 6))) : Fin 6 → Fin 6 → Prop :=
  Relation.ReflTransGen fun a b ↦
    ∃ q : Fin 5,
      (∃ π₁ ∈ Z, ∃ π₂ ∈ Z, π₂ = valueTransition π₁ q.castSucc q.succ) ∧
      ((a = q.castSucc ∧ b = q.succ) ∨ (a = q.succ ∧ b = q.castSucc))

lemma swapRel_of_isMCCCluster {Z : Finset (Equiv.Perm (Fin 6))} (hcc : IsMCCCluster 4 Z)
    {c₀ π : Equiv.Perm (Fin 6)} (hc₀ : c₀ ∈ Z) (hπ : π ∈ Z) (r : Fin 6) :
    SwapRel Z (c₀ r) (π r) := by
  rcases hcc.2.preconnected ⟨c₀, hc₀⟩ ⟨π, hπ⟩ with ⟨p⟩
  have hwalk : ∀ {u v : (Z : Set (Equiv.Perm (Fin 6)))},
      ((scmGraph 6).induce (Z : Set (Equiv.Perm (Fin 6)))).Walk u v →
      SwapRel Z (u.1 r) (v.1 r) := by
    intro u v p'
    induction p' with
    | nil => exact Relation.ReflTransGen.refl
    | @cons x y w hadj q' ih =>
      rcases hadj with ⟨a, ha, heq⟩
      let qs : Fin 5 := ⟨a, by omega⟩
      have heq' : y.1 = valueTransition x.1 qs.castSucc qs.succ := heq
      have hocc : ∃ π₁ ∈ Z, ∃ π₂ ∈ Z, π₂ = valueTransition π₁ qs.castSucc qs.succ :=
        ⟨x.1, x.2, y.1, y.2, heq'⟩
      have hstep : SwapRel Z (x.1 r) (y.1 r) := by
        rw [heq', valueTransition_apply]
        by_cases hxc : x.1 r = qs.castSucc
        · rw [hxc, Equiv.swap_apply_left]
          exact Relation.ReflTransGen.single ⟨qs, hocc, Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hxs : x.1 r = qs.succ
          · rw [hxs, Equiv.swap_apply_right]
            exact Relation.ReflTransGen.single ⟨qs, hocc, Or.inr ⟨rfl, rfl⟩⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hxc hxs]
            exact Relation.ReflTransGen.refl
      exact hstep.trans ih
  exact hwalk p

lemma swapRel_apply_of_mem {idx : Fin 60} {π : Equiv.Perm (Fin 6)}
    (hπ : π ∈ canonicalCluster60 idx) (r : Fin 6) :
    SwapRel (canonicalCluster60 idx) r (π r) := by
  have hw := swapRel_of_isMCCCluster (canonicalCluster60_isMCCCluster idx)
    (one_mem_canonicalCluster60 idx) hπ r
  simpa using hw

lemma orderEmb_affine_of_swapRel {m : ℕ} {v : Fin 6 ↪o Fin m}
    {Z : Finset (Equiv.Perm (Fin 6))}
    (hv : ∀ q : Fin 5,
      (∃ π₁ ∈ Z, ∃ π₂ ∈ Z, π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1)
    {r s : Fin 6} (hrs : SwapRel Z r s) :
    (v s : ℕ) + r.val = (v r : ℕ) + s.val := by
  induction hrs with
  | refl => rfl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨q, hocc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hq := hv q hocc
      change (v q.succ : ℕ) + r.val = (v r : ℕ) + (q.val + 1)
      change (v q.castSucc : ℕ) + r.val = (v r : ℕ) + q.val at ih
      omega
    · have hq := hv q hocc
      change (v q.castSucc : ℕ) + r.val = (v r : ℕ) + q.val
      change (v q.succ : ℕ) + r.val = (v r : ℕ) + (q.val + 1) at ih
      omega

private lemma orderEmb_no_cross_jump {m : ℕ} {v : Fin 6 ↪o Fin m}
    {Z : Finset (Equiv.Perm (Fin 6))}
    (hv : ∀ q : Fin 5,
      (∃ π₁ ∈ Z, ∃ π₂ ∈ Z, π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1)
    {t : ℕ} (ht : t + 1 < 6)
    (hjump : (v ⟨t + 1, ht⟩ : ℕ) ≠ (v ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ) + 1)
    {r s : Fin 6} (hrs : SwapRel Z r s) :
    r.val ≤ t ↔ s.val ≤ t := by
  induction hrs with
  | refl => exact Iff.rfl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨q, hocc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hqt : q.val ≠ t := by
        rintro rfl
        exact hjump (hv q hocc)
      change r.val ≤ t ↔ q.val + 1 ≤ t
      change r.val ≤ t ↔ q.val ≤ t at ih
      omega
    · have hqt : q.val ≠ t := by
        rintro rfl
        exact hjump (hv q hocc)
      change r.val ≤ t ↔ q.val ≤ t
      change r.val ≤ t ↔ q.val + 1 ≤ t at ih
      omega

private lemma exists_jump_of_orderEmb_gt {m : ℕ} (v : Fin 6 ↪o Fin m) {a b : Fin 6}
    (hab : a.val ≤ b.val) (hgt : (v a : ℕ) + (b.val - a.val) < (v b : ℕ)) :
    ∃ (t : ℕ) (ht : t + 1 < 6),
      a.val ≤ t ∧ t < b.val ∧ (v ⟨t + 1, ht⟩ : ℕ) ≠ (v ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ) + 1 := by
  suffices h : ∀ (d : ℕ) (ha : a.val + d < 6),
      (v a : ℕ) + d < (v ⟨a.val + d, ha⟩ : ℕ) →
      ∃ (t : ℕ) (ht : t + 1 < 6),
        a.val ≤ t ∧ t < a.val + d ∧
        (v ⟨t + 1, ht⟩ : ℕ) ≠ (v ⟨t, Nat.lt_of_succ_lt ht⟩ : ℕ) + 1 by
    have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin 6) = b := by ext; dsimp; omega
    rcases h (b.val - a.val) (by omega) (by rw [hb_eq]; exact hgt) with ⟨t, ht, h1, h2, h3⟩
    exact ⟨t, ht, h1, by omega, h3⟩
  intro d
  induction d with
  | zero =>
    intro ha hlt
    have ha_eq : (⟨a.val + 0, ha⟩ : Fin 6) = a := by ext; simp
    rw [ha_eq] at hlt
    omega
  | succ d ih =>
    intro ha hlt
    have hlt_fin : (⟨a.val + d, by omega⟩ : Fin 6) < ⟨a.val + (d + 1), ha⟩ :=
      Fin.lt_def.mpr (by simp only; omega)
    have hmid_lt_nxt : (v ⟨a.val + d, by omega⟩ : ℕ) < (v ⟨a.val + (d + 1), ha⟩ : ℕ) :=
      v.lt_iff_lt.mpr hlt_fin
    by_cases hstep : (v ⟨a.val + (d + 1), ha⟩ : ℕ) = (v ⟨a.val + d, by omega⟩ : ℕ) + 1
    · rcases ih (by omega) (by omega) with ⟨t, ht, h1, h2, h3⟩
      exact ⟨t, ht, h1, by omega, h3⟩
    · refine ⟨a.val + d, ha, by omega, by omega, hstep⟩

lemma affine_of_no_jump_both {m : ℕ} {v : Fin 6 ↪o Fin m}
    {U₁ U₂ : Finset (Equiv.Perm (Fin 6))} (hU₁ : IsMCCCluster 4 U₁) (hU₂ : IsMCCCluster 4 U₂)
    {c₀ : Equiv.Perm (Fin 6)} (hc₀ : c₀ ∈ U₁) {d₀ : Equiv.Perm (Fin 6)} (hd₀ : d₀ ∈ U₂)
    (hv₁ : ∀ a : Fin 5,
      (∃ π₁ ∈ U₁, ∃ π₂ ∈ U₁, π₂ = valueTransition π₁ a.castSucc a.succ) →
      (v a.succ : ℕ) = (v a.castSucc : ℕ) + 1)
    (hv₂ : ∀ a : Fin 5,
      (∃ ρ₁ ∈ U₂, ∃ ρ₂ ∈ U₂, ρ₂ = valueTransition ρ₁ a.castSucc a.succ) →
      (v a.succ : ℕ) = (v a.castSucc : ℕ) + 1)
    (q : Fin 6)
    (hsum : (∑ π ∈ U₁, (v (π q)).val) = ∑ ρ ∈ U₂, (v (ρ q)).val) :
    (v (c₀ q) : ℕ) + (d₀ q).val = (v (d₀ q) : ℕ) + (c₀ q).val := by
  rcases le_total (d₀ q).val (c₀ q).val with hle | hge
  · have hmono : (v (d₀ q) : ℕ) + ((c₀ q).val - (d₀ q).val) ≤ (v (c₀ q) : ℕ) := by
      suffices h : ∀ (d : ℕ) (ha : (d₀ q).val + d < 6),
          (v (d₀ q) : ℕ) + d ≤ (v ⟨(d₀ q).val + d, ha⟩ : ℕ) by
        have hce : (⟨(d₀ q).val + ((c₀ q).val - (d₀ q).val), by omega⟩ : Fin 6) = c₀ q := by
          ext; dsimp; omega
        have h' := h ((c₀ q).val - (d₀ q).val) (by omega)
        rw [hce] at h'
        exact h'
      intro d
      induction d with
      | zero =>
        intro ha
        have ha_eq : (⟨(d₀ q).val + 0, ha⟩ : Fin 6) = d₀ q := by ext; simp
        rw [ha_eq]
        simp
      | succ d ih =>
        intro ha
        have ih' := ih (by omega)
        have hlt_fin : (⟨(d₀ q).val + d, by omega⟩ : Fin 6) < ⟨(d₀ q).val + (d + 1), ha⟩ :=
          Fin.lt_def.mpr (by simp only; omega)
        have hlt : (v ⟨(d₀ q).val + d, by omega⟩ : ℕ) < (v ⟨(d₀ q).val + (d + 1), ha⟩ : ℕ) :=
          v.lt_iff_lt.mpr hlt_fin
        omega
    by_contra hne
    have hgt : (v (d₀ q) : ℕ) + ((c₀ q).val - (d₀ q).val) < (v (c₀ q) : ℕ) := by omega
    rcases exists_jump_of_orderEmb_gt v hle hgt with ⟨t, ht, h1, h2, hjump⟩
    have hU₂_le : ∀ ρ ∈ U₂, (ρ q).val ≤ t := fun ρ hρ ↦
      (orderEmb_no_cross_jump hv₂ ht hjump (swapRel_of_isMCCCluster hU₂ hd₀ hρ q)).mp h1
    have hU₁_gt : ∀ π ∈ U₁, t < (π q).val := by
      intro π hπ
      by_contra hnot
      have hle_t := (orderEmb_no_cross_jump hv₁ ht hjump (swapRel_of_isMCCCluster hU₁ hc₀ hπ q)).mpr
        (by omega)
      omega
    have hsum_lt : (∑ ρ ∈ U₂, (v (ρ q)).val) < ∑ π ∈ U₁, (v (π q)).val := by
      calc
        (∑ ρ ∈ U₂, (v (ρ q)).val) < ∑ _ρ ∈ U₂, (v ⟨t + 1, ht⟩ : ℕ) := by
          refine Finset.sum_lt_sum_of_nonempty ?_ fun ρ hρ ↦ ?_
          · exact Finset.card_pos.mp (by rw [hU₂.1]; omega)
          · have hle_rho := hU₂_le ρ hρ
            exact v.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
        _ = 4 * (v ⟨t + 1, ht⟩ : ℕ) := by simp [Finset.sum_const, hU₂.1]
        _ = ∑ _π ∈ U₁, (v ⟨t + 1, ht⟩ : ℕ) := by simp [Finset.sum_const, hU₁.1]
        _ ≤ ∑ π ∈ U₁, (v (π q)).val := by
          refine Finset.sum_le_sum fun π hπ ↦ ?_
          have hgt_pi := hU₁_gt π hπ
          exact v.le_iff_le.mpr (Fin.le_def.mpr (by dsimp; omega))
    omega
  · have hmono : (v (c₀ q) : ℕ) + ((d₀ q).val - (c₀ q).val) ≤ (v (d₀ q) : ℕ) := by
      suffices h : ∀ (d : ℕ) (ha : (c₀ q).val + d < 6),
          (v (c₀ q) : ℕ) + d ≤ (v ⟨(c₀ q).val + d, ha⟩ : ℕ) by
        have hde : (⟨(c₀ q).val + ((d₀ q).val - (c₀ q).val), by omega⟩ : Fin 6) = d₀ q := by
          ext; dsimp; omega
        have h' := h ((d₀ q).val - (c₀ q).val) (by omega)
        rw [hde] at h'
        exact h'
      intro d
      induction d with
      | zero =>
        intro ha
        have ha_eq : (⟨(c₀ q).val + 0, ha⟩ : Fin 6) = c₀ q := by ext; simp
        rw [ha_eq]
        simp
      | succ d ih =>
        intro ha
        have ih' := ih (by omega)
        have hlt_fin : (⟨(c₀ q).val + d, by omega⟩ : Fin 6) < ⟨(c₀ q).val + (d + 1), ha⟩ :=
          Fin.lt_def.mpr (by simp only; omega)
        have hlt : (v ⟨(c₀ q).val + d, by omega⟩ : ℕ) < (v ⟨(c₀ q).val + (d + 1), ha⟩ : ℕ) :=
          v.lt_iff_lt.mpr hlt_fin
        omega
    by_contra hne
    have hgt : (v (c₀ q) : ℕ) + ((d₀ q).val - (c₀ q).val) < (v (d₀ q) : ℕ) := by omega
    rcases exists_jump_of_orderEmb_gt v hge hgt with ⟨t, ht, h1, h2, hjump⟩
    have hU₁_le : ∀ π ∈ U₁, (π q).val ≤ t := fun π hπ ↦
      (orderEmb_no_cross_jump hv₁ ht hjump (swapRel_of_isMCCCluster hU₁ hc₀ hπ q)).mp h1
    have hU₂_gt : ∀ ρ ∈ U₂, t < (ρ q).val := by
      intro ρ hρ
      by_contra hnot
      have hle_t := (orderEmb_no_cross_jump hv₂ ht hjump (swapRel_of_isMCCCluster hU₂ hd₀ hρ q)).mpr
        (by omega)
      omega
    have hsum_lt : (∑ π ∈ U₁, (v (π q)).val) < ∑ ρ ∈ U₂, (v (ρ q)).val := by
      calc
        (∑ π ∈ U₁, (v (π q)).val) < ∑ _π ∈ U₁, (v ⟨t + 1, ht⟩ : ℕ) := by
          refine Finset.sum_lt_sum_of_nonempty ?_ fun π hπ ↦ ?_
          · exact Finset.card_pos.mp (by rw [hU₁.1]; omega)
          · have hle_pi := hU₁_le π hπ
            exact v.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
        _ = 4 * (v ⟨t + 1, ht⟩ : ℕ) := by simp [Finset.sum_const, hU₁.1]
        _ = ∑ _ρ ∈ U₂, (v ⟨t + 1, ht⟩ : ℕ) := by simp [Finset.sum_const, hU₂.1]
        _ ≤ ∑ ρ ∈ U₂, (v (ρ q)).val := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hgt_rho := hU₂_gt ρ hρ
          exact v.le_iff_le.mpr (Fin.le_def.mpr (by dsimp; omega))
    omega

lemma clusterCode_liftCluster_static {m : ℕ} (v : Fin 6 ↪o Fin m)
    (c : Equiv.Perm (Fin m)) (idx : Fin 60) (i : Fin m)
    (hstat : c i ∉ v '' (moved6 idx : Set (Fin 6))) :
    clusterCode (liftCluster v c (canonicalCluster60 idx)) i = 4 * (c i).val := by
  rw [clusterCode_def, liftCluster_def]
  have hcongr :
      (∑ π ∈ canonicalCluster60 idx, ((liftValuePerm v π * c) i : ℕ)) =
        ∑ _π ∈ canonicalCluster60 idx, (c i).val := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hrange : c i ∈ Set.range v
    · rcases hrange with ⟨r, hr⟩
      have hr_not : r ∉ moved6 idx := fun hmem ↦ hstat ⟨r, hmem, hr⟩
      have hfix : π r = r := (notMem_moved6_iff_forall_eq.mp hr_not) π hπ
      rw [← hr, liftValuePerm_apply, hfix]
    · rw [liftValuePerm_apply_of_notMem v π hrange]
  rw [Finset.sum_map]
  change (∑ π ∈ canonicalCluster60 idx, ((liftValuePerm v π * c) i : ℕ)) = 4 * (c i).val
  rw [hcongr, Finset.sum_const, (canonicalCluster60_isMCCCluster idx).1, smul_eq_mul]

lemma clusterCode_liftCluster_moved {m : ℕ} {v : Fin 6 ↪o Fin m}
    {c : Equiv.Perm (Fin m)} {idx : Fin 60}
    (hv : ∀ q : Fin 5,
      (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
        π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1)
    {i : Fin m} {r : Fin 6} (hci : c i = v r) :
    clusterCode (liftCluster v c (canonicalCluster60 idx)) i + 4 * r.val =
      4 * (v r).val + clusterCode (canonicalCluster60 idx) r := by
  rw [clusterCode_def, clusterCode_def, liftCluster_def, Finset.sum_map]
  have hcard : (canonicalCluster60 idx).card = 4 := (canonicalCluster60_isMCCCluster idx).1
  have hsum :
      (∑ π ∈ canonicalCluster60 idx, (((liftValuePerm v π * c) i : ℕ) + r.val)) =
        ∑ π ∈ canonicalCluster60 idx, ((v r).val + (π r).val) := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hci, liftValuePerm_apply]
    exact orderEmb_affine_of_swapRel hv (swapRel_apply_of_mem hπ r)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    hcard, smul_eq_mul, smul_eq_mul] at hsum
  exact hsum

lemma eq_of_clusterCode_liftCluster_eq_four_mul {m : ℕ} {v : Fin 6 ↪o Fin m}
    {c : Equiv.Perm (Fin m)} {idx : Fin 60}
    (hv : ∀ q : Fin 5,
      (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
        π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1)
    {i : Fin m} {r : Fin 6} (hr : r ∈ moved6 idx) (hci : c i = v r)
    {x : Fin m} (heq : clusterCode (liftCluster v c (canonicalCluster60 idx)) i = 4 * x.val) :
    x ∈ v '' (moved6 idx : Set (Fin 6)) ∧
      (x = v r → clusterCode (canonicalCluster60 idx) r = 4 * r.val) := by
  have hmov := clusterCode_liftCluster_moved hv hci
  rw [heq] at hmov
  have hcode_le20 : clusterCode (canonicalCluster60 idx) r ≤ 20 := by
    rw [clusterCode_def]
    calc ∑ π ∈ canonicalCluster60 idx, (π r : ℕ)
        ≤ ∑ _π ∈ canonicalCluster60 idx, 5 :=
          Finset.sum_le_sum fun π _ ↦ Nat.lt_succ_iff.mp (π r).isLt
      _ = (canonicalCluster60 idx).card * 5 := by simp
      _ = 20 := by rw [(canonicalCluster60_isMCCCluster idx).1]
  have hs_lt : r.val + x.val - (v r).val < 6 := by omega
  have hs_ge : (v r).val ≤ r.val + x.val := by omega
  let s : Fin 6 := ⟨r.val + x.val - (v r).val, hs_lt⟩
  have hcode_s : clusterCode (canonicalCluster60 idx) r = 4 * s.val := by
    dsimp [s]
    omega
  have hex_pi : ∃ π ∈ canonicalCluster60 idx, π r = s := by
    have hall : (List.finRange 60).all
        (fun i' ↦ (List.finRange 6).all fun r' ↦ (List.finRange 6).all fun s' ↦
          !(isMoved6B i' r' && decide ((codeList6 i')[r'.val]! = 4 * s'.val)) ||
            ((canonicalCluster60List i').any fun π ↦ decide (π r' = s'))) = true := by
      decide
    have h1 := List.all_eq_true.mp hall idx (List.mem_finRange idx)
    have h2 := List.all_eq_true.mp h1 r (List.mem_finRange r)
    have h3 := List.all_eq_true.mp h2 s (List.mem_finRange s)
    have hrB : isMoved6B idx r = true := (isMoved6B_eq_true_iff idx r).mpr hr
    have hget : (codeList6 idx)[r.val]! = clusterCode (canonicalCluster60 idx) r := by
      rw [getElem!_pos (codeList6 idx) r.val (by simp [codeList6])]
      exact codeList6_getElem idx r
    simp only [hrB, Bool.true_and, hget, hcode_s, decide_true, Bool.not_true, Bool.false_or,
      List.any_eq_true, decide_eq_true_eq] at h3
    rcases h3 with ⟨π, hπ, hπr⟩
    exact ⟨π, (mem_canonicalCluster60List_iff idx π).mp hπ, hπr⟩
  rcases hex_pi with ⟨π, hπ, hπr⟩
  have haff := orderEmb_affine_of_swapRel hv (swapRel_apply_of_mem hπ r)
  rw [hπr] at haff
  have hsval : s.val = r.val + x.val - (v r).val := rfl
  have hx_eq : x = v s := Fin.ext (by omega)
  have hs_mov : s ∈ moved6 idx := by
    by_cases hsr : s = r
    · exact hsr ▸ hr
    · by_cases hπs : π s = s
      · exfalso; exact hsr (π.injective (hπs.trans hπr.symm))
      · exact mem_moved6_iff_exists_ne.mpr ⟨π, hπ, hπs⟩
  refine ⟨⟨s, hs_mov, hx_eq.symm⟩, ?_⟩
  intro hxr
  have hxr_val : x.val = (v r).val := congrArg Fin.val hxr
  omega

private lemma swapRel_lt_iff_of_notMem_moved {m : ℕ} {v : Fin 6 ↪o Fin m} {idx : Fin 60}
    (hv : ∀ q : Fin 5,
      (∃ π₁ ∈ canonicalCluster60 idx, ∃ π₂ ∈ canonicalCluster60 idx,
        π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v q.succ : ℕ) = (v q.castSucc : ℕ) + 1)
    {x₀ : Fin m} (hx₀ : x₀ ∉ v '' (moved6 idx : Set (Fin 6)))
    {r s : Fin 6} (hrs : SwapRel (canonicalCluster60 idx) r s) :
    (v r : ℕ) < x₀.val ↔ (v s : ℕ) < x₀.val := by
  induction hrs with
  | refl => exact Iff.rfl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨q, hocc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hq_step := hv q hocc
      have hq_mov := swapOccurs_mem_moved6 hocc
      have hne1 : (v q.castSucc : ℕ) ≠ x₀.val := fun h ↦ hx₀ ⟨q.castSucc, hq_mov.1, Fin.ext h⟩
      have hne2 : (v q.succ : ℕ) ≠ x₀.val := fun h ↦ hx₀ ⟨q.succ, hq_mov.2, Fin.ext h⟩
      omega
    · have hq_step := hv q hocc
      have hq_mov := swapOccurs_mem_moved6 hocc
      have hne1 : (v q.castSucc : ℕ) ≠ x₀.val := fun h ↦ hx₀ ⟨q.castSucc, hq_mov.1, Fin.ext h⟩
      have hne2 : (v q.succ : ℕ) ≠ x₀.val := fun h ↦ hx₀ ⟨q.succ, hq_mov.2, Fin.ext h⟩
      omega

/-- **Symmetric-difference minimality elimination** (Section 3.2, Cases (3-1) and (3-2)):
if two 4-cc template lifts on `Fin m` have equal chromatic codes and the same minimum moved
subcode `v₁ 0 = v₂ 0`, then the minimum element `x₀` of the symmetric difference of their moved
subcode sets cannot belong to `(v₁ '' moved6 idx₁) \ (v₂ '' moved6 idx₂)`. -/
lemma notMem_moved_image_of_min_symmDiff {m : ℕ}
    {v₁ v₂ : Fin 6 ↪o Fin m} {c₁ c₂ : Equiv.Perm (Fin m)} {idx₁ idx₂ : Fin 60}
    (hv₁ : ∀ q : Fin 5,
      (∃ π₁ ∈ canonicalCluster60 idx₁, ∃ π₂ ∈ canonicalCluster60 idx₁,
        π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v₁ q.succ : ℕ) = (v₁ q.castSucc : ℕ) + 1)
    (hv₂ : ∀ q : Fin 5,
      (∃ π₁ ∈ canonicalCluster60 idx₂, ∃ π₂ ∈ canonicalCluster60 idx₂,
        π₂ = valueTransition π₁ q.castSucc q.succ) →
      (v₂ q.succ : ℕ) = (v₂ q.castSucc : ℕ) + 1)
    (hcode_lift :
      clusterCode (liftCluster v₁ c₁ (canonicalCluster60 idx₁)) =
        clusterCode (liftCluster v₂ c₂ (canonicalCluster60 idx₂)))
    (hmin_both : v₁ 0 = v₂ 0)
    {x₀ : Fin m}
    (hx₂ : x₀ ∉ v₂ '' (moved6 idx₂ : Set (Fin 6)))
    (hx₁ : x₀ ∈ v₁ '' (moved6 idx₁ : Set (Fin 6))) : False := by
  rcases hx₁ with ⟨r₀, hr₀_m, hr₀_eq⟩
  have hr₀_ne0 : r₀ ≠ 0 := by
    rintro rfl
    exact hx₂ ⟨0, zero_mem_moved6 idx₂, hmin_both.symm.trans hr₀_eq⟩
  have hr₀_ne1 : r₀ ≠ 1 := by
    rintro rfl
    have h01_1 := hv₁ 0 (swap01_occurs_canonicalCluster60 idx₁)
    have h01_2 := hv₂ 0 (swap01_occurs_canonicalCluster60 idx₂)
    change (v₁ 1 : ℕ) = (v₁ 0 : ℕ) + 1 at h01_1
    change (v₂ 1 : ℕ) = (v₂ 0 : ℕ) + 1 at h01_2
    have h1_m2 : (1 : Fin 6) ∈ moved6 idx₂ :=
      (swapOccurs_mem_moved6 (swap01_occurs_canonicalCluster60 idx₂)).2
    have hv1_eq : v₂ 1 = v₁ 1 := Fin.ext (by
      have h0 : (v₁ 0 : ℕ) = (v₂ 0 : ℕ) := congrArg Fin.val hmin_both
      omega)
    exact hx₂ ⟨1, h1_m2, hv1_eq.trans hr₀_eq⟩
  have hr₀_ge2 : 2 ≤ r₀.val := by
    fin_cases r₀ <;> first | exact absurd rfl hr₀_ne0 | exact absurd rfl hr₀_ne1 | decide
  let q₀ : Fin 5 := ⟨r₀.val - 1, by omega⟩
  have hq₀_cast : q₀.castSucc = ⟨r₀.val - 1, by omega⟩ := rfl
  have hq₀_succ : q₀.succ = r₀ := Fin.ext (by dsimp [q₀]; omega)
  let L : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (c₂ i).val < x₀.val
  have hL_card : L.card = x₀.val := by
    have himg : L.image (fun i ↦ (c₂ i).val) = Finset.range x₀.val := by
      ext y; simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      refine ⟨?_, fun hy ↦ ⟨c₂.symm ⟨y, by have := x₀.isLt; omega⟩, ?_, ?_⟩⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
      · simp [hy]
      · simp
    rw [← Finset.card_range x₀.val, ← himg,
      Finset.card_image_of_injective L (fun _ _ h ↦ c₂.injective (Fin.ext h))]
  have h2_lt_L : ∀ i ∈ L, ∀ ρ ∈ liftCluster v₂ c₂ (canonicalCluster60 idx₂),
      (ρ i : ℕ) < x₀.val := by
    intro i hi ρ hρ
    rw [liftCluster_def] at hρ
    rcases Finset.mem_map.mp hρ with ⟨β, hβ, rfl⟩
    change (liftValuePerm v₂ β (c₂ i) : ℕ) < x₀.val
    by_cases hr : c₂ i ∈ Set.range v₂
    · rcases hr with ⟨s, hs⟩
      rw [← hs, liftValuePerm_apply]
      have hlt_s : (v₂ s : ℕ) < x₀.val := by rw [hs]; exact (Finset.mem_filter.mp hi).2
      exact (swapRel_lt_iff_of_notMem_moved hv₂ hx₂ (swapRel_apply_of_mem hβ s)).mp hlt_s
    · rw [liftValuePerm_apply_of_notMem v₂ β hr]
      exact (Finset.mem_filter.mp hi).2
  have hcard2 : (liftCluster v₂ c₂ (canonicalCluster60 idx₂)).card = 4 := by
    rw [liftCluster_def, Finset.card_map, (canonicalCluster60_isMCCCluster idx₂).1]
  have hsum2 : ∑ i ∈ L, clusterCode (liftCluster v₂ c₂ (canonicalCluster60 idx₂)) i =
      4 * ∑ k ∈ Finset.range L.card, k := by
    rw [← smul_eq_mul, ← hcard2, ← Finset.sum_const]
    simp only [clusterCode_def]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ hρ ↦ sum_perm_eq_of_forall_lt (fun i hi ↦ by
      rw [hL_card]; exact h2_lt_L i hi ρ hρ)
  have hcard1 : (liftCluster v₁ c₁ (canonicalCluster60 idx₁)).card = 4 := by
    rw [liftCluster_def, Finset.card_map, (canonicalCluster60_isMCCCluster idx₁).1]
  have h1_lt_L : ∀ π ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁),
      ∀ i ∈ L, (π i : ℕ) < x₀.val := by
    intro π hπ
    have hπ_sum : ∑ i ∈ L, (π i : ℕ) = ∑ k ∈ Finset.range L.card, k := by
      have hge1 := sum_perm_ge_sum_range L π
      have hrest : ∑ σ ∈ (liftCluster v₁ c₁ (canonicalCluster60 idx₁)).erase π,
          ∑ k ∈ Finset.range L.card, k ≤
          ∑ σ ∈ (liftCluster v₁ c₁ (canonicalCluster60 idx₁)).erase π, ∑ i ∈ L, (σ i : ℕ) :=
        Finset.sum_le_sum fun σ _ ↦ sum_perm_ge_sum_range L σ
      have hsplit : ∑ σ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁), ∑ i ∈ L, (σ i : ℕ) =
          (∑ i ∈ L, (π i : ℕ)) +
            ∑ σ ∈ (liftCluster v₁ c₁ (canonicalCluster60 idx₁)).erase π, ∑ i ∈ L, (σ i : ℕ) :=
        (Finset.add_sum_erase _ _ hπ).symm
      have hsplit_r : ∑ _σ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁),
          ∑ k ∈ Finset.range L.card, k =
          (∑ k ∈ Finset.range L.card, k) +
            ∑ _σ ∈ (liftCluster v₁ c₁ (canonicalCluster60 idx₁)).erase π,
              ∑ k ∈ Finset.range L.card, k :=
        (Finset.add_sum_erase _ _ hπ).symm
      have htot : ∑ σ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁), ∑ i ∈ L, (σ i : ℕ) =
          ∑ _σ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁), ∑ k ∈ Finset.range L.card, k := by
        rw [Finset.sum_comm]
        change (∑ i ∈ L, clusterCode (liftCluster v₁ c₁ (canonicalCluster60 idx₁)) i) = _
        rw [hcode_lift, hsum2, Finset.sum_const, hcard1, smul_eq_mul]
      omega
    intro i hi
    rw [← hL_card]
    exact forall_lt_of_sum_perm_eq hπ_sum i hi
  have hnoprev : ¬ ∃ α₁ ∈ canonicalCluster60 idx₁, ∃ α₂ ∈ canonicalCluster60 idx₁,
      α₂ = valueTransition α₁ q₀.castSucc q₀.succ := by
    rintro ⟨α₁, hα₁, α₂, hα₂, rfl⟩
    let π₁ := liftValuePerm v₁ α₁ * c₁
    let π₂ := liftValuePerm v₁ (valueTransition α₁ q₀.castSucc q₀.succ) * c₁
    have hπ₁_mem : π₁ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁) := by
      rw [liftCluster_def]; exact Finset.mem_map.mpr ⟨α₁, hα₁, rfl⟩
    have hπ₂_mem : π₂ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁) := by
      rw [liftCluster_def]; exact Finset.mem_map.mpr ⟨_, hα₂, rfl⟩
    have hπ₁_img : L.image π₁ = Finset.univ.filter fun y : Fin m ↦ y.val < x₀.val := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1_lt_L π₁ hπ₁_mem i hi⟩
      · let B : Finset (Fin m) := Finset.univ.filter fun y : Fin m ↦ y.val < x₀.val
        have hfilt_card : B.card = x₀.val := by
          have himg : B.image Fin.val = Finset.range x₀.val := by
            ext y; simp only [B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            refine ⟨?_, fun hy ↦ ⟨⟨y, by have := x₀.isLt; omega⟩, hy, rfl⟩⟩
            · rintro ⟨w, hw, rfl⟩; exact hw
          rw [← Finset.card_range x₀.val, ← himg,
            Finset.card_image_of_injective B Fin.val_injective]
        change B.card ≤ (L.image π₁).card
        rw [Finset.card_image_of_injective L π₁.injective, hL_card, hfilt_card]
    have hvq_lt : (v₁ q₀.castSucc).val < x₀.val := by
      rw [← hr₀_eq, ← hq₀_succ]
      exact Fin.lt_def.mp (v₁.lt_iff_lt.mpr Fin.castSucc_lt_succ)
    have hvq_mem : v₁ q₀.castSucc ∈ L.image π₁ := by
      rw [hπ₁_img]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvq_lt⟩
    rcases Finset.mem_image.mp hvq_mem with ⟨j₁, hj₁_L, hj₁_eq⟩
    have hπ₂_j₁ : π₂ j₁ = x₀ := by
      dsimp [π₂]
      rw [liftValuePerm_valueTransition]
      change valueTransition π₁ (v₁ q₀.castSucc) (v₁ q₀.succ) j₁ = x₀
      rw [valueTransition_apply, hj₁_eq, Equiv.swap_apply_left, hq₀_succ, hr₀_eq]
    have hlt := h1_lt_L π₂ hπ₂_mem j₁ hj₁_L
    rw [hπ₂_j₁] at hlt
    exact lt_irrefl _ hlt
  have hcode6 := moved6_code_between_of_no_prev_swap idx₁ hr₀_m hr₀_ge2 hnoprev
  let i₀ := c₁.symm x₀
  have hi₀_c1 : c₁ i₀ = v₁ r₀ := by dsimp [i₀]; rw [Equiv.apply_symm_apply, hr₀_eq]
  have hmov1 := clusterCode_liftCluster_moved hv₁ hi₀_c1
  have hcode1_bounds :
      4 * x₀.val + 1 ≤ clusterCode (liftCluster v₁ c₁ (canonicalCluster60 idx₁)) i₀ ∧
        clusterCode (liftCluster v₁ c₁ (canonicalCluster60 idx₁)) i₀ ≤ 4 * x₀.val + 3 := by
    rw [hr₀_eq] at hmov1
    omega
  have hc1_mem : c₁ ∈ liftCluster v₁ c₁ (canonicalCluster60 idx₁) := by
    rw [liftCluster_def]; exact Finset.mem_map.mpr
      ⟨1, one_mem_canonicalCluster60 idx₁,
        by change liftValuePerm v₁ 1 * c₁ = c₁; rw [liftValuePerm_one, one_mul]⟩
  have hi₀_not_L : i₀ ∉ L := by
    intro hmem
    have hlt := h1_lt_L c₁ hc1_mem i₀ hmem
    have hc1_i₀ : c₁ i₀ = x₀ := by dsimp [i₀]; simp
    rw [hc1_i₀] at hlt
    exact lt_irrefl _ hlt
  have hc2_ge : x₀.val ≤ (c₂ i₀ : ℕ) := by
    have : ¬ (c₂ i₀ : ℕ) < x₀.val := fun hlt ↦
      hi₀_not_L (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt⟩)
    omega
  have hcode_i₀ := congrFun hcode_lift i₀
  by_cases hc2_in : c₂ i₀ ∈ v₂ '' (moved6 idx₂ : Set (Fin 6))
  · rcases hc2_in with ⟨s₀, hs₀_m, hs₀_eq⟩
    have hc2_gt : x₀.val < (v₂ s₀ : ℕ) := by
      have hne_x : v₂ s₀ ≠ x₀ := fun h ↦ hx₂ ⟨s₀, hs₀_m, h⟩
      have hval_ne : (v₂ s₀ : ℕ) ≠ x₀.val := fun h ↦ hne_x (Fin.ext h)
      rw [← hs₀_eq] at hc2_ge
      omega
    have hsum2_ge :
        4 * (x₀.val + 1) ≤ clusterCode (liftCluster v₂ c₂ (canonicalCluster60 idx₂)) i₀ := by
      rw [clusterCode_def, liftCluster_def, Finset.sum_map]
      have hall_ge : ∀ β ∈ canonicalCluster60 idx₂,
          x₀.val + 1 ≤ ((liftValuePerm v₂ β * c₂) i₀ : ℕ) := by
        intro β hβ
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, ← hs₀_eq, liftValuePerm_apply]
        have hnot_lt : ¬ (v₂ (β s₀) : ℕ) < x₀.val := fun hlt ↦
          not_lt_of_ge (le_of_lt hc2_gt)
            ((swapRel_lt_iff_of_notMem_moved hv₂ hx₂ (swapRel_apply_of_mem hβ s₀)).mpr hlt)
        have hβ_mov : β s₀ ∈ moved6 idx₂ := by
          by_cases hβs : β s₀ = s₀
          · rw [hβs]; exact hs₀_m
          · exact mem_moved6_iff_exists_ne.mpr ⟨β, hβ, fun heq ↦ hβs (β.injective heq)⟩
        have hne_beta : (v₂ (β s₀) : ℕ) ≠ x₀.val := fun h ↦ hx₂ ⟨β s₀, hβ_mov, Fin.ext h⟩
        have hle_beta : x₀.val ≤ (v₂ (β s₀) : ℕ) := Nat.not_lt.mp hnot_lt
        omega
      calc
        4 * (x₀.val + 1) = ∑ _β ∈ canonicalCluster60 idx₂, (x₀.val + 1) := by
          rw [Finset.sum_const, (canonicalCluster60_isMCCCluster idx₂).1, smul_eq_mul]
        _ ≤ ∑ β ∈ canonicalCluster60 idx₂, ((liftValuePerm v₂ β * c₂) i₀ : ℕ) :=
          Finset.sum_le_sum hall_ge
    omega
  · have hstat2 := clusterCode_liftCluster_static v₂ c₂ idx₂ i₀ hc2_in
    omega

end SwapConnectivityAndAffine

end Papers.arxiv_2610_37395
