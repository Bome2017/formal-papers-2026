module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Allan Lo, "Long antipaths in
   oriented graphs", arXiv:2607.24738v1, https://arxiv.org/abs/2607.24738. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24738.Defs

/-!
# Even Antipaths from Short Even Anticycles

Complete proof under standard Lean axioms of the Klimošová–Stein short even anticycle lemma
used in Gao–Lo (`arXiv:2607.24738v1`): in any finite oriented digraph `D` with minimum
pseudo-semidegree at least `k ≥ 1`, every even anticycle of length `2 * ℓ + 2 < 2 * k - 1`
yields an antipath of the same length `2 * ℓ + 2`. Consequently, whenever `D` has maximum
antipath length `2 * ℓ + 1 < 2 * k - 1`, `D` contains no `(2 * ℓ + 2)`-anticycle.

## Main declarations

- `Papers.arxiv_2607_24738.containsAntipath_even_of_lt_two_mul_sub_one`: an anticycle of even
  length `2 * ℓ + 2 < 2 * k - 1` in a finite oriented digraph with `k ≤ D.minPseudoSemidegree`
  (`1 ≤ k`) yields a `(2 * ℓ + 2)`-antipath.
- `Papers.arxiv_2607_24738.IsMaxAntipathLength.not_containsAnticycle_two_mul_add_two`: a finite
  oriented digraph with `k ≤ D.minPseudoSemidegree` (`1 ≤ k`) and maximum antipath length
  `2 * ℓ + 1 < 2 * k - 1` contains no `(2 * ℓ + 2)`-anticycle.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 2, Lemma 2.2 (, lines 236–240, Klimošová–Stein `[KS2023]`):
    `containsAntipath_even_of_lt_two_mul_sub_one`,
    `IsMaxAntipathLength.not_containsAnticycle_two_mul_add_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

private lemma exists_notMem_adj_or_adj_rev {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {S : Finset V} {v : V} {k : ℕ} (hk : 1 ≤ k) (hv : v ∈ S)
    (hout : k ≤ D.outDegree v) (hin : k ≤ D.inDegree v) (hcard : #S ≤ 2 * k) :
    ∃ w ∉ S, D.Adj v w ∨ D.Adj w v := by
  classical
  by_contra hnone
  push Not at hnone
  let Aout : Finset V := Finset.univ.filter fun w ↦ D.Adj v w
  let Ain : Finset V := Finset.univ.filter fun w ↦ D.Adj w v
  have hdisj : Disjoint Aout Ain := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hD h1 h2
  have hsub : Aout ∪ Ain ⊆ S.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    rcases Finset.mem_union.mp hw with h | h
    · have hadj : D.Adj v w := (Finset.mem_filter.mp h).2
      refine ⟨(hD.isLoopless.ne_of_adj hadj).symm, ?_⟩
      by_contra hwS; exact (hnone w hwS).1 hadj
    · have hadj : D.Adj w v := (Finset.mem_filter.mp h).2
      refine ⟨hD.isLoopless.ne_of_adj hadj, ?_⟩
      by_contra hwS; exact (hnone w hwS).2 hadj
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv,
    ← D.outDegree_eq_card_filter v, ← D.inDegree_eq_card_filter v] at hle
  omega

private lemma zmod_two_mul_val_add_mod_two {m : ℕ} (hm : 1 ≤ m) (x y : ZMod (2 * m)) :
    (x + y).val % 2 = (x.val + y.val) % 2 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]

private def anticycleShiftIso (m : ℕ) (hm : 1 ≤ m) (s : ZMod (2 * m)) (hs : s.val % 2 = 0) :
    (anticycle m).Iso (anticycle m) where
  toEquiv := Equiv.addRight s
  map_rel_iff' := fun {i j} ↦ by
    change (anticycle m).Adj (i + s) (j + s) ↔ (anticycle m).Adj i j
    simp only [anticycle_adj, zmod_two_mul_val_add_mod_two hm]
    have hsi : (i.val + s.val) % 2 = i.val % 2 := by omega
    have hsj : (j.val + s.val) % 2 = j.val % 2 := by omega
    rw [hsi, hsj]
    have h_eq : ∀ a b : ZMod (2 * m), a + s = b + s + 1 ↔ a = b + 1 := fun a b ↦ by
      rw [add_assoc b s 1, add_comm s 1, ← add_assoc b 1 s, add_right_cancel_iff]
    simp only [h_eq]

private lemma isAlternatingList_anticycleForward {V : Type*} {D : Digraph V} {m : ℕ}
    (hm : 1 ≤ m) (f : (anticycle m).Copy D) (start : ZMod (2 * m)) (len : ℕ)
    (hlen1 : 1 ≤ len) (hlenm : len ≤ 2 * m) :
    D.IsAlternatingList (decide (start.val % 2 = 0))
      (List.ofFn fun j : Fin len ↦ f (start + (j.val : ZMod (2 * m)))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [isAlternatingList_iff_forall_getElem]
  refine ⟨fun hnil ↦ by have h := congrArg List.length hnil; simp at h; omega,
    List.nodup_ofFn.mpr fun {a b} hab ↦ Fin.ext ?_, fun i hi ↦ ?_⟩
  · have hadd := congrArg ZMod.val (add_left_cancel (f.injective hab))
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hadd
  · rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
    have hval_i : (i : ZMod (2 * m)).val = i := ZMod.val_natCast_of_lt (by omega)
    have hpar_sum : ((start + (i : ZMod (2 * m))).val % 2 = 0) ↔
        (if i % 2 = 0 then start.val % 2 = 0 else start.val % 2 ≠ 0) := by
      rw [zmod_two_mul_val_add_mod_two hm, hval_i]
      by_cases hs : start.val % 2 = 0 <;> by_cases hi2 : i % 2 = 0 <;> simp [hs, hi2] <;> omega
    have hdir :
        (if i % 2 = 0 then decide (start.val % 2 = 0) else !decide (start.val % 2 = 0)) =
          decide ((start + (i : ZMod (2 * m))).val % 2 = 0) := by
      by_cases hs : start.val % 2 = 0 <;> by_cases hi2 : i % 2 = 0 <;> simp [hs, hi2, hpar_sum]
    rw [hdir]
    by_cases hcur : (start + (i : ZMod (2 * m))).val % 2 = 0
    · simp only [hcur, decide_true, ↓reduceIte]
      exact f.map_adj ((anticycle_adj m _ _).mpr (.inl ⟨by push_cast; ring, hcur⟩))
    · simp only [hcur, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact f.map_adj ((anticycle_adj m _ _).mpr (.inr ⟨by push_cast; ring, by omega⟩))

private lemma anticycle_step1_mem {V : Type*} {D : Digraph V} {m : ℕ} (hm : 1 ≤ m)
    (f : (anticycle m).Copy D) (hno : ¬ D.ContainsAntipath (2 * m)) :
    (∀ i : ZMod (2 * m), i.val % 2 = 0 → ∀ x, D.Adj (f i) x → ∃ j, f j = x) ∧
    (∀ i : ZMod (2 * m), i.val % 2 = 1 → ∀ y, D.Adj y (f i) → ∃ j, f j = y) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have haux : ∀ (i : ZMod (2 * m)) (b : Bool),
      (if (i + 1).val % 2 = 0 then b = true else b = false) →
      ∀ z : V, (if b then D.Adj z (f i) else D.Adj (f i) z) → ∃ j, f j = z := by
    intro i b hb z hz; by_contra hnone
    let L₀ := List.ofFn fun j : Fin (2 * m) ↦ f ((i + 1) + (j.val : ZMod (2 * m)))
    have hL₀ := isAlternatingList_anticycleForward hm f (i + 1) (2 * m) (by omega) le_rfl
    have hM_rev := isAlternatingList_reverseList hL₀
    have hpar_len : (2 * m - 1) % 2 ≠ 0 := by omega
    rw [show (List.ofFn fun j : Fin (2 * m) ↦ f ((i + 1) + (j.val : ZMod (2 * m)))).length =
      2 * m by simp] at hM_rev
    have hM : D.IsAlternatingList (!b) L₀.reverse := by
      by_cases hi1 : (i + 1).val % 2 = 0 <;> simp only [hi1, ↓reduceIte] at hb <;>
        subst hb <;> simpa [L₀, hpar_len, hi1] using hM_rev
    have hM_head : L₀.reverse.head hM.ne_nil = f i := by
      rw [List.head_reverse, List.getLast_eq_getElem]
      simp only [L₀, List.length_ofFn, List.getElem_ofFn]; congr 1
      have h1 : (2 * m : ℕ) = (2 * m - 1) + 1 := by omega
      have hcast : ((2 * m - 1 : ℕ) : ZMod (2 * m)) = -1 := by
        calc ((2 * m - 1 : ℕ) : ZMod (2 * m))
            = ((2 * m - 1 + 1 : ℕ) : ZMod (2 * m)) - 1 := by push_cast; ring
          _ = ((2 * m : ℕ) : ZMod (2 * m)) - 1 := by rw [← h1]
          _ = (0 : ZMod (2 * m)) - 1 := by rw [ZMod.natCast_self]
          _ = -1 := by ring
      rw [hcast]; ring
    have hzM : z ∉ L₀.reverse := fun hmM ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hmM)
      exact hnone ⟨(i + 1) + (j.val : ZMod (2 * m)), rfl⟩
    have hcons := hM.cons (b := b) hzM (by rw [hM_head]; cases b <;> simpa using hz)
    exact hno ((by simp [L₀] : (z :: L₀.reverse).length - 1 = 2 * m) ▸ hcons.containsAntipath)
  refine ⟨fun i hi0 x hx ↦ haux i false ?_ x hx, fun i hi1 y hy ↦ haux i true ?_ y hy⟩
  · have hmod : (i + 1).val % 2 = 1 := by
      rw [zmod_two_mul_val_add_mod_two hm, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]; omega
    simp [hmod]
  · have hmod : (i + 1).val % 2 = 0 := by
      rw [zmod_two_mul_val_add_mod_two hm, ZMod.val_one_eq_one_mod,
        Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]; omega
    simp [hmod]

private lemma zmod_two_mul_cast_inj {m a b : ℕ} (hm : 1 ≤ m) (ha : a < 2 * m) (hb : b < 2 * m)
    (h : (a : ZMod (2 * m)) = (b : ZMod (2 * m))) : a = b := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma zmod_two_mul_shift_eq {m : ℕ} (hm : 1 ≤ m) (a b c : ℕ) :
    ((2 * a + c : ℕ) : ZMod (2 * m)) + ((2 * b : ℕ) : ZMod (2 * m)) =
      ((2 * ((b + a) % m) + c : ℕ) : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hdiv : 2 * ((b + a) % m) = (2 * (b + a)) % (2 * m) := by rw [Nat.mul_mod_mul_left]
  have hcast : ((2 * (b + a) % (2 * m) : ℕ) : ZMod (2 * m)) =
      ((2 * (b + a) : ℕ) : ZMod (2 * m)) := by simp [ZMod.natCast_mod]
  calc ((2 * a + c : ℕ) : ZMod (2 * m)) + ((2 * b : ℕ) : ZMod (2 * m))
      = ((2 * (b + a) : ℕ) : ZMod (2 * m)) + (c : ZMod (2 * m)) := by push_cast; ring
    _ = ((2 * ((b + a) % m) : ℕ) : ZMod (2 * m)) + (c : ZMod (2 * m)) := by rw [hdiv, hcast]
    _ = ((2 * ((b + a) % m) + c : ℕ) : ZMod (2 * m)) := by push_cast; rfl

private lemma anticycle_exists_crossing {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hℓ : 1 ≤ ℓ) (hkl : ℓ + 2 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (f : (anticycle (ℓ + 1)).Copy D) (hno : ¬ D.ContainsAntipath (2 * ℓ + 2)) :
    ∃ (i : Fin (ℓ + 1)) (r : Fin ℓ),
      D.Adj (f ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1))))
        (f ((2 * ((i.val + r.val + 1) % (ℓ + 1)) : ℕ) : ZMod (2 * (ℓ + 1)))) ∧
      D.Adj (f ((2 * ((i.val + 1) % (ℓ + 1)) : ℕ) : ZMod (2 * (ℓ + 1))))
        (f ((2 * ((i.val + r.val + 1) % (ℓ + 1)) + 1 : ℕ) : ZMod (2 * (ℓ + 1)))) := by
  classical
  have hm : 1 ≤ ℓ + 1 := by omega
  have hno' : ¬ D.ContainsAntipath (2 * (ℓ + 1)) :=
    (show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega) ▸ hno
  obtain ⟨hmem_even, _⟩ := anticycle_step1_mem hm f hno'
  let ev : Fin (ℓ + 1) → ZMod (2 * (ℓ + 1)) := fun i ↦ ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1)))
  let od : Fin (ℓ + 1) → ZMod (2 * (ℓ + 1)) :=
    fun i ↦ ((2 * i.val + 1 : ℕ) : ZMod (2 * (ℓ + 1)))
  let stepIdx (i : Fin (ℓ + 1)) (r : Fin ℓ) : Fin (ℓ + 1) :=
    ⟨(i.val + r.val + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ)⟩
  let nextIdx (i : Fin (ℓ + 1)) : Fin (ℓ + 1) :=
    ⟨(i.val + 1) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ)⟩
  have hev_val : ∀ i, (ev i).val = 2 * i.val := fun i ↦ ZMod.val_natCast_of_lt (by omega)
  have hod_val : ∀ i, (od i).val = 2 * i.val + 1 := fun i ↦ ZMod.val_natCast_of_lt (by omega)
  have hev_mod : ∀ i, (ev i).val % 2 = 0 := fun i ↦ by rw [hev_val]; omega
  let S₁ : Fin (ℓ + 1) → Finset (Fin ℓ) := fun i ↦
    Finset.univ.filter fun r ↦ D.Adj (f (ev i)) (f (ev (stepIdx i r)))
  let S₂ : Fin (ℓ + 1) → Finset (Fin ℓ) := fun i ↦
    Finset.univ.filter fun r ↦ D.Adj (f (ev (nextIdx i))) (f (od (stepIdx i r)))
  let E_out : Fin (ℓ + 1) → Finset (Fin (ℓ + 1)) := fun i ↦
    Finset.univ.filter fun j ↦ D.Adj (f (ev i)) (f (ev j))
  let O_out : Fin (ℓ + 1) → Finset (Fin (ℓ + 1)) := fun i ↦
    Finset.univ.filter fun j ↦ D.Adj (f (ev i)) (f (od j))
  have hout_le : ∀ i, D.outDegree (f (ev i)) ≤ #(E_out i) + #(O_out i) := fun i ↦ by
    rw [outDegree_eq_card_filter, ← Finset.card_disjSum]
    refine Finset.card_le_card_of_surjOn (Sum.elim (fun j ↦ f (ev j)) (fun j ↦ f (od j)))
      fun w hw ↦ ?_
    have hadj := (Finset.mem_filter.mp hw).2
    obtain ⟨z, rfl⟩ := hmem_even (ev i) (hev_mod i) w hadj
    have hz_lt := ZMod.val_lt z
    let j : Fin (ℓ + 1) := ⟨z.val / 2, by omega⟩
    by_cases hz2 : z.val % 2 = 0
    · have hev_z : ev j = z := ZMod.val_injective _ (by rw [hev_val]; dsimp [j]; omega)
      exact ⟨.inl j, Finset.mem_coe.mpr (Finset.inl_mem_disjSum.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hev_z ▸ hadj⟩)), by simp [hev_z]⟩
    · have hod_z : od j = z := ZMod.val_injective _ (by rw [hod_val]; dsimp [j]; omega)
      exact ⟨.inr j, Finset.mem_coe.mpr (Finset.inr_mem_disjSum.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hod_z ▸ hadj⟩)), by simp [hod_z]⟩
  have hstep_surj : ∀ i j : Fin (ℓ + 1), j ≠ i → ∃ r : Fin ℓ, stepIdx i r = j :=
      fun i j hji ↦ by
    have hij_val : i.val ≠ j.val := fun h ↦ hji (Fin.ext h).symm
    let d := (j.val + (ℓ + 1) - i.val - 1) % (ℓ + 1)
    have hd_lt : d < ℓ := by
      dsimp [d]
      by_cases hlt : i.val < j.val
      · rw [show j.val + (ℓ + 1) - i.val - 1 = (ℓ + 1) + (j.val - i.val - 1) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨⟨d, hd_lt⟩, Fin.ext ?_⟩
    dsimp [stepIdx, d]
    rw [show i.val + (j.val + (ℓ + 1) - i.val - 1) % (ℓ + 1) + 1 =
        (j.val + (ℓ + 1) - i.val - 1) % (ℓ + 1) + (i.val + 1) by ring, Nat.mod_add_mod,
      show j.val + (ℓ + 1) - i.val - 1 + (i.val + 1) = j.val + (ℓ + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hE_le : ∀ i, #(E_out i) ≤ #(S₁ i) := fun i ↦
    Finset.card_le_card_of_surjOn (stepIdx i) fun j hj ↦ by
      have hadj := (Finset.mem_filter.mp hj).2
      obtain ⟨r, hr⟩ := hstep_surj i j fun h ↦ hD.isLoopless.not_adj_self _ (h ▸ hadj)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ hadj⟩, hr⟩
  have hO_le : ∀ i, #(O_out (nextIdx i)) ≤ #(S₂ i) + 1 := fun i ↦ by
    have herase : #((O_out (nextIdx i)).erase i) ≤ #(S₂ i) :=
      Finset.card_le_card_of_surjOn (stepIdx i) fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hj
        obtain ⟨r, hr⟩ := hstep_surj i j hj.1
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr ▸ hj.2.2⟩, hr⟩
    have := Finset.pred_card_le_card_erase (s := O_out (nextIdx i)) (a := i); omega
  have hnext_bij : Function.Bijective nextIdx := Function.bijective_iff_has_inverse.mpr
    ⟨fun i ↦ ⟨(i.val + ℓ) % (ℓ + 1), Nat.mod_lt _ (Nat.succ_pos ℓ)⟩,
     fun i ↦ Fin.ext (by
       dsimp [nextIdx]
       rw [Nat.mod_add_mod, show i.val + 1 + ℓ = i.val + (ℓ + 1) by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]),
     fun i ↦ Fin.ext (by
       dsimp [nextIdx]
       rw [Nat.mod_add_mod, show i.val + ℓ + 1 = i.val + (ℓ + 1) by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])⟩
  have hsum_O : ∑ i : Fin (ℓ + 1), #(O_out (nextIdx i)) = ∑ i : Fin (ℓ + 1), #(O_out i) :=
    Fintype.sum_bijective nextIdx hnext_bij _ _ fun _ ↦ rfl
  have hk_out : ∀ i, k ≤ D.outDegree (f (ev i)) := fun i ↦
    le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo
      (f.map_adj ((anticycle_adj (ℓ + 1) _ _).mpr
        (.inl ⟨by push_cast [ev, od]; rfl, hev_mod i⟩)))
  have hsum_ge : (ℓ + 1) * k ≤ ∑ i : Fin (ℓ + 1), (#(S₁ i) + #(S₂ i) + 1) := by
    calc (ℓ + 1) * k = ∑ _ : Fin (ℓ + 1), k := by simp
      _ ≤ ∑ i, D.outDegree (f (ev i)) := Finset.sum_le_sum fun i _ ↦ hk_out i
      _ ≤ ∑ i, (#(E_out i) + #(O_out i)) := Finset.sum_le_sum fun i _ ↦ hout_le i
      _ = (∑ i, #(E_out i)) + ∑ i, #(O_out (nextIdx i)) := by
          rw [Finset.sum_add_distrib, hsum_O]
      _ ≤ (∑ i, #(S₁ i)) + ∑ i, (#(S₂ i) + 1) :=
          Nat.add_le_add (Finset.sum_le_sum fun i _ ↦ hE_le i)
            (Finset.sum_le_sum fun i _ ↦ hO_le i)
      _ = ∑ i, (#(S₁ i) + #(S₂ i) + 1) := by
          rw [← Finset.sum_add_distrib]; simp only [add_assoc]
  have hnot_disj : ¬ ∀ i, Disjoint (S₁ i) (S₂ i) := fun hdisj ↦ by
    have hsum_le : ∑ i : Fin (ℓ + 1), (#(S₁ i) + #(S₂ i) + 1) ≤ (ℓ + 1) * (ℓ + 1) := by
      calc ∑ i : Fin (ℓ + 1), (#(S₁ i) + #(S₂ i) + 1)
          = (∑ i, (#(S₁ i) + #(S₂ i))) + (ℓ + 1) := by rw [Finset.sum_add_distrib]; simp
        _ ≤ (∑ _ : Fin (ℓ + 1), ℓ) + (ℓ + 1) := Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦
            (Finset.card_union_of_disjoint (hdisj i)).symm.trans_le
              ((Finset.card_le_univ _).trans_eq (Fintype.card_fin ℓ))) _
        _ = (ℓ + 1) * ℓ + (ℓ + 1) := by simp
        _ = (ℓ + 1) * (ℓ + 1) := by ring
    have := Nat.mul_le_mul_left (ℓ + 1) hkl
    have := Nat.mul_lt_mul_of_pos_left (show ℓ + 1 < ℓ + 2 by omega) (show 0 < ℓ + 1 by omega)
    omega
  push Not at hnot_disj; obtain ⟨i, hi⟩ := hnot_disj
  obtain ⟨r, hr1, hr2⟩ := Finset.not_disjoint_iff.mp hi
  exact ⟨i, r, (Finset.mem_filter.mp hr1).2, (Finset.mem_filter.mp hr2).2⟩

private lemma exists_notMem_outNeighbor_of_odd_step1 {V : Type*} [Fintype V] {D : Digraph V}
    {m k : ℕ} (hm : 1 ≤ m) (hmk : m + 1 ≤ k)
    (g : (anticycle m).Copy D) (hno : ¬ D.ContainsAntipath (2 * m))
    {z : V} (hz_not : ∀ j : ZMod (2 * m), g j ≠ z) (hz_deg : k ≤ D.outDegree z) :
    ∃ w : V, (∀ j : ZMod (2 * m), g j ≠ w) ∧ D.Adj z w := by
  classical
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨_, hmem_odd⟩ := anticycle_step1_mem hm g hno
  let ev : Fin m → ZMod (2 * m) := fun i ↦ ((2 * i.val : ℕ) : ZMod (2 * m))
  let Evens : Finset V := Finset.univ.image (fun i : Fin m ↦ g (ev i))
  have hEvens_card : #Evens ≤ m := Finset.card_image_le.trans_eq (Fintype.card_fin m)
  by_contra hnone; push Not at hnone
  have hsub : Finset.univ.filter (fun w ↦ D.Adj z w) ⊆ Evens := by
    intro w hw; have hzw := (Finset.mem_filter.mp hw).2
    have hw_range : ∃ j : ZMod (2 * m), g j = w := by
      by_contra hn; exact hnone w (fun j hj ↦ hn ⟨j, hj⟩) hzw
    obtain ⟨j, rfl⟩ := hw_range
    have hj_lt := ZMod.val_lt j
    have hj_even : j.val % 2 = 0 := by
      by_contra hj_ne; obtain ⟨j', hj'⟩ := hmem_odd j (by omega) z hzw; exact hz_not j' hj'
    let i : Fin m := ⟨j.val / 2, by omega⟩
    have hev_eq : ev i = j := ZMod.val_injective _
      (by dsimp [ev, i]; rw [ZMod.val_natCast_of_lt (by omega)]; omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [hev_eq]⟩
  have hle := Finset.card_le_card hsub
  rw [← D.outDegree_eq_card_filter z] at hle; omega

private lemma anticycle_even_contra_of_rotated {V : Type*} [Fintype V] {D : Digraph V}
    {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkl : ℓ + 2 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (g : (anticycle (ℓ + 1)).Copy D)
    (hno : ¬ D.ContainsAntipath (2 * ℓ + 2)) {r₁ : ℕ} (hr1_ge : 1 ≤ r₁) (hr1_le : r₁ ≤ ℓ)
    (h0r : D.Adj (g 0) (g ((2 * r₁ : ℕ) : ZMod (2 * (ℓ + 1)))))
    (h2r : D.Adj (g 2) (g ((2 * r₁ + 1 : ℕ) : ZMod (2 * (ℓ + 1))))) : False := by
  classical
  have hm : 1 ≤ ℓ + 1 := by omega
  have : NeZero (2 * (ℓ + 1)) := ⟨by omega⟩
  have hno' : ¬ D.ContainsAntipath (2 * (ℓ + 1)) :=
    (show 2 * (ℓ + 1) = 2 * ℓ + 2 by omega) ▸ hno
  obtain ⟨hmem_even, _⟩ := anticycle_step1_mem hm g hno'
  let v_2r := g ((2 * r₁ : ℕ) : ZMod (2 * (ℓ + 1)))
  have hv_even : ((2 * r₁ : ℕ) : ZMod (2 * (ℓ + 1))).val % 2 = 0 := by
    rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have hv_succ : D.Adj v_2r (g ((2 * r₁ + 1 : ℕ) : ZMod (2 * (ℓ + 1)))) :=
    g.map_adj ((anticycle_adj (ℓ + 1) _ _).mpr (.inl ⟨by push_cast; ring, hv_even⟩))
  let S : Finset V := Finset.univ.image g
  have hmemS : ∀ j, g j ∈ S := fun j ↦ Finset.mem_image_of_mem g (Finset.mem_univ j)
  have hcardS : #S ≤ 2 * k := by
    have hle : #S ≤ Fintype.card (ZMod (2 * (ℓ + 1))) := Finset.card_image_le
    rw [ZMod.card] at hle; omega
  obtain ⟨z, hzS, hz_adj⟩ := exists_notMem_adj_or_adj_rev hD hk (hmemS ((2 * r₁ : ℕ) : _))
    (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo hv_succ)
    (le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo h0r) hcardS
  have hzv : D.Adj z v_2r := hz_adj.elim
    (fun hvz ↦ let ⟨j, hj⟩ := hmem_even _ hv_even z hvz; (hzS (hj ▸ hmemS j)).elim) id
  have hz_not : ∀ j : ZMod (2 * (ℓ + 1)), g j ≠ z := fun j hj ↦ hzS (hj ▸ hmemS j)
  obtain ⟨w, hw_not, hzw⟩ := exists_notMem_outNeighbor_of_odd_step1 hm hkl g hno' hz_not
    (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo hzv)
  have h0_neg1 : D.Adj (g 0) (g ((2 * ℓ + 1 : ℕ) : ZMod (2 * (ℓ + 1)))) := by
    have hval : ((2 * ℓ + 1 : ℕ) : ZMod (2 * (ℓ + 1))).val % 2 = 1 := by
      rw [ZMod.val_natCast_of_lt (by omega)]; omega
    refine g.map_adj ((anticycle_adj (ℓ + 1) _ _).mpr (.inr ⟨?_, hval⟩))
    have hsum : ((2 * ℓ + 1 : ℕ) : ZMod (2 * (ℓ + 1))) + 1 =
        ((2 * (ℓ + 1) : ℕ) : ZMod (2 * (ℓ + 1))) := by push_cast; ring
    rw [hsum, ZMod.natCast_self]
  let P4 : List V := [w, z, v_2r, g 0]
  have hP4 : D.IsAlternatingList false P4 := by
    have hwz := isAlternatingList_pair (b := false) (hD.isLoopless.ne_of_adj hzw).symm hzw
    have hvg := isAlternatingList_pair (b := false) (fun h ↦ by
      have := zmod_two_mul_cast_inj hm (a := 2 * r₁) (b := 0) (by omega) (by omega)
        (by simpa using g.injective h)
      omega) h0r
    have hdisj : List.Disjoint [w, z] [v_2r, g 0] := by
      intro x hx1 hx2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
      exacts [hw_not _ rfl, hw_not _ rfl, hz_not _ rfl, hz_not _ rfl]
    exact isAlternatingList_append hwz hvg hdisj (by simpa using hzv) (by simp)
  have hP4_disj_range : ∀ M : List V,
      (∀ x ∈ M, ∃ t : ℕ, t < 2 * (ℓ + 1) ∧ t ≠ 0 ∧ t ≠ 2 * r₁ ∧ g t = x) →
      List.Disjoint P4 M := fun M hM x hxP hxM ↦ by
    obtain ⟨t, ht_lt, ht0, ht2r, rfl⟩ := hM x hxM
    simp only [P4, List.mem_cons, List.not_mem_nil, or_false] at hxP
    rcases hxP with rfl | rfl | h_eq | h_eq
    exacts [hw_not _ rfl, hz_not _ rfl,
      ht2r (zmod_two_mul_cast_inj hm ht_lt (by omega) (g.injective h_eq)),
      ht0 (zmod_two_mul_cast_inj hm ht_lt (by omega) (by simpa using g.injective h_eq))]
  let B₀ := List.ofFn fun j : Fin (2 * ℓ + 1 - 2 * r₁) ↦
    g (((2 * r₁ + 1 : ℕ) : ZMod (2 * (ℓ + 1))) + (j.val : ZMod (2 * (ℓ + 1))))
  let B := B₀.reverse
  have hB : D.IsAlternatingList false B := by
    have hfwd := isAlternatingList_anticycleForward hm g ((2 * r₁ + 1 : ℕ) : ZMod (2 * (ℓ + 1)))
      (2 * ℓ + 1 - 2 * r₁) (by omega) (by omega)
    rw [ZMod.val_natCast_of_lt (by omega)] at hfwd
    have hmod : (2 * r₁ + 1) % 2 ≠ 0 := by omega
    have hB₀ : D.IsAlternatingList false B₀ := by simpa [B₀, hmod] using hfwd
    have hrev := isAlternatingList_reverseList hB₀
    rw [show B₀.length = 2 * ℓ + 1 - 2 * r₁ by simp [B₀]] at hrev
    simpa [B, show (2 * ℓ + 1 - 2 * r₁ - 1) % 2 = 0 by omega] using hrev
  have hB_len : B.length = 2 * ℓ + 1 - 2 * r₁ := by simp [B, B₀]
  have hB_head : B.head hB.ne_nil = g ((2 * ℓ + 1 : ℕ) : ZMod (2 * (ℓ + 1))) := by
    rw [List.head_reverse, List.getLast_eq_getElem]
    simp only [B₀, List.length_ofFn, List.getElem_ofFn]; congr 1; norm_cast; congr 1; omega
  have hB_last : B.getLast hB.ne_nil = g ((2 * r₁ + 1 : ℕ) : ZMod (2 * (ℓ + 1))) := by
    rw [List.getLast_reverse, List.head_eq_getElem]
    simp only [B₀, List.getElem_ofFn]; congr 1; simp
  have hB_idx : ∀ x ∈ B, ∃ t : ℕ, 2 * r₁ + 1 ≤ t ∧ t ≤ 2 * ℓ + 1 ∧
      g (t : ZMod (2 * (ℓ + 1))) = x := fun x hx ↦ by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact ⟨2 * r₁ + 1 + j.val, by omega, by omega, by congr 1; push_cast; ring⟩
  have hP4_last : P4.getLast hP4.ne_nil = g 0 := rfl
  have hP4_len : P4.length = 4 := rfl
  have hP4B := isAlternatingList_append hP4 hB (hP4_disj_range B fun x hx ↦
    let ⟨t, ht1, ht2, heq⟩ := hB_idx x hx; ⟨t, by omega, by omega, by omega, heq⟩)
    (by rw [hP4_len, hP4_last, hB_head]; exact h0_neg1) (by rw [hP4_len]; rfl)
  have hP4B_len : (P4 ++ B).length = 2 * ℓ + 5 - 2 * r₁ := by
    rw [List.length_append, hP4_len, hB_len]; omega
  by_cases hr1 : r₁ = 1
  · exact hno ((by rw [hP4B_len, hr1]; omega : (P4 ++ B).length - 1 = 2 * ℓ + 2) ▸
      hP4B.containsAntipath)
  · let C := List.ofFn fun j : Fin (2 * r₁ - 2) ↦
      g ((2 : ZMod (2 * (ℓ + 1))) + (j.val : ZMod (2 * (ℓ + 1))))
    have hC : D.IsAlternatingList true C := by
      have h2_val : (2 : ZMod (2 * (ℓ + 1))).val = 2 := by
        simpa using ZMod.val_natCast_of_lt (show 2 < 2 * (ℓ + 1) by omega)
      have hfwd := isAlternatingList_anticycleForward hm g 2 (2 * r₁ - 2) (by omega) (by omega)
      rw [h2_val] at hfwd; simpa [C] using hfwd
    have hC_head : C.head hC.ne_nil = g 2 := by
      rw [List.head_eq_getElem]; simp only [C, List.getElem_ofFn, Nat.cast_zero, add_zero]
    have hC_idx : ∀ x ∈ C, ∃ t : ℕ, 2 ≤ t ∧ t ≤ 2 * r₁ - 1 ∧
        g (t : ZMod (2 * (ℓ + 1))) = x := fun x hx ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨2 + j.val, by omega, by omega, by congr 1; push_cast; ring⟩
    have hdisj_all : List.Disjoint (P4 ++ B) C := fun x hx1 hx2 ↦ by
      rcases List.mem_append.mp hx1 with hxP | hxB
      · exact hP4_disj_range C (fun y hy ↦
          let ⟨t, ht1, ht2, heq⟩ := hC_idx y hy; ⟨t, by omega, by omega, by omega, heq⟩) hxP hx2
      · obtain ⟨t, ht1, ht2, rfl⟩ := hC_idx x hx2
        obtain ⟨s, hs1, hs2, h_eq⟩ := hB_idx _ hxB
        have := zmod_two_mul_cast_inj hm (by omega) (by omega) (g.injective h_eq.symm); omega
    have hpar_all : (2 * ℓ + 5 - 2 * r₁ - 1) % 2 = 0 := by omega
    have hpar_all' : (2 * ℓ + 5 - 2 * r₁) % 2 ≠ 0 := by omega
    have hfinal := isAlternatingList_append hP4B hC hdisj_all
      (by rw [hP4B_len, List.getLast_append_of_ne_nil _ hB.ne_nil, hB_last, hC_head]
          simp only [hpar_all, ↓reduceIte]; exact h2r)
      (by rw [hP4B_len]; simp [hpar_all'])
    have hC_len : C.length = 2 * r₁ - 2 := by simp [C]
    exact hno ((by rw [List.length_append, hP4B_len, hC_len]; omega :
      ((P4 ++ B) ++ C).length - 1 = 2 * ℓ + 2) ▸ hfinal.containsAntipath)

/-- In a finite oriented digraph with minimum pseudo-semidegree at least `k ≥ 1`, any anticycle
of even length `2 * ℓ + 2 < 2 * k - 1` yields an antipath of length `2 * ℓ + 2`. -/
theorem containsAntipath_even_of_lt_two_mul_sub_one {V : Type*} [Fintype V]
    {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hcyc : D.ContainsAnticycle (2 * ℓ + 2)) (hlt : 2 * ℓ + 2 < 2 * k - 1) :
    D.ContainsAntipath (2 * ℓ + 2) := by
  rw [containsAnticycle_iff] at hcyc
  have hk_two : 2 * k - 1 + 1 = 2 * k :=
    Nat.sub_add_cancel (Nat.le_trans hk (Nat.le_mul_of_pos_left k two_pos))
  have hℓ : 1 ≤ ℓ := by have := hcyc.2.1; omega
  have hkl : ℓ + 2 ≤ k := by omega
  obtain ⟨f⟩ := (show (2 * ℓ + 2) / 2 = ℓ + 1 by omega) ▸ hcyc.2.2
  by_contra hno
  obtain ⟨i, r, hadj1, hadj2⟩ := anticycle_exists_crossing hD hℓ hkl hpseudo f hno
  have hm : 1 ≤ ℓ + 1 := by omega
  have : NeZero (2 * (ℓ + 1)) := ⟨by omega⟩
  let s : ZMod (2 * (ℓ + 1)) := ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1)))
  have hs_even : s.val % 2 = 0 := by
    dsimp [s]; rw [ZMod.val_natCast_of_lt (by omega)]; omega
  let g : (anticycle (ℓ + 1)).Copy D :=
    f.comp (Copy.ofIso (anticycleShiftIso (ℓ + 1) hm s hs_even))
  have h0r : D.Adj (g 0) (g ((2 * (r.val + 1) : ℕ) : ZMod (2 * (ℓ + 1)))) := by
    change D.Adj (f (0 + ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1)))))
      (f (((2 * (r.val + 1) : ℕ) : ZMod (2 * (ℓ + 1))) +
        ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1)))))
    rw [zero_add, show (2 * (r.val + 1) : ℕ) = 2 * (r.val + 1) + 0 from rfl,
      zmod_two_mul_shift_eq hm (r.val + 1) i.val 0]
    simpa [add_assoc] using hadj1
  have h2r : D.Adj (g 2) (g ((2 * (r.val + 1) + 1 : ℕ) : ZMod (2 * (ℓ + 1)))) := by
    change D.Adj (f ((2 : ZMod (2 * (ℓ + 1))) + ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1)))))
      (f (((2 * (r.val + 1) + 1 : ℕ) : ZMod (2 * (ℓ + 1))) +
        ((2 * i.val : ℕ) : ZMod (2 * (ℓ + 1)))))
    rw [show (2 : ZMod (2 * (ℓ + 1))) = ((2 * 1 + 0 : ℕ) : ZMod (2 * (ℓ + 1))) by norm_num,
      zmod_two_mul_shift_eq hm 1 i.val 0, zmod_two_mul_shift_eq hm (r.val + 1) i.val 1]
    simpa [add_assoc] using hadj2
  exact anticycle_even_contra_of_rotated hD hk hℓ hkl hpseudo g hno
    (Nat.succ_pos r.val) r.isLt h0r h2r

/-- If a finite oriented digraph with minimum pseudo-semidegree at least `k ≥ 1` has maximum
antipath length `2 * ℓ + 1 < 2 * k - 1`, then it contains no `(2 * ℓ + 2)`-anticycle. -/
theorem IsMaxAntipathLength.not_containsAnticycle_two_mul_add_two {V : Type*} [Fintype V]
    {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) : ¬ D.ContainsAnticycle (2 * ℓ + 2) := by
  intro hcyc
  have hk_two : 2 * k - 1 + 1 = 2 * k :=
    Nat.sub_add_cancel (Nat.le_trans hk (Nat.le_mul_of_pos_left k two_pos))
  have hlt' : 2 * ℓ + 2 < 2 * k - 1 := by omega
  exact hmax.not_containsAntipath_succ
    (containsAntipath_even_of_lt_two_mul_sub_one hD hk hpseudo hcyc hlt')

end Papers.arxiv_2607_24738
