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
public import Papers.arxiv_2607_24738.EvenAnticycle

/-!
# Existence of a Two-End Antipath Blow-up with One Fat End

Complete proof under standard Lean axioms of the Grzesik–Skrzypczyk one-fat-end lemma in Gao–Lo's
proof of Stein's antipath conjecture: whenever a finite oriented digraph `D` has minimum
pseudo-semidegree at least `k ≥ 1` and maximum antipath length `2 * ℓ + 1 < 2 * k - 1`, there
exists a two-end antipath blow-up `V₀ v₁ ... v_{2ℓ} V_last` with `2 ≤ max #V₀ #V_last` (and hence
one with `2 ≤ #V₀` in either `D` or `D.reverse`).

## Main declarations

- `Papers.arxiv_2607_24738.two_le_and_one_le_of_isMaxAntipathLength_odd_lt`: derives `2 ≤ k`
  and `1 ≤ ℓ` from `k ≤ D.minPseudoSemidegree` and a longest antipath of length
  `2 * ℓ + 1 < 2 * k - 1`.
- `Papers.arxiv_2607_24738.clm_fatend`: given a `(2 * ℓ + 1)`-antipath copy `f`, either there
  exists a right end `U` with `2 ≤ #U` forming a two-end antipath blow-up with `{f 0}` and the
  internal path of `f`, or there is a crossing index `1 ≤ p ≤ 2 * ℓ - 1` with `f 0 → f (p + 1)`
  and `f (2 * ℓ) → f p`.
- `Papers.arxiv_2607_24738.exists_isTwoEndAntipathBlowup_max_card_ge_two`: existence of a
  two-end antipath blow-up with `2 ≤ max #V₀ #V_last`.
- `Papers.arxiv_2607_24738.exists_isTwoEndAntipathBlowup_two_le_left_or_reverse`:
  reversal-normalized corollary producing a two-end antipath blow-up with `2 ≤ #V₀` in either `D`
  or `D.reverse`.

## Source correspondence

- `antipath_submitted.tex` (`arXiv:2607.24738v1`):
  - Section 3, Lemma 3.1 (, lines 1123–1255):
    `Papers.arxiv_2607_24738.two_le_and_one_le_of_isMaxAntipathLength_odd_lt`,
    `Papers.arxiv_2607_24738.exists_isTwoEndAntipathBlowup_max_card_ge_two`,
    `Papers.arxiv_2607_24738.exists_isTwoEndAntipathBlowup_two_le_left_or_reverse`.
  - Section 3, Claim 3.2 (, lines 1143–1160):
    `Papers.arxiv_2607_24738.clm_fatend`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24738

open Digraph Finset Function

section OneFatEnd

private lemma disjoint_take_drop_reverse {V : Type*} {L : List V} (hL : L.Nodup) {a b : ℕ}
    (hab : a ≤ b) : List.Disjoint (L.take a) (L.drop b).reverse := fun _ hxa hxb ↦ by
  have hnodup : (L.take b ++ L.drop b).Nodup := by simpa [List.take_append_drop] using hL
  exact List.disjoint_iff_ne.mpr (List.nodup_append.mp hnodup).2.2
    ((List.take_sublist_take_left hab).mem hxa) (List.mem_reverse.mp hxb)

private lemma getElem_notMem_take {V : Type*} {L : List V} (hL : L.Nodup) {a i : ℕ}
    (hai : a ≤ i) (hi : i < L.length) : L[i] ∉ L.take a := fun hmem ↦ by
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_take] at hj; rw [List.getElem_take] at hEq
  have := hL.getElem_inj_iff.mp hEq; omega

private lemma getElem_notMem_drop {V : Type*} {L : List V} (hL : L.Nodup) {i b : ℕ}
    (hib : i < b) (hi : i < L.length) : L[i] ∉ L.drop b := fun hmem ↦ by
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem
  rw [List.length_drop] at hj; rw [List.getElem_drop] at hEq
  have := hL.getElem_inj_iff.mp hEq; omega

private lemma getElem_toAlternatingList {V : Type*} {D : Digraph V} {n : ℕ} {b : Bool}
    (f : (antipath b n).Copy D) {i : ℕ} (hi : i < f.toAlternatingList.length) :
    f.toAlternatingList[i] = f ⟨i, by simpa [Copy.toAlternatingList_def] using hi⟩ := by
  simp only [Copy.toAlternatingList_def, List.getElem_ofFn]

private lemma mem_toAlternatingList_iff {V : Type*} {D : Digraph V} {n : ℕ} {b : Bool}
    (f : (antipath b n).Copy D) {z : V} :
    z ∈ f.toAlternatingList ↔ ∃ i, f i = z := by
  simp only [Copy.toAlternatingList_def, List.mem_ofFn]

private lemma antipath_odd_adj_step {V : Type*} {D : Digraph V} {n : ℕ}
    (f : (antipath true n).Copy D) {i : ℕ} (hi : i + 1 ≤ n) :
    if i % 2 = 0 then D.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)
    else D.Adj (f ⟨i + 1, by omega⟩) (f ⟨i, by omega⟩) := by
  by_cases hp : i % 2 = 0
  · simp only [hp, ↓reduceIte]
    exact f.map_adj ((antipath_adj true n ⟨i, by omega⟩ ⟨i + 1, by omega⟩).mpr
      (.inl ⟨rfl, Nat.lt_of_succ_le hi, by simp [hp]⟩))
  · simp only [hp, ↓reduceIte]
    exact f.map_adj ((antipath_adj true n ⟨i + 1, by omega⟩ ⟨i, by omega⟩).mpr
      (.inr ⟨rfl, Nat.lt_of_succ_le hi, by simp [hp]⟩))

/-- In a finite oriented digraph with minimum pseudo-semidegree at least `k` and a longest
antipath of odd length `2 * ℓ + 1 < 2 * k - 1`, both `2 ≤ k` and `1 ≤ ℓ` hold. -/
theorem two_le_and_one_le_of_isMaxAntipathLength_odd_lt {V : Type*} [Fintype V]
    {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1) :
    2 ≤ k ∧ 1 ≤ ℓ := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hpos : 0 < D.minPseudoSemidegree := by omega
  obtain ⟨u, v, huv⟩ := minPseudoSemidegree_pos_iff.mp hpos
  have hout : 2 ≤ D.outDegree u :=
    hk2.trans (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo huv)
  let S : Finset V := Finset.univ.filter fun w ↦ D.Adj u w
  have hS_eq : #S = D.outDegree u := by rw [D.outDegree_eq_card_filter u]
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  have huw₁ : D.Adj u w₁ := (Finset.mem_filter.mp hw₁).2
  have huw₂ : D.Adj u w₂ := (Finset.mem_filter.mp hw₂).2
  have hnodup : ([w₁, u, w₂] : List V).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton w₂⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hD.isLoopless.ne_of_adj huw₁).symm, hne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hD.isLoopless.ne_of_adj huw₂
  have hlist : D.IsAlternatingList false [w₁, u, w₂] :=
    ⟨List.cons_ne_nil _ _, hnodup, huw₁, huw₂, isAlternatingChain_singleton D _ w₂⟩
  have hle : 2 ≤ 2 * ℓ + 1 := hmax.le_of_containsAntipath (by simpa using hlist.containsAntipath)
  exact ⟨hk2, by omega⟩

private lemma not_adj_zero_last_of_isMaxAntipathLength {V : Type*} [Fintype V]
    {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (f : (antipath true (2 * ℓ + 1)).Copy D) :
    ¬ D.Adj (f 0) (f ⟨2 * ℓ + 1, by omega⟩) := by
  intro hadj
  have : NeZero (2 * (ℓ + 1)) := ⟨by omega⟩
  let g : (anticycle (ℓ + 1)).Copy D :=
    { toHom :=
        ⟨fun z ↦ f ⟨z.val, by have := ZMod.val_lt z; omega⟩,
         fun {a b} hab ↦ by
           rw [anticycle_adj] at hab
           have hsucc : ∀ x : ZMod (2 * (ℓ + 1)), x.val < 2 * ℓ + 1 → (x + 1).val = x.val + 1 :=
             fun x hx ↦ by
               rw [ZMod.val_add, ZMod.val_one_eq_one_mod,
                 Nat.mod_eq_of_lt (by omega : 1 < 2 * (ℓ + 1)), Nat.mod_eq_of_lt (by omega)]
           have ha : a.val < 2 * ℓ + 2 := by have := ZMod.val_lt a; omega
           have hb : b.val < 2 * ℓ + 2 := by have := ZMod.val_lt b; omega
           rcases hab with ⟨rfl, ha0⟩ | ⟨rfl, hb1⟩
           · have hstep := antipath_odd_adj_step f (i := a.val) (by omega)
             simp only [ha0, ↓reduceIte] at hstep
             convert hstep using 2; exact Fin.ext (hsucc a (by omega))
           · by_cases hbl : b.val = 2 * ℓ + 1
             · have hb1_eq : b + 1 = 0 := by
                 have hb_cast : b = ((2 * ℓ + 1 : ℕ) : ZMod (2 * (ℓ + 1))) := by
                   rw [← hbl, ZMod.natCast_zmod_val]
                 have hsum : ((2 * ℓ + 1 : ℕ) : ZMod (2 * (ℓ + 1))) + 1 =
                     ((2 * (ℓ + 1) : ℕ) : ZMod (2 * (ℓ + 1))) := by push_cast; ring
                 rw [hb_cast, hsum, ZMod.natCast_self]
               convert hadj using 2
               · exact Fin.ext (by simp [hb1_eq])
               · exact Fin.ext hbl
             · have hstep := antipath_odd_adj_step f (i := b.val) (by omega)
               simp only [show b.val % 2 ≠ 0 by omega, ↓reduceIte] at hstep
               convert hstep using 2; exact Fin.ext (hsucc b (by omega))⟩
      injective' := fun {a b} hab ↦ ZMod.val_injective _ (by
        simpa using congrArg Fin.val (f.injective hab)) }
  have hcyc : D.ContainsAnticycle (2 * ℓ + 2) :=
    ⟨⟨ℓ + 1, by omega⟩, by omega, (show (2 * ℓ + 2) / 2 = ℓ + 1 by omega) ▸ ⟨g⟩⟩
  exact hmax.not_containsAnticycle_two_mul_add_two hD hk hpseudo hlt hcyc

private lemma outNeighbor_zero_exists_of_isMaxAntipathLength {V : Type*} [Fintype V]
    {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) (f : (antipath true (2 * ℓ + 1)).Copy D)
    {x : V} (hx : D.Adj (f 0) x) :
    ∃ p : Fin (2 * ℓ), f ⟨p.val + 1, by omega⟩ = x := by
  have hL := f.isAlternatingList_toAlternatingList
  have hlen : f.toAlternatingList.length = 2 * ℓ + 2 := by simp [Copy.toAlternatingList_def]
  have hxL : x ∈ f.toAlternatingList := by
    by_contra hxn
    have hhead : f.toAlternatingList.head hL.ne_nil = f 0 := by
      rw [List.head_eq_getElem, getElem_toAlternatingList]; rfl
    exact hmax.not_containsAntipath_succ (by
      simpa [hlen] using (hL.cons (b := false) hxn (by simpa [hhead] using hx)).containsAntipath)
  obtain ⟨j, rfl⟩ := (mem_toAlternatingList_iff f).mp hxL
  have hj0 : j.val ≠ 0 := fun h0 ↦ hD.isLoopless.not_adj_self (f 0) (by
    convert hx using 2; exact Fin.ext h0.symm)
  have hjL : j.val ≠ 2 * ℓ + 1 := fun hL_eq ↦
    not_adj_zero_last_of_isMaxAntipathLength hD hk hℓ hpseudo hmax hlt f (by
      convert hx using 2; exact Fin.ext hL_eq.symm)
  refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
  congr 1; exact Fin.ext (by simp; omega)

private lemma antipath_prefix_isAlternatingList_and_length {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) :
    D.IsAlternatingList true (f.toAlternatingList.take (2 * ℓ + 1)) ∧
      (f.toAlternatingList.take (2 * ℓ + 1)).length = 2 * ℓ + 1 := by
  have hL := f.isAlternatingList_toAlternatingList
  have hlen : f.toAlternatingList.length = 2 * ℓ + 2 := by simp [Copy.toAlternatingList_def]
  exact ⟨hL.take (by omega), by rw [List.length_take, hlen]; omega⟩

private noncomputable def antipathPrefixFinset {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) : Finset V := by
  classical exact Finset.univ.image fun i : Fin (2 * ℓ + 1) ↦ f i.castSucc

private lemma mem_antipathPrefixFinset_of_lt {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) {j : ℕ} (hj : j < 2 * ℓ + 1) :
    f ⟨j, by omega⟩ ∈ antipathPrefixFinset f := by
  classical exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩

private lemma card_antipathPrefixFinset {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) :
    #(antipathPrefixFinset f) = 2 * ℓ + 1 := by
  classical
  dsimp only [antipathPrefixFinset]
  rw [Finset.card_image_of_injective _ fun i j h ↦ Fin.castSucc_injective _ (f.injective h),
    Finset.card_fin]

private lemma antipath_prefix_mem_finset {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) :
    ∀ z ∈ f.toAlternatingList.take (2 * ℓ + 1), z ∈ antipathPrefixFinset f := by
  intro z hz
  have hlen : f.toAlternatingList.length = 2 * ℓ + 2 := by simp [Copy.toAlternatingList_def]
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  rw [List.length_take, hlen] at hj
  rw [List.getElem_take, getElem_toAlternatingList]
  exact mem_antipathPrefixFinset_of_lt f (by omega)

private lemma antipath_prefix_take {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * ℓ + 1) :
    D.IsAlternatingList true ((f.toAlternatingList.take (2 * ℓ + 1)).take a) ∧
      ((f.toAlternatingList.take (2 * ℓ + 1)).take a).length = a ∧
      (∀ hne, ((f.toAlternatingList.take (2 * ℓ + 1)).take a).head hne = f 0) ∧
      (∀ hne, ((f.toAlternatingList.take (2 * ℓ + 1)).take a).getLast hne =
        f ⟨a - 1, by omega⟩) := by
  have hL := f.isAlternatingList_toAlternatingList
  have hlen : f.toAlternatingList.length = 2 * ℓ + 2 := by simp [Copy.toAlternatingList_def]
  have htake_eq : (f.toAlternatingList.take (2 * ℓ + 1)).take a = f.toAlternatingList.take a := by
    rw [List.take_take, Nat.min_eq_left ha2]
  rw [htake_eq]
  have htlen : (f.toAlternatingList.take a).length = a := by rw [List.length_take, hlen]; omega
  refine ⟨hL.take ha1, htlen, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [List.head_eq_getElem, List.getElem_take, getElem_toAlternatingList]; rfl
  · rw [List.getLast_eq_getElem, List.getElem_take, getElem_toAlternatingList]
    congr 1; ext; simp [htlen]

private lemma antipath_prefix_drop_reverse {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (f : (antipath true (2 * ℓ + 1)).Copy D) {b : ℕ} (hb : b ≤ 2 * ℓ) :
    D.IsAlternatingList true ((f.toAlternatingList.take (2 * ℓ + 1)).drop b).reverse ∧
      ((f.toAlternatingList.take (2 * ℓ + 1)).drop b).reverse.length = 2 * ℓ + 1 - b ∧
      (∀ hne, ((f.toAlternatingList.take (2 * ℓ + 1)).drop b).reverse.head hne =
        f ⟨2 * ℓ, by omega⟩) ∧
      (∀ hne, ((f.toAlternatingList.take (2 * ℓ + 1)).drop b).reverse.getLast hne =
        f ⟨b, by omega⟩) := by
  let Pstar := f.toAlternatingList.take (2 * ℓ + 1)
  obtain ⟨hPstar, hPstar_len⟩ : D.IsAlternatingList true Pstar ∧ Pstar.length = 2 * ℓ + 1 :=
    antipath_prefix_isAlternatingList_and_length f
  have hdlen : (Pstar.drop b).length = 2 * ℓ + 1 - b := by rw [List.length_drop, hPstar_len]
  have hrev_raw := isAlternatingList_reverseList (hPstar.drop (m := b) (by omega))
  rw [hdlen] at hrev_raw
  have hrev : D.IsAlternatingList true (Pstar.drop b).reverse := by
    by_cases hb2 : b % 2 = 0
    · have hp : (2 * ℓ + 1 - b - 1) % 2 = 0 := by omega
      simpa [hb2, hp] using hrev_raw
    · have hp : (2 * ℓ + 1 - b - 1) % 2 ≠ 0 := by omega
      simpa [hb2, hp] using hrev_raw
  refine ⟨hrev, by rw [List.length_reverse, hdlen], fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [List.head_reverse, List.getLast_eq_getElem, List.getElem_drop, List.getElem_take,
      getElem_toAlternatingList]
    congr 1; exact Fin.ext (by simp [Copy.toAlternatingList_def]; omega)
  · rw [List.getLast_reverse, List.head_eq_getElem, List.getElem_drop, List.getElem_take,
      getElem_toAlternatingList]
    rfl

private lemma isTwoEndAntipathBlowup_left_of_list {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (Vstar W : Finset V) (hW : W.Nonempty) (hW_out : ∀ x ∈ W, x ∉ Vstar)
    {M : List V} (hM : D.IsAlternatingList false M) (hlen : M.length = 2 * ℓ + 1)
    (hM_sub : ∀ z ∈ M, z ∈ Vstar) (hW_adj : ∀ x ∈ W, D.Adj x (M.head hM.ne_nil)) :
    IsTwoEndAntipathBlowup D ℓ W
      (fun i : Fin (2 * ℓ) ↦ M.dropLast[i.val]'(by rw [List.length_dropLast, hlen]; omega))
      {M.getLast hM.ne_nil} := by
  have hlast_mem : M.getLast hM.ne_nil ∈ Vstar := hM_sub _ (List.getLast_mem hM.ne_nil)
  have hdisj_ends : Disjoint W {M.getLast hM.ne_nil} :=
    Finset.disjoint_singleton_right.mpr fun hmem ↦ hW_out _ hmem hlast_mem
  have hdrop_eq : M.dropLast = M.take (2 * ℓ) := by rw [List.dropLast_eq_take, hlen]; simp
  have hdrop_list : D.IsAlternatingList false M.dropLast := by
    rw [hdrop_eq]; exact hM.take (by omega)
  have hdrop_len : M.dropLast.length = 2 * ℓ := by rw [List.length_dropLast, hlen]; simp
  have hdisj_left : ∀ x ∈ W, x ∉ M.dropLast := fun x hx hmem ↦
    hW_out x hx (hM_sub x ((List.take_sublist _ _).mem (hdrop_eq ▸ hmem)))
  have hdisj_right : ∀ y ∈ ({M.getLast hM.ne_nil} : Finset V), y ∉ M.dropLast := by
    intro y hy hmem; rw [Finset.mem_singleton] at hy; subst hy
    have hnodup_app : (M.dropLast ++ [M.getLast hM.ne_nil]).Nodup := by
      rw [List.dropLast_append_getLast hM.ne_nil]; exact hM.nodup
    exact (List.nodup_append.mp hnodup_app).2.2 _ hmem _ (List.mem_singleton.mpr rfl) rfl
  have harc_left : ∀ x ∈ W, D.Adj x (M.dropLast[0]'(by omega)) := by
    intro x hx
    have h0 : M.dropLast[0]'(by omega) = M.head hM.ne_nil := by
      rw [List.getElem_of_eq hdrop_eq, List.getElem_take, List.head_eq_getElem]
    rw [h0]; exact hW_adj x hx
  have harc_right : ∀ y ∈ ({M.getLast hM.ne_nil} : Finset V),
      D.Adj (M.dropLast[2 * ℓ - 1]'(by omega)) y := by
    intro y hy; rw [Finset.mem_singleton] at hy; subst hy
    have hchain := (isAlternatingList_iff_forall_getElem.mp hM).2.2 (2 * ℓ - 1) (by omega)
    have hpar : (2 * ℓ - 1) % 2 ≠ 0 := by omega
    simp only [hpar, ↓reduceIte, Bool.not_false] at hchain
    have h1 : M.dropLast[2 * ℓ - 1]'(by omega) = M[2 * ℓ - 1]'(by omega) := by
      rw [List.getElem_of_eq hdrop_eq, List.getElem_take]
    have h2 : M.getLast hM.ne_nil = M[2 * ℓ]'(by omega) := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [h1, h2]
    simpa [show 2 * ℓ - 1 + 1 = 2 * ℓ by omega] using hchain
  exact IsTwoEndAntipathBlowup.ofList hℓ hW (Finset.singleton_nonempty _) hdisj_ends hdrop_len
    hdrop_list.nodup hdrop_list.isAlternatingChain hdisj_left hdisj_right harc_left harc_right

private lemma isTwoEndAntipathBlowup_right_of_list {V : Type*} {D : Digraph V} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (Vstar W : Finset V) (hW : W.Nonempty) (hW_out : ∀ y ∈ W, y ∉ Vstar)
    {M : List V} (hM : D.IsAlternatingList true M) (hlen : M.length = 2 * ℓ + 1)
    (hM_sub : ∀ z ∈ M, z ∈ Vstar) (hW_adj : ∀ y ∈ W, D.Adj (M.getLast hM.ne_nil) y) :
    IsTwoEndAntipathBlowup D ℓ {M.head hM.ne_nil}
      (fun i : Fin (2 * ℓ) ↦ (M.drop 1)[i.val]'(by rw [List.length_drop, hlen]; omega)) W := by
  have hhead_mem : M.head hM.ne_nil ∈ Vstar := hM_sub _ (List.head_mem hM.ne_nil)
  have hdisj_ends : Disjoint {M.head hM.ne_nil} W :=
    Finset.disjoint_singleton_left.mpr fun hmem ↦ hW_out _ hmem hhead_mem
  have hdrop_list : D.IsAlternatingList false (M.drop 1) := by
    simpa using hM.drop (m := 1) (by omega)
  have hdrop_len : (M.drop 1).length = 2 * ℓ := by rw [List.length_drop, hlen]; simp
  have hdisj_left : ∀ x ∈ ({M.head hM.ne_nil} : Finset V), x ∉ M.drop 1 := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx
    cases M with
    | nil => exact absurd rfl hM.ne_nil
    | cons a as => simpa using (List.nodup_cons.mp hM.nodup).1
  have hdisj_right : ∀ y ∈ W, y ∉ M.drop 1 := fun y hy hmem ↦
    hW_out y hy (hM_sub y ((List.drop_sublist 1 M).mem hmem))
  have harc_left : ∀ x ∈ ({M.head hM.ne_nil} : Finset V),
      D.Adj x ((M.drop 1)[0]'(by omega)) := by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx
    have hchain := (isAlternatingList_iff_forall_getElem.mp hM).2.2 0 (by omega)
    simp only [Nat.zero_mod, ↓reduceIte] at hchain
    rw [List.head_eq_getElem, List.getElem_drop]; simpa using hchain
  have harc_right : ∀ y ∈ W, D.Adj ((M.drop 1)[2 * ℓ - 1]'(by omega)) y := by
    intro y hy
    have hlast : (M.drop 1)[2 * ℓ - 1]'(by omega) = M.getLast hM.ne_nil := by
      rw [List.getElem_drop, List.getLast_eq_getElem]; congr 1; omega
    rw [hlast]; exact hW_adj y hy
  exact IsTwoEndAntipathBlowup.ofList hℓ (Finset.singleton_nonempty _) hW hdisj_ends hdrop_len
    hdrop_list.nodup hdrop_list.isAlternatingChain hdisj_left hdisj_right harc_left harc_right

private lemma exists_two_le_out_or_in_diff {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) {Vstar : Finset V} {k ℓ : ℕ} (hkl : ℓ + 2 ≤ k)
    (hcardV : #Vstar = 2 * ℓ + 1) {v : V} (hv : v ∈ Vstar)
    (hout : k ≤ D.outDegree v) (hin : k ≤ D.inDegree v) :
    ∃ Wpos Wneg : Finset V, (∀ y ∈ Wpos, D.Adj v y ∧ y ∉ Vstar) ∧
      (∀ x ∈ Wneg, D.Adj x v ∧ x ∉ Vstar) ∧ (2 ≤ #Wpos ∨ 2 ≤ #Wneg) := by
  classical
  let Aout : Finset V := Finset.univ.filter fun y ↦ D.Adj v y
  let Ain : Finset V := Finset.univ.filter fun x ↦ D.Adj x v
  let Wpos : Finset V := Finset.univ.filter fun y ↦ D.Adj v y ∧ y ∉ Vstar
  let Wneg : Finset V := Finset.univ.filter fun x ↦ D.Adj x v ∧ x ∉ Vstar
  have hdisj : Disjoint Aout Ain := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hD h1 h2
  have hsub : Aout ∪ Ain ⊆ Wpos ∪ Wneg ∪ Vstar.erase v := fun w hw ↦ by
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_erase]
    by_cases hwV : w ∈ Vstar
    · rcases Finset.mem_union.mp hw with h | h
      · exact .inr ⟨(hD.isLoopless.ne_of_adj (Finset.mem_filter.mp h).2).symm, hwV⟩
      · exact .inr ⟨hD.isLoopless.ne_of_adj (Finset.mem_filter.mp h).2, hwV⟩
    · rcases Finset.mem_union.mp hw with h | h
      · exact .inl (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h).2, hwV⟩))
      · exact .inl (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h).2, hwV⟩))
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← D.outDegree_eq_card_filter v,
    ← D.inDegree_eq_card_filter v] at hle
  have hle_rhs : #(Wpos ∪ Wneg ∪ Vstar.erase v) ≤ #Wpos + #Wneg + #(Vstar.erase v) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  rw [Finset.card_erase_of_mem hv, hcardV] at hle_rhs
  exact ⟨Wpos, Wneg, fun _ hy ↦ (Finset.mem_filter.mp hy).2,
    fun _ hx ↦ (Finset.mem_filter.mp hx).2, by omega⟩

/-- Given a `(2 * ℓ + 1)`-antipath copy `f` in a finite oriented digraph `D` with
`1 ≤ k ≤ D.minPseudoSemidegree` and maximum antipath length `2 * ℓ + 1 < 2 * k - 1`, either there
exists a right end set `U` of size at least `2` forming a two-end antipath blow-up with `{f 0}`
and the internal path of `f`, or there exists a crossing index `1 ≤ p ≤ 2 * ℓ - 1` with
`D.Adj (f 0) (f (p + 1))` and `D.Adj (f (2 * ℓ)) (f p)`. -/
theorem clm_fatend {V : Type*} [Fintype V] {D : Digraph V} {k ℓ : ℕ}
    (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1)
    (f : (antipath true (2 * ℓ + 1)).Copy D) :
    (∃ U : Finset V, 2 ≤ #U ∧
      IsTwoEndAntipathBlowup D ℓ {f 0}
        (fun i : Fin (2 * ℓ) ↦ f ⟨i.val + 1, by omega⟩) U) ∨
    ∃ (p : ℕ) (hp : 1 ≤ p ∧ p ≤ 2 * ℓ - 1),
      D.Adj (f 0) (f ⟨p + 1, by omega⟩) ∧ D.Adj (f ⟨2 * ℓ, by omega⟩) (f ⟨p, by omega⟩) := by
  classical
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  have hkl : ℓ + 2 ≤ k := by omega
  let Vstar : Finset V := antipathPrefixFinset f
  let U : Finset V := Finset.univ.filter fun y ↦ D.Adj (f ⟨2 * ℓ, by omega⟩) y ∧ y ∉ Vstar
  by_cases hU : 2 ≤ #U
  · left
    let Pstar := f.toAlternatingList.take (2 * ℓ + 1)
    obtain ⟨hPstar, hPstar_len⟩ : D.IsAlternatingList true Pstar ∧ Pstar.length = 2 * ℓ + 1 :=
      antipath_prefix_isAlternatingList_and_length f
    have hhead : Pstar.head hPstar.ne_nil = f 0 := by
      rw [List.head_eq_getElem, List.getElem_take, getElem_toAlternatingList]; rfl
    have hlast : Pstar.getLast hPstar.ne_nil = f ⟨2 * ℓ, by omega⟩ := by
      rw [List.getLast_eq_getElem, List.getElem_take, getElem_toAlternatingList]
      congr 1; ext; simp [hPstar_len]
    have hblow := isTwoEndAntipathBlowup_right_of_list hℓ Vstar U
      (Finset.card_pos.mp (by omega)) (fun y hy ↦ (Finset.mem_filter.mp hy).2.2) hPstar
      hPstar_len (antipath_prefix_mem_finset f)
      (fun y hy ↦ hlast ▸ (Finset.mem_filter.mp hy).2.1)
    have hmid_eq : (fun i : Fin (2 * ℓ) ↦ (Pstar.drop 1)[i.val]'(by
        rw [List.length_drop, hPstar_len]; omega)) =
        fun i : Fin (2 * ℓ) ↦ f ⟨i.val + 1, by omega⟩ := by
      funext i; rw [List.getElem_drop, List.getElem_take, getElem_toAlternatingList]
      congr 1; ext; simp; omega
    rw [hhead, hmid_eq] at hblow
    exact ⟨U, hU, hblow⟩
  · right
    have hlast_step : D.Adj (f ⟨2 * ℓ, by omega⟩) (f ⟨2 * ℓ + 1, by omega⟩) := by
      simpa using antipath_odd_adj_step f (i := 2 * ℓ) (by omega)
    have h01 : D.Adj (f 0) (f ⟨1, by omega⟩) := by
      simpa using antipath_odd_adj_step f (i := 0) (by omega)
    let AoutL : Finset V := Finset.univ.filter fun y ↦ D.Adj (f ⟨2 * ℓ, by omega⟩) y
    have hk_last : k ≤ #AoutL := by
      have hA_eq : #AoutL = D.outDegree (f ⟨2 * ℓ, by omega⟩) := by
        rw [D.outDegree_eq_card_filter]
      rw [hA_eq]; exact le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo hlast_step
    have hk_0 : k ≤ D.outDegree (f 0) := le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo h01
    have hsubL : AoutL ⊆ (AoutL ∩ Vstar) ∪ U := fun y hy ↦ by
      by_cases hyV : y ∈ Vstar
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyV⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2, hyV⟩)
    have hcard_interV : k ≤ #(AoutL ∩ Vstar) + 1 := by
      have hle := (Finset.card_le_card hsubL).trans (Finset.card_union_le _ _)
      omega
    let B₁ : Finset (Fin (2 * ℓ)) :=
      Finset.univ.filter fun p ↦ D.Adj (f 0) (f ⟨p.val + 1, by omega⟩)
    let B₂ : Finset (Fin (2 * ℓ)) :=
      Finset.univ.filter fun p ↦ D.Adj (f ⟨2 * ℓ, by omega⟩) (f ⟨p.val, by omega⟩)
    have hB₁ : k ≤ #B₁ := hk_0.trans (by
      rw [D.outDegree_eq_card_filter]
      refine Finset.card_le_card_of_surjOn (fun p : Fin (2 * ℓ) ↦ f ⟨p.val + 1, by omega⟩)
        fun x hx ↦ ?_
      obtain ⟨p, hp⟩ := outNeighbor_zero_exists_of_isMaxAntipathLength hD hk hℓ hpseudo hmax hlt f
        (Finset.mem_filter.mp hx).2
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp ▸ (Finset.mem_filter.mp hx).2⟩, hp⟩)
    have hB₂_le : #(AoutL ∩ Vstar) ≤ #B₂ := by
      refine Finset.card_le_card_of_surjOn (fun p : Fin (2 * ℓ) ↦ f ⟨p.val, by omega⟩)
        fun y hy ↦ ?_
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_filter] at hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy.2
      have hne : q.val ≠ 2 * ℓ := fun heq ↦
        hD.isLoopless.not_adj_self (f ⟨2 * ℓ, by omega⟩)
          (by convert hy.1.2 using 2; exact Fin.ext heq.symm)
      have hq : q.val < 2 * ℓ := by omega
      exact ⟨⟨q.val, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1.2⟩, rfl⟩
    have hunion : #(B₁ ∪ B₂) ≤ 2 * ℓ :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * ℓ))
    have hinter_card : 3 ≤ #(B₁ ∩ B₂) := by
      have hcard := Finset.card_inter_add_card_union B₁ B₂; omega
    have : NeZero (2 * ℓ) := ⟨by omega⟩
    have herase_ne : ((B₁ ∩ B₂).erase 0).Nonempty := Finset.card_pos.mp (by
      have hle := Finset.pred_card_le_card_erase (s := B₁ ∩ B₂) (a := 0); omega)
    obtain ⟨p, hp⟩ := herase_ne
    rw [Finset.mem_erase, Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hp
    exact ⟨p.val, ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne hp.1), by omega⟩, hp.2.1.2, hp.2.2.2⟩

private lemma oneFatEnd_odd_case {V : Type*} [Fintype V] {D : Digraph V} {k ℓ p : ℕ}
    (hD : D.IsOriented) (hℓ : 1 ≤ ℓ) (hkl : ℓ + 2 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (f : (antipath true (2 * ℓ + 1)).Copy D) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * ℓ - 1)
    (hp_odd : p % 2 = 1) (hadj0 : D.Adj (f 0) (f ⟨p + 1, by omega⟩))
    (hadjL : D.Adj (f ⟨2 * ℓ, by omega⟩) (f ⟨p, by omega⟩)) :
    ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ max #V₀ #V_last := by
  let Vstar : Finset V := antipathPrefixFinset f
  have hp_mem : f ⟨p + 1, by omega⟩ ∈ Vstar := mem_antipathPrefixFinset_of_lt f (by omega)
  have hadj_pp : D.Adj (f ⟨p + 1, by omega⟩) (f ⟨p, by omega⟩) := by
    have hstep := antipath_odd_adj_step f (i := p) (by omega)
    have hne : p % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte] at hstep; exact hstep
  obtain ⟨Wpos, Wneg, hWpos, hWneg, hcardW⟩ := exists_two_le_out_or_in_diff hD hkl
    (card_antipathPrefixFinset f) hp_mem
    (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo hadj_pp)
    (le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo hadj0)
  let Pstar := f.toAlternatingList.take (2 * ℓ + 1)
  obtain ⟨hPstar, hPstar_len⟩ : D.IsAlternatingList true Pstar ∧ Pstar.length = 2 * ℓ + 1 :=
    antipath_prefix_isAlternatingList_and_length f
  obtain ⟨hT₁, hT₁_len, hT₁_head, hT₁_last⟩ := antipath_prefix_take f (a := p + 1)
    (by omega) (by omega)
  rcases hcardW with hWpos_card | hWneg_card
  · obtain ⟨hT₂, hT₂_len, hT₂_head, hT₂_last⟩ := antipath_prefix_drop_reverse f (b := p + 1)
      (by omega)
    have hpar₁ : (p + 1 - 1) % 2 ≠ 0 := by omega
    have hpar₁' : (p + 1) % 2 = 0 := by omega
    let M := Pstar.take (p + 1) ++ (Pstar.drop (p + 1)).reverse
    have hM : D.IsAlternatingList true M := isAlternatingList_append hT₁ hT₂
      (disjoint_take_drop_reverse hPstar.nodup le_rfl)
      (by rw [hT₁_len, hT₁_last, hT₂_head]; simp only [hpar₁, ↓reduceIte]; exact hadjL)
      (by rw [hT₁_len]; simp [hpar₁'])
    have hM_len : M.length = 2 * ℓ + 1 := by rw [List.length_append, hT₁_len, hT₂_len]; omega
    have hM_last : M.getLast hM.ne_nil = f ⟨p + 1, by omega⟩ := by
      rw [List.getLast_append_of_ne_nil _ hT₂.ne_nil, hT₂_last]
    have hM_sub : ∀ z ∈ M, z ∈ Vstar := fun z hz ↦ by
      rcases List.mem_append.mp hz with h | h
      · exact antipath_prefix_mem_finset f z (List.mem_of_mem_take h)
      · exact antipath_prefix_mem_finset f z (List.mem_of_mem_drop (List.mem_reverse.mp h))
    have hblow := isTwoEndAntipathBlowup_right_of_list hℓ Vstar Wpos
      (Finset.card_pos.mp (by omega)) (fun y hy ↦ (hWpos y hy).2) hM hM_len hM_sub
      (fun y hy ↦ hM_last ▸ (hWpos y hy).1)
    exact ⟨_, _, Wpos, hblow, le_max_of_le_right hWpos_card⟩
  · have hvp_not_take : f ⟨p + 1, by omega⟩ ∉ Pstar.take (p + 1) := by
      have heq : Pstar[p + 1]'(by rw [hPstar_len]; omega) = f ⟨p + 1, by omega⟩ := by
        rw [List.getElem_take, getElem_toAlternatingList]
      exact heq ▸ getElem_notMem_take hPstar.nodup le_rfl (by rw [hPstar_len]; omega)
    have hvp_pair := isAlternatingList_singleton D false (f ⟨p + 1, by omega⟩)
    have hH := isAlternatingList_append hvp_pair hT₁ (List.singleton_disjoint.mpr hvp_not_take)
      (by simpa [hT₁_head] using hadj0) (by simp)
    have hH_len : ([f ⟨p + 1, by omega⟩] ++ Pstar.take (p + 1)).length = p + 2 := by
      rw [List.length_append, List.length_singleton, hT₁_len]; omega
    have hH_sub : ∀ z ∈ [f ⟨p + 1, by omega⟩] ++ Pstar.take (p + 1), z ∈ Vstar := fun z hz ↦ by
      rcases List.mem_append.mp hz with h | h
      · rw [List.mem_singleton.mp h]; exact hp_mem
      · exact antipath_prefix_mem_finset f z (List.mem_of_mem_take h)
    by_cases hp_last : p + 1 = 2 * ℓ
    · have hH_len' : ([f ⟨p + 1, by omega⟩] ++ Pstar.take (p + 1)).length = 2 * ℓ + 1 := by
        omega
      have hH_head : ([f ⟨p + 1, by omega⟩] ++ Pstar.take (p + 1)).head hH.ne_nil =
          f ⟨p + 1, by omega⟩ := rfl
      have hblow := isTwoEndAntipathBlowup_left_of_list hℓ Vstar Wneg
        (Finset.card_pos.mp (by omega)) (fun x hx ↦ (hWneg x hx).2) hH hH_len' hH_sub
        (fun x hx ↦ by rw [hH_head]; exact (hWneg x hx).1)
      exact ⟨Wneg, _, _, hblow, le_max_of_le_left hWneg_card⟩
    · obtain ⟨hT₂, hT₂_len, hT₂_head, _⟩ := antipath_prefix_drop_reverse f (b := p + 2)
        (by omega)
      have hdisj_all : List.Disjoint ([f ⟨p + 1, by omega⟩] ++ Pstar.take (p + 1))
          (Pstar.drop (p + 2)).reverse := fun z hz1 hz2 ↦ by
        rcases List.mem_append.mp hz1 with h1 | h1
        · rw [List.mem_singleton.mp h1] at hz2
          have heq : Pstar[p + 1]'(by rw [hPstar_len]; omega) = f ⟨p + 1, by omega⟩ := by
            rw [List.getElem_take, getElem_toAlternatingList]
          have hmem_drop : Pstar[p + 1]'(by rw [hPstar_len]; omega) ∈ Pstar.drop (p + 2) :=
            List.mem_reverse.mp (by simpa [heq] using hz2)
          exact getElem_notMem_drop hPstar.nodup (Nat.lt_succ_self (p + 1))
            (by rw [hPstar_len]; omega) hmem_drop
        · exact disjoint_take_drop_reverse hPstar.nodup (Nat.le_succ _) h1 hz2
      have hparH : (p + 2 - 1) % 2 = 0 := by omega
      let M := ([f ⟨p + 1, by omega⟩] ++ Pstar.take (p + 1)) ++ (Pstar.drop (p + 2)).reverse
      have hM : D.IsAlternatingList false M := isAlternatingList_append hH hT₂ hdisj_all
        (by rw [hH_len, List.getLast_append_of_ne_nil _ hT₁.ne_nil, hT₁_last, hT₂_head]
            simp only [hparH, ↓reduceIte, Nat.add_sub_cancel]; exact hadjL)
        (by rw [hH_len]; simp [hp_odd])
      have hM_len : M.length = 2 * ℓ + 1 := by rw [List.length_append, hH_len, hT₂_len]; omega
      have hM_head : M.head hM.ne_nil = f ⟨p + 1, by omega⟩ := rfl
      have hM_sub : ∀ z ∈ M, z ∈ Vstar := fun z hz ↦ by
        rcases List.mem_append.mp hz with h | h
        · exact hH_sub z h
        · exact antipath_prefix_mem_finset f z (List.mem_of_mem_drop (List.mem_reverse.mp h))
      have hblow := isTwoEndAntipathBlowup_left_of_list hℓ Vstar Wneg
        (Finset.card_pos.mp (by omega)) (fun x hx ↦ (hWneg x hx).2) hM hM_len hM_sub
        (fun x hx ↦ hM_head ▸ (hWneg x hx).1)
      exact ⟨Wneg, _, _, hblow, le_max_of_le_left hWneg_card⟩

private lemma oneFatEnd_even_case {V : Type*} [Fintype V] {D : Digraph V} {k ℓ p : ℕ}
    (hD : D.IsOriented) (hℓ : 1 ≤ ℓ) (hkl : ℓ + 2 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (f : (antipath true (2 * ℓ + 1)).Copy D) (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * ℓ - 1)
    (hp_even : p % 2 = 0) (hadj0 : D.Adj (f 0) (f ⟨p + 1, by omega⟩))
    (hadjL : D.Adj (f ⟨2 * ℓ, by omega⟩) (f ⟨p, by omega⟩)) :
    ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ max #V₀ #V_last := by
  have hp_ge2 : 2 ≤ p := by omega
  have hp_le2 : p ≤ 2 * ℓ - 2 := by omega
  let Vstar : Finset V := antipathPrefixFinset f
  have hp_mem : f ⟨p, by omega⟩ ∈ Vstar := mem_antipathPrefixFinset_of_lt f (by omega)
  have hadj_pp : D.Adj (f ⟨p, by omega⟩) (f ⟨p + 1, by omega⟩) := by
    have hstep := antipath_odd_adj_step f (i := p) (by omega)
    simp only [hp_even, ↓reduceIte] at hstep; exact hstep
  obtain ⟨Upos, Uneg, hUpos, hUneg, hcardU⟩ := exists_two_le_out_or_in_diff hD hkl
    (card_antipathPrefixFinset f) hp_mem
    (le_outDegree_of_le_minPseudoSemidegree_of_adj hpseudo hadj_pp)
    (le_inDegree_of_le_minPseudoSemidegree_of_adj hpseudo hadjL)
  let Pstar := f.toAlternatingList.take (2 * ℓ + 1)
  obtain ⟨hPstar, hPstar_len⟩ : D.IsAlternatingList true Pstar ∧ Pstar.length = 2 * ℓ + 1 :=
    antipath_prefix_isAlternatingList_and_length f
  obtain ⟨hS₁, hS₁_len, hS₁_head, hS₁_last⟩ := antipath_prefix_drop_reverse f (b := p + 1)
    (by omega)
  rcases hcardU with hUpos_card | hUneg_card
  · obtain ⟨hS₂, hS₂_len, hS₂_head, hS₂_last⟩ := antipath_prefix_take f (a := p + 1)
      (by omega) (by omega)
    have hpar₁ : (2 * ℓ + 1 - (p + 1) - 1) % 2 ≠ 0 := by omega
    have hpar₁' : (2 * ℓ - p) % 2 = 0 := by omega
    let M := (Pstar.drop (p + 1)).reverse ++ Pstar.take (p + 1)
    have hM : D.IsAlternatingList true M := isAlternatingList_append hS₁ hS₂
      (disjoint_take_drop_reverse hPstar.nodup le_rfl).symm
      (by rw [hS₁_len, hS₁_last, hS₂_head]; simp only [hpar₁, ↓reduceIte]; exact hadj0)
      (by rw [hS₁_len]; simp [hpar₁'])
    have hM_len : M.length = 2 * ℓ + 1 := by rw [List.length_append, hS₁_len, hS₂_len]; omega
    have hM_last : M.getLast hM.ne_nil = f ⟨p, by omega⟩ := by
      rw [List.getLast_append_of_ne_nil _ hS₂.ne_nil, hS₂_last]
      simp only [Nat.add_sub_cancel]
    have hM_sub : ∀ z ∈ M, z ∈ Vstar := fun z hz ↦ by
      rcases List.mem_append.mp hz with h | h
      · exact antipath_prefix_mem_finset f z (List.mem_of_mem_drop (List.mem_reverse.mp h))
      · exact antipath_prefix_mem_finset f z (List.mem_of_mem_take h)
    have hblow := isTwoEndAntipathBlowup_right_of_list hℓ Vstar Upos
      (Finset.card_pos.mp (by omega)) (fun y hy ↦ (hUpos y hy).2) hM hM_len hM_sub
      (fun y hy ↦ hM_last ▸ (hUpos y hy).1)
    exact ⟨_, _, Upos, hblow, le_max_of_le_right hUpos_card⟩
  · have hvp_not_drop : f ⟨p, by omega⟩ ∉ (Pstar.drop (p + 1)).reverse := by
      have heq : Pstar[p]'(by rw [hPstar_len]; omega) = f ⟨p, by omega⟩ := by
        rw [List.getElem_take, getElem_toAlternatingList]
      exact fun hmem ↦ getElem_notMem_drop hPstar.nodup (Nat.lt_succ_self p)
        (by rw [hPstar_len]; omega) (List.mem_reverse.mp (by simpa [heq] using hmem))
    have hvp_pair := isAlternatingList_singleton D false (f ⟨p, by omega⟩)
    have hH := isAlternatingList_append hvp_pair hS₁ (List.singleton_disjoint.mpr hvp_not_drop)
      (by simpa [hS₁_head] using hadjL) (by simp)
    have hH_len : ([f ⟨p, by omega⟩] ++ (Pstar.drop (p + 1)).reverse).length = 2 * ℓ - p + 1 := by
      rw [List.length_append, List.length_singleton, hS₁_len]; omega
    obtain ⟨hS₂, hS₂_len, hS₂_head, _⟩ := antipath_prefix_take f (a := p) (by omega) (by omega)
    have hdisj_all : List.Disjoint ([f ⟨p, by omega⟩] ++ (Pstar.drop (p + 1)).reverse)
        (Pstar.take p) := fun z hz1 hz2 ↦ by
      rcases List.mem_append.mp hz1 with h1 | h1
      · rw [List.mem_singleton.mp h1] at hz2
        have heq : Pstar[p]'(by rw [hPstar_len]; omega) = f ⟨p, by omega⟩ := by
          rw [List.getElem_take, getElem_toAlternatingList]
        exact getElem_notMem_take (a := p) (i := p) hPstar.nodup le_rfl
          (by rw [hPstar_len]; omega) (by simpa [heq] using hz2)
      · exact (disjoint_take_drop_reverse hPstar.nodup (Nat.le_succ _)).symm h1 hz2
    have hparH : (2 * ℓ - p + 1 - 1) % 2 = 0 := by omega
    have hparH' : (2 * ℓ - p + 1) % 2 ≠ 0 := by omega
    let M := ([f ⟨p, by omega⟩] ++ (Pstar.drop (p + 1)).reverse) ++ Pstar.take p
    have hM : D.IsAlternatingList false M := isAlternatingList_append hH hS₂ hdisj_all
      (by rw [hH_len, List.getLast_append_of_ne_nil _ hS₁.ne_nil, hS₁_last, hS₂_head]
          simp only [hparH, ↓reduceIte]; exact hadj0)
      (by rw [hH_len]; simp [hparH'])
    have hM_len : M.length = 2 * ℓ + 1 := by rw [List.length_append, hH_len, hS₂_len]; omega
    have hM_head : M.head hM.ne_nil = f ⟨p, by omega⟩ := rfl
    have hM_sub : ∀ z ∈ M, z ∈ Vstar := fun z hz ↦ by
      rcases List.mem_append.mp hz with h | h
      · rcases List.mem_append.mp h with h1 | h1
        · rw [List.mem_singleton.mp h1]; exact hp_mem
        · exact antipath_prefix_mem_finset f z (List.mem_of_mem_drop (List.mem_reverse.mp h1))
      · exact antipath_prefix_mem_finset f z (List.mem_of_mem_take h)
    have hblow := isTwoEndAntipathBlowup_left_of_list hℓ Vstar Uneg
      (Finset.card_pos.mp (by omega)) (fun x hx ↦ (hUneg x hx).2) hM hM_len hM_sub
      (fun x hx ↦ hM_head ▸ (hUneg x hx).1)
    exact ⟨Uneg, _, _, hblow, le_max_of_le_left hUneg_card⟩

/-- Every finite oriented digraph `D` with minimum pseudo-semidegree at least `k ≥ 1` whose
longest antipath has length `2 * ℓ + 1 < 2 * k - 1` admits a two-end antipath blow-up
`V₀ v₁ ... v_{2ℓ} V_last` with `2 ≤ max #V₀ #V_last`. -/
theorem exists_isTwoEndAntipathBlowup_max_card_ge_two {V : Type*} [Fintype V] {D : Digraph V}
    {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k) (hpseudo : k ≤ D.minPseudoSemidegree)
    (hmax : IsMaxAntipathLength D (2 * ℓ + 1)) (hlt : 2 * ℓ + 1 < 2 * k - 1) :
    ∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ max #V₀ #V_last := by
  obtain ⟨_, hℓ⟩ := two_le_and_one_le_of_isMaxAntipathLength_odd_lt hD hpseudo hmax hlt
  have hkl : ℓ + 2 ≤ k := by omega
  obtain ⟨f⟩ := (containsAntipath_odd_iff D ℓ).mp hmax.containsAntipath
  rcases clm_fatend hD hk hpseudo hmax hlt f with ⟨U, hU, hblow⟩ | ⟨p, ⟨hp1, hp2⟩, hadj0, hadjL⟩
  · exact ⟨{f 0}, _, U, hblow, le_max_of_le_right hU⟩
  · by_cases hp_odd : p % 2 = 1
    · exact oneFatEnd_odd_case hD hℓ hkl hpseudo f hp1 hp2 hp_odd hadj0 hadjL
    · exact oneFatEnd_even_case hD hℓ hkl hpseudo f hp1 hp2 (by omega) hadj0 hadjL

/-- Reversal-normalized one-fat-end lemma: every finite oriented digraph `D` with minimum
pseudo-semidegree at least `k ≥ 1` whose longest antipath has length `2 * ℓ + 1 < 2 * k - 1`
admits, in either `D` or `D.reverse`, a two-end antipath blow-up `V₀ v₁ ... v_{2ℓ} V_last`
with `2 ≤ #V₀`. -/
theorem exists_isTwoEndAntipathBlowup_two_le_left_or_reverse {V : Type*} [Fintype V]
    {D : Digraph V} {k ℓ : ℕ} (hD : D.IsOriented) (hk : 1 ≤ k)
    (hpseudo : k ≤ D.minPseudoSemidegree) (hmax : IsMaxAntipathLength D (2 * ℓ + 1))
    (hlt : 2 * ℓ + 1 < 2 * k - 1) :
    (∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D ℓ V₀ v V_last ∧ 2 ≤ #V₀) ∨
    (∃ (V₀ : Finset V) (v : Fin (2 * ℓ) → V) (V_last : Finset V),
      IsTwoEndAntipathBlowup D.reverse ℓ V₀ v V_last ∧ 2 ≤ #V₀) := by
  obtain ⟨V₀, v, V_last, hblow, hmax_card⟩ :=
    exists_isTwoEndAntipathBlowup_max_card_ge_two hD hk hpseudo hmax hlt
  rcases le_max_iff.mp hmax_card with hleft | hright
  · exact .inl ⟨V₀, v, V_last, hblow, hleft⟩
  · exact .inr ⟨V_last, v ∘ Fin.rev, V₀, hblow.reverse, hright⟩

end OneFatEnd

end Papers.arxiv_2607_24738
