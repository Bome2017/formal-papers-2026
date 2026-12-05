module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.EulerianProjector
public import Papers.arxiv_2609_40291.GeneralMagnusShuffle
public import Papers.arxiv_2609_40291.MuruaTreeCoefficientsBase
public import Papers.arxiv_2609_40291.SpanningTreeSurvivalBase
public import Papers.arxiv_2609_40291.TreePosets
public import Papers.arxiv_2609_40291.WordAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.FriedrichsCriterion
import Papers.arxiv_2609_40291.SolomonIdempotent

/-!
# Edge-Deletion Shuffle Expansion and General Spanning-Tree Murua Formula

Building on `Papers.«arxiv-2609.40291».MuruaTreeCoefficientsBase`, this module formalizes the
general spanning-tree Murua formula from Sections 5.2 and 5.3 of `arXiv:2609.40291v1`, proved
under standard Lean axioms:

- Edge-deletion shuffle expansion `signWordSum_eq_two_pow_mul_linearExtWordPoly_add_shuffles`
  (`eq:F-linear-extensions-plus-shuffles`) and Eulerian projection
  `adjointEulerianProj_signWordSum_eq` (`eq:F-linear-extension-projection`), together with
  `adjointEulerianProj_linearExtWordPoly_orientationsOf`.
- Spanning-tree Murua coefficient `treeMurua`, block projection `eq:block-constant-Murua`,
  linear-extension formula `treeMurua_eq_sum_eulerianWeight` (`eq:general-Murua-linear-extensions`),
  identity-extension specialization (`eq:general-Murua-linear-extensions-identity`), full expansion
  `adjointEulerianProj_linearExtWordPoly_eq_sum` (`eq:Eulerian-linear-extension-Murua`), QFT/WQFT
  spanning-tree matching (`qft_wqft_tree_matching`, `magnusGraphCoeff_tree_eq_wqft`), and worked
  evaluations on `threeStarOut`, `fourStarOut`, `fourStarOneFlip`, and `directedChain`.

## Main declarations

- `Papers.«arxiv-2609.40291».signWordSum_eq_two_pow_mul_linearExtWordPoly_add_shuffles`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_signWordSum_eq`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_linearExtWordPoly_orientationsOf`.
- `Papers.«arxiv-2609.40291».treeMurua`,
  `Papers.«arxiv-2609.40291».treeMurua_eq_wordPairing`,
  `Papers.«arxiv-2609.40291».treeMurua_eq_sum_eulerianWeight`,
  `Papers.«arxiv-2609.40291».treeMurua_eq_sum_eulerianWeight_of_id`,
  `Papers.«arxiv-2609.40291».wordPairing_wordOfPerm_adjointEulerianProj_linearExtWordPoly`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_linearExtWordPoly_eq_sum`,
  `Papers.«arxiv-2609.40291».qft_wqft_tree_matching`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_tree_eq_wqft_of_orientation`,
  `Papers.«arxiv-2609.40291».magnusGraphCoeff_tree_eq_wqft`.
- `Papers.«arxiv-2609.40291».treeMurua_threeStarOut`,
  `Papers.«arxiv-2609.40291».treeMurua_fourStarOut`,
  `Papers.«arxiv-2609.40291».treeMurua_fourStarOneFlip`,
  `Papers.«arxiv-2609.40291».treeMurua_directedChain`.

## Source correspondence

- `arXiv:2609.40291v1`, Section 5.2 (`eq:qftXwithg0`–`eq:block-constant-Murua`) and Section 5.3
  (`eq:omega-g`–`eq:general-Murua-from-chains`, worked examples on three-star, four-star, one-flip
  four-star, and directed chain).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

open Complex
open scoped BigOperators TensorProduct

/-! ### Binary-shuffle cut expansion for edge-deletion subwords -/

private lemma length_mem_listBinaryShuffle {A : Type*} :
    ∀ {u v w : List A}, w ∈ listBinaryShuffle u v → w.length = u.length + v.length
  | [], v, w, hw => by rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw; subst hw; simp
  | a :: u, [], w, hw => by
    rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, w, hw => by
    rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have ih := length_mem_listBinaryShuffle hw'; simp only [List.length_cons] at ih ⊢; omega
    · have ih := length_mem_listBinaryShuffle hw'; simp only [List.length_cons] at ih ⊢; omega

private lemma sum_map_cons_wordBasis (R : Type*) [CommRing R] {A : Type*} (x : A)
    (L : List (List A)) :
    ((L.map (x :: ·)).map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum =
      FreeAlgebra.ι R x * (L.map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    have hz : FreeMonoid.ofList (x :: z) = FreeMonoid.of x * FreeMonoid.ofList z := rfl
    simp only [List.map_cons, List.sum_cons, hz, wordBasis_mul, wordBasis_of, ih, mul_add]

private lemma tensorWordPairing_ι_mul {R A : Type*} [CommRing R] [DecidableEq A]
    (c a b : A) (T : FreeAlgebra R A ⊗[R] FreeAlgebra R A) (U V : FreeAlgebra R A) :
    tensorWordPairing ((FreeAlgebra.ι R c ⊗ₜ[R] 1 + 1 ⊗ₜ[R] FreeAlgebra.ι R c) * T)
        ((FreeAlgebra.ι R a * U) ⊗ₜ[R] (FreeAlgebra.ι R b * V)) =
      (if c = a then tensorWordPairing T (U ⊗ₜ[R] (FreeAlgebra.ι R b * V)) else 0) +
        (if c = b then tensorWordPairing T ((FreeAlgebra.ι R a * U) ⊗ₜ[R] V) else 0) := by
  induction T using TensorProduct.inductionOn with
  | tmul T₁ T₂ =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_add,
      LinearMap.add_apply, tensorWordPairing_tmul, wordPairing_ι_mul_left]
    split_ifs <;> simp
  | add X Y hX hY =>
    simp only [mul_add, map_add, LinearMap.add_apply, hX, hY]
    split_ifs <;> abel

private lemma wordPairing_shuffleProduct_eq_listBinaryShuffle (R : Type*) [CommRing R]
    {A : Type*} :
    ∀ (w u v : List A),
      wordPairing (wordBasis R (FreeMonoid.ofList w))
          (shuffleProduct (wordBasis R (FreeMonoid.ofList u))
            (wordBasis R (FreeMonoid.ofList v))) =
        wordPairing (wordBasis R (FreeMonoid.ofList w))
          ((listBinaryShuffle u v).map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum
  | w, [], v => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | w, a :: u, [] => by
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    simp [h1]
  | [], a :: u, b :: v => by
    classical
    have h1 : (FreeMonoid.ofList ([] : List A) : FreeMonoid A) = 1 := rfl
    have ha : FreeMonoid.ofList (a :: u) = FreeMonoid.of a * FreeMonoid.ofList u := rfl
    have hb : FreeMonoid.ofList (b :: v) = FreeMonoid.of b * FreeMonoid.ofList v := rfl
    rw [h1, wordBasis_one, ← wordEpsilon_eq_wordPairing_one, ← wordEpsilon_eq_wordPairing_one,
      wordEpsilon_shuffleProduct, ha, wordBasis_mul, wordBasis_of, map_mul, wordEpsilon_ι,
      zero_mul, zero_mul, map_list_sum, List.map_map]
    symm
    refine List.sum_eq_zero fun r hr ↦ ?_
    rcases List.mem_map.mp hr with ⟨z, hz, rfl⟩
    have hlen := length_mem_listBinaryShuffle hz
    simp only [List.length_cons] at hlen
    have hne : FreeMonoid.ofList z ≠ (1 : FreeMonoid A) := fun h ↦ by
      have hl : z.length = 0 := by simpa using congr_arg (fun m : FreeMonoid A ↦ m.toList.length) h
      omega
    simp [wordEpsilon_wordBasis, hne]
  | c :: w', a :: u, b :: v => by
    classical
    have hc : FreeMonoid.ofList (c :: w') = FreeMonoid.of c * FreeMonoid.ofList w' := rfl
    have ha : FreeMonoid.ofList (a :: u) = FreeMonoid.of a * FreeMonoid.ofList u := rfl
    have hb : FreeMonoid.ofList (b :: v) = FreeMonoid.of b * FreeMonoid.ofList v := rfl
    have ha' : FreeAlgebra.ι R a * wordBasis R (FreeMonoid.ofList u) =
        wordBasis R (FreeMonoid.ofList (a :: u)) := by rw [ha, wordBasis_mul, wordBasis_of]
    have hb' : FreeAlgebra.ι R b * wordBasis R (FreeMonoid.ofList v) =
        wordBasis R (FreeMonoid.ofList (b :: v)) := by rw [hb, wordBasis_mul, wordBasis_of]
    have hB :
        ((listBinaryShuffle (a :: u) (b :: v)).map fun z ↦
            wordBasis R (FreeMonoid.ofList z)).sum =
          FreeAlgebra.ι R a *
              ((listBinaryShuffle u (b :: v)).map fun z ↦ wordBasis R (FreeMonoid.ofList z)).sum +
            FreeAlgebra.ι R b *
              ((listBinaryShuffle (a :: u) v).map fun z ↦
                wordBasis R (FreeMonoid.ofList z)).sum := by
      rw [listBinaryShuffle_cons_cons, List.map_append, List.sum_append, sum_map_cons_wordBasis,
        sum_map_cons_wordBasis]
    rw [hB, hc, wordBasis_mul, wordBasis_of, wordPairing_shuffleProduct_eq, map_mul,
      shuffleCoprod_ι]
    nth_rw 1 [ha]
    nth_rw 1 [hb]
    rw [wordBasis_mul, wordBasis_of, wordBasis_mul, wordBasis_of, tensorWordPairing_ι_mul,
      ← wordPairing_shuffleProduct_eq, ← wordPairing_shuffleProduct_eq, ha', hb',
      wordPairing_shuffleProduct_eq_listBinaryShuffle R w' u (b :: v),
      wordPairing_shuffleProduct_eq_listBinaryShuffle R w' (a :: u) v,
      map_add, wordPairing_ι_mul_left, wordPairing_ι_mul_left]

private lemma shuffleProduct_wordBasis_eq_listBinaryShuffle (R : Type*) [CommRing R]
    {A : Type*} (u v : List A) :
    shuffleProduct (wordBasis R (FreeMonoid.ofList u)) (wordBasis R (FreeMonoid.ofList v)) =
      ((listBinaryShuffle u v).map fun w ↦ wordBasis R (FreeMonoid.ofList w)).sum := by
  classical
  refine wordCoeff_inj R fun w ↦ ?_
  rw [← wordPairing_wordBasis_left, ← wordPairing_wordBasis_left]
  have hw : w = FreeMonoid.ofList w.toList := (FreeMonoid.ofList_toList w).symm
  conv_lhs => rw [hw]
  conv_rhs => rw [hw]
  exact wordPairing_shuffleProduct_eq_listBinaryShuffle R w.toList u v

private lemma perm_of_mem_listBinaryShuffle {A : Type*} :
    ∀ {u v w : List A}, w ∈ listBinaryShuffle u v → w.Perm (u ++ v)
  | [], v, w, hw => by
    rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw; subst hw; simp
  | a :: u, [], w, hw => by
    rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
  | a :: u, b :: v, w, hw => by
    rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · exact (perm_of_mem_listBinaryShuffle hw').cons a
    · exact ((perm_of_mem_listBinaryShuffle hw').cons b).trans
        (List.perm_middle (a := b) (l₁ := a :: u) (l₂ := v)).symm

private lemma filter_mem_of_mem_listBinaryShuffle {A : Type*} [DecidableEq A] :
    ∀ {u v w : List A}, List.Disjoint u v → w ∈ listBinaryShuffle u v →
      w.filter (· ∈ u) = u ∧ w.filter (· ∈ v) = v
  | [], v, w, _, hw => by
    rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw; subst hw
    exact ⟨by simp, by simp [List.filter_eq_self]⟩
  | a :: u, [], w, _, hw => by
    rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw; subst hw
    refine ⟨List.filter_eq_self.mpr fun x hx ↦ by simp [hx], by simp⟩
  | a :: u, b :: v, w, hdisj, hw => by
    have ha_v : a ∉ v := fun h ↦ hdisj List.mem_cons_self (List.mem_cons_of_mem b h)
    have hb_u : b ∉ u := fun h ↦ hdisj (List.mem_cons_of_mem a h) List.mem_cons_self
    have hab : a ≠ b := fun h ↦ hdisj List.mem_cons_self (h ▸ List.mem_cons_self)
    have hdisj1 : List.Disjoint u (b :: v) := fun x hx ↦ hdisj (List.mem_cons_of_mem a hx)
    have hdisj2 : List.Disjoint (a :: u) v := fun x hx hv ↦ hdisj hx (List.mem_cons_of_mem b hv)
    rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩
    · have ih := filter_mem_of_mem_listBinaryShuffle hdisj1 hw'
      have hfu : w'.filter (· ∈ a :: u) = w'.filter (· ∈ u) :=
        List.filter_congr fun x hx ↦ by
          have hxm : x ∈ u ∨ x = b ∨ x ∈ v := by
            simpa using (perm_of_mem_listBinaryShuffle hw').mem_iff.mp hx
          rcases eq_or_ne x a with rfl | hxa
          · have hxu : x ∈ u := hxm.elim id fun h ↦ h.elim (absurd · hab) (absurd · ha_v)
            simp [hxu]
          · simp [hxa]
      have ha_bv : a ∉ b :: v := by simp [hab, ha_v]
      refine ⟨?_, ?_⟩
      · rw [List.filter_cons]
        simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte, hfu, ih.1]
      · rw [List.filter_cons]; simp only [decide_eq_true_eq, ha_bv, ↓reduceIte, ih.2]
    · have ih := filter_mem_of_mem_listBinaryShuffle hdisj2 hw'
      have hfv : w'.filter (· ∈ b :: v) = w'.filter (· ∈ v) :=
        List.filter_congr fun x hx ↦ by
          have hxm : x = a ∨ x ∈ u ∨ x ∈ v := by
            simpa [or_assoc] using (perm_of_mem_listBinaryShuffle hw').mem_iff.mp hx
          rcases eq_or_ne x b with rfl | hxb
          · have hxv : x ∈ v := hxm.elim (absurd · hab.symm) (·.elim (absurd · hb_u) id)
            simp [hxv]
          · simp [hxb]
      have hb_au : b ∉ a :: u := by simp [hab.symm, hb_u]
      refine ⟨?_, ?_⟩
      · rw [List.filter_cons]; simp only [decide_eq_true_eq, hb_au, ↓reduceIte, ih.1]
      · rw [List.filter_cons]
        simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte, hfv, ih.2]

private lemma nodup_listBinaryShuffle {A : Type*} :
    ∀ {u v : List A}, (u ++ v).Nodup → (listBinaryShuffle u v).Nodup
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: u, b :: v, hnd => by
    have hnd1 : (u ++ b :: v).Nodup := hnd.of_cons
    have hnd2 : ((a :: u) ++ v).Nodup :=
      ((List.perm_middle (a := b) (l₁ := a :: u) (l₂ := v)).symm.nodup_iff.mpr hnd).of_cons
    have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    rw [listBinaryShuffle_cons_cons, List.nodup_append]
    refine ⟨(nodup_listBinaryShuffle hnd1).map fun _ _ h ↦ (List.cons.inj h).2,
      (nodup_listBinaryShuffle hnd2).map fun _ _ h ↦ (List.cons.inj h).2, ?_⟩
    intro w₁ hw1 w₂ hw2 h
    rcases List.mem_map.mp hw1 with ⟨u₁, _, rfl⟩
    rcases List.mem_map.mp hw2 with ⟨u₂, _, rfl⟩
    exact hab (List.cons.inj h).1

private lemma filter_cons_eq_of_notMem {A : Type*} [DecidableEq A] {x : A} {w s : List A}
    (hx : x ∉ w) : w.filter (· ∈ x :: s) = w.filter (· ∈ s) :=
  List.filter_congr fun y hy ↦ by simp [show y ≠ x from fun h ↦ hx (h ▸ hy)]

private lemma mem_listBinaryShuffle_iff {A : Type*} [DecidableEq A] :
    ∀ {w u v : List A}, (u ++ v).Nodup → w.Perm (u ++ v) →
      (w ∈ listBinaryShuffle u v ↔ w.filter (· ∈ u) = u ∧ w.filter (· ∈ v) = v)
  | [], u, v, _, hp => by
    have huv : u = [] ∧ v = [] := by simpa using hp.symm.length_eq
    rcases huv with ⟨rfl, rfl⟩; simp
  | x :: w', u, v, hnd, hp => by
    have hdisj : List.Disjoint u v :=
      fun a hau hav ↦ (List.nodup_append.mp hnd).2.2 a hau a hav rfl
    refine ⟨fun hw ↦ filter_mem_of_mem_listBinaryShuffle hdisj hw, ?_⟩
    rintro ⟨hfu, hfv⟩
    have hx_notin : x ∉ w' := (List.nodup_cons.mp (hp.symm.nodup hnd)).1
    have hx_uv : x ∈ u ++ v := hp.mem_iff.mp List.mem_cons_self
    rcases List.mem_append.mp hx_uv with hxu | hxv
    · rcases u with _ | ⟨a, u'⟩
      · simp at hxu
      · have hxa : x = a := by
          have hfu' := hfu
          rw [List.filter_cons] at hfu'
          simp only [decide_eq_true_eq, hxu, ↓reduceIte] at hfu'
          exact (List.cons.inj hfu').1
        subst hxa
        have hx_v : x ∉ v := fun h ↦ hdisj List.mem_cons_self h
        have hf_u' : w'.filter (· ∈ u') = u' := by
          rw [List.filter_cons] at hfu
          simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte] at hfu
          exact (filter_cons_eq_of_notMem hx_notin) ▸ (List.cons.inj hfu).2
        have hf_v : w'.filter (· ∈ v) = v := by simpa [List.filter_cons, hx_v] using hfv
        have hw' := (mem_listBinaryShuffle_iff hnd.of_cons
          (by simpa using hp.cons_inv)).mpr ⟨hf_u', hf_v⟩
        rcases v with _ | ⟨b, v'⟩
        · rw [listBinaryShuffle_nil_right, List.mem_singleton] at hw'; subst hw'; simp
        · rw [listBinaryShuffle_cons_cons, List.mem_append, List.mem_map]
          exact Or.inl ⟨w', hw', rfl⟩
    · have hnxu : x ∉ u := fun h ↦ hdisj h hxv
      rcases v with _ | ⟨b, v'⟩
      · simp at hxv
      · have hxb : x = b := by
          have hfv' := hfv
          rw [List.filter_cons] at hfv'
          simp only [decide_eq_true_eq, hxv, ↓reduceIte] at hfv'
          exact (List.cons.inj hfv').1
        subst hxb
        have hnd' : (u ++ v').Nodup :=
          ((List.perm_middle (a := x) (l₁ := u) (l₂ := v')).symm.nodup_iff.mpr hnd).of_cons
        have hf_u : w'.filter (· ∈ u) = u := by simpa [List.filter_cons, hnxu] using hfu
        have hf_v' : w'.filter (· ∈ v') = v' := by
          rw [List.filter_cons] at hfv
          simp only [decide_eq_true_eq, List.mem_cons_self, ↓reduceIte] at hfv
          exact (filter_cons_eq_of_notMem hx_notin) ▸ (List.cons.inj hfv).2
        have hp' : w'.Perm (u ++ v') :=
          (hp.trans (List.perm_middle (a := x) (l₁ := u) (l₂ := v'))).cons_inv
        have hw' := (mem_listBinaryShuffle_iff hnd' hp').mpr ⟨hf_u, hf_v'⟩
        rcases u with _ | ⟨a, u'⟩
        · rw [listBinaryShuffle_nil_left, List.mem_singleton] at hw'; subst hw'; simp
        · rw [listBinaryShuffle_cons_cons, List.mem_append]
          exact Or.inr (List.mem_map.mpr ⟨w', hw', rfl⟩)

private lemma idxOf_lt_of_sublist {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, List.Sublist l₁ l₂ → l₂.Nodup → ∀ {a b : α}, a ∈ l₁ → b ∈ l₁ →
      (l₁.idxOf a < l₁.idxOf b ↔ l₂.idxOf a < l₂.idxOf b)
  | _, _, .slnil, _, _, _, ha, _ => by simp at ha
  | l₁, c :: l₂, .cons _ hl, hnd, a, b, ha, hb => by
    have hac : a ≠ c := fun h ↦ (List.nodup_cons.mp hnd).1 (hl.subset (h ▸ ha))
    have hbc : b ≠ c := fun h ↦ (List.nodup_cons.mp hnd).1 (hl.subset (h ▸ hb))
    have ih := idxOf_lt_of_sublist hl hnd.of_cons ha hb
    rw [List.idxOf_cons_ne _ hac.symm, List.idxOf_cons_ne _ hbc.symm]
    omega
  | c :: l₁, _ :: l₂, .cons_cons _ hl, hnd, a, b, ha, hb => by
    rcases eq_or_ne a c with rfl | hac
    · rcases eq_or_ne b a with rfl | hba
      · simp
      · simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm]; omega
    · rcases eq_or_ne b c with rfl | hbc
      · simp only [List.idxOf_cons_self, List.idxOf_cons_ne _ hac.symm]; omega
      · have ih := idxOf_lt_of_sublist hl hnd.of_cons (by simpa [hac] using ha)
          (by simpa [hbc] using hb)
        rw [List.idxOf_cons_ne _ hac.symm, List.idxOf_cons_ne _ hbc.symm,
          List.idxOf_cons_ne _ hac.symm, List.idxOf_cons_ne _ hbc.symm]
        omega

private lemma idxOf_ofFn_injective {m : ℕ} {α : Type*} [DecidableEq α]
    {f : Fin m → α} (hf : Function.Injective f) (i : Fin m) :
    (List.ofFn f).idxOf (f i) = (i : ℕ) := by
  have hget : (List.ofFn f)[(i : ℕ)] = f i := List.getElem_ofFn _
  rw [← hget, List.Nodup.idxOf_getElem (List.nodup_ofFn.mpr hf)]

private lemma perm_of_list_perm_finRange {n : ℕ} {w : List (Fin n)}
    (hw : w.Perm (List.finRange n)) : ∃ ρ : Equiv.Perm (Fin n), List.ofFn ρ = w := by
  have hlen : w.length = n := by simpa using hw.length_eq
  have hnd : w.Nodup := hw.symm.nodup (List.nodup_finRange n)
  let f : Fin n → Fin n := fun i ↦ w[i.1]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  exact List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp [f]

private lemma blockPerm_exists {n : ℕ} (S : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) :
    ∃! σ : Equiv.Perm (Fin S.card), (List.ofFn ρ).filter (· ∈ S) = blockWord S σ := by
  let l := (List.ofFn ρ).filter (· ∈ S)
  have hl_nd : l.Nodup := (List.nodup_ofFn.mpr ρ.injective).filter _
  have hl_mem : ∀ x, x ∈ l ↔ x ∈ S := fun x ↦
    ⟨fun h ↦ of_decide_eq_true (List.mem_filter.mp h).2,
      fun hx ↦ List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨ρ⁻¹ x, by simp⟩, decide_eq_true hx⟩⟩
  have hp : l.Perm (List.ofFn (S.orderEmbOfFin rfl)) := by
    rw [List.perm_ext_iff_of_nodup hl_nd (List.nodup_ofFn.mpr (S.orderEmbOfFin rfl).injective)]
    intro x
    rw [hl_mem, List.mem_ofFn]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem S rfl i⟩
    exact ⟨(S.orderIsoOfFin rfl).symm ⟨x, hx⟩,
      congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
  have hlen : l.length = S.card := by simpa using hp.length_eq
  let g : Fin S.card → Fin S.card := fun i ↦
    (S.orderIsoOfFin rfl).symm ⟨l[i.1]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩
  have hinj : Function.Injective g := fun i j hij ↦ by
    have h1 := congr_arg (fun t ↦ (S.orderIsoOfFin rfl t).1) hij
    simp only [g, OrderIso.apply_symm_apply] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp h1)
  let σ : Equiv.Perm (Fin S.card) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
  have hblock : l = blockWord S σ := by
    refine List.ext_getElem (by rw [hlen, blockWord_def, List.length_ofFn]) fun i hi _ ↦ ?_
    simp only [blockWord_def, List.getElem_ofFn, Function.comp_apply, σ, Equiv.ofBijective_apply,
      g]
    have heq : (S.orderEmbOfFin rfl) ((S.orderIsoOfFin rfl).symm
        ⟨l[i]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩) =
        ((S.orderIsoOfFin rfl) ((S.orderIsoOfFin rfl).symm
          ⟨l[i]'(by omega), (hl_mem _).mp (List.getElem_mem _)⟩)).1 := rfl
    rw [heq, OrderIso.apply_symm_apply]
  refine ⟨σ, hblock, fun σ' hσ' ↦ ?_⟩
  have heq : blockWord S σ' = blockWord S σ := hσ'.symm.trans hblock
  rw [blockWord_def, blockWord_def, List.ofFn_inj] at heq
  exact Equiv.ext fun i ↦ (S.orderEmbOfFin rfl).injective (congr_fun heq i)

private def posIn {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin S.card)) (x : Fin n) : ℕ :=
  if hx : x ∈ S then (σ⁻¹ ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩) : ℕ) else 0

private lemma posIn_lt_iff {n : ℕ} {S : Finset (Fin n)} {ρ : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin S.card)} (hfilt : (List.ofFn ρ).filter (· ∈ S) = blockWord S σ)
    {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) :
    posIn S σ a < posIn S σ b ↔ ρ⁻¹ a < ρ⁻¹ b := by
  have hsub : List.Sublist (blockWord S σ) (List.ofFn ρ) := by
    rw [← hfilt]; exact List.filter_sublist
  have hidx := idxOf_lt_of_sublist hsub (List.nodup_ofFn.mpr ρ.injective)
    ((mem_blockWord_iff S σ a).mpr ha) ((mem_blockWord_iff S σ b).mpr hb)
  have hb_idx : ∀ x (hx : x ∈ S), (blockWord S σ).idxOf x = posIn S σ x := fun x hx ↦ by
    let idx := σ⁻¹ ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)
    have hx_eq : x = (S.orderEmbOfFin rfl ∘ σ) idx := by
      change x = (S.orderEmbOfFin rfl) (σ (σ⁻¹ ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)))
      have hσ : σ (σ⁻¹ ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩)) =
          (S.orderIsoOfFin rfl).symm ⟨x, hx⟩ := σ.apply_symm_apply _
      rw [hσ]
      exact (congr_arg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)).symm
    conv_lhs => rw [hx_eq, blockWord_def]
    rw [idxOf_ofFn_injective ((S.orderEmbOfFin rfl).injective.comp σ.injective) idx]
    simp [posIn, hx, idx]
  have hp_idx : ∀ x : Fin n, (List.ofFn ρ).idxOf x = (ρ⁻¹ x : ℕ) := fun x ↦ by
    conv_lhs => rw [show x = ρ (ρ⁻¹ x) by simp]
    exact idxOf_ofFn_injective ρ.injective _
  rw [hb_idx a ha, hb_idx b hb, hp_idx a, hp_idx b] at hidx
  exact hidx

private noncomputable def subWordPoly (R : Type*) [CommRing R] {n : ℕ}
    (T : Finset (Fin n × Fin n)) : FreeAlgebra R (Fin n) :=
  ∑ ρ : Equiv.Perm (Fin n),
    (∏ e ∈ T, if ρ⁻¹ e.1 < ρ⁻¹ e.2 then (1 : R) else 0) • wordOfPerm R ρ

private lemma subWordPoly_eq_shuffle_of_cut (R : Type*) [CommRing R] {n : ℕ}
    {T : Finset (Fin n × Fin n)} {A : Finset (Fin n)}
    (hcut : ∀ e ∈ T, (e.1 ∈ A ∧ e.2 ∈ A) ∨ (e.1 ∈ Aᶜ ∧ e.2 ∈ Aᶜ)) :
    let B := Aᶜ
    let T_A := T.filter fun e ↦ e.1 ∈ A ∧ e.2 ∈ A
    let T_B := T.filter fun e ↦ e.1 ∈ B ∧ e.2 ∈ B
    let P_A : FreeAlgebra R (Fin n) :=
      ∑ σA : Equiv.Perm (Fin A.card),
        (∏ e ∈ T_A, if posIn A σA e.1 < posIn A σA e.2 then (1 : R) else 0) •
          wordOfTuple R (A.orderEmbOfFin rfl ∘ σA)
    let P_B : FreeAlgebra R (Fin n) :=
      ∑ σB : Equiv.Perm (Fin B.card),
        (∏ e ∈ T_B, if posIn B σB e.1 < posIn B σB e.2 then (1 : R) else 0) •
          wordOfTuple R (B.orderEmbOfFin rfl ∘ σB)
    subWordPoly R T = shuffleProduct P_A P_B := by
  classical
  intro B T_A T_B P_A P_B
  have hT_disj : Disjoint T_A T_B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    exact Finset.mem_compl.mp (Finset.mem_filter.mp heB).2.1 (Finset.mem_filter.mp heA).2.1
  have hT_union : T_A ∪ T_B = T := by
    ext e
    simp only [T_A, T_B, Finset.mem_union, Finset.mem_filter, B]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro he; exact (hcut e he).imp (fun h ↦ ⟨he, h⟩) (fun h ↦ ⟨he, h⟩)
  refine wordCoeff_inj R fun w ↦ ?_
  have hshuf : ∀ (σA : Equiv.Perm (Fin A.card)) (σB : Equiv.Perm (Fin B.card)),
      wordCoeff R w
        (shuffleProduct (wordOfTuple R (A.orderEmbOfFin rfl ∘ σA))
          (wordOfTuple R (B.orderEmbOfFin rfl ∘ σB))) =
      if w.toList ∈ listBinaryShuffle (blockWord A σA) (blockWord B σB) then 1 else 0 := by
    intro σA σB
    rw [wordOfTuple_def, wordOfTuple_def, ← blockWord_def, ← blockWord_def,
      shuffleProduct_wordBasis_eq_listBinaryShuffle, map_list_sum, List.map_map]
    have hnd_ab : (blockWord A σA ++ blockWord B σB).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_blockWord A σA, nodup_blockWord B σB, fun x hxA y hyB heq ↦ ?_⟩
      rw [mem_blockWord_iff] at hxA hyB
      exact Finset.mem_compl.mp (by simpa [B, heq] using hyB) hxA
    have hnd_sh : (listBinaryShuffle (blockWord A σA) (blockWord B σB)).Nodup :=
      nodup_listBinaryShuffle hnd_ab
    have hsum_eq :
        ((listBinaryShuffle (blockWord A σA) (blockWord B σB)).map
          ((wordCoeff R w) ∘ (fun z ↦ wordBasis R (FreeMonoid.ofList z)))).sum =
        ∑ z ∈ (listBinaryShuffle (blockWord A σA) (blockWord B σB)).toFinset,
          if z = w.toList then (1 : R) else 0 := by
      rw [← List.sum_toFinset _ hnd_sh]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Function.comp_apply, wordCoeff_wordBasis]
      have hfm : FreeMonoid.ofList z = w ↔ z = w.toList := by
        rw [FreeMonoid.ext_iff, FreeMonoid.toList_ofList]
      simp [hfm]
    rw [hsum_eq, Finset.sum_ite_eq']
    simp [List.mem_toFinset]
  have hshuf_sumA :
      shuffleProduct P_A P_B =
        ∑ σA : Equiv.Perm (Fin A.card),
          shuffleProduct
            ((∏ e ∈ T_A, if posIn A σA e.1 < posIn A σA e.2 then (1 : R) else 0) •
              wordOfTuple R (A.orderEmbOfFin rfl ∘ σA)) P_B := by
    have hL : shuffleProduct P_A =
        ∑ σA : Equiv.Perm (Fin A.card),
          shuffleProduct
            ((∏ e ∈ T_A, if posIn A σA e.1 < posIn A σA e.2 then (1 : R) else 0) •
              wordOfTuple R (A.orderEmbOfFin rfl ∘ σA)) := by
      dsimp only [P_A]; exact map_sum _ _ _
    rw [hL, LinearMap.sum_apply]
  conv_rhs => rw [hshuf_sumA, map_sum]
  dsimp only [P_B]
  have hPA_sum : ∀ σA : Equiv.Perm (Fin A.card),
      wordCoeff R w
        (shuffleProduct ((∏ e ∈ T_A, if posIn A σA e.1 < posIn A σA e.2 then (1 : R) else 0) •
          wordOfTuple R (A.orderEmbOfFin rfl ∘ σA))
          (∑ σB : Equiv.Perm (Fin B.card),
            (∏ e ∈ T_B, if posIn B σB e.1 < posIn B σB e.2 then (1 : R) else 0) •
              wordOfTuple R (B.orderEmbOfFin rfl ∘ σB))) =
      ∑ σB : Equiv.Perm (Fin B.card),
        ((∏ e ∈ T_A, if posIn A σA e.1 < posIn A σA e.2 then (1 : R) else 0) *
          (∏ e ∈ T_B, if posIn B σB e.1 < posIn B σB e.2 then (1 : R) else 0)) *
          (if w.toList ∈ listBinaryShuffle (blockWord A σA) (blockWord B σB) then 1 else 0) := by
    intro σA
    rw [map_smul, LinearMap.smul_apply, map_smul, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σB _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hshuf σA σB]; ring
  simp_rw [hPA_sum]
  by_cases hw_perm : w.toList.Perm (List.finRange n)
  · obtain ⟨ρ, hρ⟩ := perm_of_list_perm_finRange hw_perm
    have hw_eq : w = FreeMonoid.ofList (List.ofFn ρ) := by
      rw [hρ, FreeMonoid.ofList_toList]
    have hRHS : wordCoeff R w (subWordPoly R T) =
        ∏ e ∈ T, if ρ⁻¹ e.1 < ρ⁻¹ e.2 then (1 : R) else 0 := by
      rw [subWordPoly, map_sum, Finset.sum_eq_single ρ]
      · simp [wordOfPerm_def, wordOfTuple_def, hw_eq]
      · intro τ _ hne
        rw [map_smul, wordOfPerm_def, wordOfTuple_def, wordCoeff_wordBasis, hw_eq]
        have hfm_ne : FreeMonoid.ofList (List.ofFn τ) ≠ FreeMonoid.ofList (List.ofFn ρ) := by
          intro h
          rw [FreeMonoid.ext_iff, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
            List.ofFn_inj] at h
          exact hne (Equiv.ext (congr_fun h))
        simp [hfm_ne]
      · intro h; exact absurd (Finset.mem_univ _) h
    obtain ⟨σA₀, hσA₀, hσA₀_uniq⟩ := blockPerm_exists A ρ
    obtain ⟨σB₀, hσB₀, hσB₀_uniq⟩ := blockPerm_exists B ρ
    have hperm_ab : ∀ σA σB, (blockWord A σA ++ blockWord B σB).Perm (List.finRange n) := by
      intro σA σB
      have hnd : (blockWord A σA ++ blockWord B σB).Nodup := by
        rw [List.nodup_append]
        refine ⟨nodup_blockWord A σA, nodup_blockWord B σB, fun x hxA y hyB heq ↦ ?_⟩
        rw [mem_blockWord_iff] at hxA hyB
        exact Finset.mem_compl.mp (by simpa [B, heq] using hyB) hxA
      rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
      intro x
      simp only [List.mem_append, mem_blockWord_iff, List.mem_finRange, iff_true, B]
      exact (em (x ∈ A)).imp_right Finset.mem_compl.mpr
    have hmem_iff : ∀ σA σB,
        w.toList ∈ listBinaryShuffle (blockWord A σA) (blockWord B σB) ↔
          σA = σA₀ ∧ σB = σB₀ := by
      intro σA σB
      have hnd : (blockWord A σA ++ blockWord B σB).Nodup :=
        (hperm_ab σA σB).symm.nodup (List.nodup_finRange n)
      have hwp : w.toList.Perm (blockWord A σA ++ blockWord B σB) :=
        hw_perm.trans (hperm_ab σA σB).symm
      rw [mem_listBinaryShuffle_iff hnd hwp, ← hρ]
      have hfA : (List.ofFn ρ).filter (· ∈ blockWord A σA) = (List.ofFn ρ).filter (· ∈ A) :=
        List.filter_congr fun x _ ↦ by simp
      have hfB : (List.ofFn ρ).filter (· ∈ blockWord B σB) = (List.ofFn ρ).filter (· ∈ B) :=
        List.filter_congr fun x _ ↦ by simp
      rw [hfA, hfB]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨hσA₀_uniq σA h1, hσB₀_uniq σB h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hσA₀, hσB₀⟩
    rw [hRHS, Finset.sum_eq_single σA₀]
    · rw [Finset.sum_eq_single σB₀]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hmem_iff σA₀ σB₀).mpr ⟨rfl, rfl⟩) h, mul_one,
          ← hT_union, Finset.prod_union hT_disj]
        congr 1
        · refine Finset.prod_congr rfl fun e he ↦ ?_
          have hmem := (Finset.mem_filter.mp he).2
          simp only [posIn_lt_iff hσA₀ hmem.1 hmem.2]
        · refine Finset.prod_congr rfl fun e he ↦ ?_
          have hmem := (Finset.mem_filter.mp he).2
          simp only [posIn_lt_iff hσB₀ hmem.1 hmem.2]
      · intro σB _ hne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_iff σA₀ σB).mp h).2 hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σA _ hne
      refine Finset.sum_eq_zero fun σB _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hmem_iff σA σB).mp h).1 hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hLHS : (∑ σA : Equiv.Perm (Fin A.card), ∑ σB : Equiv.Perm (Fin B.card),
        ((∏ e ∈ T_A, if posIn A σA e.1 < posIn A σA e.2 then (1 : R) else 0) *
          (∏ e ∈ T_B, if posIn B σB e.1 < posIn B σB e.2 then (1 : R) else 0)) *
          (if w.toList ∈ listBinaryShuffle (blockWord A σA) (blockWord B σB) then 1 else 0)) =
        0 := by
      refine Finset.sum_eq_zero fun σA _ ↦ Finset.sum_eq_zero fun σB _ ↦ ?_
      have hnot : w.toList ∉ listBinaryShuffle (blockWord A σA) (blockWord B σB) := fun hm ↦ by
        apply hw_perm
        refine (perm_of_mem_listBinaryShuffle hm).trans ?_
        have hnd : (blockWord A σA ++ blockWord B σB).Nodup := by
          rw [List.nodup_append]
          refine ⟨nodup_blockWord A σA, nodup_blockWord B σB, fun x hxA y hyB heq ↦ ?_⟩
          rw [mem_blockWord_iff] at hxA hyB
          exact Finset.mem_compl.mp (by simpa [B, heq] using hyB) hxA
        rw [List.perm_ext_iff_of_nodup hnd (List.nodup_finRange n)]
        intro x
        simp only [List.mem_append, mem_blockWord_iff, List.mem_finRange, iff_true, B]
        exact (em (x ∈ A)).imp_right Finset.mem_compl.mpr
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
    have hRHS : wordCoeff R w (subWordPoly R T) = 0 := by
      rw [subWordPoly, map_sum]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [map_smul, wordOfPerm_def, wordOfTuple_def, wordCoeff_wordBasis]
      have hne : FreeMonoid.ofList (List.ofFn τ) ≠ w := fun h ↦ by
        apply hw_perm
        have htl : w.toList = List.ofFn τ := by
          rw [← h, FreeMonoid.toList_ofList]
        rw [htl, List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr τ.injective)
          (List.nodup_finRange n)]
        intro x
        exact ⟨fun _ ↦ List.mem_finRange x, fun _ ↦ List.mem_ofFn.mpr ⟨τ⁻¹ x, by simp⟩⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, smul_zero]
    rw [hLHS, hRHS]

/-- **Sign-weighted word sum decomposition into linear extensions plus binary shuffles**
(`eq:F-linear-extensions-plus-shuffles`): for a simple spanning tree `G` on `n ≥ 1` vertices and any
orientation `g₀ ∈ orientationsOf G`, `F_{g₀}` decomposes as `2^{n-1} L_{g₀}` plus a linear
combination of binary shuffles of nonempty-word sums (vanishing counit on each factor). -/
theorem signWordSum_eq_two_pow_mul_linearExtWordPoly_add_shuffles (R : Type*) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) :
    ∃ S ∈ Submodule.span R {W : FreeAlgebra R (Fin n) |
      ∃ U V : FreeAlgebra R (Fin n),
        wordEpsilon R (Fin n) U = 0 ∧ wordEpsilon R (Fin n) V = 0 ∧
        W = shuffleProduct U V},
      signWordSum R g₀ = (2 : R) ^ (n - 1) • linearExtWordPoly R g₀ + S := by
  classical
  have hg₀' := (OrientedMultigraph.isOrientationOf_iff g₀ G).mp ((mem_orientationsOf_iff).mp hg₀)
  let E : Finset (Fin n × Fin n) := Finset.univ.filter fun e ↦ 0 < g₀.dirMult e.1 e.2
  have hE_mult1 : ∀ e ∈ E, g₀.dirMult e.1 e.2 = 1 := fun e he ↦ by
    have hpos : 0 < g₀.dirMult e.1 e.2 := (Finset.mem_filter.mp he).2
    have hsum : g₀.dirMult e.1 e.2 + g₀.dirMult e.2 e.1 = G.mult e.1 e.2 := by
      rw [← OrientedMultigraph.underlying_mult, hg₀'.1]
    have hle := hSimple e.1 e.2
    omega
  have hE_card : E.card = n - 1 := by
    have hcard_edge : E.card = G.toSimpleGraph.edgeFinset.card := by
      refine Finset.card_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          UndirectedMultigraph.toSimpleGraph_adj, ← hg₀'.1, OrientedMultigraph.underlying_mult]
        have := (Finset.mem_filter.mp he).2
        omega
      · intro e₁ he₁ e₂ he₂ heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · have hp1 : 0 < g₀.dirMult e₁.1 e₁.2 := (Finset.mem_filter.mp he₁).2
          have hp2 : 0 < g₀.dirMult e₂.1 e₂.2 := (Finset.mem_filter.mp he₂).2
          rw [h1, h2] at hp1
          rcases hg₀'.2 e₂.2 e₂.1 with h0 | h0 <;> omega
      · intro s hs
        induction s using Sym2.ind with
        | _ a b =>
          have hadj : G.toSimpleGraph.Adj a b := SimpleGraph.mem_edgeFinset.mp hs
          rw [UndirectedMultigraph.toSimpleGraph_adj, ← hg₀'.1,
            OrientedMultigraph.underlying_mult] at hadj
          by_cases hab : 0 < g₀.dirMult a b
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
          · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Sym2.eq_swap⟩
            dsimp only
            omega
    have htree_card := hTree.card_edgeFinset
    rw [Fintype.card_fin] at htree_card
    omega
  have hsign_expand : ∀ ρ : Equiv.Perm (Fin n),
      signOrderGraph R g₀ ρ =
        ∑ T ∈ E.powerset,
          ((-1 : R) ^ (E.card - T.card) * (2 : R) ^ T.card) *
            ∏ e ∈ T, if ρ⁻¹ e.1 < ρ⁻¹ e.2 then (1 : R) else 0 := by
    intro ρ
    have h1 : signOrderGraph R g₀ ρ =
        ∏ e ∈ E, (2 * (if ρ⁻¹ e.1 < ρ⁻¹ e.2 then (1 : R) else 0) + (-1 : R)) := by
      rw [signOrderGraph_def, ← Finset.prod_product', Finset.univ_product_univ]
      rw [← Finset.prod_subset (Finset.subset_univ E)]
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        rw [hE_mult1 e he, pow_one]
        split_ifs <;> ring
      · intro e _ hnot
        have hd0 : g₀.dirMult e.1 e.2 = 0 := by
          by_contra hpos
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Nat.pos_of_ne_zero hpos⟩)
        rw [hd0, pow_zero]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTE : T ⊆ E := Finset.mem_powerset.mp hT
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff_of_subset hTE]
    ring
  have hF_expand : signWordSum R g₀ =
      ∑ T ∈ E.powerset, ((-1 : R) ^ (E.card - T.card) * (2 : R) ^ T.card) • subWordPoly R T := by
    rw [signWordSum_def]
    simp_rw [hsign_expand, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [subWordPoly, Finset.smul_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [smul_smul]
  have hE_mem : E ∈ E.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
  rw [hF_expand, ← Finset.add_sum_erase _ _ hE_mem]
  have hE_term : ((-1 : R) ^ (E.card - E.card) * (2 : R) ^ E.card) • subWordPoly R E =
      (2 : R) ^ (n - 1) • linearExtWordPoly R g₀ := by
    rw [Nat.sub_self, pow_zero, one_mul, hE_card]
    congr 1
    rw [subWordPoly, linearExtWordPoly_def]
    rw [← Finset.sum_subset (Finset.subset_univ (linearExtensionFinset g₀))]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hprod : (∏ e ∈ E, if ρ⁻¹ e.1 < ρ⁻¹ e.2 then (1 : R) else 0) = 1 :=
        Finset.prod_eq_one fun e he ↦ by
          have harc : g₀.hasArc e.1 e.2 := (OrientedMultigraph.hasArc_iff _ _ _).mpr
            (Finset.mem_filter.mp he).2
          have hlt := (isGraphLinearExtension_iff g₀ ρ).mp
            ((mem_linearExtensionFinset g₀ ρ).mp hρ) e.1 e.2 harc
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      rw [hprod, one_smul]
    · intro ρ _ hnot
      rw [mem_linearExtensionFinset, isGraphLinearExtension_iff] at hnot
      push Not at hnot
      obtain ⟨u, v, huv, hlt⟩ := hnot
      have he : (u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (OrientedMultigraph.hasArc_iff g₀ u v).mp huv⟩
      have h0 : (∏ e ∈ E, if ρ⁻¹ e.1 < ρ⁻¹ e.2 then (1 : R) else 0) = 0 :=
        Finset.prod_eq_zero he (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlt))
      rw [h0, zero_smul]
  let S := ∑ T ∈ E.powerset.erase E,
    ((-1 : R) ^ (E.card - T.card) * (2 : R) ^ T.card) • subWordPoly R T
  refine ⟨S, Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ ?_, ?_⟩
  · obtain ⟨hne, hTE⟩ := Finset.mem_erase.mp hT
    rw [Finset.mem_powerset] at hTE
    have hdiff : (E \ T).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne (Finset.Subset.antisymm hTE hemp)
    obtain ⟨⟨u, v⟩, huv⟩ := hdiff
    obtain ⟨huvE, huvT⟩ := Finset.mem_sdiff.mp huv
    have huv_arc : 0 < g₀.dirMult u v := (Finset.mem_filter.mp huvE).2
    have huv_adj : G.toSimpleGraph.Adj u v := by
      rw [UndirectedMultigraph.toSimpleGraph_adj, ← hg₀'.1, OrientedMultigraph.underlying_mult]
      omega
    have hbridge : G.toSimpleGraph.IsBridge s(u, v) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic) huv_adj
    have hnot_reach : ¬ (G.toSimpleGraph.deleteEdges {s(u, v)}).Reachable u v :=
      SimpleGraph.isBridge_iff.mp hbridge
    let H := G.toSimpleGraph.deleteEdges {s(u, v)}
    let A : Finset (Fin n) := Finset.univ.filter fun x ↦ H.Reachable u x
    have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, SimpleGraph.Reachable.refl u⟩
    have hvB : v ∈ Aᶜ := by
      rw [Finset.mem_compl, Finset.mem_filter, not_and]
      exact fun _ ↦ hnot_reach
    have hcut : ∀ e ∈ T, (e.1 ∈ A ∧ e.2 ∈ A) ∨ (e.1 ∈ Aᶜ ∧ e.2 ∈ Aᶜ) := by
      intro ⟨a, b⟩ heT
      have heE := hTE heT
      have hab_arc : 0 < g₀.dirMult a b := (Finset.mem_filter.mp heE).2
      have hab_adj : G.toSimpleGraph.Adj a b := by
        rw [UndirectedMultigraph.toSimpleGraph_adj, ← hg₀'.1, OrientedMultigraph.underlying_mult]
        omega
      have hab_ne : s(a, b) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at heT; exact huvT heT
        · rw [h1, h2] at hab_arc
          rcases hg₀'.2 u v with h0 | h0 <;> omega
      have hH_adj : H.Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab_adj, by simpa using hab_ne⟩
      by_cases ha : a ∈ A
      · left
        exact ⟨ha, Finset.mem_filter.mpr
          ⟨Finset.mem_univ b, (Finset.mem_filter.mp ha).2.trans hH_adj.reachable⟩⟩
      · right
        refine ⟨Finset.mem_compl.mpr ha, Finset.mem_compl.mpr fun hb ↦ ha ?_⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, (Finset.mem_filter.mp hb).2.trans hH_adj.symm.reachable⟩
    rw [subWordPoly_eq_shuffle_of_cut R hcut]
    refine Submodule.subset_span ⟨_, _, ?_, ?_, rfl⟩
    · rw [map_sum]
      refine Finset.sum_eq_zero fun σA _ ↦ ?_
      rw [map_smul, wordEpsilon_wordOfTuple R (Finset.card_pos.mpr ⟨u, huA⟩), smul_zero]
    · rw [map_sum]
      refine Finset.sum_eq_zero fun σB _ ↦ ?_
      rw [map_smul, wordEpsilon_wordOfTuple R (Finset.card_pos.mpr ⟨v, hvB⟩), smul_zero]
  · rw [hE_term]

/-- **Eulerian projection of `signWordSum`** (`eq:F-linear-extension-projection`): over any field of
characteristic zero, `π₁*(F_{g₀}) = 2^{n-1} π₁*(L_{g₀})` for any oriented spanning tree `g₀`. -/
theorem adjointEulerianProj_signWordSum_eq (R : Type*) [Field R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) :
    adjointEulerianProj (signWordSum R g₀) =
      (2 : R) ^ (n - 1) • adjointEulerianProj (linearExtWordPoly R g₀) := by
  obtain ⟨S, hS, hEq⟩ := signWordSum_eq_two_pow_mul_linearExtWordPoly_add_shuffles
    R hn hTree hSimple hg₀
  have hspan0 : ∀ T ∈ Submodule.span R {W : FreeAlgebra R (Fin n) |
      ∃ U V : FreeAlgebra R (Fin n),
        wordEpsilon R (Fin n) U = 0 ∧ wordEpsilon R (Fin n) V = 0 ∧
        W = shuffleProduct U V},
      adjointEulerianProj T = 0 := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem W hW =>
      rcases hW with ⟨U, V, hU, hV, rfl⟩
      exact adjointEulerianProj_shuffleProduct_eq_zero hU hV
    | zero => exact map_zero _
    | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [map_smul, hx, smul_zero]
  rw [hEq, map_add, map_smul, hspan0 S hS, add_zero]

/-- Orientation invariance of `adjointEulerianProj (linearExtWordPoly ℝ g)` up to the flip sign:
for `g₀, g ∈ orientationsOf G`, `π₁*(L_{g₀}) = (-1)^{s(g₀, g)} π₁*(L_g)`. -/
theorem adjointEulerianProj_linearExtWordPoly_orientationsOf {n : ℕ} (hn : 1 ≤ n)
    {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ g : OrientedMultigraph n}
    (hg₀ : g₀ ∈ orientationsOf G) (hg : g ∈ orientationsOf G) :
    adjointEulerianProj (linearExtWordPoly ℝ g₀) =
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g •
        adjointEulerianProj (linearExtWordPoly ℝ g) := by
  have hF : signWordSum ℝ g₀ = (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g • signWordSum ℝ g := by
    rw [signWordSum_orientationsOf ℝ hg₀ hg, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow,
      one_smul]
  have hproj : (2 : ℝ) ^ (n - 1) • adjointEulerianProj (linearExtWordPoly ℝ g₀) =
      (2 : ℝ) ^ (n - 1) • ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g •
        adjointEulerianProj (linearExtWordPoly ℝ g)) := by
    calc (2 : ℝ) ^ (n - 1) • adjointEulerianProj (linearExtWordPoly ℝ g₀)
        = adjointEulerianProj (signWordSum ℝ g₀) :=
            (adjointEulerianProj_signWordSum_eq ℝ hn hTree hSimple hg₀).symm
      _ = (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g •
            adjointEulerianProj (signWordSum ℝ g) := by
            conv_lhs => rw [hF, map_smul]
      _ = (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g •
            ((2 : ℝ) ^ (n - 1) • adjointEulerianProj (linearExtWordPoly ℝ g)) := by
            rw [adjointEulerianProj_signWordSum_eq ℝ hn hTree hSimple hg]
      _ = (2 : ℝ) ^ (n - 1) • ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g •
            adjointEulerianProj (linearExtWordPoly ℝ g)) := smul_comm _ _ _
  exact smul_right_injective _ (pow_ne_zero (n - 1) two_ne_zero) hproj

/-! ### Spanning-tree Murua coefficients, linear-extension formula, and QFT/WQFT matching -/

/-- Murua coefficient `ω(g)` of an oriented graph `g`, defined as the common coefficient
`⟨γ, π₁*(L_g)⟩` on the linear-extension block `LE(g)` (or `0` when `LE(g)` is empty). -/
noncomputable def treeMurua {n : ℕ} (g : OrientedMultigraph n) : ℝ :=
  if h : (linearExtensionFinset g).Nonempty then
    wordPairing (wordOfPerm ℝ h.choose) (adjointEulerianProj (linearExtWordPoly ℝ g))
  else 0

/-- Unfolding characterization of `treeMurua`. -/
lemma treeMurua_def {n : ℕ} (g : OrientedMultigraph n) :
    treeMurua g =
      if h : (linearExtensionFinset g).Nonempty then
        wordPairing (wordOfPerm ℝ h.choose) (adjointEulerianProj (linearExtWordPoly ℝ g))
      else 0 := by
  rfl

/-- `treeMurua g` equals `⟨w_γ, π₁*(L_g)⟩` for every `γ ∈ linearExtensionFinset g`. -/
theorem treeMurua_eq_wordPairing {n : ℕ} {g : OrientedMultigraph n} {γ : Equiv.Perm (Fin n)}
    (hγ : γ ∈ linearExtensionFinset g) :
    treeMurua g = wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (linearExtWordPoly ℝ g)) := by
  have hne : (linearExtensionFinset g).Nonempty := ⟨γ, hγ⟩
  simp only [treeMurua_def, hne, ↓reduceDIte]
  exact wordPairing_adjointEulerianProj_linearExtWordPoly_eq_of_mem_self g hne.choose_spec hγ

/-- **General Murua linear-extension formula** (`eq:general-Murua-linear-extensions`): for `1 ≤ n`
and any linear extension `γ ∈ linearExtensionFinset g`,
`ω(g) = ∑_{f ∈ LE(g)} (-1)^{d(γ⁻¹ f)} / (n choose(n - 1, d(γ⁻¹ f)))`. -/
theorem treeMurua_eq_sum_eulerianWeight {n : ℕ} (hn : 1 ≤ n) {g : OrientedMultigraph n}
    {γ : Equiv.Perm (Fin n)} (hγ : γ ∈ linearExtensionFinset g) :
    treeMurua g =
      ∑ f ∈ linearExtensionFinset g, eulerianWeight ℝ n (γ⁻¹ * f).descentCount := by
  classical
  rw [treeMurua_eq_wordPairing hγ, linearExtWordPoly_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [adjointEulerianProj_wordOfPerm hn, map_sum]
  have huniq : ∀ ρ : Equiv.Perm (Fin n), γ = f * ρ⁻¹ ↔ ρ = γ⁻¹ * f := fun ρ ↦
    ⟨fun h ↦ by
      have := congr_arg (fun τ ↦ γ⁻¹ * τ * ρ) h
      simpa [mul_assoc] using this,
    fun h ↦ by simp [h, mul_inv_rev]⟩
  rw [Finset.sum_eq_single (γ⁻¹ * f)]
  · rw [map_smul, wordPairing_wordOfPerm,
      ite_eq_left_iff.mpr fun h ↦ absurd ((huniq (γ⁻¹ * f)).mpr rfl) h, smul_eq_mul, mul_one]
  · intro ρ _ hne
    rw [map_smul, wordPairing_wordOfPerm,
      ite_eq_right_iff.mpr fun h ↦ absurd ((huniq ρ).mp h) hne, smul_eq_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Identity-extension specialization (`eq:general-Murua-linear-extensions-identity`,
`eq:general-Murua-from-chains`): when `1 ∈ linearExtensionFinset g`,
`ω(g) = ∑_{f ∈ LE(g)} eulerianWeight ℝ n f.descentCount`. -/
theorem treeMurua_eq_sum_eulerianWeight_of_id {n : ℕ} (hn : 1 ≤ n) {g : OrientedMultigraph n}
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ linearExtensionFinset g) :
    treeMurua g = ∑ f ∈ linearExtensionFinset g, eulerianWeight ℝ n f.descentCount := by
  simpa using treeMurua_eq_sum_eulerianWeight hn h1

/-- Block projection identity (`eq:block-constant-Murua`): for `g₀, g ∈ orientationsOf G` on a
simple tree `G` (`1 ≤ n`) and any `γ ∈ linearExtensionFinset g`,
`⟨w_γ, π₁*(L_{g₀})⟩ = (-1)^{s(g₀, g)} ω(g)`. -/
theorem wordPairing_wordOfPerm_adjointEulerianProj_linearExtWordPoly {n : ℕ} (hn : 1 ≤ n)
    {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ g : OrientedMultigraph n}
    (hg₀ : g₀ ∈ orientationsOf G) (hg : g ∈ orientationsOf G) {γ : Equiv.Perm (Fin n)}
    (hγ : γ ∈ linearExtensionFinset g) :
    wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (linearExtWordPoly ℝ g₀)) =
      (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g := by
  rw [adjointEulerianProj_linearExtWordPoly_orientationsOf hn hTree hSimple hg₀ hg, map_smul,
    smul_eq_mul, treeMurua_eq_wordPairing hγ]

/-- **Eulerian linear-extension Murua expansion** (`eq:Eulerian-linear-extension-Murua`):
for `1 ≤ n`, a simple tree `G`, and `g₀ ∈ orientationsOf G`,
`π₁*(L_{g₀}) = ∑_{g ∈ A(G)} (-1)^{s(g₀, g)} ω(g) L_g`. -/
theorem adjointEulerianProj_linearExtWordPoly_eq_sum {n : ℕ} (hn : 1 ≤ n)
    {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, G.mult i j ≤ 1) {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G) :
    adjointEulerianProj (linearExtWordPoly ℝ g₀) =
      ∑ g ∈ orientationsOf G,
        ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g) •
          linearExtWordPoly ℝ g := by
  have hLHS_mem : adjointEulerianProj (linearExtWordPoly ℝ g₀) ∈ multilinearSubspace ℝ n := by
    rw [linearExtWordPoly_def, map_sum]
    exact Submodule.sum_mem _ fun ρ _ ↦ adjointEulerianProj_wordOfPerm_mem_multilinearSubspace hn ρ
  have hRHS_mem : (∑ g ∈ orientationsOf G,
      ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g) •
        linearExtWordPoly ℝ g) ∈ multilinearSubspace ℝ n :=
    Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ _ (linearExtWordPoly_mem_multilinearSubspace ℝ g)
  suffices hpair : ∀ γ : Equiv.Perm (Fin n),
      wordPairing (wordOfPerm ℝ γ) (adjointEulerianProj (linearExtWordPoly ℝ g₀)) =
      wordPairing (wordOfPerm ℝ γ)
        (∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g) •
            linearExtWordPoly ℝ g) by
    have hsub : (⟨_, hLHS_mem⟩ : multilinearSubspace ℝ n) = ⟨_, hRHS_mem⟩ := by
      apply (multilinearEquiv ℝ n).symm.injective
      ext γ
      rw [multilinearEquiv_symm_apply, multilinearEquiv_symm_apply]
      exact hpair γ
    exact congr_arg Subtype.val hsub
  intro γ
  have hmem_uni : γ ∈ (orientationsOf G).biUnion linearExtensionFinset := by
    rw [biUnion_linearExtensionFinset_eq_univ]; exact Finset.mem_univ γ
  obtain ⟨g, hg, hγ⟩ := Finset.mem_biUnion.mp hmem_uni
  rw [wordPairing_wordOfPerm_adjointEulerianProj_linearExtWordPoly hn hTree hSimple hg₀ hg hγ,
    map_sum, Finset.sum_eq_single g]
  · rw [map_smul, wordPairing_wordOfPerm_linearExtWordPoly, ite_eq_left_iff.mpr fun h ↦ absurd hγ h,
      smul_eq_mul, mul_one]
  · intro g' hg' hne
    rw [map_smul, wordPairing_wordOfPerm_linearExtWordPoly_disjoint ℝ hg hg' hne.symm hγ, smul_zero]
  · intro h; exact absurd hg h

/-- **QFT/WQFT spanning-tree matching** (`eq:propagator-tree-murua-identity`,
`eq:initial-QFT-WQFT-equality`, `eq:qftXwithg0`): on pairwise distinct proper times `τ`,
both the linear-extension sum and the sign-weighted permutation sum of `dressedThetaN` agree with
the WQFT orientation sum weighted by `(-1)^{s(g₀, g)} treeMurua g * graphRegion g τ`. -/
theorem qft_wqft_tree_matching {n : ℕ} (hn : 1 ≤ n) {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    (∑ f ∈ linearExtensionFinset g₀, dressedThetaN f τ =
      ∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g * graphRegion g τ) ∧
    (∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ g₀ ρ =
      (2 : ℝ) ^ (n - 1) *
        ∑ g ∈ orientationsOf G,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g * graphRegion g τ) := by
  let LFun : DistinctProperTimes n → ℝ := ∑ f ∈ linearExtensionFinset g₀, dressedThetaNFun n f
  have hLFun_mem : LFun ∈ RegionSpace n :=
    Submodule.sum_mem _ fun f _ ↦ dressedThetaN_mem_regionSpace n f
  let WFun : DistinctProperTimes n → ℝ :=
    ∑ g ∈ orientationsOf G,
      ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g) • graphRegionFun n g
  have hWFun_mem : WFun ∈ RegionSpace n :=
    Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (graphRegion_mem_regionSpace n g)
  have hT_L : regionWordEquiv n ⟨LFun, hLFun_mem⟩ =
      ⟨adjointEulerianProj (linearExtWordPoly ℝ g₀), by
        rw [linearExtWordPoly_def, map_sum]
        exact Submodule.sum_mem _ fun f _ ↦
          adjointEulerianProj_wordOfPerm_mem_multilinearSubspace hn f⟩ := by
    have hcoe : (⟨LFun, hLFun_mem⟩ : RegionSpace n) =
        ∑ f ∈ linearExtensionFinset g₀,
          ⟨dressedThetaNFun n f, dressedThetaN_mem_regionSpace n f⟩ := by
      ext1; simp [LFun]
    ext1
    rw [hcoe, map_sum, Submodule.coe_sum]
    simp only [regionWordEquiv_dressedThetaN hn, linearExtWordPoly_def, map_sum]
  have hT_W : regionWordEquiv n ⟨WFun, hWFun_mem⟩ =
      ⟨∑ g ∈ orientationsOf G,
        ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g) • linearExtWordPoly ℝ g,
        Submodule.sum_mem _ fun g _ ↦
          Submodule.smul_mem _ _ (linearExtWordPoly_mem_multilinearSubspace ℝ g)⟩ := by
    have hcoe : (⟨WFun, hWFun_mem⟩ : RegionSpace n) =
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g) •
            ⟨graphRegionFun n g, graphRegion_mem_regionSpace n g⟩ := by
      ext1; simp [WFun]
    ext1
    rw [hcoe, map_sum, Submodule.coe_sum]
    simp only [map_smul, SetLike.val_smul, regionWordEquiv_graphRegion]
  have hFun_eq : LFun = WFun := by
    have hR : regionWordEquiv n ⟨LFun, hLFun_mem⟩ = regionWordEquiv n ⟨WFun, hWFun_mem⟩ := by
      rw [hT_L, hT_W]
      ext1
      exact adjointEulerianProj_linearExtWordPoly_eq_sum hn hTree hSimple hg₀
    exact congr_arg Subtype.val ((regionWordEquiv n).injective hR)
  have h1 : ∑ f ∈ linearExtensionFinset g₀, dressedThetaN f τ =
      ∑ g ∈ orientationsOf G,
        (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g * graphRegion g τ := by
    have hev := congr_fun hFun_eq ⟨τ, hτ⟩
    simp only [LFun, WFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dressedThetaNFun_apply,
      graphRegionFun_apply] at hev
    simpa [mul_assoc] using hev
  let FFun : DistinctProperTimes n → ℝ :=
    ∑ ρ : Equiv.Perm (Fin n), signOrderGraph ℝ g₀ ρ • dressedThetaNFun n ρ
  have hFFun_mem : FFun ∈ RegionSpace n :=
    Submodule.sum_mem _ fun ρ _ ↦ Submodule.smul_mem _ _ (dressedThetaN_mem_regionSpace n ρ)
  have hT_F : regionWordEquiv n ⟨FFun, hFFun_mem⟩ =
      ⟨adjointEulerianProj (signWordSum ℝ g₀), by
        rw [signWordSum_def, map_sum]
        refine Submodule.sum_mem _ fun ρ _ ↦ ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _
          (adjointEulerianProj_wordOfPerm_mem_multilinearSubspace hn ρ)⟩ := by
    have hcoe : (⟨FFun, hFFun_mem⟩ : RegionSpace n) =
        ∑ ρ : Equiv.Perm (Fin n),
          signOrderGraph ℝ g₀ ρ • ⟨dressedThetaNFun n ρ, dressedThetaN_mem_regionSpace n ρ⟩ := by
      ext1; simp [FFun]
    ext1
    rw [hcoe, map_sum, Submodule.coe_sum]
    simp only [map_smul, SetLike.val_smul, regionWordEquiv_dressedThetaN hn, signWordSum_def,
      map_sum]
  have hFun2_eq : FFun = (2 : ℝ) ^ (n - 1) • LFun := by
    have hR : regionWordEquiv n ⟨FFun, hFFun_mem⟩ =
        regionWordEquiv n ((2 : ℝ) ^ (n - 1) • ⟨LFun, hLFun_mem⟩) := by
      rw [hT_F, map_smul, hT_L]
      ext1
      exact adjointEulerianProj_signWordSum_eq ℝ hn hTree hSimple hg₀
    exact congr_arg Subtype.val ((regionWordEquiv n).injective hR)
  have h2 : ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ g₀ ρ =
      (2 : ℝ) ^ (n - 1) *
        ∑ g ∈ orientationsOf G,
          (-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g * graphRegion g τ := by
    have hev := congr_fun hFun2_eq ⟨τ, hτ⟩
    simp only [FFun, LFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dressedThetaNFun_apply]
      at hev
    rw [← h1]
    convert hev using 1
    exact Finset.sum_congr rfl fun ρ _ ↦ mul_comm _ _
  exact ⟨h1, h2⟩

private lemma edgeCount_simple_tree {n : ℕ} (hn : 1 ≤ n) {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1) :
    G.edgeCount = n - 1 := by
  classical
  let up : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ 0 < G.mult p.1 p.2
  have hsum : G.edgeCount = up.card := by
    rw [UndirectedMultigraph.edgeCount_def]
    simp only [up, Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    have hle := hSimple i j
    split_ifs <;> omega
  have hbij : up.card = G.toSimpleGraph.edgeFinset.card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        UndirectedMultigraph.toSimpleGraph_adj]
      exact (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp1 := (Finset.mem_filter.mp hp₁).2.1
      have hp2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (hp1.trans (h2 ▸ h1 ▸ hp2)) (lt_irrefl _)
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        have hadj : G.toSimpleGraph.Adj a b := SimpleGraph.mem_edgeFinset.mp hs
        have hpos : 0 < G.mult a b := (UndirectedMultigraph.toSimpleGraph_adj G a b).mp hadj
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hpos⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, G.symm a b ▸ hpos⟩,
            Sym2.eq_swap⟩
  have htc := hTree.card_edgeFinset
  rw [Fintype.card_fin] at htc
  omega

/-- **QFT/WQFT complex coefficient matching on spanning trees**: for any simple tree `G` on
`n ≥ 1` vertices and any orientation `g₀ ∈ orientationsOf G`, `magnusGraphCoeff G τ` agrees with the
WQFT orientation sum up to the relative flip sign `(-1)^{s(g_upper, g₀)}` between `g₀` and the
canonical `i < j` reference orientation `orientationFromSubset G (upperEdgeFinset G)`. -/
theorem magnusGraphCoeff_tree_eq_wqft_of_orientation {n : ℕ} (hn : 1 ≤ n)
    {G : UndirectedMultigraph n} (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {g₀ : OrientedMultigraph n} (hg₀ : g₀ ∈ orientationsOf G)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    magnusGraphCoeff G τ =
      (-1 : ℂ) ^ OrientedMultigraph.flipCount (orientationFromSubset G (upperEdgeFinset G)) g₀ *
        (2 * Complex.I) ^ (n - 1) *
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g * graphRegion g τ : ℂ) := by
  let gUp : OrientedMultigraph n := orientationFromSubset G (upperEdgeFinset G)
  have hgUp : gUp ∈ orientationsOf G := by
    rw [orientationsOf_def, Finset.mem_image]
    exact ⟨upperEdgeFinset G, Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩
  have hsign_up : ∀ ρ : Equiv.Perm (Fin n),
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), orderSign ρ i j ^ G.mult i j) =
        signOrderGraph ℝ gUp ρ := by
    intro ρ
    rw [signOrderGraph_def]
    have hsplit : (∏ i : Fin n, ∏ j : Fin n,
          (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) =
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
          (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (¬ i < ·),
          (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    have hrest : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (¬ i < ·),
        (if ρ⁻¹ i < ρ⁻¹ j then (1 : ℝ) else -1) ^ gUp.dirMult i j) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j hj ↦ ?_
      have hnot : ¬ i < j := (Finset.mem_filter.mp hj).2
      have hdir0 : gUp.dirMult i j = 0 := by
        simp only [gUp, orientationFromSubset_dirMult, hnot, ite_false]
        split_ifs with hji hmem
        · rfl
        · have hsymm := G.symm j i
          rw [mem_upperEdgeFinset] at hmem
          dsimp only at hmem
          omega
        · rfl
      rw [hdir0, pow_zero]
    rw [hsplit, hrest, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [orderSign_def]
    by_cases hpos : 0 < G.mult i j
    · have hmem : (i, j) ∈ upperEdgeFinset G := mem_upperEdgeFinset G (i, j) |>.mpr ⟨hij, hpos⟩
      simp [gUp, hij, hmem]
    · have hm0 : G.mult i j = 0 := by omega
      simp [gUp, hij, hm0]
  have hden : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), ((G.mult i j).factorial : ℂ)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ by
      have hle := hSimple i j
      have hf : (G.mult i j).factorial = 1 := by interval_cases G.mult i j <;> rfl
      simp [hf]
  have hedge : G.edgeCount = n - 1 := edgeCount_simple_tree hn hTree hSimple
  have hsum_real : magnusGraphSum G τ =
      (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
        ∑ ρ : Equiv.Perm (Fin n), dressedThetaN ρ τ * signOrderGraph ℝ g₀ ρ := by
    rw [magnusGraphSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [hsign_up ρ, signOrderGraph_orientationsOf ℝ hgUp hg₀ ρ]
    have hsq : (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
        (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ = 1 := by
      rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
    calc
      dressedThetaN ρ τ * signOrderGraph ℝ gUp ρ
        = (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
            (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
            (dressedThetaN ρ τ * signOrderGraph ℝ gUp ρ) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ *
            (dressedThetaN ρ τ *
              ((-1 : ℝ) ^ OrientedMultigraph.flipCount gUp g₀ * signOrderGraph ℝ gUp ρ)) := by
          ring
  rw [magnusGraphCoeff_eq_mul_magnusGraphSum, hden, div_one, hedge, hsum_real,
    (qft_wqft_tree_matching hn hTree hSimple hg₀ hτ).2]
  push_cast
  rw [mul_pow]
  ring

/-- Canonical `i < j` version of `magnusGraphCoeff_tree_eq_wqft_of_orientation` matching
`eq:monomial-coefficient`:
`magnusGraphCoeff G τ = (2 * I)^{n - 1} ∑_{g ∈ A(G)} (-1)^{s(g_upper, g)} ω(g) Θ_g(τ)`. -/
theorem magnusGraphCoeff_tree_eq_wqft {n : ℕ} (hn : 1 ≤ n) {G : UndirectedMultigraph n}
    (hTree : G.toSimpleGraph.IsTree) (hSimple : ∀ i j, G.mult i j ≤ 1)
    {τ : Fin n → ℝ} (hτ : Pairwise fun i j ↦ τ i ≠ τ j) :
    let g₀ := orientationFromSubset G (upperEdgeFinset G)
    magnusGraphCoeff G τ =
      (2 * Complex.I) ^ (n - 1) *
        ∑ g ∈ orientationsOf G,
          ((-1 : ℝ) ^ OrientedMultigraph.flipCount g₀ g * treeMurua g * graphRegion g τ : ℂ) := by
  intro g₀
  have hg₀ : g₀ ∈ orientationsOf G := by
    rw [orientationsOf_def, Finset.mem_image]
    exact ⟨upperEdgeFinset G, Finset.mem_powerset.mpr Finset.Subset.rfl, rfl⟩
  have hfc : OrientedMultigraph.flipCount g₀ g₀ = 0 :=
    OrientedMultigraph.flipCount_self ((OrientedMultigraph.isPureOrientation_iff g₀).mpr
      ((OrientedMultigraph.isOrientationOf_iff g₀ G).mp ((mem_orientationsOf_iff).mp hg₀)).2)
  have h := magnusGraphCoeff_tree_eq_wqft_of_orientation hn hTree hSimple hg₀ hτ
  rwa [hfc, pow_zero, one_mul] at h

/-! ### Worked examples: stars and directed chain (Section 5.3) -/

/-- Worked example (`L3093`): the three-vertex outgoing star has Murua coefficient `1/6`. -/
theorem treeMurua_threeStarOut : treeMurua threeStarOut = 1 / 6 := by
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ linearExtensionFinset threeStarOut := by
    rw [linearExtensionFinset_threeStarOut]; exact Finset.mem_insert_self _ _
  rw [treeMurua_eq_sum_eulerianWeight_of_id (by omega : 1 ≤ 3) h1,
    linearExtensionFinset_threeStarOut]
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 := by decide
  rw [Finset.sum_pair hne]
  have hd0 : (1 : Equiv.Perm (Fin 3)).descentCount = 0 := by decide
  have hd1 : (Equiv.swap (1 : Fin 3) 2).descentCount = 1 := by decide
  rw [hd0, hd1, eulerianWeight_def, eulerianWeight_def]
  norm_num

/-- Worked example (`L3151`): the four-vertex outgoing star has Murua coefficient `0`. -/
theorem treeMurua_fourStarOut : treeMurua fourStarOut = 0 := by
  have h1 : (1 : Equiv.Perm (Fin 4)) ∈ linearExtensionFinset fourStarOut := by
    rw [mem_linearExtensionFinset_fourStarOut]; rfl
  rw [treeMurua_eq_sum_eulerianWeight_of_id (by omega : 1 ≤ 4) h1]
  have hp0 : ∀ ρ : Equiv.Perm (Fin 4), (Equiv.Perm.decomposeFin ρ).1 = ρ 0 := fun ρ ↦ by
    conv_rhs =>
      rw [← Equiv.Perm.decomposeFin.symm_apply_apply ρ,
        ← Prod.mk.eta (p := Equiv.Perm.decomposeFin ρ),
        Equiv.Perm.decomposeFin_symm_apply_zero]
  let φ : {f : Equiv.Perm (Fin 4) // f ∈ linearExtensionFinset fourStarOut} ≃
      Equiv.Perm (Fin 3) :=
    { toFun := fun f ↦ (Equiv.Perm.decomposeFin f.1).2
      invFun := fun σ ↦
        ⟨Equiv.Perm.decomposeFin.symm (0, σ),
          (mem_linearExtensionFinset_fourStarOut _).mpr
            (Equiv.Perm.decomposeFin_symm_apply_zero 0 σ)⟩
      left_inv := fun ⟨ρ, hρ⟩ ↦ Subtype.ext <| by
        have h0 := (hp0 ρ).trans ((mem_linearExtensionFinset_fourStarOut ρ).mp hρ)
        calc Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin ρ).2)
            = Equiv.Perm.decomposeFin.symm
                ((Equiv.Perm.decomposeFin ρ).1, (Equiv.Perm.decomposeFin ρ).2) := by rw [h0]
          _ = ρ := by simp
      right_inv := fun σ ↦ by simp }
  have hsum :
      (∑ f ∈ linearExtensionFinset fourStarOut, eulerianWeight ℝ 4 f.descentCount) =
        ∑ σ : Equiv.Perm (Fin 3),
          eulerianWeight ℝ 4 (Equiv.Perm.decomposeFin.symm (0, σ)).descentCount := by
    rw [← Finset.sum_coe_sort (linearExtensionFinset fourStarOut)
      (fun f ↦ eulerianWeight ℝ 4 f.descentCount)]
    refine Fintype.sum_equiv φ
      (fun f ↦ eulerianWeight ℝ 4 f.1.descentCount)
      (fun σ ↦ eulerianWeight ℝ 4 (Equiv.Perm.decomposeFin.symm (0, σ)).descentCount)
      fun ⟨ρ, hρ⟩ ↦ ?_
    have h0 := (hp0 ρ).trans ((mem_linearExtensionFinset_fourStarOut ρ).mp hρ)
    have hρ_eq : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin ρ).2) = ρ := by
      rw [← h0]; simp
    simp [φ, hρ_eq]
  rw [hsum, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1]
  let mkP (i : Fin 3) (j : Fin 2) : Equiv.Perm (Fin 4) :=
    Equiv.Perm.decomposeFin.symm
      (0, Equiv.Perm.decomposeFin.symm (i, Equiv.Perm.decomposeFin.symm (j, 1)))
  have hd : (mkP 0 0).descentCount = 0 ∧ (mkP 0 1).descentCount = 1 ∧
      (mkP 1 0).descentCount = 1 ∧ (mkP 1 1).descentCount = 1 ∧
      (mkP 2 0).descentCount = 2 ∧ (mkP 2 1).descentCount = 1 := by decide
  change (eulerianWeight ℝ 4 (mkP 0 0).descentCount +
      eulerianWeight ℝ 4 (mkP 0 1).descentCount) +
      (eulerianWeight ℝ 4 (mkP 1 0).descentCount +
        eulerianWeight ℝ 4 (mkP 1 1).descentCount) +
      (eulerianWeight ℝ 4 (mkP 2 0).descentCount +
        eulerianWeight ℝ 4 (mkP 2 1).descentCount) = 0
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, eulerianWeight_def,
    eulerianWeight_def, eulerianWeight_def]
  norm_num

/-- Worked example (`L3218`): the one-flip four-vertex star has Murua coefficient `1/6`. -/
theorem treeMurua_fourStarOneFlip : treeMurua fourStarOneFlip = 1 / 6 := by
  let γ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hγ : γ ∈ linearExtensionFinset fourStarOneFlip := by
    rw [linearExtensionFinset_fourStarOneFlip]; exact Finset.mem_insert_self _ _
  rw [treeMurua_eq_sum_eulerianWeight (by omega : 1 ≤ 4) hγ,
    linearExtensionFinset_fourStarOneFlip]
  have hne : γ ≠ γ * Equiv.swap 2 3 := by decide
  rw [Finset.sum_pair hne]
  have hd1 : (γ⁻¹ * γ).descentCount = 0 := by decide
  have hd2 : (γ⁻¹ * (γ * Equiv.swap 2 3)).descentCount = 1 := by decide
  rw [hd1, hd2, eulerianWeight_def, eulerianWeight_def]
  norm_num

/-- Worked example (`L3249`): the directed `(m + 1)`-vertex chain has Murua coefficient
`1 / (m + 1)`. -/
theorem treeMurua_directedChain (m : ℕ) : treeMurua (directedChain m) = 1 / ((m + 1 : ℕ) : ℝ) := by
  have h1 : (1 : Equiv.Perm (Fin (m + 1))) ∈ linearExtensionFinset (directedChain m) := by
    rw [linearExtensionFinset_directedChain]; exact Finset.mem_singleton_self _
  rw [treeMurua_eq_sum_eulerianWeight_of_id (by omega : 1 ≤ m + 1) h1,
    linearExtensionFinset_directedChain, Finset.sum_singleton, Equiv.Perm.descentCount_perm_one,
    eulerianWeight_def]
  simp

end Papers.arxiv_2609_40291
