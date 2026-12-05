module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Long Lattice Paths with No
   Three Collinear Vertices", arXiv:2608.07906, https://arxiv.org/abs/2608.07906. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2608_07906.Words

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Papers.arxiv_2608_07906.Iteration

/-!
# Finite Planar Walks with a Small Step Set

This module formalizes Section 6 of Samuel Korsky's
*Long Lattice Paths with No Three Collinear Vertices* (`arXiv:2608.07906`) in Lean with standard
axioms.

## Main declarations

- `IsSWalk`, `isSWalk_def`: $S$-walks in $\mathbb{Z}^2$ for a finite step set
  `S : Finset (Fin 2 → ℤ)`.
- `swalkBox`, `swalkBox_def`, `mem_swalkBox`: the step bounding box
  $\{1\} \times \{1, \ldots, (n+1)^3\} \subseteq \mathbb{Z}^2$.
- `exists_swalk_of_threeFree`: self-contained projection of any 3-free word of length `n` over
  `Fin d` to a planar $S$-walk of `n` steps with `S ⊆ swalkBox n`, `S.card ≤ d`, distinct
  vertices, and no three collinear vertices.
- `swalk_projection`: quantitative finite planar walk bound deduced from `main_lower_bound`.

## Source correspondence

- Section 6 (`Lattice.tex`, lines 660–725):
  - Definition of $S$-walk (`Lattice.tex`, line 662): `IsSWalk`.
  - Step box (`eq:step-set-box`): `swalkBox`.
  - Projection argument (`Lattice.tex`, lines 689–725): `exists_swalk_of_threeFree`.
  - Theorem (`thm:swalk-projection`, `Lattice.tex`, lines 664–687): `swalk_projection`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_07906

/-! ### Planar $S$-walks and the step bounding box -/

/-- For a finite set `S : Finset (Fin 2 → ℤ)`, an `S`-walk of `n` steps is a sequence of `n + 1`
vertices in `ℤ²` whose successive increments belong to `S`. -/
def IsSWalk (S : Finset (Fin 2 → ℤ)) {n : ℕ} (Q : Fin (n + 1) → (Fin 2 → ℤ)) : Prop :=
  ∀ t : Fin n, Q t.succ - Q t.castSucc ∈ S

/-- Definitional expansion of `IsSWalk`. -/
theorem isSWalk_def (S : Finset (Fin 2 → ℤ)) {n : ℕ} (Q : Fin (n + 1) → (Fin 2 → ℤ)) :
    IsSWalk S Q ↔ ∀ t : Fin n, Q t.succ - Q t.castSucc ∈ S :=
  Iff.rfl

/-- The planar step bounding box `{1} × {1, ..., (n + 1)^3} ⊆ ℤ²`. -/
def swalkBox (n : ℕ) : Set (Fin 2 → ℤ) :=
  {s | s 0 = 1 ∧ 1 ≤ s 1 ∧ s 1 ≤ ((n + 1 : ℕ) : ℤ) ^ 3}

/-- Definitional expansion of `swalkBox`. -/
theorem swalkBox_def (n : ℕ) :
    swalkBox n = {s | s 0 = 1 ∧ 1 ≤ s 1 ∧ s 1 ≤ ((n + 1 : ℕ) : ℤ) ^ 3} :=
  rfl

@[simp, grind =]
theorem mem_swalkBox (n : ℕ) (s : Fin 2 → ℤ) :
    s ∈ swalkBox n ↔ s 0 = 1 ∧ 1 ≤ s 1 ∧ s 1 ≤ ((n + 1 : ℕ) : ℤ) ^ 3 :=
  Iff.rfl

/-! ### Projection of a 3-free word to a planar $S$-walk -/

private def obstructionVec {d : ℕ} (X : List (Fin d)) (i j k : ℕ) (c : Fin d) : ℤ :=
  ((k - j : ℕ) : ℤ) * (intervalCount X i j c : ℤ) -
    ((j - i : ℕ) : ℤ) * (intervalCount X j k c : ℤ)

private lemma exists_good_projection_weights {d n : ℕ} (hd : 0 < d) {X : List (Fin d)}
    (hlen : X.length = n) (hX : IsThreeFree X) :
    ∃ w : Fin d → Fin ((n + 1) ^ 3),
      ∀ i j k : Fin (n + 1), i < j → j < k →
        ∑ c : Fin d, obstructionVec X i.1 j.1 k.1 c * ((w c).1 + 1 : ℤ) ≠ 0 := by
  let K := (n + 1) ^ 3
  have hK : 0 < K := by positivity
  let badTriples : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter (fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2)
  have htriples_lt : badTriples.card < K := by
    have hssub : badTriples ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have h0 : ((0 : Fin (n + 1)), (0 : Fin (n + 1)), (0 : Fin (n + 1))) ∈ badTriples := by
        rw [heq]
        exact Finset.mem_univ _
      simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and] at h0
      exact lt_irrefl _ h0.1
    have hcard := Finset.card_lt_card hssub
    simpa [K, Fintype.card_prod, Fintype.card_fin, pow_three] using hcard
  let badWeights (p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
      Finset (Fin d → Fin K) :=
    Finset.univ.filter (fun w =>
      ∑ c : Fin d, obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c * ((w c).1 + 1 : ℤ) = 0)
  have hbad_card : ∀ p ∈ badTriples, (badWeights p).card ≤ K ^ (d - 1) := by
    intro p hp
    simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hij, hjk⟩
    have hij' : p.1.1 < p.2.1.1 := hij
    have hjk' : p.2.1.1 < p.2.2.1 := hjk
    have hk_le : p.2.2.1 ≤ X.length := by
      rw [hlen]
      exact Nat.le_of_lt_succ p.2.2.2
    have hnotbad := hX p.1.1 p.2.1.1 p.2.2.1
    rw [isBadPair_def] at hnotbad
    simp only [hij', hjk', hk_le, true_and, not_forall] at hnotbad
    rcases hnotbad with ⟨c₀, hc₀⟩
    have hc₀_ne : obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c₀ ≠ 0 := by
      intro heq
      apply hc₀
      have hz : ((p.2.2.1 - p.2.1.1 : ℕ) : ℤ) * (intervalCount X p.1.1 p.2.1.1 c₀ : ℤ) =
          ((p.2.1.1 - p.1.1 : ℕ) : ℤ) * (intervalCount X p.2.1.1 p.2.2.1 c₀ : ℤ) := by
        dsimp only [obstructionVec] at heq
        omega
      exact Nat.cast_injective (R := ℤ) (by push_cast; exact hz)
    let proj : (Fin d → Fin K) → ({c : Fin d // c ≠ c₀} → Fin K) := fun w c => w c.1
    have hinj : Set.InjOn proj (badWeights p) := by
      intro w₁ hw₁ w₂ hw₂ hproj
      simp only [Finset.mem_coe, badWeights, Finset.mem_filter, Finset.mem_univ, true_and]
        at hw₁ hw₂
      have hother : ∀ c ≠ c₀, w₁ c = w₂ c := fun c hc => congrFun hproj ⟨c, hc⟩
      have hsplit : ∀ w : Fin d → Fin K,
          ∑ c : Fin d, obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c * ((w c).1 + 1 : ℤ) =
            obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c₀ * ((w c₀).1 + 1 : ℤ) +
              ∑ c ∈ Finset.univ.erase c₀,
                obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c * ((w c).1 + 1 : ℤ) :=
        fun w => (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)).symm
      have hrest :
          ∑ c ∈ Finset.univ.erase c₀,
              obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c * ((w₁ c).1 + 1 : ℤ) =
            ∑ c ∈ Finset.univ.erase c₀,
              obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c * ((w₂ c).1 + 1 : ℤ) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hother c (Finset.mem_erase.mp hc).1]
      rw [hsplit w₁] at hw₁
      rw [hsplit w₂] at hw₂
      have hmul_eq :
          obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c₀ * ((w₁ c₀).1 + 1 : ℤ) =
            obstructionVec X p.1.1 p.2.1.1 p.2.2.1 c₀ * ((w₂ c₀).1 + 1 : ℤ) := by
        linarith
      have hc₀_val : ((w₁ c₀).1 + 1 : ℤ) = ((w₂ c₀).1 + 1 : ℤ) :=
        mul_left_cancel₀ hc₀_ne hmul_eq
      have hc₀_eq : w₁ c₀ = w₂ c₀ := Fin.ext (by omega)
      funext c
      by_cases hc : c = c₀
      · subst hc; exact hc₀_eq
      · exact hother c hc
    have hcard_le := Finset.card_le_card_of_injOn proj
      (fun _ _ => Finset.mem_univ _) hinj
    have hcard_target :
        (Finset.univ : Finset ({c : Fin d // c ≠ c₀} → Fin K)).card = K ^ (d - 1) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      change Fintype.card {c : Fin d // ¬ c = c₀} = d - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    exact hcard_le.trans_eq hcard_target
  let allBad : Finset (Fin d → Fin K) := badTriples.biUnion badWeights
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin d → Fin K)).card := by
    have h1 : allBad.card ≤ ∑ p ∈ badTriples, (badWeights p).card := Finset.card_biUnion_le
    have h2 : ∑ p ∈ badTriples, (badWeights p).card ≤ badTriples.card * K ^ (d - 1) := by
      calc
        ∑ p ∈ badTriples, (badWeights p).card
          ≤ ∑ _p ∈ badTriples, K ^ (d - 1) := Finset.sum_le_sum hbad_card
        _ = badTriples.card * K ^ (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : badTriples.card * K ^ (d - 1) < K * K ^ (d - 1) :=
      Nat.mul_lt_mul_of_pos_right htriples_lt (pow_pos hK (d - 1))
    have h4 : K * K ^ (d - 1) = K ^ d := by
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
      conv_rhs => rw [← hd_eq, pow_succ']
    have h5 : (Finset.univ : Finset (Fin d → Fin K)).card = K ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨w, fun i j k hij hjk => ?_⟩
  have hmem : (i, j, k) ∈ badTriples := by
    simp only [badTriples, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hij, hjk⟩
  intro hzero
  apply hw
  exact Finset.mem_biUnion.mpr ⟨(i, j, k), hmem, by
    simpa [badWeights] using hzero⟩

private lemma not_collinear_ordered_of_good_weights {d n : ℕ} {X : List (Fin d)}
    (w : Fin d → Fin ((n + 1) ^ 3))
    (Q : Fin (n + 1) → (Fin 2 → ℤ))
    (hQ0 : ∀ t : Fin (n + 1), Q t 0 = (t.1 : ℤ))
    (hQ1 : ∀ t : Fin (n + 1),
      Q t 1 = ∑ c : Fin d, (prefixCount X t.1 c : ℤ) * ((w c).1 + 1 : ℤ))
    {i j k : Fin (n + 1)} (hij : i < j) (hjk : j < k)
    (hw : ∑ c : Fin d, obstructionVec X i.1 j.1 k.1 c * ((w c).1 + 1 : ℤ) ≠ 0) :
    ¬ Collinear ℝ ({(fun idx => (Q i idx : ℝ)), (fun idx => (Q j idx : ℝ)),
      (fun idx => (Q k idx : ℝ))} : Set (Fin 2 → ℝ)) := by
  let rQ : Fin (n + 1) → (Fin 2 → ℝ) := fun t idx => (Q t idx : ℝ)
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert _ _)] at hcol
  rcases hcol with ⟨v, hv⟩
  rcases hv (rQ j) (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) with ⟨r₁, hr₁⟩
  rcases hv (rQ k)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) with ⟨r₂, hr₂⟩
  have hj_sub : rQ j - rQ i = r₁ • v := by
    rw [hr₁, vadd_eq_add, add_sub_cancel_right]
  have hk_sub : rQ k - rQ i = r₂ • v := by
    rw [hr₂, vadd_eq_add, add_sub_cancel_right]
  have hkj_sub : rQ k - rQ j = (r₂ - r₁) • v := by
    rw [sub_smul, ← hk_sub, ← hj_sub]
    abel
  have h0_ji : rQ j 0 - rQ i 0 = ((j.1 - i.1 : ℕ) : ℝ) := by
    simp only [rQ, hQ0, Int.cast_natCast]
    rw [Nat.cast_sub hij.le]
  have h0_kj : rQ k 0 - rQ j 0 = ((k.1 - j.1 : ℕ) : ℝ) := by
    simp only [rQ, hQ0, Int.cast_natCast]
    rw [Nat.cast_sub hjk.le]
  have h0_ji_v : ((j.1 - i.1 : ℕ) : ℝ) = r₁ * v 0 := by
    rw [← h0_ji]
    exact congrFun hj_sub 0
  have h0_kj_v : ((k.1 - j.1 : ℕ) : ℝ) = (r₂ - r₁) * v 0 := by
    rw [← h0_kj]
    exact congrFun hkj_sub 0
  have h1_ji_v : rQ j 1 - rQ i 1 = r₁ * v 1 := congrFun hj_sub 1
  have h1_kj_v : rQ k 1 - rQ j 1 = (r₂ - r₁) * v 1 := congrFun hkj_sub 1
  have hdet0 : ((k.1 - j.1 : ℕ) : ℝ) * (rQ j 1 - rQ i 1) -
      ((j.1 - i.1 : ℕ) : ℝ) * (rQ k 1 - rQ j 1) = 0 := by
    rw [h0_ji_v, h0_kj_v, h1_ji_v, h1_kj_v]
    ring
  have h1_ji : rQ j 1 - rQ i 1 =
      ∑ c : Fin d, (intervalCount X i.1 j.1 c : ℝ) * ((w c).1 + 1 : ℝ) := by
    simp only [rQ, hQ1]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalCount_eq_prefixCount_sub X hij.le c]
    have hle : prefixCount X i.1 c ≤ prefixCount X j.1 c := by
      have := prefixCount_add_intervalCount X hij.le c
      omega
    push_cast [hle]
    ring
  have h1_kj : rQ k 1 - rQ j 1 =
      ∑ c : Fin d, (intervalCount X j.1 k.1 c : ℝ) * ((w c).1 + 1 : ℝ) := by
    simp only [rQ, hQ1]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalCount_eq_prefixCount_sub X hjk.le c]
    have hle : prefixCount X j.1 c ≤ prefixCount X k.1 c := by
      have := prefixCount_add_intervalCount X hjk.le c
      omega
    push_cast [hle]
    ring
  have hdet_int :
      ((∑ c : Fin d, obstructionVec X i.1 j.1 k.1 c * ((w c).1 + 1 : ℤ) : ℤ) : ℝ) =
        ((k.1 - j.1 : ℕ) : ℝ) * (rQ j 1 - rQ i 1) -
          ((j.1 - i.1 : ℕ) : ℝ) * (rQ k 1 - rQ j 1) := by
    rw [h1_ji, h1_kj, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    push_cast [obstructionVec]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hsum_zero :
      ((∑ c : Fin d, obstructionVec X i.1 j.1 k.1 c * ((w c).1 + 1 : ℤ) : ℤ) : ℝ) =
        ((0 : ℤ) : ℝ) := by
    rw [hdet_int, hdet0, Int.cast_zero]
  exact hw (Int.cast_injective hsum_zero)

/-- Projection of a 3-free word of length `n` over `Fin d` to a planar `S`-walk of `n` steps
with `S ⊆ {1} × {1, ..., (n + 1)^3}`, `S.card ≤ d`, distinct vertices, and no collinear
triple. -/
theorem exists_swalk_of_threeFree {d n : ℕ} {X : List (Fin d)}
    (hlen : X.length = n) (hX : IsThreeFree X) :
    ∃ (S : Finset (Fin 2 → ℤ)) (Q : Fin (n + 1) → (Fin 2 → ℤ)),
      (S : Set (Fin 2 → ℤ)) ⊆ swalkBox n ∧ S.card ≤ d ∧ IsSWalk S Q ∧
        Function.Injective Q ∧ HasNoCollinearTriple (Set.range fun t i => (Q t i : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hn : n = 0 := by
      cases X with
      | nil => simpa using hlen.symm
      | cons a _ => exact Fin.elim0 a
    subst hn
    refine ⟨∅, fun _ => 0, by simp, by simp, fun t => Fin.elim0 t, ?_, ?_⟩
    · intro a b _; exact Fin.ext (by omega)
    · intro a b c ha hb _ hab _ _
      rcases ha with ⟨ta, rfl⟩
      rcases hb with ⟨tb, rfl⟩
      have htab : ta = tb := Fin.ext (by omega)
      exact False.elim (hab (by subst htab; rfl))
  · obtain ⟨w, hw⟩ := exists_good_projection_weights hd hlen hX
    let stepVec (c : Fin d) : Fin 2 → ℤ :=
      fun idx => if idx = 0 then 1 else ((w c).1 + 1 : ℤ)
    let S : Finset (Fin 2 → ℤ) := Finset.univ.image stepVec
    let Q : Fin (n + 1) → (Fin 2 → ℤ) :=
      fun t idx =>
        if idx = 0 then (t.1 : ℤ)
        else ∑ c : Fin d, (prefixCount X t.1 c : ℤ) * ((w c).1 + 1 : ℤ)
    refine ⟨S, Q, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at hs
      rcases hs with ⟨c, rfl⟩
      rw [mem_swalkBox]
      refine ⟨by simp [stepVec], ?_, ?_⟩
      · simp only [stepVec, Fin.isValue, one_ne_zero, ↓reduceIte]
        have hw0 : (0 : ℤ) ≤ ((w c).1 : ℤ) := Int.natCast_nonneg _
        omega
      · simp only [stepVec, Fin.isValue, one_ne_zero, ↓reduceIte]
        have hw_lt : (w c).1 + 1 ≤ (n + 1) ^ 3 := (w c).2
        exact_mod_cast hw_lt
    · exact (Finset.card_image_le).trans (by simp)
    · intro t
      let c₀ : Fin d := X[t.1]'(by rw [hlen]; exact t.2)
      have hstep : Q t.succ - Q t.castSucc = stepVec c₀ := by
        ext idx
        have hidx : idx = 0 ∨ idx = 1 := by omega
        rcases hidx with rfl | rfl
        · simp only [Pi.sub_apply, Q, stepVec, ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
          omega
        · simp only [Pi.sub_apply, Q, stepVec, Fin.isValue, one_ne_zero, ↓reduceIte,
            Fin.val_succ, Fin.val_castSucc]
          rw [← Finset.sum_sub_distrib]
          have htake : X.take (t.1 + 1) = X.take t.1 ++ [c₀] :=
            (List.take_concat_get' X t.1 (by rw [hlen]; exact t.2)).symm
          have hterm : ∀ c : Fin d,
              ((prefixCount X (t.1 + 1) c : ℤ) * ((w c).1 + 1 : ℤ) -
                (prefixCount X t.1 c : ℤ) * ((w c).1 + 1 : ℤ)) =
                if c = c₀ then ((w c₀).1 + 1 : ℤ) else 0 := by
            intro c
            simp only [prefixCount_def, htake, List.count_append, List.count_cons, List.count_nil]
            by_cases hc : c = c₀
            · subst hc; simp; ring
            · have hne : (c₀ == c) = false := beq_false_of_ne (Ne.symm hc)
              simp [hc, hne]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hstep]
      exact Finset.mem_image_of_mem stepVec (Finset.mem_univ c₀)
    · intro t₁ t₂ h
      have h0 := congrFun h 0
      simp only [Q, ↓reduceIte] at h0
      exact Fin.ext (by omega)
    · have hQ0 : ∀ t : Fin (n + 1), Q t 0 = (t.1 : ℤ) := fun t => by simp [Q]
      have hQ1 : ∀ t : Fin (n + 1),
          Q t 1 = ∑ c : Fin d, (prefixCount X t.1 c : ℤ) * ((w c).1 + 1 : ℤ) :=
        fun t => by simp [Q]
      have check_ord : ∀ ⦃u v z : Fin (n + 1)⦄, u < v → v < z →
          Collinear ℝ ({(fun idx => (Q u idx : ℝ)), (fun idx => (Q v idx : ℝ)),
            (fun idx => (Q z idx : ℝ))} : Set (Fin 2 → ℝ)) → False :=
        fun u v z huv hvz hcol =>
          not_collinear_ordered_of_good_weights w Q hQ0 hQ1 huv hvz (hw u v z huv hvz) hcol
      intro a b c ha hb hc hab hbc hac hcol
      rcases ha with ⟨ta, rfl⟩
      rcases hb with ⟨tb, rfl⟩
      rcases hc with ⟨tc, rfl⟩
      have htab : ta ≠ tb := fun h => hab (by subst h; rfl)
      have htbc : tb ≠ tc := fun h => hbc (by subst h; rfl)
      have htac : ta ≠ tc := fun h => hac (by subst h; rfl)
      rcases lt_or_gt_of_ne htab with h1 | h1
      · rcases lt_or_gt_of_ne htac with h3 | h3
        · rcases lt_or_gt_of_ne htbc with h2 | h2
          · exact check_ord h1 h2 hcol
          · have hs : ({(fun idx => (Q ta idx : ℝ)), (fun idx => (Q tb idx : ℝ)),
                (fun idx => (Q tc idx : ℝ))} : Set (Fin 2 → ℝ)) =
                {(fun idx => (Q ta idx : ℝ)), (fun idx => (Q tc idx : ℝ)),
                  (fun idx => (Q tb idx : ℝ))} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact check_ord h3 h2 (hs ▸ hcol)
        · have hs : ({(fun idx => (Q ta idx : ℝ)), (fun idx => (Q tb idx : ℝ)),
              (fun idx => (Q tc idx : ℝ))} : Set (Fin 2 → ℝ)) =
              {(fun idx => (Q tc idx : ℝ)), (fun idx => (Q ta idx : ℝ)),
                (fun idx => (Q tb idx : ℝ))} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact check_ord h3 h1 (hs ▸ hcol)
      · rcases lt_or_gt_of_ne htbc with h2 | h2
        · rcases lt_or_gt_of_ne htac with h3 | h3
          · have hs : ({(fun idx => (Q ta idx : ℝ)), (fun idx => (Q tb idx : ℝ)),
                (fun idx => (Q tc idx : ℝ))} : Set (Fin 2 → ℝ)) =
                {(fun idx => (Q tb idx : ℝ)), (fun idx => (Q ta idx : ℝ)),
                  (fun idx => (Q tc idx : ℝ))} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact check_ord h1 h3 (hs ▸ hcol)
          · have hs : ({(fun idx => (Q ta idx : ℝ)), (fun idx => (Q tb idx : ℝ)),
                (fun idx => (Q tc idx : ℝ))} : Set (Fin 2 → ℝ)) =
                {(fun idx => (Q tb idx : ℝ)), (fun idx => (Q tc idx : ℝ)),
                  (fun idx => (Q ta idx : ℝ))} := by
              ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            exact check_ord h2 h3 (hs ▸ hcol)
        · have hs : ({(fun idx => (Q ta idx : ℝ)), (fun idx => (Q tb idx : ℝ)),
              (fun idx => (Q tc idx : ℝ))} : Set (Fin 2 → ℝ)) =
              {(fun idx => (Q tc idx : ℝ)), (fun idx => (Q tb idx : ℝ)),
                (fun idx => (Q ta idx : ℝ))} := by
            ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          exact check_ord h2 h1 (hs ▸ hcol)

/-! ### Finite planar walks from the main lower bound on $L(d)$ -/

private lemma swalk_projection_of_lower_bound
    (hmain : ∃ C₀ : ℝ, ∃ D₀ : ℕ, ∀ d ≥ D₀,
      (((2 / 5 : ℝ) * (d : ℝ) - C₀ : ℝ) : EReal) ≤
        log2Log2ENat (maxThreeFreePathLength d)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (S : Finset (Fin 2 → ℤ)) (Q : Fin (n + 1) → (Fin 2 → ℤ)),
        (S : Set (Fin 2 → ℤ)) ⊆ swalkBox n ∧
          (S.card : ℝ) ≤ (5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 n) + C ∧
          IsSWalk S Q ∧ Function.Injective Q ∧
          HasNoCollinearTriple (Set.range fun t i => (Q t i : ℝ)) := by
  rcases hmain with ⟨C₀, D₀, hbound⟩
  let C₁ : ℝ := max C₀ 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hC₀_le : C₀ ≤ C₁ := le_max_left C₀ 1
  refine ⟨(5 / 2 : ℝ) * C₁ + 1, by linarith, max 4 (2 ^ (2 ^ D₀)), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 (2 ^ (2 ^ D₀))).trans hn
  have hn_pow : 2 ^ (2 ^ D₀) ≤ n := (le_max_right 4 (2 ^ (2 ^ D₀))).trans hn
  have h4nR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hpowR : ((2 : ℝ) ^ (2 ^ D₀)) ≤ (n : ℝ) := by exact_mod_cast hn_pow
  have hlog2_4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have h2_le_logn : 2 ≤ Real.logb 2 (n : ℝ) := by
    conv_lhs => rw [← hlog2_4]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h4nR
  have h1_le_loglogn : 1 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2_le_logn
  have hD₀_le_loglogn : (D₀ : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hlog_pow1 : ((2 ^ D₀ : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h1 : Real.logb 2 ((2 : ℝ) ^ (2 ^ D₀)) = ((2 ^ D₀ : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      rw [← h1]
      exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpowR
    have h2 : Real.logb 2 ((2 : ℝ) ^ D₀) = (D₀ : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← h2]
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
      (by exact_mod_cast hlog_pow1)
  let x : ℝ := (5 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 (n : ℝ)) + C₁)
  have hx_nonneg : 0 ≤ x := by dsimp [x]; linarith
  let d : ℕ := Nat.ceil x
  have hd_ge : D₀ ≤ d := by
    have hDx : (D₀ : ℝ) ≤ x := by dsimp [x]; nlinarith
    exact Nat.cast_le.mp (hDx.trans (Nat.le_ceil x))
  have hmain_d := hbound d hd_ge
  have hloglog_le_main :
      ((Real.logb 2 (Real.logb 2 (n : ℝ)) : ℝ) : EReal) ≤
        log2Log2ENat (maxThreeFreePathLength d) := by
    have h1 : Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (2 / 5 : ℝ) * (d : ℝ) - C₀ := by
      have hceil := Nat.le_ceil x
      dsimp only [d]
      dsimp only [x] at hceil
      linarith
    exact (EReal.coe_le_coe h1).trans hmain_d
  have hn_le_L : (n : ENat) ≤ maxThreeFreePathLength d := by
    cases hm : maxThreeFreePathLength d with
    | top => simp
    | coe m =>
      rw [hm, log2Log2ENat_natCast, EReal.coe_le_coe_iff] at hloglog_le_main
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm01 : m = 0 ∨ m = 1 := by omega
        rcases hm01 with rfl | rfl <;> simp at hloglog_le_main <;> linarith
      have hm1R : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hlogm_pos : 0 < Real.logb 2 (m : ℝ) := Real.logb_pos (by norm_num) hm1R
      have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
      have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (m : ℝ) :=
        (Real.logb_le_logb (by norm_num) hlogn_pos hlogm_pos).mp hloglog_le_main
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hnmR : (n : ℝ) ≤ (m : ℝ) :=
        (Real.logb_le_logb (by norm_num) hn_pos hm_pos).mp hlog_le
      exact ENat.natCast_le_natCast.mpr (Nat.cast_le.mp hnmR)
  obtain ⟨X, hlen, hX⟩ := exists_threeFree_of_natCast_le_maxThreeFreePathLength hn_le_L
  obtain ⟨S, Q, hSbox, hScard, hwalk, hinj, hncol⟩ := exists_swalk_of_threeFree hlen hX
  refine ⟨S, Q, hSbox, ?_, hwalk, hinj, hncol⟩
  have hd_lt : (d : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have hScardR : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hScard
  dsimp only [x] at hd_lt
  linarith

/-- **Finite planar walks with a small step set**: there exist an absolute constant `C > 0` and
`N₀ : ℕ` such that for every `n ≥ N₀`, there are a finite set
`S ⊆ {1} × {1, ..., (n + 1)^3} ⊆ ℤ²` with `|S| ≤ (5 / 2) * log₂ (log₂ n) + C` and an `S`-walk
of `n` steps whose vertices are distinct and contain no three collinear points. -/
theorem swalk_projection :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (S : Finset (Fin 2 → ℤ)) (Q : Fin (n + 1) → (Fin 2 → ℤ)),
        (S : Set (Fin 2 → ℤ)) ⊆ swalkBox n ∧
          (S.card : ℝ) ≤ (5 / 2 : ℝ) * Real.logb 2 (Real.logb 2 n) + C ∧
          IsSWalk S Q ∧ Function.Injective Q ∧
          HasNoCollinearTriple (Set.range fun t i => (Q t i : ℝ)) := by
  obtain ⟨C₀, _, D₀, h⟩ := main_lower_bound
  exact swalk_projection_of_lower_bound ⟨C₀, D₀, h⟩

end Papers.arxiv_2608_07906
