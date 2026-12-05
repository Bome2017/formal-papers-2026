module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Thi Thu Hien, Thanh Vu, "Associated
   primes of powers of closed neighborhood ideals and diameters of graphs", arXiv:2604.23428,
   https://arxiv.org/abs/2604.23428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.ClosedNeighborhood
public import Mathlib.Algebra.MvPolynomial.Rename
public import Papers.arxiv_2604_23428.Defs
public import Papers.arxiv_2604_23428.ExtremalGraphs

import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Monomial Colon Criterion and Extremal Chain Graphs `G_t` (`arXiv:2604.23428`)

Formalizes the monomial-colon criterion for `MvPolynomial.idealOfVars V k` to be an associated
prime of `MvPolynomial V k ⧸ J ^ t` for a squarefree monomial ideal `J`, together with the
associated-prime witness and copy-sum separation properties of the extremal chain graphs
`extremeGraph t` (`G_t`) from *Associated primes of powers of closed neighborhood ideals and
diameters of graphs* (`arXiv:2604.23428`, Ha Thi Thu Hien and Thanh Vu), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Monomial colon criterion for `MvPolynomial.idealOfVars V k ∈ associatedPrimes _ (_ ⧸ J ^ t)`.
- Extremal chain graphs `extremeGraph t` (`G_t`): exact diameter `7 * t - 1` and membership of
  `idealOfVars` in `associatedPrimes _ (_ ⧸ NI(G_t)^(t+1))` for `t ≥ 1`.
- Strict inequality between `NI(G_t)` and the sum of the `t` copy ideals for `t ≥ 2`.

## Main declarations

Inside `namespace Papers.arxiv_2604_23428`:

- `closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff`
- `idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal`
- `closedNeighborhoodIdeal_extremeGraph_ne_iSup_copies`

## Source correspondence

- `asspowersneighborhoodideals.tex` (`arXiv:2604.23428`), Section 2:
  - `\label{lem_quotient}`: `closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff`.
  - `\label{lem_extreme_graph}`:
    `idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal`.
  - Remark on sum of copy ideals (L451--453):
    `closedNeighborhoodIdeal_extremeGraph_ne_iSup_copies`.

## Formalization notes

In `asspowersneighborhoodideals.tex`, `\label{lem_quotient}` states `J : f = \mm` instead of
`J^t : f = \mm`; here `closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff` uses
`(J ^ t).colon`. See `Papers/arxiv_2604_23428/README.md` for further formalization notes.
-/

public section

namespace Papers.arxiv_2604_23428

open SimpleGraph

/-! ### 1. Monomial Colon Criterion for Powers of Squarefree Monomial Ideals -/

section QuotCriterion

/-- Over a field `k` and finite variable type `V`, the homogeneous maximal ideal
`MvPolynomial.idealOfVars V k` is an associated prime of `MvPolynomial V k ⧸ J ^ t` for a
squarefree monomial ideal `J` if and only if there exists an exponent `α : V →₀ ℕ` with
`α v < t` for all `v : V` such that `(J ^ t).colon {MvPolynomial.monomial α 1}` equals
`MvPolynomial.idealOfVars V k`. -/
theorem closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff
    {V k : Type*} [Field k] [Finite V] {J : Ideal (MvPolynomial V k)}
    (hJ : MvPolynomial.IsSquarefreeMonomialIdeal J) (t : ℕ) :
    MvPolynomial.idealOfVars V k ∈
        associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ J ^ t) ↔
      ∃ α : V →₀ ℕ, (∀ v : V, α v < t) ∧
        (J ^ t).colon ({MvPolynomial.monomial α (1 : k)} : Set (MvPolynomial V k)) =
          MvPolynomial.idealOfVars V k := by
  simpa [MvPolynomial.coordVarIdeal_univ] using
    hJ.isAssociatedPrime_coordVarIdeal_pow_iff t (Set.univ : Set V)

end QuotCriterion

/-! ### 2. Extremal Graphs `G_t` and Copy-Sum Separation -/

section ExtremeGraphAssoc

private def extremeUnitNbrB (c w : Fin 12) : Bool :=
  match c.val with
  | 0 => w.val == 0 || w.val == 1
  | 1 => w.val == 0 || w.val == 1 || w.val == 2 || w.val == 4
  | 2 => w.val == 1 || w.val == 2 || w.val == 3 || w.val == 7
  | 3 => w.val == 2 || w.val == 3 || w.val == 5 || w.val == 9
  | 4 => w.val == 1 || w.val == 4 || w.val == 5 || w.val == 8
  | 5 => w.val == 3 || w.val == 4 || w.val == 5 || w.val == 6
  | 6 => w.val == 5 || w.val == 6 || w.val == 7 || w.val == 10
  | 7 => w.val == 2 || w.val == 6 || w.val == 7 || w.val == 8
  | 8 => w.val == 4 || w.val == 7 || w.val == 8 || w.val == 9
  | 9 => w.val == 3 || w.val == 8 || w.val == 9 || w.val == 10
  | 10 => w.val == 6 || w.val == 9 || w.val == 10 || w.val == 11
  | 11 => w.val == 10 || w.val == 11
  | _ => false

private lemma mem_extremeUnitNbrB (c w : Fin 12) :
    (w = c ∨ extremeUnitGraph.Adj c w) ↔ extremeUnitNbrB c w = true := by
  fin_cases c <;> fin_cases w <;> decide

private def extremeUnitPair (j : Fin 12) : Fin 12 × Fin 12 :=
  match j.val with
  | 0 => (1, 9) | 1 => (2, 4) | 2 => (3, 7) | 3 => (2, 9) | 4 => (5, 8) | 5 => (4, 6)
  | 6 => (5, 7) | 7 => (6, 8) | 8 => (4, 7) | 9 => (3, 8) | 10 => (6, 9) | 11 => (2, 10)
  | _ => (1, 9)

private lemma extremeUnit_core_of_closedNeighborSet_subset (c : Fin 12)
    (hc : ∀ w : Fin 12, (w = c ∨ extremeUnitGraph.Adj c w) → 1 ≤ w.val ∧ w.val ≤ 10) :
    2 ≤ c.val ∧ c.val ≤ 9 := by
  have hall : ∀ c : Fin 12,
      (∀ w : Fin 12, extremeUnitNbrB c w = true → 1 ≤ w.val ∧ w.val ≤ 10) →
        2 ≤ c.val ∧ c.val ≤ 9 := by decide
  exact hall c fun w hw ↦ hc w ((mem_extremeUnitNbrB c w).mpr hw)

private lemma extremeUnit_closedNeighborSet_inter_of_mid (c₁ c₂ : Fin 12)
    (h1 : 2 ≤ c₁.val ∧ c₁.val ≤ 9) (h2 : 2 ≤ c₂.val ∧ c₂.val ≤ 9) :
    ∃ w : Fin 12,
      (w = c₁ ∨ extremeUnitGraph.Adj c₁ w) ∧ (w = c₂ ∨ extremeUnitGraph.Adj c₂ w) := by
  have hall : ∀ c₁ c₂ : Fin 12, (2 ≤ c₁.val ∧ c₁.val ≤ 9) → (2 ≤ c₂.val ∧ c₂.val ≤ 9) →
      (List.finRange 12).any (fun w ↦ extremeUnitNbrB c₁ w && extremeUnitNbrB c₂ w) = true := by
    decide
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp (hall c₁ c₂ h1 h2)
  obtain ⟨hw1, hw2⟩ := Bool.and_eq_true_iff.mp hw
  exact ⟨w, (mem_extremeUnitNbrB c₁ w).mpr hw1, (mem_extremeUnitNbrB c₂ w).mpr hw2⟩

private lemma extremeUnitPair_interior (j : Fin 12) :
    (extremeUnitPair j).1 ≠ 0 ∧ (extremeUnitPair j).1 ≠ 11 ∧
      (extremeUnitPair j).2 ≠ 0 ∧ (extremeUnitPair j).2 ≠ 11 := by
  have hall : ∀ j : Fin 12, (extremeUnitPair j).1 ≠ 0 ∧ (extremeUnitPair j).1 ≠ 11 ∧
      (extremeUnitPair j).2 ≠ 0 ∧ (extremeUnitPair j).2 ≠ 11 := by decide
  exact hall j

private lemma extremeUnitPair_cover (c w : Fin 12) :
    (if w = (extremeUnitPair c).1 ∨ extremeUnitGraph.Adj (extremeUnitPair c).1 w
        then 1 else 0) +
      (if w = (extremeUnitPair c).2 ∨ extremeUnitGraph.Adj (extremeUnitPair c).2 w
        then 1 else 0) ≤
      (if w = c then 1 else 0) + (if 1 ≤ w.val ∧ w.val ≤ 10 then 1 else 0) := by
  have hall : ∀ c w : Fin 12,
      (if extremeUnitNbrB (extremeUnitPair c).1 w = true then 1 else 0) +
        (if extremeUnitNbrB (extremeUnitPair c).2 w = true then 1 else 0) ≤
        (if w = c then 1 else 0) + (if 1 ≤ w.val ∧ w.val ≤ 10 then 1 else 0) := by decide
  rw [if_congr (mem_extremeUnitNbrB (extremeUnitPair c).1 w) rfl rfl,
    if_congr (mem_extremeUnitNbrB (extremeUnitPair c).2 w) rfl rfl]
  exact hall c w

private lemma extremeUnit_five_cover (w : Fin 12)
    (hw : w = 5 ∨ extremeUnitGraph.Adj 5 w) : 1 ≤ w.val ∧ w.val ≤ 10 := by
  have hall : ∀ w : Fin 12, extremeUnitNbrB 5 w = true → 1 ≤ w.val ∧ w.val ≤ 10 := by decide
  exact hall w ((mem_extremeUnitNbrB 5 w).mp hw)

private lemma mem_closedNeighborSet_extremeGraph_of_interior {t : ℕ} {i : Fin t} {c : Fin 12}
    (hc0 : c ≠ 0) (hc11 : c ≠ 11) (w : Fin t × Fin 12) :
    w ∈ (extremeGraph t).closedNeighborSet (i, c) ↔
      w.1 = i ∧ (w.2 = c ∨ extremeUnitGraph.Adj c w.2) := by
  rw [mem_closedNeighborSet, extremeGraph_adj_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hw1, hw2⟩ ↦ ?_⟩
  · rcases h with rfl | ⟨h1, h2⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨h1.symm, Or.inr h2⟩
    · exact False.elim (hc11 h2)
    · exact False.elim (hc0 h3)
  · rcases hw2 with hw2 | hw2
    · exact Or.inl (Prod.ext hw1 hw2)
    · exact Or.inr (Or.inl ⟨hw1.symm, hw2⟩)

private lemma closedNeighborSet_indicator_eq_ite {V : Type*} [Finite V] (G : SimpleGraph V)
    (v w : V) [Decidable (w ∈ G.closedNeighborSet v)] :
    (((G.closedNeighborSet v).toFinite.toFinset).sum fun z ↦ Finsupp.single z (1 : ℕ)) w =
      if w ∈ G.closedNeighborSet v then 1 else 0 := by
  classical
  rw [Finset.sum_apply']
  by_cases hw : w ∈ G.closedNeighborSet v
  · have hmem : w ∈ (G.closedNeighborSet v).toFinite.toFinset :=
      (Set.Finite.mem_toFinset _).mpr hw
    rw [Finset.sum_eq_single w (fun z _ hzw ↦ Finsupp.single_eq_of_ne hzw.symm)
      (fun hnot ↦ False.elim (hnot hmem)), Finsupp.single_eq_same, ite_eq_left hw]
  · rw [Finset.sum_eq_zero fun z hz ↦ Finsupp.single_eq_of_ne fun hwz : w = z ↦
      hw (hwz ▸ (Set.Finite.mem_toFinset _).mp hz), ite_eq_right hw]

/-- For every `t ≥ 1` and every field `k`, the extremal chain graph `extremeGraph t` has
diameter `7 * t - 1`, and the homogeneous maximal ideal `MvPolynomial.idealOfVars` is an
associated prime of `MvPolynomial _ k ⧸ (extremeGraph t).closedNeighborhoodIdeal k ^ (t + 1)`. -/
theorem idealOfVars_mem_associatedPrimes_extremeGraph_closedNeighborhoodIdeal
    (k : Type*) [Field k] {t : ℕ} (ht : 1 ≤ t) :
    (extremeGraph t).diam = 7 * t - 1 ∧
      MvPolynomial.idealOfVars (Fin t × Fin 12) k ∈
        associatedPrimes (MvPolynomial (Fin t × Fin 12) k)
          (MvPolynomial (Fin t × Fin 12) k ⧸
            (extremeGraph t).closedNeighborhoodIdeal k ^ (t + 1)) := by
  classical
  refine ⟨extremeGraph_diam ht, ?_⟩
  let G := extremeGraph t
  let J := G.closedNeighborhoodIdeal k
  have hJ_sqf : MvPolynomial.IsSquarefreeMonomialIdeal J :=
    G.isSquarefreeMonomialIdeal_closedNeighborhoodIdeal k
  rw [closedNeighborhood_idealOfVars_mem_associatedPrimes_pow_iff hJ_sqf (t + 1)]
  let U : Finset (Fin t × Fin 12) :=
    Finset.univ.filter fun w : Fin t × Fin 12 ↦ 1 ≤ w.2.val ∧ w.2.val ≤ 10
  let α : (Fin t × Fin 12) →₀ ℕ := U.sum fun w ↦ Finsupp.single w 1
  have hα_apply (w : Fin t × Fin 12) :
      α w = if 1 ≤ w.2.val ∧ w.2.val ≤ 10 then 1 else 0 := by
    rw [Finset.sum_apply']
    by_cases hw : 1 ≤ w.2.val ∧ w.2.val ≤ 10
    · have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
      rw [Finset.sum_eq_single w (fun z _ hzw ↦ Finsupp.single_eq_of_ne hzw.symm)
        (fun hnot ↦ False.elim (hnot hwU)), Finsupp.single_eq_same, ite_eq_left hw]
    · rw [Finset.sum_eq_zero fun z hz ↦ Finsupp.single_eq_of_ne fun hwz : w = z ↦
        hw (hwz ▸ (Finset.mem_filter.mp hz).2), ite_eq_right hw]
  refine ⟨α, fun w ↦ by rw [hα_apply]; split_ifs <;> omega, ?_⟩
  rw [SimpleGraph.colon_singleton_monomial_eq_idealOfVars_iff (hJ_sqf.isMonomialIdeal.pow (t + 1))]
  refine ⟨?_, ?_⟩
  · intro hmem
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      hJ_sqf.isMonomialIdeal.mem_monomialUpperSet_pow_iff] at hmem
    obtain ⟨f, hf, hfle⟩ := hmem
    have hex (j : Fin (t + 1)) : ∃ v_j : Fin t × Fin 12,
        ∀ w ∈ G.closedNeighborSet v_j, 1 ≤ f j w :=
      mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mp (hf j)
    choose v hv using hex
    have hv_mid (j : Fin (t + 1)) : 2 ≤ (v j).2.val ∧ (v j).2.val ≤ 9 := by
      have hv_sub : ∀ w ∈ G.closedNeighborSet (v j), 1 ≤ w.2.val ∧ w.2.val ≤ 10 := by
        intro w hw
        have h1 : 1 ≤ f j w := hv j w hw
        have hsum : (∑ i, f i) w = ∑ i, f i w := by rw [Finset.sum_apply']
        have h2 : f j w ≤ (∑ i, f i) w := hsum ▸ Finset.single_le_sum
          (f := fun i ↦ f i w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have h3 := (h2.trans (hfle w)).trans_eq (hα_apply w)
        split_ifs at h3 with hc <;> [exact hc; omega]
      have hv_self := hv_sub (v j) (G.self_mem_closedNeighborSet (v j))
      have hc0 : (v j).2 ≠ 0 := by intro h; rw [h] at hv_self; omega
      have hc11 : (v j).2 ≠ 11 := by intro h; rw [h] at hv_self; omega
      exact extremeUnit_core_of_closedNeighborSet_subset (v j).2 fun w hw ↦ hv_sub ((v j).1, w)
        ((mem_closedNeighborSet_extremeGraph_of_interior hc0 hc11 ((v j).1, w)).mpr ⟨rfl, hw⟩)
    obtain ⟨j₁, j₂, hjne, hjeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (t + 1) ↦ (v j).1) (by simp)
    obtain ⟨w₀, hw₁, hw₂⟩ :=
      extremeUnit_closedNeighborSet_inter_of_mid (v j₁).2 (v j₂).2 (hv_mid j₁) (hv_mid j₂)
    have hv1_0 : (v j₁).2 ≠ 0 := by have := hv_mid j₁; intro h; rw [h] at this; omega
    have hv1_11 : (v j₁).2 ≠ 11 := by have := hv_mid j₁; intro h; rw [h] at this; omega
    have hv2_0 : (v j₂).2 ≠ 0 := by have := hv_mid j₂; intro h; rw [h] at this; omega
    have hv2_11 : (v j₂).2 ≠ 11 := by have := hv_mid j₂; intro h; rw [h] at this; omega
    let z₀ : Fin t × Fin 12 := ((v j₁).1, w₀)
    have hz1 := (mem_closedNeighborSet_extremeGraph_of_interior hv1_0 hv1_11 z₀).mpr ⟨rfl, hw₁⟩
    have hz2 := (mem_closedNeighborSet_extremeGraph_of_interior hv2_0 hv2_11 z₀).mpr ⟨hjeq, hw₂⟩
    have hsum_ge : 2 ≤ (∑ j, f j) z₀ := by
      rw [Finset.sum_apply']
      have hpair : f j₁ z₀ + f j₂ z₀ ≤ ∑ j : Fin (t + 1), f j z₀ :=
        (Finset.sum_pair hjne (f := fun j ↦ f j z₀)).symm.trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _)
      have hf1 := hv j₁ z₀ hz1; have hf2 := hv j₂ z₀ hz2; omega
    have hα_le : α z₀ ≤ 1 := by rw [hα_apply]; split_ifs <;> omega
    have := hfle z₀; omega
  · rintro ⟨i, c⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      ← MvPolynomial.mem_monomialUpperSet_iff,
      hJ_sqf.isMonomialIdeal.mem_monomialUpperSet_pow_iff]
    let vert : Fin (t + 1) → Fin t × Fin 12 :=
      Fin.lastCases (i, (extremeUnitPair c).2) fun j ↦
        if j = i then (i, (extremeUnitPair c).1) else (j, 5)
    let f : Fin (t + 1) → (Fin t × Fin 12) →₀ ℕ := fun r ↦
      (G.closedNeighborSet (vert r)).toFinite.toFinset.sum fun z ↦ Finsupp.single z 1
    refine ⟨f, fun r ↦ mem_monomialUpperSet_closedNeighborhoodIdeal_iff.mpr
      ⟨vert r, fun w hw ↦ by rw [closedNeighborSet_indicator_eq_ite, ite_eq_left hw]⟩, fun w ↦ ?_⟩
    rw [Finset.sum_apply', Finsupp.add_apply, hα_apply]
    have hf_eq (r : Fin (t + 1)) : f r w = if w ∈ G.closedNeighborSet (vert r) then 1 else 0 :=
      closedNeighborSet_indicator_eq_ite G (vert r) w
    rw [Fin.sum_univ_castSucc, add_comm,
      ← Finset.add_sum_erase Finset.univ (fun r : Fin t ↦ f r.castSucc w) (Finset.mem_univ i)]
    have hint := extremeUnitPair_interior c
    have h5_0 : (5 : Fin 12) ≠ 0 := by decide
    have h5_11 : (5 : Fin 12) ≠ 11 := by decide
    have hlast_vert : vert (Fin.last t) = (i, (extremeUnitPair c).2) := by simp [vert]
    have hi_vert : vert i.castSucc = (i, (extremeUnitPair c).1) := by simp [vert]
    have hother_vert (j : Fin t) (hji : j ≠ i) : vert j.castSucc = (j, 5) := by simp [vert, hji]
    by_cases hw1 : w.1 = i
    · have hrest : ∑ r ∈ Finset.univ.erase i, f r.castSucc w = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hji := Finset.ne_of_mem_erase hj
          rw [hf_eq, hother_vert j hji,
            mem_closedNeighborSet_extremeGraph_of_interior h5_0 h5_11 w, ite_eq_right]
          exact fun ⟨hwj, _⟩ ↦ hji (hwj.symm.trans hw1)
      rw [hrest, add_zero, hf_eq, hf_eq, hlast_vert, hi_vert,
        mem_closedNeighborSet_extremeGraph_of_interior hint.2.2.1 hint.2.2.2 w,
        mem_closedNeighborSet_extremeGraph_of_interior hint.1 hint.2.1 w]
      have hsing : (Finsupp.single (i, c) (1 : ℕ)) w = if w.2 = c then 1 else 0 := by
        rw [Finsupp.single_apply]; rcases w with ⟨w1, w2⟩; cases hw1
        by_cases hwc : c = w2
        · simp [hwc]
        · have hne : (w1, c) ≠ (w1, w2) := fun h ↦ hwc (congrArg Prod.snd h)
          simp [hne, Ne.symm hwc]
      have hcov := extremeUnitPair_cover c w.2
      rw [hsing]; simp only [hw1, true_and]; omega
    · have hlast0 : f (Fin.last t) w = 0 := by
        rw [hf_eq, hlast_vert,
          mem_closedNeighborSet_extremeGraph_of_interior hint.2.2.1 hint.2.2.2 w, ite_eq_right]
        exact fun ⟨h, _⟩ ↦ hw1 h
      have hi0 : f i.castSucc w = 0 := by
        rw [hf_eq, hi_vert,
          mem_closedNeighborSet_extremeGraph_of_interior hint.1 hint.2.1 w, ite_eq_right]
        exact fun ⟨h, _⟩ ↦ hw1 h
      have hrest : ∑ r ∈ Finset.univ.erase i, f r.castSucc w ≤
          if 1 ≤ w.2.val ∧ w.2.val ≤ 10 then 1 else 0 := by
        rw [Finset.sum_eq_single w.1]
        · rw [hf_eq, hother_vert w.1 hw1,
            mem_closedNeighborSet_extremeGraph_of_interior h5_0 h5_11 w]
          by_cases hnb : w.2 = 5 ∨ extremeUnitGraph.Adj 5 w.2
          · rw [ite_eq_left ⟨rfl, hnb⟩, ite_eq_left (extremeUnit_five_cover w.2 hnb)]
          · rw [ite_eq_right fun h ↦ hnb h.2]; exact Nat.zero_le _
        · intro j hj hjw
          rw [hf_eq, hother_vert j (Finset.ne_of_mem_erase hj),
            mem_closedNeighborSet_extremeGraph_of_interior h5_0 h5_11 w, ite_eq_right]
          exact fun ⟨h, _⟩ ↦ hjw h.symm
        · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ w.1⟩))
      rw [hlast0, hi0, zero_add, zero_add]; omega

/-- For `t ≥ 2` and every field `k`, the closed neighborhood ideal
`(extremeGraph t).closedNeighborhoodIdeal k` differs strictly from the supremum of the renamed
closed neighborhood ideals of the `t` copies of `extremeUnitGraph`. -/
theorem closedNeighborhoodIdeal_extremeGraph_ne_iSup_copies
    (k : Type*) [Field k] {t : ℕ} (ht : 2 ≤ t) :
    (extremeGraph t).closedNeighborhoodIdeal k ≠
      ⨆ i : Fin t, (extremeUnitGraph.closedNeighborhoodIdeal k).map
        (MvPolynomial.rename (fun c : Fin 12 ↦ (i, c))).toRingHom := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  let pUnit : MvPolynomial (Fin 12) k := MvPolynomial.X 10 * MvPolynomial.X 11
  let p : MvPolynomial (Fin t × Fin 12) k := MvPolynomial.X (i₀, 10) * MvPolynomial.X (i₀, 11)
  have hpUnit_mem : pUnit ∈ extremeUnitGraph.closedNeighborhoodIdeal k := by
    have hnb : (extremeUnitGraph.closedNeighborSet 11).toFinite.toFinset = {10, 11} := by
      rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
      ext c
      rw [mem_closedNeighborSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      fin_cases c <;> decide
    have hmem := extremeUnitGraph.squarefreeMonomial_closedNeighborSet_mem_closedNeighborhoodIdeal
      k 11
    rw [hnb, MvPolynomial.squarefreeMonomial_def,
      Finset.prod_pair (by decide : (10 : Fin 12) ≠ 11)] at hmem
    exact hmem
  have hp_rhs : p ∈ ⨆ i : Fin t, (extremeUnitGraph.closedNeighborhoodIdeal k).map
      (MvPolynomial.rename (fun c : Fin 12 ↦ (i, c))).toRingHom := by
    refine le_iSup (fun i : Fin t ↦ (extremeUnitGraph.closedNeighborhoodIdeal k).map
      (MvPolynomial.rename (fun c : Fin 12 ↦ (i, c))).toRingHom) i₀ ?_
    have hmap : (MvPolynomial.rename (R := k) (fun c : Fin 12 ↦ (i₀, c))).toRingHom pUnit = p := by
      simp [pUnit, p]
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hpUnit_mem
  intro heq
  have hp_lhs : p ∈ (extremeGraph t).closedNeighborhoodIdeal k := heq ▸ hp_rhs
  let α : (Fin t × Fin 12) →₀ ℕ := Finsupp.single (i₀, 10) 1 + Finsupp.single (i₀, 11) 1
  have hp_mon : p = MvPolynomial.monomial α (1 : k) := by
    simp [p, α, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  rw [hp_mon, ← MvPolynomial.mem_monomialUpperSet_iff,
    mem_monomialUpperSet_closedNeighborhoodIdeal_iff] at hp_lhs
  obtain ⟨v, hv⟩ := hp_lhs
  have hv_self := hv v ((extremeGraph t).self_mem_closedNeighborSet v)
  have hv_cases : v = (i₀, 10) ∨ v = (i₀, 11) := by
    by_contra hnot
    push Not at hnot
    simp only [α, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2)] at hv_self
    omega
  rcases hv_cases with rfl | rfl
  · have hadj109 : extremeUnitGraph.Adj 10 9 := by decide
    have h1 := hv (i₀, 9) (Or.inr (Or.inl ⟨rfl, hadj109⟩))
    have h109 : (10 : Fin 12) ≠ 9 := by decide
    have h119 : (11 : Fin 12) ≠ 9 := by decide
    have hne1 : (i₀, (10 : Fin 12)) ≠ (i₀, 9) := fun h ↦ h109 (congrArg Prod.snd h)
    have hne2 : (i₀, (11 : Fin 12)) ≠ (i₀, 9) := fun h ↦ h119 (congrArg Prod.snd h)
    simp only [α, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right hne1, ite_eq_right hne2] at h1
    omega
  · have hadj : (extremeGraph t).Adj (i₀, 11) (i₁, 0) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    have h1 := hv (i₁, 0) (Or.inr hadj)
    have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hne1 : (i₀, (10 : Fin 12)) ≠ (i₁, 0) := fun h ↦ hi_ne (congrArg Prod.fst h)
    have hne2 : (i₀, (11 : Fin 12)) ≠ (i₁, 0) := fun h ↦ hi_ne (congrArg Prod.fst h)
    simp only [α, Finsupp.add_apply, Finsupp.single_apply,
      ite_eq_right hne1, ite_eq_right hne2] at h1
    omega

end ExtremeGraphAssoc

end Papers.arxiv_2604_23428
