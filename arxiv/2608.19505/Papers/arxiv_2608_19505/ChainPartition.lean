module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Few Ideals from a Chain Partition

This module formalizes Section 2 of Keigo Oka, *"Counting Linear Extensions Faster than $2^n$"*
(`arXiv:2608.19505`, `main.tex`, lines 68–102):

* The order-ideal dynamic programming recurrence $F(\varnothing) = 1$,
  $F(I) = \sum_{v \in \max_P(I)} F(I \setminus \{v\})$, and its dual forward recurrence over
  minimal elements.
* The bijection between order ideals and antichains (maximal elements vs. downward closure).
* Dilworth's chain-partition bound $|\mathcal{I}(P)| \le \prod_{i=1}^r (\ell_i + 1)$ using
  `Cslib.Algorithms.Lean.MaxFlow.exists_isAntichain_and_chain_coloring`.
* Equations (1) and (2): $\ell + 1 \le 2^\ell (3/4)^{\ell - 1}$ for $\ell \ge 1$ and
  $|\mathcal{I}(P)| \le 2^n (3/4)^k$ where $k = n - \mathrm{width}(P)$.

## Main definitions

* `maximalElems`, `minimalElems`: maximal and minimal elements of a finite subset of a poset.
* `numLinearExtensionsSub`: number of linear extensions $F(I) = e(P[I])$ of the induced subposet.
* `orderIdealsEquivAntichains`: bijection between order ideals and antichains.

## Main results

* `numLinearExtensionsSub_empty`, `numLinearExtensionsSub_univ`,
  `numLinearExtensionsSub_eq_sum_maximal`, `numLinearExtensionsSub_eq_sum_minimal`:
  the order-ideal recurrence of Section 2.
* `chain_one_nat`, `chain_one_real`, `chain_one_eq_one`, `chain_one_eq_two`: Equation (1).
* `numOrderIdeals_le_chain_prod`, `numOrderIdeals_mul_four_pow_le`,
  `numOrderIdeals_le_pow_three_fourths`: Equation (2).
-/

public section

namespace Papers.arxiv_2608_19505

section OrderIdealRecurrence

variable {V : Type*} [PartialOrder V]

/-- The set $\max_P(I)$ of maximal elements of a finite subset $I \subseteq V$. -/
noncomputable def maximalElems (I : Finset V) : Finset V := by
  classical
  exact I.filter fun v => ∀ u ∈ I, v ≤ u → u = v

/-- The set $\min_P(I)$ of minimal elements of a finite subset $I \subseteq V$. -/
noncomputable def minimalElems (I : Finset V) : Finset V := by
  classical
  exact I.filter fun v => ∀ u ∈ I, u ≤ v → u = v

/-- Membership characterization for `maximalElems`. -/
theorem mem_maximalElems {I : Finset V} {v : V} :
    v ∈ maximalElems I ↔ v ∈ I ∧ ∀ u ∈ I, v ≤ u → u = v := by
  classical
  simp [maximalElems]

/-- Membership characterization for `minimalElems`. -/
theorem mem_minimalElems {I : Finset V} {v : V} :
    v ∈ minimalElems I ↔ v ∈ I ∧ ∀ u ∈ I, u ≤ v → u = v := by
  classical
  simp [minimalElems]

/-- The maximal elements of any finite subset form an antichain. -/
theorem isAntichain_maximalElems (I : Finset V) :
    IsAntichain (· ≤ ·) (maximalElems I : Set V) := by
  intro x hx y hy hne hxy
  rw [Finset.mem_coe, mem_maximalElems] at hx hy
  exact hne (hx.2 y hy.1 hxy).symm

/-- Every element of a finite subset $I$ lies below some maximal element of $I$. -/
theorem exists_maximalElems_ge {I : Finset V} {x : V} (hx : x ∈ I) :
    ∃ m ∈ maximalElems I, x ≤ m := by
  classical
  have haux : ∀ k : ℕ, ∀ (S : Finset V), S.card = k → ∀ y ∈ S,
      ∃ m ∈ maximalElems S, y ≤ m := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard y hy
      by_cases hmax : ∀ u ∈ S, y ≤ u → u = y
      · exact ⟨y, mem_maximalElems.mpr ⟨hy, hmax⟩, le_rfl⟩
      · push Not at hmax
        obtain ⟨u, huS, hyu, huy⟩ := hmax
        let S' := S.filter fun z => y < z
        have hS'sub : S' ⊆ S.erase y := by
          intro z hz
          simp only [S', Finset.mem_filter, Finset.mem_erase] at hz ⊢
          exact ⟨ne_of_gt hz.2, hz.1⟩
        have hS'lt : S'.card < k := by
          rw [← hcard]
          exact (Finset.card_le_card hS'sub).trans_lt (Finset.card_erase_lt_of_mem hy)
        have huS' : u ∈ S' := Finset.mem_filter.mpr ⟨huS, lt_of_le_of_ne hyu huy.symm⟩
        obtain ⟨m, hm, _⟩ := ih S'.card hS'lt S' rfl u huS'
        rw [mem_maximalElems] at hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hm.1).1
        have hym : y < m := (Finset.mem_filter.mp hm.1).2
        refine ⟨m, mem_maximalElems.mpr ⟨hmS, fun w hwS hmw => ?_⟩, hym.le⟩
        exact hm.2 w (Finset.mem_filter.mpr ⟨hwS, lt_of_lt_of_le hym hmw⟩) hmw
  exact haux I.card I rfl x hx

/-- Removing a maximal element from an order ideal yields an order ideal. -/
theorem isLowerSet_erase_of_mem_maximalElems [DecidableEq V] {I : Finset V}
    (hI : IsLowerSet (I : Set V)) {v : V} (hv : v ∈ maximalElems I) :
    IsLowerSet ((I.erase v : Finset V) : Set V) := by
  rw [mem_maximalElems] at hv
  intro x y hyx hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hI hyx hx.2⟩
  rintro rfl
  exact hx.1 (hv.2 x hx.2 hyx)

/-- Inserting an element $v \notin I$ into an order ideal $I$ yields an order ideal iff every
element strictly below $v$ already lies in $I$. -/
theorem isLowerSet_insert_iff [DecidableEq V] {I : Finset V}
    (hI : IsLowerSet (I : Set V)) {v : V} (hv : v ∉ I) :
    IsLowerSet ((insert v I : Finset V) : Set V) ↔ ∀ u : V, u < v → u ∈ I := by
  constructor
  · intro hins u huv
    have hu : u ∈ insert v I := hins huv.le (Finset.mem_insert_self v I)
    exact (Finset.mem_insert.mp hu).resolve_left huv.ne
  · intro hall x y hyx hx
    rw [Finset.mem_coe, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hxI
    · rcases eq_or_lt_of_le hyx with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (hall y hlt)
    · exact Or.inr (hI hyx hxI)

/-- The number $F(I) = e(P[I])$ of linear extensions of the subposet induced by `I : Finset V`. -/
noncomputable def numLinearExtensionsSub (I : Finset V) : ℕ :=
  numLinearExtensionsOf { x : V // x ∈ I }

/-- Base case of Section 2: $F(\varnothing) = 1$. -/
theorem numLinearExtensionsSub_empty :
    numLinearExtensionsSub (∅ : Finset V) = 1 := by
  classical
  unfold numLinearExtensionsSub
  rw [numLinearExtensionsOf_eq_card_rank]
  have hcard : Fintype.card { x : V // x ∈ (∅ : Finset V) } = 0 := by simp
  have : IsEmpty (Fin (Fintype.card { x : V // x ∈ (∅ : Finset V) })) := by
    rw [hcard]; infer_instance
  have : Subsingleton (LinearExtensionRank { x : V // x ∈ (∅ : Finset V) }) :=
    ⟨fun _ _ => LinearExtensionRank.ext (Equiv.ext fun x => (Finset.notMem_empty x.1 x.2).elim)⟩
  have : Nonempty (LinearExtensionRank { x : V // x ∈ (∅ : Finset V) }) :=
    ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => (Finset.notMem_empty x.1 x.2).elim⟩⟩
  exact Nat.card_unique

/-- Top value: $F(V) = e(P)$. -/
theorem numLinearExtensionsSub_univ [Fintype V] :
    numLinearExtensionsSub (Finset.univ : Finset V) = numLinearExtensionsOf V := by
  refine numLinearExtensionsOf_congr ?_
  exact
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

/-- Helper equivalence for removing the last element from a linear extension sequence of `I`. -/
private noncomputable def seqLastSigmaEquiv [DecidableEq V] {I : Finset V} (hI : I.Nonempty) :
    LinearExtensionSeq { x : V // x ∈ I } ≃
      Σ v : { v : V // v ∈ maximalElems I },
        LinearExtensionSeq { x : V // x ∈ I.erase v.1 } := by
  classical
  have hpos : 0 < I.card := Finset.card_pos.mpr hI
  have hcardI : Fintype.card { x : V // x ∈ I } = I.card := Fintype.card_coe I
  let lastIdx : Fin (Fintype.card { x : V // x ∈ I }) := ⟨I.card - 1, by omega⟩
  have hcardErase : ∀ v ∈ I,
      Fintype.card { x : V // x ∈ I.erase v } = I.card - 1 := fun v hv => by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hv]
  refine
    { toFun := fun π => ?_
      invFun := fun ⟨⟨v, hv⟩, σ⟩ => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let v := (π.seq lastIdx).1
    have hvI : v ∈ I := (π.seq lastIdx).2
    have hvMax : v ∈ maximalElems I := by
      rw [mem_maximalElems]
      refine ⟨hvI, fun u huI hvu => ?_⟩
      let iu := π.seq.symm ⟨u, huI⟩
      have hle : lastIdx ≤ iu := by
        apply π.order_compatible
        have hseq : π.seq iu = ⟨u, huI⟩ := π.seq.apply_symm_apply _
        rw [hseq]
        exact hvu
      have heq : lastIdx = iu := by
        apply Fin.ext
        have : iu.val < I.card := hcardI ▸ iu.isLt
        have : lastIdx.val ≤ iu.val := hle
        dsimp only [lastIdx] at this ⊢
        omega
      have hsub : π.seq lastIdx = ⟨u, huI⟩ := by rw [heq]; simp [iu]
      exact (congrArg Subtype.val hsub).symm
    let eCard : Fin (Fintype.card { x : V // x ∈ I.erase v }) ≃ Fin (I.card - 1) :=
      finCongr (hcardErase v hvI)
    let toSub : Fin (I.card - 1) → { x : V // x ∈ I.erase v } := fun j =>
      let x := π.seq ⟨j.val, by omega⟩
      ⟨x.1, Finset.mem_erase.mpr ⟨fun hxv => by
        have hxEq : x = π.seq lastIdx := Subtype.ext hxv
        have hjEq : (⟨j.val, by omega⟩ : Fin (Fintype.card { x : V // x ∈ I })) = lastIdx :=
          π.seq.injective hxEq
        have := congrArg Fin.val hjEq
        dsimp only [lastIdx] at this
        omega, x.2⟩⟩
    have htoSub_inj : Function.Injective toSub := by
      intro j₁ j₂ hj
      have hval : π.seq ⟨j₁.val, by omega⟩ = π.seq ⟨j₂.val, by omega⟩ :=
        Subtype.ext (congrArg (fun z : { x : V // x ∈ I.erase v } => z.1) hj)
      have := congrArg Fin.val (π.seq.injective hval)
      exact Fin.ext this
    have htoSub_bij : Function.Bijective toSub :=
      (Fintype.bijective_iff_injective_and_card toSub).mpr
        ⟨htoSub_inj, by rw [Fintype.card_fin, hcardErase v hvI]⟩
    let eqv : Fin (Fintype.card { x : V // x ∈ I.erase v }) ≃ { x : V // x ∈ I.erase v } :=
      eCard.trans (Equiv.ofBijective toSub htoSub_bij)
    refine ⟨⟨v, hvMax⟩, ⟨eqv, fun i j hij => ?_⟩⟩
    have hpi : π.seq ⟨(eCard i).val, by omega⟩ ≤ π.seq ⟨(eCard j).val, by omega⟩ := hij
    have hle := π.order_compatible _ _ hpi
    exact Fin.le_def.mpr (by simpa [eCard] using hle)
  · have hvI : v ∈ I := (mem_maximalElems.mp hv).1
    let eCard : Fin (I.card - 1) ≃ Fin (Fintype.card { x : V // x ∈ I.erase v }) :=
      (finCongr (hcardErase v hvI)).symm
    let toFull : Fin (Fintype.card { x : V // x ∈ I }) → { x : V // x ∈ I } := fun i =>
      if hi : i.val < I.card - 1 then
        let y := σ.seq (eCard ⟨i.val, hi⟩)
        ⟨y.1, Finset.mem_of_mem_erase y.2⟩
      else ⟨v, hvI⟩
    have htoFull_inj : Function.Injective toFull := by
      intro i₁ i₂ h
      dsimp only [toFull] at h
      split_ifs at h with h₁ h₂ h₂
      · have hsub : σ.seq (eCard ⟨i₁.val, h₁⟩) = σ.seq (eCard ⟨i₂.val, h₂⟩) :=
          Subtype.ext (congrArg (fun z : { x : V // x ∈ I } => z.1) h)
        have hfin : (⟨i₁.val, h₁⟩ : Fin (I.card - 1)) = ⟨i₂.val, h₂⟩ :=
          eCard.injective (σ.seq.injective hsub)
        exact Fin.ext (by simpa using congrArg Fin.val hfin)
      · exact absurd (congrArg (fun z : { x : V // x ∈ I } => z.1) h)
          (Finset.mem_erase.mp (σ.seq (eCard ⟨i₁.val, h₁⟩)).2).1
      · exact absurd (congrArg (fun z : { x : V // x ∈ I } => z.1) h).symm
          (Finset.mem_erase.mp (σ.seq (eCard ⟨i₂.val, h₂⟩)).2).1
      · apply Fin.ext
        have : i₁.val < I.card := hcardI ▸ i₁.isLt
        have : i₂.val < I.card := hcardI ▸ i₂.isLt
        omega
    have htoFull_bij : Function.Bijective toFull :=
      (Fintype.bijective_iff_injective_and_card toFull).mpr ⟨htoFull_inj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective toFull htoFull_bij, fun i j hij => ?_⟩
    change toFull i ≤ toFull j at hij
    dsimp only [toFull] at hij
    split_ifs at hij with hi hj hj
    · have hσ := σ.order_compatible _ _ hij
      exact Fin.le_def.mpr (by simpa [eCard] using hσ)
    · have hjlt : j.val < I.card := hcardI ▸ j.isLt
      exact Fin.le_def.mpr (by omega)
    · exfalso
      have hmem := (σ.seq (eCard ⟨j.val, hj⟩)).2
      have heq := (mem_maximalElems.mp hv).2 _ (Finset.mem_of_mem_erase hmem) hij
      exact (Finset.mem_erase.mp hmem).1 heq
    · have hilt : i.val < I.card := hcardI ▸ i.isLt
      have hjlt : j.val < I.card := hcardI ▸ j.isLt
      exact Fin.le_def.mpr (by omega)
  · intro π
    apply LinearExtensionSeq.ext
    ext i
    simp only [Equiv.ofBijective_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    split_ifs with hi
    · rfl
    · have hilt : i.val < I.card := hcardI ▸ i.isLt
      have : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
      rw [this]
  · rintro ⟨⟨v, hv⟩, σ⟩
    have hheq : ∀ (w : { w : V // w ∈ maximalElems I }) (hw : w = ⟨v, hv⟩)
        (τ : LinearExtensionSeq { x : V // x ∈ I.erase w.1 }),
        (∀ (i : ℕ) (h₁ : i < Fintype.card { x : V // x ∈ I.erase w.1 })
          (h₂ : i < Fintype.card { x : V // x ∈ I.erase v }),
          (τ.seq ⟨i, h₁⟩).1 = (σ.seq ⟨i, h₂⟩).1) → HEq τ σ := by
      intro w hw τ h
      subst hw
      apply heq_of_eq
      apply LinearExtensionSeq.ext
      ext i
      exact h i.val i.isLt i.isLt
    refine Sigma.ext (Subtype.ext (by simp [lastIdx]))
      (hheq _ (Subtype.ext (by simp [lastIdx])) _ ?_)
    intro i h₁ h₂
    have hi : i < I.card - 1 := by
      rw [hcardErase v (mem_maximalElems.mp hv).1] at h₂
      exact h₂
    simp only [Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply, Fin.val_cast]
    simp [hi]

/-- **Section 2 recurrence (`main.tex`, lines 74–76):** for every nonempty finite subset
$I \subseteq V$ (in particular every nonempty order ideal),
$$F(I) = \sum_{v \in \max_P(I)} F(I \setminus \{v\}).$$ -/
theorem numLinearExtensionsSub_eq_sum_maximal [DecidableEq V] {I : Finset V} (hI : I.Nonempty) :
    numLinearExtensionsSub I = ∑ v ∈ maximalElems I, numLinearExtensionsSub (I.erase v) := by
  classical
  unfold numLinearExtensionsSub
  rw [numLinearExtensionsOf_eq_card_seq, Nat.card_congr (seqLastSigmaEquiv hI)]
  let _ : ∀ v : { v : V // v ∈ maximalElems I },
      Fintype (LinearExtensionSeq { x : V // x ∈ I.erase v.1 }) := fun _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.univ_eq_attach]
  rw [← Finset.sum_attach (maximalElems I)
    (fun v => numLinearExtensionsOf { x : V // x ∈ I.erase v })]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [numLinearExtensionsOf_eq_card_seq, Nat.card_eq_fintype_card]

/-- Dual recurrence over minimal elements: for every nonempty finite subset $I \subseteq V$,
$$F(I) = \sum_{v \in \min_P(I)} F(I \setminus \{v\}).$$ -/
theorem numLinearExtensionsSub_eq_sum_minimal [DecidableEq V] {I : Finset V} (hI : I.Nonempty) :
    numLinearExtensionsSub I = ∑ v ∈ minimalElems I, numLinearExtensionsSub (I.erase v) := by
  classical
  let Iod : Finset Vᵒᵈ := I.map OrderDual.toDual.toEmbedding
  have hIod : Iod.Nonempty := hI.map
  have hsubEq : ∀ S : Finset V,
      numLinearExtensionsSub S =
        numLinearExtensionsSub (S.map OrderDual.toDual.toEmbedding) := fun S => by
    unfold numLinearExtensionsSub
    have e : { x : V // x ∈ S }ᵒᵈ ≃o { x : Vᵒᵈ // x ∈ S.map OrderDual.toDual.toEmbedding } :=
      { toFun := fun x => ⟨OrderDual.toDual (OrderDual.ofDual x).1,
          Finset.mem_map.mpr ⟨(OrderDual.ofDual x).1, (OrderDual.ofDual x).2, rfl⟩⟩
        invFun := fun y => OrderDual.toDual ⟨OrderDual.ofDual y.1, by
          obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp y.2
          simpa [← hab] using ha⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    rw [← numLinearExtensionsOf_orderDual, numLinearExtensionsOf_congr e]
  rw [hsubEq I, numLinearExtensionsSub_eq_sum_maximal hIod]
  have hmaxEq : maximalElems Iod = (minimalElems I).map OrderDual.toDual.toEmbedding := by
    ext x
    simp only [Iod, mem_maximalElems, mem_minimalElems, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hall⟩
      refine ⟨a, ⟨ha, fun u hu hua => ?_⟩, rfl⟩
      have := hall (OrderDual.toDual u) ⟨u, hu, rfl⟩ hua
      exact OrderDual.toDual.injective this
    · rintro ⟨a, ⟨ha, hall⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, fun u hu hua => ?_⟩
      obtain ⟨b, hb, rfl⟩ := hu
      exact congrArg OrderDual.toDual (hall b hb hua)
  rw [hmaxEq, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hsubEq (I.erase v)]
  congr 1
  ext x
  simp only [Iod, Finset.mem_erase, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hne, a, ha, rfl⟩
    exact ⟨a, ⟨fun h => hne (congrArg OrderDual.toDual h), ha⟩, rfl⟩
  · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
    exact ⟨fun h => hne (OrderDual.toDual.injective h), a, ha, rfl⟩

end OrderIdealRecurrence

/-! ## Bijection between order ideals and antichains -/

section IdealsAntichains

variable {V : Type*} [Fintype V] [PartialOrder V]

/-- Downward closure of a finite subset $A \subseteq V$. -/
noncomputable def downClosure (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ a ∈ A, x ≤ a

theorem mem_downClosure {A : Finset V} {x : V} :
    x ∈ downClosure A ↔ ∃ a ∈ A, x ≤ a := by
  classical
  simp [downClosure]

theorem isLowerSet_downClosure (A : Finset V) : IsLowerSet (downClosure A : Set V) := by
  intro x y hyx hx
  rw [Finset.mem_coe, mem_downClosure] at hx ⊢
  obtain ⟨a, ha, hxa⟩ := hx
  exact ⟨a, ha, hyx.trans hxa⟩

end IdealsAntichains

/-- **Order ideals are in bijection with antichains** (`main.tex`, line 78): taking maximal
elements in one direction and downward closure in the other. -/
noncomputable def orderIdealsEquivAntichains (V : Type*) [Fintype V] [PartialOrder V] :
    { I : Finset V // IsLowerSet (I : Set V) } ≃
      { A : Finset V // IsAntichain (· ≤ ·) (A : Set V) } where
  toFun I := ⟨maximalElems I.1, isAntichain_maximalElems I.1⟩
  invFun A := ⟨downClosure A.1, isLowerSet_downClosure A.1⟩
  left_inv I := by
    apply Subtype.ext
    ext x
    rw [mem_downClosure]
    constructor
    · rintro ⟨m, hm, hxm⟩
      exact I.2 hxm (mem_maximalElems.mp hm).1
    · intro hx
      exact exists_maximalElems_ge hx
  right_inv A := by
    apply Subtype.ext
    ext x
    rw [mem_maximalElems, mem_downClosure]
    constructor
    · rintro ⟨⟨a, ha, hxa⟩, hmax⟩
      have haDown : a ∈ downClosure A.1 := mem_downClosure.mpr ⟨a, ha, le_rfl⟩
      have hax : a = x := hmax a haDown hxa
      rwa [← hax]
    · intro hx
      refine ⟨⟨x, hx, le_rfl⟩, fun u hu hxu => ?_⟩
      obtain ⟨a, ha, hua⟩ := mem_downClosure.mp hu
      have hxa : x ≤ a := hxu.trans hua
      have heq : x = a := by
        by_contra hne
        exact A.2 hx ha hne hxa
      exact le_antisymm (heq ▸ hua) hxu

/-! ## Equations (1) and (2): Chain-partition ideal bound -/

/-- **Equation (1) (`eq:chain-one`, `main.tex`, lines 90–97):** for every integer $\ell \ge 1$,
$$4^{\ell - 1} (\ell + 1) \le 2^\ell \cdot 3^{\ell - 1}.$$ -/
theorem chain_one_nat {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    4 ^ (ℓ - 1) * (ℓ + 1) ≤ 2 ^ ℓ * 3 ^ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  clear hℓ
  induction m with
  | zero => norm_num
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hstep : 4 ^ (m + 1) * (m + 1 + 1 + 1) = 4 * (4 ^ m * (m + 2)) + 4 * 4 ^ m := by ring
    have hrhs : 2 ^ (m + 1 + 1) * 3 ^ (m + 1) = 6 * (2 ^ (m + 1) * 3 ^ m) := by ring
    have hmul : 4 * (4 ^ m * (m + 2)) ≤ 4 * (2 ^ (m + 1) * 3 ^ m) :=
      Nat.mul_le_mul_left 4 ih
    have hrem : 4 * 4 ^ m ≤ 2 * (4 ^ m * (m + 2)) := by
      have h4 : 4 ≤ 2 * (m + 2) := by omega
      have := Nat.mul_le_mul_right (4 ^ m) h4
      linarith
    have hrem2 : 2 * (4 ^ m * (m + 2)) ≤ 2 * (2 ^ (m + 1) * 3 ^ m) :=
      Nat.mul_le_mul_left 2 ih
    omega

/-- **Equation (1) (`eq:chain-one`) over `ℝ`:** for every integer $\ell \ge 1$,
$$\ell + 1 \le 2^\ell \left(\frac{3}{4}\right)^{\ell - 1}.$$ -/
theorem chain_one_real {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ℓ + 1 : ℝ) ≤ (2 : ℝ) ^ ℓ * (3 / 4 : ℝ) ^ (ℓ - 1) := by
  have hnat : ((4 ^ (ℓ - 1) * (ℓ + 1) : ℕ) : ℝ) ≤ ((2 ^ ℓ * 3 ^ (ℓ - 1) : ℕ) : ℝ) := by
    exact_mod_cast chain_one_nat hℓ
  push_cast at hnat
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (ℓ - 1) := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
  linarith

/-- Equality holds in Equation (1) for $\ell = 1$. -/
theorem chain_one_eq_one :
    (1 + 1 : ℝ) = (2 : ℝ) ^ 1 * (3 / 4 : ℝ) ^ (1 - 1) := by
  norm_num

/-- Equality holds in Equation (1) for $\ell = 2$. -/
theorem chain_one_eq_two :
    (2 + 1 : ℝ) = (2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (2 - 1) := by
  norm_num

/-- **Chain-partition ideal bound (`main.tex`, line 88):** given any partition of $V$ into
$r$ chains via a coloring $f : V \to \mathrm{Fin}\, r$, the number of order ideals satisfies
$$|\mathcal{I}(V)| \le \prod_{i=1}^r (\ell_i + 1),$$
where $\ell_i = |f^{-1}(i)|$. -/
theorem numOrderIdeals_le_chain_prod {V : Type*} [Fintype V] [PartialOrder V]
    {r : ℕ} (f : V → Fin r) (hf : ∀ i, IsChain (· ≤ ·) (f ⁻¹' {i})) :
    numOrderIdeals V ≤ ∏ i : Fin r, ((Finset.univ.filter fun x => f x = i).card + 1) := by
  classical
  have hcardIdeals : numOrderIdeals V =
      Fintype.card { A : Finset V // IsAntichain (· ≤ ·) (A : Set V) } := by
    rw [← card_orderIdeals, ← Fintype.card_coe,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => mem_orderIdeals),
      Fintype.card_congr (orderIdealsEquivAntichains V)]
  rw [hcardIdeals]
  let C : Fin r → Finset V := fun i => Finset.univ.filter fun x => f x = i
  let pick : { A : Finset V // IsAntichain (· ≤ ·) (A : Set V) } →
      (i : Fin r) → Option { x : V // x ∈ C i } := fun A i =>
    if h : ∃ x ∈ A.1, f x = i then
      let x := Classical.choose h
      have hx := Classical.choose_spec h
      some ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2⟩⟩
    else none
  have hpick_inj : Function.Injective pick := by
    intro A B hAB
    apply Subtype.ext
    ext x
    have hi := congrFun hAB (f x)
    dsimp only [pick] at hi
    constructor
    · intro hxA
      have hExA : ∃ y ∈ A.1, f y = f x := ⟨x, hxA, rfl⟩
      rw [dite_eq_left hExA] at hi
      by_cases hExB : ∃ y ∈ B.1, f y = f x
      · rw [dite_eq_left hExB] at hi
        have hEq : Classical.choose hExA = Classical.choose hExB :=
          congrArg Subtype.val (Option.some.inj hi)
        have hSpecA := Classical.choose_spec hExA
        have hSpecB := Classical.choose_spec hExB
        have hxEq : x = Classical.choose hExA := by
          by_contra hne
          rcases hf (f x) (show x ∈ f ⁻¹' {f x} from rfl)
              (show Classical.choose hExA ∈ f ⁻¹' {f x} from hSpecA.2) hne with hle | hle
          · exact A.2 hxA hSpecA.1 hne hle
          · exact A.2 hSpecA.1 hxA (Ne.symm hne) hle
        rw [hxEq, hEq]
        exact hSpecB.1
      · rw [dite_eq_right hExB] at hi
        cases hi
    · intro hxB
      have hExB : ∃ y ∈ B.1, f y = f x := ⟨x, hxB, rfl⟩
      rw [dite_eq_left hExB] at hi
      by_cases hExA : ∃ y ∈ A.1, f y = f x
      · rw [dite_eq_left hExA] at hi
        have hEq : Classical.choose hExA = Classical.choose hExB :=
          congrArg Subtype.val (Option.some.inj hi)
        have hSpecA := Classical.choose_spec hExA
        have hSpecB := Classical.choose_spec hExB
        have hxEq : x = Classical.choose hExB := by
          by_contra hne
          rcases hf (f x) (show x ∈ f ⁻¹' {f x} from rfl)
              (show Classical.choose hExB ∈ f ⁻¹' {f x} from hSpecB.2) hne with hle | hle
          · exact B.2 hxB hSpecB.1 hne hle
          · exact B.2 hSpecB.1 hxB (Ne.symm hne) hle
        rw [hxEq, ← hEq]
        exact hSpecA.1
      · rw [dite_eq_right hExA] at hi
        cases hi
  have hle := Fintype.card_le_of_injective pick hpick_inj
  rw [Fintype.card_pi] at hle
  refine hle.trans_eq ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_option, Fintype.card_coe]

/-- **Equation (2) (`eq:ideal-bound`, `main.tex`, lines 98–101), exact integer form:**
$$4^k |\mathcal{I}(V)| \le 2^n \cdot 3^k,$$
where $n = |V|$ and $k = n - \mathrm{width}(V)$. -/
theorem numOrderIdeals_mul_four_pow_le {V : Type*} [Fintype V] [PartialOrder V] :
    4 ^ (Fintype.card V - posetWidth V) * numOrderIdeals V ≤
      2 ^ Fintype.card V * 3 ^ (Fintype.card V - posetWidth V) := by
  classical
  obtain ⟨A, f, hA, hf⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_isAntichain_and_chain_coloring (α := V)
  have hAeq : A.card = posetWidth V := by
    apply le_antisymm (card_le_posetWidth_of_isAntichain hA)
    obtain ⟨B, hB, hBcard⟩ := exists_max_antichain V
    rw [← hBcard]
    have hinj : Set.InjOn f (B : Set V) := by
      intro x hx y hy hxy
      by_contra hne
      rcases hf (f x) (show x ∈ f ⁻¹' {f x} from rfl)
          (show y ∈ f ⁻¹' {f x} from hxy.symm) hne with hle | hle
      · exact hB hx hy hne hle
      · exact hB hy hx (Ne.symm hne) hle
    calc B.card = (B.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin A.card)).card := Finset.card_le_univ _
      _ = A.card := Fintype.card_fin A.card
  let C : Fin A.card → Finset V := fun i => Finset.univ.filter fun x => f x = i
  have hCpos : ∀ i : Fin A.card, 1 ≤ (C i).card := by
    have hinj : Set.InjOn f (A : Set V) := by
      intro x hx y hy hxy
      by_contra hne
      rcases hf (f x) (show x ∈ f ⁻¹' {f x} from rfl)
          (show y ∈ f ⁻¹' {f x} from hxy.symm) hne with hle | hle
      · exact hA hx hy hne hle
      · exact hA hy hx (Ne.symm hne) hle
    have himg : A.image f = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj, Fintype.card_fin])
    intro i
    have hi : i ∈ A.image f := himg.symm ▸ Finset.mem_univ i
    obtain ⟨a, _, hai⟩ := Finset.mem_image.mp hi
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hai⟩⟩
  have hsum : ∑ i : Fin A.card, (C i).card = Fintype.card V := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset (Fin A.card))) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [C] using this.symm
  have hsumSub : ∑ i : Fin A.card, ((C i).card - 1) = Fintype.card V - posetWidth V := by
    have h1 : (∑ i : Fin A.card, ((C i).card - 1)) + A.card = ∑ i : Fin A.card, (C i).card := by
      calc (∑ i : Fin A.card, ((C i).card - 1)) + A.card
          = ∑ i : Fin A.card, ((C i).card - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
        _ = ∑ i : Fin A.card, (C i).card :=
            Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hCpos i)
    omega
  have hprod := numOrderIdeals_le_chain_prod f hf
  calc 4 ^ (Fintype.card V - posetWidth V) * numOrderIdeals V
      ≤ 4 ^ (Fintype.card V - posetWidth V) * ∏ i : Fin A.card, ((C i).card + 1) :=
        Nat.mul_le_mul_left _ hprod
    _ = (∏ i : Fin A.card, 4 ^ ((C i).card - 1)) * ∏ i : Fin A.card, ((C i).card + 1) := by
        rw [Finset.prod_pow_eq_pow_sum, hsumSub]
    _ = ∏ i : Fin A.card, (4 ^ ((C i).card - 1) * ((C i).card + 1)) :=
        (Finset.prod_mul_distrib).symm
    _ ≤ ∏ i : Fin A.card, (2 ^ (C i).card * 3 ^ ((C i).card - 1)) :=
        Finset.prod_le_prod fun i _ => chain_one_nat (hCpos i)
    _ = (∏ i : Fin A.card, 2 ^ (C i).card) * ∏ i : Fin A.card, 3 ^ ((C i).card - 1) :=
        Finset.prod_mul_distrib
    _ = 2 ^ Fintype.card V * 3 ^ (Fintype.card V - posetWidth V) := by
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum, hsumSub]

/-- **Equation (2) (`eq:ideal-bound`, `main.tex`, line 100) over `ℝ`:**
$$|\mathcal{I}(V)| \le 2^n \left(\frac{3}{4}\right)^k,$$
where $n = |V|$ and $k = n - \mathrm{width}(V)$. -/
theorem numOrderIdeals_le_pow_three_fourths {V : Type*} [Fintype V] [PartialOrder V] :
    (numOrderIdeals V : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V * (3 / 4 : ℝ) ^ (Fintype.card V - posetWidth V) := by
  have hnat : ((4 ^ (Fintype.card V - posetWidth V) * numOrderIdeals V : ℕ) : ℝ) ≤
      ((2 ^ Fintype.card V * 3 ^ (Fintype.card V - posetWidth V) : ℕ) : ℝ) := by
    exact_mod_cast numOrderIdeals_mul_four_pow_le (V := V)
  push_cast at hnat
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (Fintype.card V - posetWidth V) := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ hpos]
  linarith

end Papers.arxiv_2608_19505
