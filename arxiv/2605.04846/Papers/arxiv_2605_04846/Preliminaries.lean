

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Hatem, Sara Mohamed, Isabel Müller,
   Daoud Siniora, "Cofinality of Regular Tournaments", arXiv:2605.04846,
   https://arxiv.org/abs/2605.04846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Preliminaries: Tournaments, Score Sequences, Charge, and Regularity

Formalization of Section 2 and the basic definitions of Section 4 of Omar Hatem, Sara Mohamed,
Isabel Müller, and Daoud Siniora, *Cofinality of Regular Tournaments* (`arXiv:2605.04846`),
built on `Digraph.IsTournament`, `Digraph.IsBalanced`, `Digraph.IsRegularOfDegree`, and
`TauCeti.incSort`:

1. **Tournament characterization**: irreflexive, antisymmetric, and distinct-pair total binary
   relation equivalence (`Digraph.isTournament_iff_irrefl_antisymm_total_distinct`).
2. **Score sequences and transitive tournaments**: the nondecreasing outdegree sequence
   `Digraph.scoreSeq`, permutation invariance (`Digraph.scoreSeq_eq_incSort`), monotonicity
   (`Digraph.scoreSeq_monotone`), isomorphism invariance (`Digraph.Iso.scoreSeq_eq`), and exact
   characterization of transitive tournaments by the score sequence `(0, 1, ..., |V| - 1)`
   (`Digraph.IsTournament.scoreSeq_of_isTrans`, `Digraph.IsTournament.isTrans_iff_scoreSeq_eq_val`).
3. **Vertex charge and parity remark**: `Digraph.charge`, `Digraph.IsNeutralCharge`, converse
   and isomorphism laws, the tournament identity
   `D.charge v = |V| - (2 * D.outDegree v + 1)`, and parity equivalences
   (`Digraph.IsTournament.even_card_iff_odd_charge`,
   `Digraph.IsTournament.even_card_iff_exists_odd_charge`,
   `Digraph.IsTournament.even_card_iff_forall_odd_charge`).
4. **Regular tournaments and six-way equivalence**: `Digraph.IsRegularTournament`, bridges to
   `Digraph.IsBalanced` and `Digraph.IsRegularOfDegree`, odd-order and half-degree identities,
   and the six-condition `List.TFAE` characterization
   (`Digraph.IsTournament.tfae_isRegularTournament`).
5. **Type-I and Type-II regular tournaments**: `Digraph.IsTypeIRegularTournament` and
   `Digraph.IsTypeIIRegularTournament` via induced subdigraphs on `inNeighborSet` and
   `outNeighborSet` and converse `Digraph.reverse`, with converse/isomorphism invariance and
   concrete witnesses on `Fin 3` and `Fin 5`.

## Main declarations

- `Digraph.isTournament_iff_irrefl_antisymm_total_distinct`
- `Digraph.scoreSeq`, `Digraph.scoreSeq_eq_incSort`, `Digraph.scoreSeq_monotone`,
  `Digraph.Iso.scoreSeq_eq`, `Digraph.IsTournament.scoreSeq_of_isTrans`,
  `Digraph.IsTournament.isTrans_iff_scoreSeq_eq_val`
- `Digraph.charge`, `Digraph.charge_reverse`, `Digraph.Iso.charge_eq`, `Digraph.IsNeutralCharge`,
  `Digraph.isNeutralCharge_iff_inDegree_eq_outDegree`,
  `Digraph.IsTournament.charge_eq_card_sub_two_mul_outDegree`,
  `Digraph.IsTournament.even_card_iff_odd_charge`,
  `Digraph.IsTournament.even_card_iff_exists_odd_charge`,
  `Digraph.IsTournament.even_card_iff_forall_odd_charge`
- `Digraph.IsRegularTournament`, `Digraph.isRegularTournament_reverse_iff`,
  `Digraph.Iso.isRegularTournament_iff`,
  `Digraph.isRegularTournament_iff_isTournament_and_isBalanced`,
  `Digraph.isRegularTournament_iff_exists_isRegularOfDegree`,
  `Digraph.IsRegularTournament.odd_card`, `Digraph.IsRegularTournament.two_mul_inDegree`,
  `Digraph.IsRegularTournament.two_mul_outDegree`, `Digraph.IsTournament.tfae_isRegularTournament`
- `Digraph.IsTypeIRegularTournament`, `Digraph.IsTypeIIRegularTournament`,
  `Digraph.isTypeIRegularTournament_reverse_iff`, `Digraph.Iso.isTypeIRegularTournament_iff`,
  `Digraph.isTypeIIRegularTournament_reverse_iff`, `Digraph.Iso.isTypeIIRegularTournament_iff`
- `Digraph.isRegularTournament_cycTournamentFinThree`,
  `Digraph.isTypeIRegularTournament_cycTournamentFinThree`,
  `Digraph.isTypeIIRegularTournament_cycTournamentFinThree`,
  `Digraph.exists_fin5_typeI_and_typeII_regularTournament`,
  `Digraph.not_isRegularTournament_ofLinearOrder_fin3`

## Source correspondence

- `arxiv.tex`:
  - Section 2, Definition (tournament):
    `Digraph.isTournament_iff_irrefl_antisymm_total_distinct`.
  - Section 2 (score sequence and transitive tournament): `Digraph.scoreSeq`,
    `Digraph.scoreSeq_eq_incSort`, `Digraph.scoreSeq_monotone`, `Digraph.Iso.scoreSeq_eq`,
    `Digraph.IsTournament.scoreSeq_of_isTrans`, `Digraph.IsTournament.isTrans_iff_scoreSeq_eq_val`.
  - Section 2 (charge, neutral charge, and `\label{rem:Teveniffvodd}`): `Digraph.charge`,
    `Digraph.IsNeutralCharge`, `Digraph.IsTournament.charge_eq_card_sub_two_mul_outDegree`,
    `Digraph.IsTournament.even_card_iff_odd_charge`,
    `Digraph.IsTournament.even_card_iff_exists_odd_charge`,
    `Digraph.IsTournament.even_card_iff_forall_odd_charge`.
  - Section 2, Definition (regular tournament) and six-way equivalence `(i)`–`(vi)`:
    `Digraph.IsRegularTournament`, `Digraph.IsRegularTournament.odd_card`,
    `Digraph.IsRegularTournament.two_mul_inDegree`,
    `Digraph.IsRegularTournament.two_mul_outDegree`,
    `Digraph.IsTournament.tfae_isRegularTournament`.
  - Section 4, Definitions of inversion, Type-I, and Type-II regular tournaments:
    `Digraph.reverse`, `Digraph.IsTypeIRegularTournament`, `Digraph.IsTypeIIRegularTournament`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Tournament Characterization -/

section TournamentCharacterization

variable {V : Type*}

/-- A digraph `D` on `V` is a tournament if and only if `D.Adj` is irreflexive, antisymmetric,
and total on pairs of distinct vertices. -/
theorem isTournament_iff_irrefl_antisymm_total_distinct {D : Digraph V} :
    D.IsTournament ↔
      (∀ v, ¬ D.Adj v v) ∧ (∀ u v, D.Adj u v → ¬ D.Adj v u) ∧
        (∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u) := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun ⟨hirr, hdich⟩ ↦ ⟨hirr, fun u v huv hvu ↦ ?_, fun u v hne ↦ ?_⟩,
    fun ⟨hirr, hanti, htot⟩ ↦
      ⟨hirr, fun u v hne ↦ ⟨hanti u v, fun hn ↦ (htot u v hne).resolve_right hn⟩⟩⟩
  · have hne : u ≠ v := fun heq ↦ hirr u (heq ▸ huv)
    exact (hdich hne).mp huv hvu
  · by_cases huv : D.Adj u v
    · exact .inl huv
    · exact .inr ((hdich hne.symm).mpr huv)

end TournamentCharacterization

/-! ### 2. Score Sequences and Transitive Tournaments -/

section ScoreSequence

variable {V W : Type*}

private lemma incSort_cast {n m : ℕ} (h : n = m) (f : Fin m → ℕ) (i : Fin n) :
    TauCeti.incSort f (Fin.cast h i) = TauCeti.incSort (f ∘ Fin.cast h) i := by
  subst h; rfl

private lemma card_filter_lt_fin {n : ℕ} (i : Fin n) :
    #(Finset.univ.filter fun j : Fin n ↦ j < i) = i.1 := by
  rw [← Finset.card_range i.1]
  refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    exact mem_range.mpr hj
  · intro a _ b _ h
    exact Fin.ext h
  · intro k hk
    have hki : k < i.1 := mem_range.mp hk
    exact ⟨⟨k, hki.trans i.isLt⟩, mem_filter.mpr ⟨mem_univ _, hki⟩, rfl⟩

/-- The score sequence of a finite digraph `D`, listing vertex outdegrees in nondecreasing order. -/
noncomputable def scoreSeq [Fintype V] (D : Digraph V) : Fin (Fintype.card V) → ℕ :=
  TauCeti.incSort (D.outDegree ∘ (Fintype.equivFin V).symm)

/-- Definitional unfolding of `Digraph.scoreSeq`. -/
lemma scoreSeq_def [Fintype V] (D : Digraph V) :
    D.scoreSeq = TauCeti.incSort (D.outDegree ∘ (Fintype.equivFin V).symm) := rfl

/-- `D.scoreSeq` equals `TauCeti.incSort (D.outDegree ∘ e)` for any indexing bijection
`e : Fin (Fintype.card V) ≃ V`. -/
theorem scoreSeq_eq_incSort [Fintype V] (D : Digraph V) (e : Fin (Fintype.card V) ≃ V) :
    D.scoreSeq = TauCeti.incSort (D.outDegree ∘ e) := by
  rw [scoreSeq_def]
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e.trans (Fintype.equivFin V)
  have hcomp : (D.outDegree ∘ (Fintype.equivFin V).symm) ∘ σ = D.outDegree ∘ e := by
    ext i
    simp [σ]
  rw [← hcomp, TauCeti.incSort_comp_perm]

/-- The score sequence of a finite digraph is nondecreasing (`Monotone`). -/
theorem scoreSeq_monotone [Fintype V] (D : Digraph V) : Monotone D.scoreSeq := by
  rw [scoreSeq_def]
  exact TauCeti.incSort_monotone _

/-- Every entry of the score sequence of the empty digraph `⊥` is `0`. -/
@[simp] theorem scoreSeq_bot [Fintype V] (i : Fin (Fintype.card V)) :
    (⊥ : Digraph V).scoreSeq i = 0 := by
  rw [scoreSeq_def]
  have hzero : (⊥ : Digraph V).outDegree ∘ (Fintype.equivFin V).symm = fun _ ↦ 0 := by
    ext j; simp
  rw [hzero, TauCeti.incSort_eq_self_of_monotone fun _ _ _ ↦ le_rfl]

/-- Summing `D.scoreSeq` over all indices equals `D.arcCount`. -/
theorem sum_scoreSeq_eq_arcCount [Fintype V] (D : Digraph V) :
    ∑ i : Fin (Fintype.card V), D.scoreSeq i = D.arcCount := by
  rw [scoreSeq_def, TauCeti.sum_incSort]
  change ∑ i : Fin (Fintype.card V), D.outDegree ((Fintype.equivFin V).symm i) = D.arcCount
  rw [(Fintype.equivFin V).symm.sum_comp D.outDegree, D.sum_outDegree_eq_arcCount]

/-- Digraph isomorphisms preserve the score sequence up to cardinality cast. -/
theorem Iso.scoreSeq_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (i : Fin (Fintype.card V)) :
    E.scoreSeq (Fin.cast (Fintype.card_congr φ.toEquiv) i) = D.scoreSeq i := by
  let h : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  let eW : Fin (Fintype.card W) ≃ W :=
    (finCongr h.symm).trans ((Fintype.equivFin V).symm.trans φ.toEquiv)
  rw [E.scoreSeq_eq_incSort eW, incSort_cast h, D.scoreSeq_def]
  congr 1
  ext j
  simp only [comp_apply, eW, Equiv.trans_apply, finCongr_apply]
  change E.outDegree (φ ((Fintype.equivFin V).symm ⟨j.1, _⟩)) =
    D.outDegree ((Fintype.equivFin V).symm j)
  rw [φ.outDegree_eq]

/-- Every transitive finite tournament has score sequence `fun i ↦ i.1`. -/
theorem IsTournament.scoreSeq_of_isTrans [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (htrans : IsTrans V D.Adj) : D.scoreSeq = fun i ↦ i.1 := by
  let l : LinearOrder V := hD.toLinearOrder htrans
  let eo : Fin (Fintype.card V) ≃o V := @Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl
  let e : Fin (Fintype.card V) ≃ V :=
    { toFun := fun i ↦ eo i.rev
      invFun := fun v ↦ (eo.symm v).rev
      left_inv := fun i ↦ by simp
      right_inv := fun v ↦ by simp }
  have hout (i : Fin (Fintype.card V)) : D.outDegree (e i) = i.1 := by
    classical
    rw [outDegree_eq_card_filter]
    have hcard : #{w : V | D.Adj (e i) w} = #{j : Fin (Fintype.card V) | j < i} := by
      refine Finset.card_bij (fun w _ ↦ (eo.symm w).rev) ?_ ?_ ?_
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw ⊢
        have hlt : i.rev < eo.symm w := by
          rw [← eo.lt_iff_lt, eo.apply_symm_apply]
          exact (hD.toLinearOrder_lt htrans _ _).mpr hw
        exact Fin.rev_lt_rev.mp (by simpa only [Fin.rev_rev] using hlt)
      · intro w₁ _ w₂ _ h
        exact eo.symm.injective (Fin.rev_injective h)
      · intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        refine ⟨eo j.rev, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
        exact (hD.toLinearOrder_lt htrans _ _).mp (eo.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr hj))
    exact hcard.trans (card_filter_lt_fin i)
  rw [D.scoreSeq_eq_incSort e, show D.outDegree ∘ e = fun i : Fin (Fintype.card V) ↦ i.1 from
    funext hout]
  exact TauCeti.incSort_eq_self_of_monotone fun _ _ hij ↦ hij

/-- A finite tournament `D` is transitive if and only if its score sequence is `fun i ↦ i.1`. -/
theorem IsTournament.isTrans_iff_scoreSeq_eq_val [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) : IsTrans V D.Adj ↔ D.scoreSeq = fun i ↦ i.1 := by
  refine ⟨fun htrans ↦ hD.scoreSeq_of_isTrans htrans, fun hseq ↦ ?_⟩
  classical
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort (D.outDegree ∘ (Fintype.equivFin V).symm)
  let e : Fin (Fintype.card V) ≃ V := σ.trans (Fintype.equivFin V).symm
  have hout (i : Fin (Fintype.card V)) : D.outDegree (e i) = i.1 := by
    change ((D.outDegree ∘ (Fintype.equivFin V).symm) ∘ σ) i = i.1
    rw [← hσ, ← D.scoreSeq_def, hseq]
  have hchar : ∀ (k : ℕ) (i : Fin (Fintype.card V)), i.1 = k →
      ∀ m : Fin (Fintype.card V), D.Adj (e i) (e m) ↔ m < i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik m
      let S : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun j ↦ j < i
      have hScard : #(S.image e) = i.1 := by
        rw [Finset.card_image_of_injective _ e.injective]
        exact card_filter_lt_fin i
      have hsub : S.image e ⊆ Finset.univ.filter fun w ↦ D.Adj (e i) w := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        have hji : j < i := (Finset.mem_filter.mp hj).2
        have hnot_ji : ¬ D.Adj (e j) (e i) := by
          rw [ih j.1 (hik ▸ hji) j rfl i]
          exact not_lt.mpr hji.le
        have hne : e i ≠ e j := e.injective.ne hji.ne'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hD.adj_iff_not_adj hne).mpr hnot_ji⟩
      have heq : S.image e = Finset.univ.filter fun w ↦ D.Adj (e i) w := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [← D.outDegree_eq_card_filter (e i), hout i, hScard]
      have hmem : e m ∈ Finset.univ.filter (fun w ↦ D.Adj (e i) w) ↔ e m ∈ S.image e := by
        rw [heq]
      simpa [S, e.injective.eq_iff] using hmem
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective v
  obtain ⟨k, rfl⟩ := e.surjective w
  have hji : j < i := (hchar i.1 i rfl j).mp huv
  have hkj : k < j := (hchar j.1 j rfl k).mp hvw
  exact (hchar i.1 i rfl k).mpr (hkj.trans hji)

end ScoreSequence

/-! ### 3. Vertex Charge and Parity Characterization -/

section Charge

variable {V W : Type*}

/-- The charge of a vertex `v` in a finite digraph `D`, defined as `(D.inDegree v : ℤ) -
(D.outDegree v : ℤ)`. -/
noncomputable def charge [Fintype V] (D : Digraph V) (v : V) : ℤ :=
  (D.inDegree v : ℤ) - (D.outDegree v : ℤ)

/-- Definitional unfolding of `Digraph.charge`. -/
lemma charge_def [Fintype V] (D : Digraph V) (v : V) :
    D.charge v = (D.inDegree v : ℤ) - (D.outDegree v : ℤ) := rfl

/-- Every vertex has charge `0` in the empty digraph `⊥`. -/
@[simp] theorem charge_bot [Fintype V] (v : V) : (⊥ : Digraph V).charge v = 0 := by
  simp [charge_def]

/-- Every vertex has charge `0` in the complete digraph `⊤`. -/
@[simp] theorem charge_top [Fintype V] (v : V) : (⊤ : Digraph V).charge v = 0 := by
  simp [charge_def]

/-- Reversing all arcs negates vertex charges. -/
@[simp, grind =] theorem charge_reverse [Fintype V] (D : Digraph V) (v : V) :
    D.reverse.charge v = - D.charge v := by
  simp [charge_def]

/-- The sum of charges over all vertices in a finite digraph is `0`. -/
@[simp] theorem sum_charge [Fintype V] (D : Digraph V) : ∑ v : V, D.charge v = 0 := by
  simp only [charge_def, Finset.sum_sub_distrib, ← Nat.cast_sum,
    D.sum_outDegree_eq_sum_inDegree, sub_self]

/-- Digraph isomorphisms preserve vertex charges. -/
theorem Iso.charge_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (v : V) : E.charge (φ v) = D.charge v := by
  simp [charge_def, φ.inDegree_eq v, φ.outDegree_eq v]

/-- A vertex `v` has neutral charge in `D` if `D.charge v = 0`. -/
def IsNeutralCharge [Fintype V] (D : Digraph V) (v : V) : Prop := D.charge v = 0

/-- Definitional unfolding of `Digraph.IsNeutralCharge`. -/
lemma isNeutralCharge_def [Fintype V] (D : Digraph V) (v : V) :
    D.IsNeutralCharge v = (D.charge v = 0) := rfl

/-- Characterization of neutral charge by `D.charge v = 0`. -/
@[simp, grind =] theorem isNeutralCharge_iff [Fintype V] {D : Digraph V} {v : V} :
    D.IsNeutralCharge v ↔ D.charge v = 0 := .rfl

/-- A vertex has neutral charge if and only if its indegree equals its outdegree. -/
theorem isNeutralCharge_iff_inDegree_eq_outDegree [Fintype V] {D : Digraph V} {v : V} :
    D.IsNeutralCharge v ↔ D.inDegree v = D.outDegree v := by
  rw [isNeutralCharge_iff, charge_def, sub_eq_zero]
  exact Int.ofNat_inj

/-- Arc reversal preserves and reflects neutral charge. -/
theorem isNeutralCharge_reverse_iff [Fintype V] {D : Digraph V} {v : V} :
    D.reverse.IsNeutralCharge v ↔ D.IsNeutralCharge v := by
  simp

/-- Digraph isomorphisms preserve and reflect neutral charge. -/
theorem Iso.isNeutralCharge_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : E.IsNeutralCharge (φ v) ↔ D.IsNeutralCharge v := by
  simp [φ.charge_eq v]

/-- In any finite tournament `D`, the charge of `v` equals `|V| - (2 * D.outDegree v + 1)`. -/
theorem IsTournament.charge_eq_card_sub_two_mul_outDegree [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (v : V) :
    D.charge v = (Fintype.card V : ℤ) - (2 * (D.outDegree v : ℤ) + 1) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hsum : (D.outDegree v : ℤ) + (D.inDegree v : ℤ) = (Fintype.card V : ℤ) - 1 := by
    have hnat := hD.outDegree_add_inDegree v
    omega
  rw [charge_def]
  omega

/-- A finite tournament has an even number of vertices if and only if `v` has odd charge. -/
theorem IsTournament.even_card_iff_odd_charge [Fintype V] {D : Digraph V} (hD : D.IsTournament)
    (v : V) : Even (Fintype.card V) ↔ Odd (D.charge v) := by
  rw [hD.charge_eq_card_sub_two_mul_outDegree v, ← Int.even_natCast]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · refine ⟨m - (D.outDegree v : ℤ) - 1, ?_⟩
    omega
  · refine ⟨k + (D.outDegree v : ℤ) + 1, ?_⟩
    omega

/-- A finite nonempty tournament has an even number of vertices if and only if some vertex has
odd charge. -/
theorem IsTournament.even_card_iff_exists_odd_charge [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : Even (Fintype.card V) ↔ ∃ v : V, Odd (D.charge v) := by
  refine ⟨fun heven ↦ ?_, fun ⟨v, hv⟩ ↦ (hD.even_card_iff_odd_charge v).mpr hv⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨v, (hD.even_card_iff_odd_charge v).mp heven⟩

/-- A finite nonempty tournament has an even number of vertices if and only if every vertex has
odd charge. -/
theorem IsTournament.even_card_iff_forall_odd_charge [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) : Even (Fintype.card V) ↔ ∀ v : V, Odd (D.charge v) := by
  refine ⟨fun heven v ↦ (hD.even_card_iff_odd_charge v).mp heven, fun hall ↦ ?_⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (hD.even_card_iff_odd_charge v).mpr (hall v)

end Charge

/-! ### 4. Regular Tournaments -/

section RegularTournament

variable {V W : Type*}

/-- A digraph `D` on a finite vertex type `V` is a regular tournament if `D` is a tournament and
every vertex has equal indegree and outdegree. -/
def IsRegularTournament [Fintype V] (D : Digraph V) : Prop :=
  D.IsTournament ∧ ∀ v : V, D.inDegree v = D.outDegree v

/-- Definitional unfolding of `Digraph.IsRegularTournament`. -/
lemma isRegularTournament_def [Fintype V] (D : Digraph V) :
    D.IsRegularTournament = (D.IsTournament ∧ ∀ v : V, D.inDegree v = D.outDegree v) := rfl

/-- Characterization of `Digraph.IsRegularTournament`. -/
@[grind =] theorem isRegularTournament_iff [Fintype V] {D : Digraph V} :
    D.IsRegularTournament ↔ D.IsTournament ∧ ∀ v : V, D.inDegree v = D.outDegree v := .rfl

/-- Every regular tournament is a tournament. -/
theorem IsRegularTournament.isTournament [Fintype V] {D : Digraph V} (h : D.IsRegularTournament) :
    D.IsTournament := h.1

/-- At every vertex of a regular tournament, indegree equals outdegree. -/
theorem IsRegularTournament.inDegree_eq_outDegree [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : D.inDegree v = D.outDegree v := h.2 v

/-- At every vertex of a regular tournament, outdegree equals indegree. -/
theorem IsRegularTournament.outDegree_eq_inDegree [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : D.outDegree v = D.inDegree v := (h.2 v).symm

/-- Every vertex of a regular tournament has charge `0`. -/
theorem IsRegularTournament.charge_eq_zero [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : D.charge v = 0 := by
  rw [charge_def, h.inDegree_eq_outDegree v, sub_self]

/-- Every vertex of a regular tournament has neutral charge. -/
theorem IsRegularTournament.isNeutralCharge [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : D.IsNeutralCharge v :=
  isNeutralCharge_iff.mpr (h.charge_eq_zero v)

/-- Every regular tournament is balanced (`Digraph.IsBalanced`). -/
theorem IsRegularTournament.isBalanced [Fintype V] {D : Digraph V} (h : D.IsRegularTournament) :
    D.IsBalanced := isBalanced_iff.mpr h.2

/-- A finite digraph is a regular tournament if and only if it is both a tournament and balanced. -/
theorem isRegularTournament_iff_isTournament_and_isBalanced [Fintype V] {D : Digraph V} :
    D.IsRegularTournament ↔ D.IsTournament ∧ D.IsBalanced := by
  rw [isRegularTournament_iff, isBalanced_iff]

/-- A finite digraph is a regular tournament if and only if it is a `d`-regular tournament for some
`d : ℕ`. -/
theorem isRegularTournament_iff_exists_isRegularOfDegree [Fintype V] {D : Digraph V} :
    D.IsRegularTournament ↔ D.IsTournament ∧ ∃ d : ℕ, D.IsRegularOfDegree d := by
  refine ⟨fun h ↦ ⟨h.isTournament, (Fintype.card V - 1) / 2, ?_⟩,
    fun ⟨hD, d, hreg⟩ ↦ ⟨hD, fun v ↦ (hreg.inDegree_eq v).trans (hreg.outDegree_eq v).symm⟩⟩
  rw [isRegularOfDegree_iff]
  intro v
  have hsum := h.isTournament.outDegree_add_inDegree v
  have heq := h.inDegree_eq_outDegree v
  omega

/-- Arc reversal preserves and reflects regular tournaments. -/
@[simp] theorem isRegularTournament_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsRegularTournament ↔ D.IsRegularTournament := by
  rw [isRegularTournament_iff_isTournament_and_isBalanced,
    isRegularTournament_iff_isTournament_and_isBalanced, isTournament_reverse_iff,
    isBalanced_reverse_iff]

/-- Digraph isomorphisms preserve and reflect regular tournaments. -/
theorem Iso.isRegularTournament_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsRegularTournament ↔ E.IsRegularTournament := by
  rw [isRegularTournament_iff_isTournament_and_isBalanced,
    isRegularTournament_iff_isTournament_and_isBalanced, φ.isTournament_iff, φ.isBalanced_iff]

/-- In a regular tournament, `2 * D.inDegree v = Fintype.card V - 1` for every vertex `v`. -/
theorem IsRegularTournament.two_mul_inDegree [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : 2 * D.inDegree v = Fintype.card V - 1 := by
  have hsum := h.isTournament.outDegree_add_inDegree v
  have heq := h.inDegree_eq_outDegree v
  omega

/-- In a regular tournament, `2 * D.outDegree v = Fintype.card V - 1` for every vertex `v`. -/
theorem IsRegularTournament.two_mul_outDegree [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) (v : V) : 2 * D.outDegree v = Fintype.card V - 1 := by
  rw [← h.inDegree_eq_outDegree v]
  exact h.two_mul_inDegree v

/-- Every finite nonempty regular tournament has an odd number of vertices. -/
theorem IsRegularTournament.odd_card [Fintype V] [Nonempty V] {D : Digraph V}
    (h : D.IsRegularTournament) : Odd (Fintype.card V) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hmul := h.two_mul_inDegree v
  exact ⟨D.inDegree v, by omega⟩

/-- Every entry of the score sequence of a regular tournament equals `(Fintype.card V - 1) / 2`. -/
theorem IsRegularTournament.scoreSeq_eq_const [Fintype V] {D : Digraph V}
    (h : D.IsRegularTournament) : D.scoreSeq = fun _ ↦ (Fintype.card V - 1) / 2 := by
  have hout : D.outDegree ∘ (Fintype.equivFin V).symm = fun _ ↦ (Fintype.card V - 1) / 2 := by
    ext i
    change D.outDegree ((Fintype.equivFin V).symm i) = (Fintype.card V - 1) / 2
    have hm := h.two_mul_outDegree ((Fintype.equivFin V).symm i)
    omega
  rw [scoreSeq_def, hout]
  exact TauCeti.incSort_eq_self_of_monotone fun _ _ _ ↦ le_rfl

/-- Six-way equivalence characterizing regularity among finite tournaments. -/
theorem IsTournament.tfae_isRegularTournament [Fintype V] {D : Digraph V} (hD : D.IsTournament) :
    List.TFAE
      [D.IsRegularTournament,
        ∀ u v : V, D.outDegree u = D.outDegree v,
        ∀ u v : V, D.inDegree u = D.inDegree v,
        ∀ v : V, (D.inDegree v : ℚ) = ((Fintype.card V : ℚ) - 1) / 2,
        ∀ v : V, (D.outDegree v : ℚ) = ((Fintype.card V : ℚ) - 1) / 2,
        ∀ v : V, D.charge v = 0] := by
  tfae_have 1 → 4 := by
    intro hreg v
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have h2 : (2 : ℚ) * (D.inDegree v : ℚ) = (Fintype.card V : ℚ) - 1 := by
      exact_mod_cast (show (2 * D.inDegree v : ℤ) = (Fintype.card V : ℤ) - 1 by
        have hm := hreg.two_mul_inDegree v
        omega)
    linarith
  tfae_have 4 → 3 := fun hin u v ↦ Nat.cast_injective ((hin u).trans (hin v).symm)
  tfae_have 3 → 2 := fun hin u v ↦ by
    have hu := hD.outDegree_add_inDegree u
    have hv := hD.outDegree_add_inDegree v
    have huv := hin u v
    omega
  tfae_have 2 → 1 := by
    intro hout
    refine ⟨hD, fun v ↦ ?_⟩
    let d := D.outDegree v
    have hconst : ∀ u : V, D.outDegree u = d := fun u ↦ hout u v
    have hin_const : ∀ u : V, D.inDegree u = Fintype.card V - 1 - d := fun u ↦ by
      have hu := hD.outDegree_add_inDegree u
      have hdu := hconst u
      omega
    have hsum := D.sum_outDegree_eq_sum_inDegree
    have hsum_out : ∑ u : V, D.outDegree u = Fintype.card V * d := by
      simp [hconst]
    have hsum_in : ∑ u : V, D.inDegree u = Fintype.card V * (Fintype.card V - 1 - d) := by
      simp [hin_const]
    rw [hsum_out, hsum_in] at hsum
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have hdeq : d = Fintype.card V - 1 - d := Nat.eq_of_mul_eq_mul_left hpos hsum
    have hv_sum := hD.outDegree_add_inDegree v
    omega
  tfae_have 1 → 5 := by
    intro hreg v
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have h2 : (2 : ℚ) * (D.outDegree v : ℚ) = (Fintype.card V : ℚ) - 1 := by
      exact_mod_cast (show (2 * D.outDegree v : ℤ) = (Fintype.card V : ℤ) - 1 by
        have hm := hreg.two_mul_outDegree v
        omega)
    linarith
  tfae_have 5 → 2 := fun hout u v ↦ Nat.cast_injective ((hout u).trans (hout v).symm)
  tfae_have 1 ↔ 6 := by
    rw [isRegularTournament_iff]
    refine ⟨fun ⟨_, hdeg⟩ v ↦ ?_, fun hch ↦ ⟨hD, fun v ↦ ?_⟩⟩
    · rw [charge_def, hdeg v, sub_self]
    · exact isNeutralCharge_iff_inDegree_eq_outDegree.mp (hch v)
  tfae_finish

end RegularTournament

/-! ### 5. Type-I and Type-II Regular Tournaments -/

section DistinguishedTypes

variable {V W : Type*}

/-- A regular tournament `D` is of Type-I if there exists a vertex `v` whose induced
in-neighborhood is isomorphic to its induced out-neighborhood. -/
def IsTypeIRegularTournament [Fintype V] (D : Digraph V) : Prop :=
  D.IsRegularTournament ∧
    ∃ v : V, Nonempty ((D.induce (D.inNeighborSet v)).Iso (D.induce (D.outNeighborSet v)))

/-- Definitional unfolding of `Digraph.IsTypeIRegularTournament`. -/
lemma isTypeIRegularTournament_def [Fintype V] (D : Digraph V) :
    D.IsTypeIRegularTournament =
      (D.IsRegularTournament ∧
        ∃ v : V,
          Nonempty ((D.induce (D.inNeighborSet v)).Iso (D.induce (D.outNeighborSet v)))) := rfl

/-- Characterization of `Digraph.IsTypeIRegularTournament`. -/
@[grind =] theorem isTypeIRegularTournament_iff [Fintype V] {D : Digraph V} :
    D.IsTypeIRegularTournament ↔
      D.IsRegularTournament ∧
        ∃ v : V,
          Nonempty ((D.induce (D.inNeighborSet v)).Iso (D.induce (D.outNeighborSet v))) := .rfl

/-- Every Type-I regular tournament is a regular tournament. -/
theorem IsTypeIRegularTournament.isRegularTournament [Fintype V] {D : Digraph V}
    (h : D.IsTypeIRegularTournament) : D.IsRegularTournament := h.1

/-- A regular tournament `D` is of Type-II if there exists a vertex `v` whose induced
in-neighborhood is isomorphic to the converse of its induced out-neighborhood. -/
def IsTypeIIRegularTournament [Fintype V] (D : Digraph V) : Prop :=
  D.IsRegularTournament ∧
    ∃ v : V,
      Nonempty ((D.induce (D.inNeighborSet v)).Iso (D.induce (D.outNeighborSet v)).reverse)

/-- Definitional unfolding of `Digraph.IsTypeIIRegularTournament`. -/
lemma isTypeIIRegularTournament_def [Fintype V] (D : Digraph V) :
    D.IsTypeIIRegularTournament =
      (D.IsRegularTournament ∧
        ∃ v : V,
          Nonempty ((D.induce (D.inNeighborSet v)).Iso (D.induce (D.outNeighborSet v)).reverse)) :=
  rfl

/-- Characterization of `Digraph.IsTypeIIRegularTournament`. -/
@[grind =] theorem isTypeIIRegularTournament_iff [Fintype V] {D : Digraph V} :
    D.IsTypeIIRegularTournament ↔
      D.IsRegularTournament ∧
        ∃ v : V,
          Nonempty ((D.induce (D.inNeighborSet v)).Iso (D.induce (D.outNeighborSet v)).reverse) :=
  .rfl

/-- Every Type-II regular tournament is a regular tournament. -/
theorem IsTypeIIRegularTournament.isRegularTournament [Fintype V] {D : Digraph V}
    (h : D.IsTypeIIRegularTournament) : D.IsRegularTournament := h.1

private def isoReverse {D : Digraph V} {E : Digraph W} (φ : D.Iso E) : D.reverse.Iso E.reverse where
  toEquiv := φ.toEquiv
  map_rel_iff' := φ.map_rel_iff'

private def induceInNeighborIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (D.induce (D.inNeighborSet v)).Iso (E.induce (E.inNeighborSet (φ v))) where
  toFun x := ⟨φ x.1, mem_inNeighborSet_iff.mpr (φ.map_rel_iff.mpr (mem_inNeighborSet_iff.mp x.2))⟩
  invFun y :=
    ⟨φ.symm y.1, mem_inNeighborSet_iff.mpr (φ.map_rel_iff.mp (by
      simpa only [RelIso.apply_symm_apply] using mem_inNeighborSet_iff.mp y.2))⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, induce_adj]
    exact φ.map_rel_iff

private def induceOutNeighborIso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (v : V) :
    (D.induce (D.outNeighborSet v)).Iso (E.induce (E.outNeighborSet (φ v))) where
  toFun x := ⟨φ x.1, mem_outNeighborSet_iff.mpr (φ.map_rel_iff.mpr (mem_outNeighborSet_iff.mp x.2))⟩
  invFun y :=
    ⟨φ.symm y.1, mem_outNeighborSet_iff.mpr (φ.map_rel_iff.mp (by
      simpa only [RelIso.apply_symm_apply] using mem_outNeighborSet_iff.mp y.2))⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, induce_adj]
    exact φ.map_rel_iff

private lemma isTypeIRegularTournament_of_reverse [Fintype V] {D : Digraph V}
    (h : D.IsTypeIRegularTournament) : D.reverse.IsTypeIRegularTournament := by
  refine ⟨isRegularTournament_reverse_iff.mpr h.isRegularTournament, ?_⟩
  obtain ⟨v, ⟨ψ⟩⟩ := h.2
  refine ⟨v, ?_⟩
  rw [inNeighborSet_reverse, outNeighborSet_reverse, ← reverse_induce, ← reverse_induce]
  exact ⟨isoReverse ψ.symm⟩

/-- Arc reversal preserves and reflects Type-I regular tournaments. -/
@[simp] theorem isTypeIRegularTournament_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsTypeIRegularTournament ↔ D.IsTypeIRegularTournament :=
  ⟨fun h ↦ reverse_reverse D ▸ isTypeIRegularTournament_of_reverse h,
    isTypeIRegularTournament_of_reverse⟩

private lemma isTypeIIRegularTournament_of_reverse [Fintype V] {D : Digraph V}
    (h : D.IsTypeIIRegularTournament) : D.reverse.IsTypeIIRegularTournament := by
  refine ⟨isRegularTournament_reverse_iff.mpr h.isRegularTournament, ?_⟩
  obtain ⟨v, ⟨ψ⟩⟩ := h.2
  refine ⟨v, ?_⟩
  rw [inNeighborSet_reverse, outNeighborSet_reverse, ← reverse_induce, ← reverse_induce,
    reverse_reverse]
  exact ⟨ψ.symm⟩

/-- Arc reversal preserves and reflects Type-II regular tournaments. -/
@[simp] theorem isTypeIIRegularTournament_reverse_iff [Fintype V] {D : Digraph V} :
    D.reverse.IsTypeIIRegularTournament ↔ D.IsTypeIIRegularTournament :=
  ⟨fun h ↦ reverse_reverse D ▸ isTypeIIRegularTournament_of_reverse h,
    isTypeIIRegularTournament_of_reverse⟩

private lemma isTypeIRegularTournament_of_iso [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (h : D.IsTypeIRegularTournament) :
    E.IsTypeIRegularTournament := by
  refine ⟨φ.isRegularTournament_iff.mp h.isRegularTournament, ?_⟩
  obtain ⟨v, ⟨ψ⟩⟩ := h.2
  exact ⟨φ v, ⟨(induceInNeighborIso φ v).symm.trans (ψ.trans (induceOutNeighborIso φ v))⟩⟩

/-- Digraph isomorphisms preserve and reflect Type-I regular tournaments. -/
theorem Iso.isTypeIRegularTournament_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsTypeIRegularTournament ↔ E.IsTypeIRegularTournament :=
  ⟨isTypeIRegularTournament_of_iso φ, isTypeIRegularTournament_of_iso φ.symm⟩

private lemma isTypeIIRegularTournament_of_iso [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (h : D.IsTypeIIRegularTournament) :
    E.IsTypeIIRegularTournament := by
  refine ⟨φ.isRegularTournament_iff.mp h.isRegularTournament, ?_⟩
  obtain ⟨v, ⟨ψ⟩⟩ := h.2
  exact ⟨φ v,
    ⟨(induceInNeighborIso φ v).symm.trans (ψ.trans (isoReverse (induceOutNeighborIso φ v)))⟩⟩

/-- Digraph isomorphisms preserve and reflect Type-II regular tournaments. -/
theorem Iso.isTypeIIRegularTournament_iff [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsTypeIIRegularTournament ↔ E.IsTypeIIRegularTournament :=
  ⟨isTypeIIRegularTournament_of_iso φ, isTypeIIRegularTournament_of_iso φ.symm⟩

end DistinguishedTypes

/-! ### 6. Concrete Witnesses -/

section Witnesses

private def circulantFinFive : Digraph (Fin 5) where
  Adj u v := v - u = 1 ∨ v - u = 2

private instance instDecidableRelCirculantFinFiveAdj : DecidableRel circulantFinFive.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v - u = 1 ∨ v - u = 2))

@[simp] private lemma circulantFinFive_adj (u v : Fin 5) :
    circulantFinFive.Adj u v ↔ v - u = 1 ∨ v - u = 2 := .rfl

private lemma cycFinThree_inNeighbor_zero (a : Fin 3) (ha : cycTournamentFinThree.Adj a 0) :
    a = 2 := by
  have h : ∀ u : Fin 3, cycTournamentFinThree.Adj u 0 → u = 2 := by decide
  exact h a ha

private lemma cycFinThree_outNeighbor_zero (b : Fin 3) (hb : cycTournamentFinThree.Adj 0 b) :
    b = 1 := by
  have h : ∀ u : Fin 3, cycTournamentFinThree.Adj 0 u → u = 1 := by decide
  exact h b hb

private def cycFinThreeInOutIso :
    (cycTournamentFinThree.induce (cycTournamentFinThree.inNeighborSet 0)).Iso
      (cycTournamentFinThree.induce (cycTournamentFinThree.outNeighborSet 0)) where
  toFun _ := ⟨1, mem_outNeighborSet_iff.mpr (by decide)⟩
  invFun _ := ⟨2, mem_inNeighborSet_iff.mpr (by decide)⟩
  left_inv x := Subtype.ext (cycFinThree_inNeighbor_zero x.1 (mem_inNeighborSet_iff.mp x.2)).symm
  right_inv y :=
    Subtype.ext (cycFinThree_outNeighbor_zero y.1 (mem_outNeighborSet_iff.mp y.2)).symm
  map_rel_iff' := by
    intro x y
    have hfalse1 :
        ¬ (cycTournamentFinThree.induce (cycTournamentFinThree.outNeighborSet 0)).Adj
            ⟨1, mem_outNeighborSet_iff.mpr (by decide)⟩
            ⟨1, mem_outNeighborSet_iff.mpr (by decide)⟩ := by
      rw [induce_adj]
      exact isTournament_cycTournamentFinThree.isLoopless.not_adj_self 1
    have hx : x.1 = 2 := cycFinThree_inNeighbor_zero x.1 (mem_inNeighborSet_iff.mp x.2)
    have hy : y.1 = 2 := cycFinThree_inNeighbor_zero y.1 (mem_inNeighborSet_iff.mp y.2)
    have hfalse2 :
        ¬ (cycTournamentFinThree.induce (cycTournamentFinThree.inNeighborSet 0)).Adj x y := by
      rw [induce_adj, hx, hy]
      exact isTournament_cycTournamentFinThree.isLoopless.not_adj_self 2
    exact iff_of_false hfalse1 hfalse2

/-- The cyclic `3`-tournament `cycTournamentFinThree` is a regular tournament. -/
theorem isRegularTournament_cycTournamentFinThree :
    cycTournamentFinThree.IsRegularTournament := by
  refine ⟨isTournament_cycTournamentFinThree, fun v ↦ ?_⟩
  rw [inDegree_eq_card_filter, outDegree_eq_card_filter]
  fin_cases v <;> decide

/-- The cyclic `3`-tournament `cycTournamentFinThree` is a Type-I regular tournament. -/
theorem isTypeIRegularTournament_cycTournamentFinThree :
    cycTournamentFinThree.IsTypeIRegularTournament :=
  ⟨isRegularTournament_cycTournamentFinThree, 0, ⟨cycFinThreeInOutIso⟩⟩

/-- The cyclic `3`-tournament `cycTournamentFinThree` is a Type-II regular tournament. -/
theorem isTypeIIRegularTournament_cycTournamentFinThree :
    cycTournamentFinThree.IsTypeIIRegularTournament := by
  refine ⟨isRegularTournament_cycTournamentFinThree, 0, ⟨{
    toEquiv := cycFinThreeInOutIso.toEquiv
    map_rel_iff' := ?_ }⟩⟩
  intro x y
  have hfalse1 :
      ¬ (cycTournamentFinThree.induce (cycTournamentFinThree.outNeighborSet 0)).reverse.Adj
          ⟨1, mem_outNeighborSet_iff.mpr (by decide)⟩
          ⟨1, mem_outNeighborSet_iff.mpr (by decide)⟩ := by
    rw [reverse_adj, induce_adj]
    exact isTournament_cycTournamentFinThree.isLoopless.not_adj_self 1
  have hx : x.1 = 2 := cycFinThree_inNeighbor_zero x.1 (mem_inNeighborSet_iff.mp x.2)
  have hy : y.1 = 2 := cycFinThree_inNeighbor_zero y.1 (mem_inNeighborSet_iff.mp y.2)
  have hfalse2 :
      ¬ (cycTournamentFinThree.induce (cycTournamentFinThree.inNeighborSet 0)).Adj x y := by
    rw [induce_adj, hx, hy]
    exact isTournament_cycTournamentFinThree.isLoopless.not_adj_self 2
  exact iff_of_false hfalse1 hfalse2

/-- The `5`-vertex circulant tournament witnesses non-trivial Type-I and Type-II regular
tournaments whose vertex neighborhoods contain directed arcs. -/
theorem exists_fin5_typeI_and_typeII_regularTournament :
    ∃ D : Digraph (Fin 5), D.IsTypeIRegularTournament ∧ D.IsTypeIIRegularTournament := by
  have hdich : ∀ u v : Fin 5, u ≠ v →
      (circulantFinFive.Adj u v ↔ ¬ circulantFinFive.Adj v u) := by decide
  have htour : circulantFinFive.IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
    exact ⟨by decide, fun u v hne ↦ hdich u v hne⟩
  have hreg : circulantFinFive.IsRegularTournament := by
    refine ⟨htour, fun v ↦ ?_⟩
    rw [inDegree_eq_card_filter, outDegree_eq_card_filter]
    fin_cases v <;> decide
  have hmem_in_to_out₁ :
      ∀ x : Fin 5, circulantFinFive.Adj x 0 → circulantFinFive.Adj 0 (x + 3) := by decide
  have hmem_out_to_in₁ :
      ∀ y : Fin 5, circulantFinFive.Adj 0 y → circulantFinFive.Adj (y + 2) 0 := by decide
  have hadd₁ : ∀ a : Fin 5, a + 3 + 2 = a := by decide
  have hadd₂ : ∀ a : Fin 5, a + 2 + 3 = a := by decide
  have hsub₁ : ∀ a b : Fin 5, (b + 3) - (a + 3) = b - a := by decide
  let isoI :
      (circulantFinFive.induce (circulantFinFive.inNeighborSet 0)).Iso
        (circulantFinFive.induce (circulantFinFive.outNeighborSet 0)) :=
    { toFun := fun x ↦ ⟨x.1 + 3, mem_outNeighborSet_iff.mpr
        (hmem_in_to_out₁ x.1 (mem_inNeighborSet_iff.mp x.2))⟩
      invFun := fun y ↦ ⟨y.1 + 2, mem_inNeighborSet_iff.mpr
        (hmem_out_to_in₁ y.1 (mem_outNeighborSet_iff.mp y.2))⟩
      left_inv := fun x ↦ Subtype.ext (hadd₁ x.1)
      right_inv := fun y ↦ Subtype.ext (hadd₂ y.1)
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, induce_adj, circulantFinFive_adj, hsub₁] }
  have hmem_in_to_out₂ :
      ∀ x : Fin 5, circulantFinFive.Adj x 0 → circulantFinFive.Adj 0 (-x) := by decide
  have hmem_out_to_in₂ :
      ∀ y : Fin 5, circulantFinFive.Adj 0 y → circulantFinFive.Adj (-y) 0 := by decide
  have hsub₂ : ∀ a b : Fin 5, (-a) - (-b) = b - a := by decide
  let isoII :
      (circulantFinFive.induce (circulantFinFive.inNeighborSet 0)).Iso
        (circulantFinFive.induce (circulantFinFive.outNeighborSet 0)).reverse :=
    { toFun := fun x ↦ ⟨-x.1, mem_outNeighborSet_iff.mpr
        (hmem_in_to_out₂ x.1 (mem_inNeighborSet_iff.mp x.2))⟩
      invFun := fun y ↦ ⟨-y.1, mem_inNeighborSet_iff.mpr
        (hmem_out_to_in₂ y.1 (mem_outNeighborSet_iff.mp y.2))⟩
      left_inv := fun x ↦ Subtype.ext (neg_neg x.1)
      right_inv := fun y ↦ Subtype.ext (neg_neg y.1)
      map_rel_iff' := by
        intro x y
        simp only [Equiv.coe_fn_mk, reverse_adj, induce_adj, circulantFinFive_adj, hsub₂] }
  exact ⟨circulantFinFive, ⟨hreg, 0, ⟨isoI⟩⟩, ⟨hreg, 0, ⟨isoII⟩⟩⟩

/-- The transitive `3`-tournament `ofLinearOrder` on `Fin 3` is not regular. -/
theorem not_isRegularTournament_ofLinearOrder_fin3 :
    ¬ (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsRegularTournament := by
  intro hreg
  have hin0 : (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).inDegree 0 = 0 :=
    inDegree_eq_zero_iff.mpr fun w hw ↦ Nat.not_lt_zero w.1 hw
  have hout0 : 0 < (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).outDegree 0 :=
    outDegree_pos_iff.mpr ⟨1, by simp⟩
  have heq := hreg.inDegree_eq_outDegree 0
  omega

end Witnesses

end Digraph
