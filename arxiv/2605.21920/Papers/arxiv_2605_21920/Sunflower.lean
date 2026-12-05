module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Papers.arxiv_2605_21920.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5a: Feasibility, Sunflower Lemma, and Constructive Sunflower Finder

This module formalizes the decision problem for minimum sum set cover (`main.tex:867-869`), the
Sunflower Lemma (`main.tex:874-876`) bridged directly to
`CslibFrontier.Foundations.Combinatorics.Sunflower`, the sunflower core-hitting lemma
(`main.tex:878`), and a constructive polynomial-time Erdős–Rado sunflower algorithm in
`Cslib.Algorithms.Lean.TimeM ℕ`.

## Main definitions

- `Papers.«arxiv-2605.21920».IsFeasibleMSSC`: decision predicate asserting the existence of a
  vertex ordering `σ` of `H` with `coverSize H σ ≤ k` and `sumCoverCost H σ ≤ w`.
- `Papers.«arxiv-2605.21920».subsetOrderingEdgePos`,
  `Papers.«arxiv-2605.21920».subsetOrderingCost`: cost of a bijection `π : ↥S ≃ Fin S.ncard`
  of a set cover `S`.
- `Papers.«arxiv-2605.21920».findSunflowerM`: constructive, polynomial-time Erdős–Rado sunflower
  finder in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main results

- `Papers.«arxiv-2605.21920».isFeasibleMSSC_iff_exists_setCover_ordering`: equivalence between
  full-ordering feasibility (`main.tex:869`) and set-cover permutation feasibility
  (`main.tex:867`).
- `Papers.«arxiv-2605.21920».sunflower_lemma_paper_bound`: bridge to
  `Cslib.containsSunflower_of_forall_card_le` for the threshold `r · r! · (k - 1)^r`.
- `Papers.«arxiv-2605.21920».exists_mem_core_of_isVertexCover_of_sunflower`: any set cover of size
  at most `k` intersects the core of every `(k + 1)`-petal sunflower.
- `Papers.«arxiv-2605.21920».sunflower_lemma_constructive`: correctness and verified polynomial
  running-time bound `O(r^3 k |E(H)|)` for `findSunflowerM`.
-/

public section

namespace Papers.arxiv_2605_21920

open Cslib.Algorithms.Lean
open scoped Hypergraph

section Feasibility

variable {V : Type*}

/-- Feasibility predicate for the decision version of MSSC (`main.tex:869`): there exists a vertex
ordering `σ` of `H` with implied cover size `|S_σ| ≤ k` and total cost `≤ w`. -/
@[expose] def IsFeasibleMSSC (H : Hypergraph V) (k w : ℕ) : Prop :=
  ∃ σ : VertexOrdering H, coverSize H σ ≤ k ∧ sumCoverCost H σ ≤ w

/-- The `1`-indexed cover position of hyperedge `e` under a permutation `π : ↥S ≃ Fin S.ncard` of
a set cover `S`. -/
noncomputable def subsetOrderingEdgePos (S : Set V) (π : ↥S ≃ Fin S.ncard)
    (e : Set V) : ℕ :=
  sInf { m : ℕ | ∃ v : ↥S, (v : V) ∈ e ∧ (π v).1 + 1 = m }

/-- If `v ∈ S` lies in `e`, then `subsetOrderingEdgePos S π e ≤ (π v).1 + 1`. -/
theorem subsetOrderingEdgePos_le_of_mem {S : Set V} {π : ↥S ≃ Fin S.ncard} {e : Set V} {v : ↥S}
    (hv : (v : V) ∈ e) : subsetOrderingEdgePos S π e ≤ (π v).1 + 1 :=
  Nat.sInf_le ⟨v, hv, rfl⟩

/-- If `e` meets `S` and every vertex of `e ∩ S` has `1`-indexed position at least `m`, then
`m ≤ subsetOrderingEdgePos S π e`. -/
theorem le_subsetOrderingEdgePos_of_forall {S : Set V} {π : ↥S ≃ Fin S.ncard} {e : Set V}
    {m : ℕ} (hne : ∃ v : ↥S, (v : V) ∈ e) (h : ∀ v : ↥S, (v : V) ∈ e → m ≤ (π v).1 + 1) :
    m ≤ subsetOrderingEdgePos S π e := by
  obtain ⟨v₀, hv₀⟩ := hne
  exact le_csInf ⟨(π v₀).1 + 1, v₀, hv₀, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)

/-- The total MSSC cost of a permutation `π : ↥S ≃ Fin S.ncard` of a set cover `S` of `H`
(`main.tex:867, 908-910`). -/
noncomputable def subsetOrderingCost (H : Hypergraph V) (hV : V(H).Finite)
    (S : Set V) (π : ↥S ≃ Fin S.ncard) : ℕ :=
  ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, subsetOrderingEdgePos S π e

/-- Express `subsetOrderingCost` as the sum of `subsetOrderingEdgePos` over `E(H)`. -/
theorem subsetOrderingCost_eq_sum (H : Hypergraph V) (hV : V(H).Finite)
    (S : Set V) (π : ↥S ≃ Fin S.ncard) :
    subsetOrderingCost H hV S π =
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, subsetOrderingEdgePos S π e := by
  rfl

/-- Equivalence between the ordering formulation (`main.tex:869`) and the subset-permutation
formulation (`main.tex:867`) of feasible MSSC instances. -/
theorem isFeasibleMSSC_iff_exists_setCover_ordering {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (k w : ℕ) :
    IsFeasibleMSSC H k w ↔
      ∃ (S : Set V) (_ : S ⊆ V(H)) (π : ↥S ≃ Fin S.ncard),
        H.IsVertexCover S ∧ S.ncard ≤ k ∧ subsetOrderingCost H hV S π ≤ w := by
  classical
  constructor
  · rintro ⟨σ, hcov_le, hcost_le⟩
    let S : Set V := prefixSet H σ (coverSize H σ)
    have hS_sub : S ⊆ V(H) := prefixSet_subset_vertexSet H σ (coverSize H σ)
    have hcs_le_ord : coverSize H σ ≤ H.order := coverSize_le_order hne σ
    have hS_card : S.ncard = coverSize H σ := prefixSet_ncard H σ hcs_le_ord
    have hS_cov : H.IsVertexCover S := isVertexCover_prefixSet_coverSize hV hne σ
    let π : ↥S ≃ Fin S.ncard :=
      { toFun := fun v => ⟨(σ ⟨v.1, hS_sub v.2⟩).1, by
          have := (mem_prefixSet_iff (H := H) (σ := σ) (k := coverSize H σ)
            (v := ⟨v.1, hS_sub v.2⟩)).mp v.2
          omega⟩
        invFun := fun i => ⟨(σ.symm ⟨i.1, by have := i.2; omega⟩ : V),
          mem_prefixSet_val_iff.mpr
            ⟨⟨i.1, by have := i.2; omega⟩, by dsimp; have := i.2; omega, rfl⟩⟩
        left_inv := fun v => Subtype.ext (by
          change (σ.symm (σ ⟨v.1, hS_sub v.2⟩) : V) = v.1
          rw [Equiv.symm_apply_apply])
        right_inv := fun i => Fin.ext (by
          change (σ ⟨(σ.symm ⟨i.1, by omega⟩ : V), _⟩).1 = i.1
          have hsub : (⟨(σ.symm ⟨i.1, by omega⟩ : V), (σ.symm ⟨i.1, by omega⟩).2⟩ : ↥V(H)) =
              σ.symm ⟨i.1, by omega⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply]) }
    refine ⟨S, hS_sub, π, hS_cov, by omega, ?_⟩
    rw [subsetOrderingCost]
    have hsum := sumCoverCost_eq_sum_edgeCoverPos hV hne σ
    have hpos_eq : ∀ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset,
        subsetOrderingEdgePos S π e = edgeCoverPos H σ e := by
      intro e he
      have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
      obtain ⟨v, hve, hvpos⟩ := exists_mem_edgeCoverPos_eq hne σ heE
      have hv_lt : (σ v).1 < coverSize H σ := by
        have h1 := edgeCoverPos_le_coverSize hV σ heE
        omega
      have hvS : (v : V) ∈ S := (mem_prefixSet_iff (v := v)).mpr hv_lt
      apply le_antisymm
      · refine Nat.sInf_le ⟨⟨v.1, hvS⟩, hve, ?_⟩
        change (σ ⟨v.1, hS_sub hvS⟩).1 + 1 = edgeCoverPos H σ e
        have : (⟨v.1, hS_sub hvS⟩ : ↥V(H)) = v := Subtype.ext rfl
        rw [this, hvpos]
      · refine le_csInf ?_ ?_
        · exact ⟨(π ⟨v.1, hvS⟩).1 + 1, ⟨v.1, hvS⟩, hve, rfl⟩
        · rintro m ⟨u, hue, rfl⟩
          exact edgeCoverPos_le_of_mem σ (v := ⟨u.1, hS_sub u.2⟩) hue
    rw [Finset.sum_congr rfl hpos_eq, ← hsum]
    exact hcost_le
  · rintro ⟨S, hS_sub, π, hS_cov, hS_le, hcost_le⟩
    have hSf : S.Finite := hV.subset hS_sub
    have hRf : (V(H) \ S).Finite := hV.sdiff
    have : Fintype ↥S := hSf.fintype
    have : Fintype ↥(V(H) \ S) := hRf.fintype
    have hord_split : S.ncard + (V(H) \ S).ncard = H.order := by
      rw [Hypergraph.order_def, ← Set.ncard_union_eq Set.disjoint_sdiff_right hSf hRf,
        Set.union_sdiff_cancel hS_sub]
    have hRcard : Fintype.card ↥(V(H) \ S) = (V(H) \ S).ncard := by
      rw [Set.ncard_def, ← Nat.card_eq_fintype_card]; rfl
    let eR : ↥(V(H) \ S) ≃ Fin (V(H) \ S).ncard :=
      (Fintype.equivFin _).trans (finCongr hRcard)
    let σ : VertexOrdering H :=
      { toFun := fun v =>
          if hv : (v : V) ∈ S then
            ⟨(π ⟨v.1, hv⟩).1, by have := (π ⟨v.1, hv⟩).2; omega⟩
          else
            ⟨S.ncard + (eR ⟨v.1, v.2, hv⟩).1, by have := (eR ⟨v.1, v.2, hv⟩).2; omega⟩
        invFun := fun i =>
          if hi : i.1 < S.ncard then
            ⟨(π.symm ⟨i.1, hi⟩).1, hS_sub (π.symm ⟨i.1, hi⟩).2⟩
          else
            ⟨(eR.symm ⟨i.1 - S.ncard, by have := i.2; omega⟩).1,
              (eR.symm ⟨i.1 - S.ncard, by have := i.2; omega⟩).2.1⟩
        left_inv := fun v => by
          by_cases hv : (v : V) ∈ S
          · simp only [hv, ↓reduceDIte]
            have hlt : (π ⟨v.1, hv⟩).1 < S.ncard := (π _).2
            simp only [hlt, ↓reduceDIte]
            apply Subtype.ext
            change (π.symm (π ⟨v.1, hv⟩)).1 = v.1
            rw [Equiv.symm_apply_apply]
          · simp only [hv, ↓reduceDIte]
            have hnot : ¬ S.ncard + (eR ⟨v.1, v.2, hv⟩).1 < S.ncard := by omega
            simp only [hnot, ↓reduceDIte]
            apply Subtype.ext
            have hfin : (⟨S.ncard + (eR ⟨v.1, v.2, hv⟩).1 - S.ncard, by
                have := (eR ⟨v.1, v.2, hv⟩).2; omega⟩ : Fin (V(H) \ S).ncard) =
                eR ⟨v.1, v.2, hv⟩ := Fin.ext (by dsimp; omega)
            change (eR.symm _).1 = v.1
            rw [hfin, Equiv.symm_apply_apply]
        right_inv := fun i => by
          by_cases hi : i.1 < S.ncard
          · simp only [hi, ↓reduceDIte]
            have hv : (π.symm ⟨i.1, hi⟩).1 ∈ S := (π.symm _).2
            simp only [hv, ↓reduceDIte]
            apply Fin.ext
            change (π (π.symm ⟨i.1, hi⟩)).1 = i.1
            rw [Equiv.apply_symm_apply]
          · simp only [hi, ↓reduceDIte]
            have hv : (eR.symm ⟨i.1 - S.ncard, by have := i.2; omega⟩).1 ∉ S :=
              (eR.symm _).2.2
            simp only [hv, ↓reduceDIte]
            apply Fin.ext
            dsimp only
            have hsub : (⟨(eR.symm ⟨i.1 - S.ncard, by have := i.2; omega⟩).1,
                (eR.symm ⟨i.1 - S.ncard, by have := i.2; omega⟩).2.1, hv⟩ : ↥(V(H) \ S)) =
                eR.symm ⟨i.1 - S.ncard, by have := i.2; omega⟩ := Subtype.ext rfl
            rw [hsub, Equiv.apply_symm_apply]
            dsimp; omega }
    have hpos_eq : ∀ e ∈ E(H), edgeCoverPos H σ e = subsetOrderingEdgePos S π e := by
      intro e he
      obtain ⟨x, hxe, hxS⟩ := hS_cov e he
      have hne_sub : { m : ℕ | ∃ v : ↥S, (v : V) ∈ e ∧ (π v).1 + 1 = m }.Nonempty :=
        ⟨(π ⟨x, hxS⟩).1 + 1, ⟨x, hxS⟩, hxe, rfl⟩
      have hsub_le_card : subsetOrderingEdgePos S π e ≤ S.ncard := by
        unfold subsetOrderingEdgePos
        have hle := Nat.sInf_le (s := { m : ℕ | ∃ v : ↥S, (v : V) ∈ e ∧ (π v).1 + 1 = m })
          ⟨⟨x, hxS⟩, hxe, rfl⟩
        have := (π ⟨x, hxS⟩).2
        omega
      apply le_antisymm
      · obtain ⟨u, hue, hu⟩ := Nat.sInf_mem hne_sub
        unfold subsetOrderingEdgePos
        rw [← hu]
        have hle := edgeCoverPos_le_of_mem σ (v := ⟨u.1, hS_sub u.2⟩) hue
        dsimp only [σ, Equiv.coe_fn_mk] at hle
        simp only [u.2, ↓reduceDIte] at hle
        exact hle
      · obtain ⟨v, hve, hv⟩ := exists_mem_edgeCoverPos_eq hne σ he
        rw [hv]
        by_cases hvS : (v : V) ∈ S
        · have hσv : (σ v).1 = (π ⟨v.1, hvS⟩).1 := by
            dsimp only [σ, Equiv.coe_fn_mk]
            simp only [hvS, ↓reduceDIte]
          rw [hσv]
          exact Nat.sInf_le ⟨⟨v.1, hvS⟩, hve, rfl⟩
        · have hσv : S.ncard ≤ (σ v).1 := by
            dsimp only [σ, Equiv.coe_fn_mk]
            simp only [hvS, ↓reduceDIte]
            omega
          omega
    refine ⟨σ, ?_, ?_⟩
    · refine coverSize_le_of_forall σ fun e he => ?_
      rw [hpos_eq e he]
      obtain ⟨x, hxe, hxS⟩ := hS_cov e he
      unfold subsetOrderingEdgePos
      have hle := Nat.sInf_le (s := { m : ℕ | ∃ v : ↥S, (v : V) ∈ e ∧ (π v).1 + 1 = m })
        ⟨⟨x, hxS⟩, hxe, rfl⟩
      have := (π ⟨x, hxS⟩).2
      omega
    · rw [sumCoverCost_eq_sum_edgeCoverPos hV hne σ]
      have hcongr : ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet hV).toFinset, edgeCoverPos H σ e =
          subsetOrderingCost H hV S π :=
        Finset.sum_congr rfl fun e he => hpos_eq e ((Set.Finite.mem_toFinset _).mp he)
      rw [hcongr]
      exact hcost_le

end Feasibility

section SunflowerLemma

variable {V : Type*} [DecidableEq V]

/-- **Sunflower Lemma (`main.tex:874-876`, existential statement)**: if a finite family `F` of
sets of size at most `r ≥ 1` has more than `r * r! * (k - 1)^r` sets (`k ≥ 1`), then `F` contains
a sunflower with `k` petals. Proved directly from `Cslib.containsSunflower_of_forall_card_le`. -/
theorem sunflower_lemma_paper_bound {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (F : Finset (Finset V)) (hcard : ∀ e ∈ F, e.card ≤ r)
    (hlarge : r * r.factorial * (k - 1) ^ r < F.card) :
    Cslib.ContainsSunflower k F := by
  by_cases hk1 : k = 1
  · subst hk1
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hs⟩ := hne
    refine ⟨{s}, Finset.singleton_subset_iff.mpr hs, Finset.card_singleton s, s, ?_⟩
    refine ⟨fun t ht => by rw [Finset.mem_singleton.mp ht], ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · have hle : Cslib.sunflowerBound k r ≤ r * r.factorial * (k - 1) ^ r := by
      rw [Cslib.sunflowerBound]
      have h1 : 1 * (r.factorial * (k - 1) ^ r) ≤ r * (r.factorial * (k - 1) ^ r) :=
        Nat.mul_le_mul_right _ hr
      calc (k - 1) ^ r * r.factorial
          = 1 * (r.factorial * (k - 1) ^ r) := by ring
        _ ≤ r * (r.factorial * (k - 1) ^ r) := h1
        _ = r * r.factorial * (k - 1) ^ r := by ring
    exact Cslib.containsSunflower_of_forall_card_le k r F hcard (lt_of_le_of_lt hle hlarge)

/-- **Core-hitting lemma (`main.tex:878, 931`)**: if `P` is a sunflower of `k + 1` hyperedges in
`H` with core `K`, then every set cover `S` of `H` of size at most `k` contains some vertex of
`K`. -/
theorem exists_mem_core_of_isVertexCover_of_sunflower {H : Hypergraph V}
    {P : Finset (Finset V)} {K : Finset V} {S : Set V} {k : ℕ}
    (hP_sub : ∀ e ∈ P, (e : Set V) ∈ E(H))
    (hP_card : P.card = k + 1)
    (hsun : Cslib.IsSunflower P K)
    (hSf : S.Finite) (hS_cov : H.IsVertexCover S) (hS_card : S.ncard ≤ k) :
    ∃ v ∈ K, v ∈ S := by
  classical
  by_contra hnone
  push Not at hnone
  have hpick : ∀ e ∈ P, ∃ v ∈ e, v ∈ S ∧ v ∉ K := by
    intro e he
    obtain ⟨v, hve, hvS⟩ := hS_cov (e : Set V) (hP_sub e he)
    exact ⟨v, Finset.mem_coe.mp hve, hvS, fun hvK => hnone v hvK hvS⟩
  choose f hf_mem hfS hfnotK using hpick
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let g : Finset V → V := fun e => if h : e ∈ P then f e h else f e0 he0
  let Sfin : Finset V := hSf.toFinset
  have hle : P.card ≤ Sfin.card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro e he
      have he' : e ∈ P := he
      simp only [g, he', ↓reduceDIte]
      exact hSf.mem_toFinset.mpr (hfS e he')
    · intro e₁ he₁ e₂ he₂ heq
      have he₁' : e₁ ∈ P := he₁
      have he₂' : e₂ ∈ P := he₂
      simp only [g, he₁', he₂', ↓reduceDIte] at heq
      by_contra hne
      have hinter : e₁ ∩ e₂ = K := hsun.2 he₁' he₂' hne
      have hv_in : f e₁ he₁' ∈ e₁ ∩ e₂ :=
        Finset.mem_inter.mpr ⟨hf_mem e₁ he₁', heq ▸ hf_mem e₂ he₂'⟩
      rw [hinter] at hv_in
      exact hfnotK e₁ he₁' hv_in
  have hSfin_card : Sfin.card = S.ncard := (Set.ncard_eq_toFinset_card S hSf).symm
  omega

end SunflowerLemma

section ConstructiveSunflower

section UntypedHelpers

variable {V α : Type*}

/-- Timed flattening of the second components of a list of pairs. -/
def flattenSecondM : List (α × List V) → TimeM ℕ (List V)
  | [] => pure []
  | p :: ps => do
    TimeM.tick (p.2.length : ℕ)
    let rest : List V ← flattenSecondM ps
    pure (p.2 ++ rest)

private lemma flattenSecondM_ret (ps : List (α × List V)) :
    (flattenSecondM ps).ret = (ps.map Prod.snd).flatten := by
  induction ps with
  | nil => simp [flattenSecondM]
  | cons p ps ih =>
    unfold flattenSecondM
    rw [TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure, ih]
    simp

private lemma flattenSecondM_time_le {w : ℕ} (ps : List (α × List V))
    (hps : ∀ p ∈ ps, p.2.length ≤ w) :
    (flattenSecondM ps).time ≤ ps.length * w := by
  induction ps with
  | nil => simp [flattenSecondM]
  | cons p ps ih =>
    unfold flattenSecondM
    rw [TimeM.time_bind, TimeM.time_tick, TimeM.time_bind, TimeM.time_pure, add_zero]
    have hp_len : p.2.length ≤ w := hps p (List.mem_cons_self ..)
    have hr := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    simp only [List.length_cons]
    nlinarith

private lemma sum_map_le_length_mul_max (U : List V) (f : V → ℕ) (M : ℕ)
    (hM : ∀ x ∈ U, f x ≤ M) :
    (U.map f).sum ≤ U.length * M := by
  induction U with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hM u (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hM y (List.mem_cons_of_mem u hy))
    nlinarith

end UntypedHelpers

variable {V α : Type*} [DecidableEq V]

/-- Timed list membership test in `TimeM ℕ Bool`. -/
def memM (x : V) : List V → TimeM ℕ Bool
  | [] => pure false
  | y :: ys => do
    TimeM.tick (1 : ℕ)
    if x = y then pure true else memM x ys

/-- Return-value specification for `memM`. -/
theorem memM_ret (x : V) (ys : List V) : (memM x ys).ret = decide (x ∈ ys) := by
  induction ys with
  | nil => simp [memM]
  | cons y ys ih =>
    unfold memM
    rw [TimeM.ret_bind]
    by_cases h : x = y
    · subst h; simp
    · simp only [h, ↓reduceIte, ih, List.mem_cons, false_or]

/-- Running-time bound for `memM`. -/
theorem memM_time_le (x : V) (ys : List V) : (memM x ys).time ≤ ys.length := by
  induction ys with
  | nil => simp [memM]
  | cons y ys ih =>
    unfold memM
    rw [TimeM.time_bind, TimeM.time_tick]
    by_cases h : x = y
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_cons]
      omega

/-- Timed disjointness test for two vertex lists in `TimeM ℕ Bool`. -/
def disjointM : List V → List V → TimeM ℕ Bool
  | [], _ => pure true
  | x :: xs, b => do
    let hit : Bool ← memM x b
    if hit then pure false else disjointM xs b

private lemma disjointM_ret (a b : List V) :
    (disjointM a b).ret = decide (Disjoint a.toFinset b.toFinset) := by
  induction a with
  | nil => simp [disjointM]
  | cons x xs ih =>
    unfold disjointM
    rw [TimeM.ret_bind, memM_ret]
    by_cases hx : x ∈ b
    · simp only [hx, decide_true, ↓reduceIte, TimeM.ret_pure]
      have hnot : ¬ Disjoint (x :: xs).toFinset b.toFinset := by
        rw [Finset.disjoint_left]
        push Not
        exact ⟨x, by simp, List.mem_toFinset.mpr hx⟩
      rw [decide_eq_false hnot]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      congr 1
      simp only [List.toFinset_cons, Finset.disjoint_insert_left, List.mem_toFinset, hx,
        not_false_eq_true, true_and]

private lemma disjointM_time_le (a b : List V) :
    (disjointM a b).time ≤ a.length * b.length := by
  induction a with
  | nil => simp [disjointM]
  | cons x xs ih =>
    unfold disjointM
    rw [TimeM.time_bind]
    have hm := memM_time_le x b
    cases (memM x b).ret
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      nlinarith
    · simp only [↓reduceIte, TimeM.time_pure, add_zero, List.length_cons]
      nlinarith

/-- Timed check whether `e` is disjoint from every set in an accumulator list of pairs. -/
def disjointAllM (e : List V) : List (α × List V) → TimeM ℕ Bool
  | [] => pure true
  | d :: ds => do
    let ok : Bool ← disjointM e d.2
    if ok then disjointAllM e ds else pure false

private lemma disjointAllM_ret (e : List V) (ds : List (α × List V)) :
    (disjointAllM e ds).ret = decide (∀ d ∈ ds, Disjoint e.toFinset d.2.toFinset) := by
  induction ds with
  | nil => simp [disjointAllM]
  | cons d ds ih =>
    unfold disjointAllM
    rw [TimeM.ret_bind, disjointM_ret]
    by_cases hd : Disjoint e.toFinset d.2.toFinset
    · simp only [hd, decide_true, ↓reduceIte, ih]
      congr 1
      simp only [List.mem_cons, forall_eq_or_imp, hd, true_and]
    · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure]
      have hnot : ¬ ∀ x ∈ d :: ds, Disjoint e.toFinset x.2.toFinset := fun h =>
        hd (h d (List.mem_cons_self ..))
      rw [decide_eq_false hnot]

private lemma disjointAllM_time_le {w : ℕ} (e : List V) (ds : List (α × List V))
    (he : e.length ≤ w) (hds : ∀ d ∈ ds, d.2.length ≤ w) :
    (disjointAllM e ds).time ≤ ds.length * w ^ 2 := by
  induction ds with
  | nil => simp [disjointAllM]
  | cons d ds ih =>
    unfold disjointAllM
    rw [TimeM.time_bind]
    have hd_len : d.2.length ≤ w := hds d (List.mem_cons_self ..)
    have hm : (disjointM e d.2).time ≤ w ^ 2 :=
      (disjointM_time_le e d.2).trans (by nlinarith)
    cases (disjointM e d.2).ret
    · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_pure, add_zero, List.length_cons]
      nlinarith
    · simp only [↓reduceIte, List.length_cons]
      have hrest := ih (fun x hx => hds x (List.mem_cons_of_mem d hx))
      nlinarith

/-- Greedy maximal pairwise-disjoint subfamily finder capped at size `k`, in `TimeM ℕ`. -/
def greedyDisjointM (k : ℕ) :
    List (α × List V) → List (α × List V) → TimeM ℕ (List (α × List V))
  | [], acc => pure acc
  | p :: ps, acc =>
    if k ≤ acc.length then pure acc
    else
      TimeM.bind (TimeM.tick.{0, 0} (1 : ℕ)) fun _ =>
        TimeM.bind (disjointAllM p.2 acc) fun ok =>
          if ok then greedyDisjointM k ps (p :: acc) else greedyDisjointM k ps acc

private lemma ret_tbind {T γ δ : Type*} [Add T] (m : TimeM T γ) (f : γ → TimeM T δ) :
    (TimeM.bind m f).ret = (f m.ret).ret := rfl

private lemma time_tbind {T γ δ : Type*} [Add T] (m : TimeM T γ) (f : γ → TimeM T δ) :
    (TimeM.bind m f).time = m.time + (f m.ret).time := rfl

private lemma greedyDisjointM_time_le {w : ℕ} (k : ℕ) (ps acc : List (α × List V))
    (hps : ∀ p ∈ ps, p.2.length ≤ w) (hacc : ∀ d ∈ acc, d.2.length ≤ w) :
    (greedyDisjointM k ps acc).time ≤ ps.length * (k * w ^ 2 + 1) := by
  induction ps generalizing acc with
  | nil => simp [greedyDisjointM]
  | cons p ps ih =>
    unfold greedyDisjointM
    by_cases hk : k ≤ acc.length
    · simp [hk]
    · simp only [hk, ↓reduceIte, time_tbind, TimeM.time_tick, List.length_cons]
      have hp_len : p.2.length ≤ w := hps p (List.mem_cons_self ..)
      have hda := disjointAllM_time_le p.2 acc hp_len hacc
      have hacc_lt : acc.length ≤ k := by omega
      have hda' : (disjointAllM p.2 acc).time ≤ k * w ^ 2 :=
        hda.trans (Nat.mul_le_mul_right _ hacc_lt)
      have hps' : ∀ q ∈ ps, q.2.length ≤ w := fun q hq => hps q (List.mem_cons_of_mem p hq)
      cases (disjointAllM p.2 acc).ret
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrest := ih acc hps' hacc
        nlinarith
      · simp only [↓reduceIte]
        have hacc' : ∀ d ∈ p :: acc, d.2.length ≤ w := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hp_len
          · exact hacc d hd'
        have hrest := ih (p :: acc) hps' hacc'
        nlinarith

private lemma greedyDisjointM_spec (k : ℕ) (ps acc : List (α × List V))
    (hacc_len : acc.length ≤ k)
    (hacc_pw : (acc.map (fun p => p.2.toFinset)).Pairwise Disjoint)
    (hacc_nd : (acc.map (fun p => p.2.toFinset)).Nodup)
    (hps_nd : (ps.map (fun p => p.2.toFinset)).Nodup)
    (hdisj_in : ∀ p ∈ ps, ∀ d ∈ acc, p.2.toFinset ≠ d.2.toFinset) :
    let D := (greedyDisjointM k ps acc).ret
    D.length ≤ k ∧
    (∀ d ∈ acc, d ∈ D) ∧
    (∀ d ∈ D, d ∈ acc ∨ d ∈ ps) ∧
    (D.map (fun p => p.2.toFinset)).Pairwise Disjoint ∧
    (D.map (fun p => p.2.toFinset)).Nodup ∧
    (D.length < k → ∀ p ∈ ps, p ∈ D ∨ ∃ d ∈ D, ¬ Disjoint p.2.toFinset d.2.toFinset) := by
  induction ps generalizing acc with
  | nil =>
    simp only [greedyDisjointM, TimeM.ret_pure, List.not_mem_nil, or_false, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨hacc_len, fun _ hd => hd, fun _ hd => hd, hacc_pw, hacc_nd⟩
  | cons p ps ih =>
    unfold greedyDisjointM
    by_cases hk : k ≤ acc.length
    · simp only [hk, ↓reduceIte, TimeM.ret_pure]
      refine ⟨hacc_len, fun _ hd => hd, fun _ hd => Or.inl hd, hacc_pw, hacc_nd,
        fun hlt => by omega⟩
    · simp only [hk, ↓reduceIte, ret_tbind, disjointAllM_ret]
      have hps_nd' : (ps.map (fun q => q.2.toFinset)).Nodup := (List.nodup_cons.mp hps_nd).2
      have hp_not_ps : p.2.toFinset ∉ ps.map (fun q => q.2.toFinset) :=
        (List.nodup_cons.mp hps_nd).1
      by_cases hok : ∀ d ∈ acc, Disjoint p.2.toFinset d.2.toFinset
      · have hdec : decide (∀ d ∈ acc, Disjoint p.2.toFinset d.2.toFinset) = true :=
          decide_eq_true hok
        simp only [hdec, ↓reduceIte]
        have hpw' : ((p :: acc).map (fun q => q.2.toFinset)).Pairwise Disjoint := by
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨?_, hacc_pw⟩
          intro s hs
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
          exact hok d hd
        have hnd' : ((p :: acc).map (fun q => q.2.toFinset)).Nodup := by
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hacc_nd⟩
          intro hmem
          obtain ⟨d, hd, hdeq⟩ := List.mem_map.mp hmem
          exact hdisj_in p (List.mem_cons_self ..) d hd hdeq.symm
        have hdisj_in' : ∀ q ∈ ps, ∀ d ∈ p :: acc, q.2.toFinset ≠ d.2.toFinset := by
          intro q hq d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · intro heq; exact hp_not_ps (List.mem_map.mpr ⟨q, hq, heq⟩)
          · exact hdisj_in q (List.mem_cons_of_mem p hq) d hd'
        have hrec := ih (p :: acc) (by simp; omega) hpw' hnd' hps_nd' hdisj_in'
        refine ⟨hrec.1, fun d hd => hrec.2.1 d (List.mem_cons_of_mem p hd), ?_,
          hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
        · intro d hd
          rcases hrec.2.2.1 d hd with hd1 | hd2
          · rcases List.mem_cons.mp hd1 with rfl | hd1'
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl hd1'
          · exact Or.inr (List.mem_cons_of_mem p hd2)
        · intro hlt q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl (hrec.2.1 q (List.mem_cons_self ..))
          · exact hrec.2.2.2.2.2 hlt q hq'
      · have hdec : decide (∀ d ∈ acc, Disjoint p.2.toFinset d.2.toFinset) = false :=
          decide_eq_false hok
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        have hdisj_in' : ∀ q ∈ ps, ∀ d ∈ acc, q.2.toFinset ≠ d.2.toFinset := fun q hq d hd =>
          hdisj_in q (List.mem_cons_of_mem p hq) d hd
        have hrec := ih acc hacc_len hacc_pw hacc_nd hps_nd' hdisj_in'
        refine ⟨hrec.1, hrec.2.1, ?_, hrec.2.2.2.1, hrec.2.2.2.2.1, ?_⟩
        · intro d hd
          rcases hrec.2.2.1 d hd with hd1 | hd2
          · exact Or.inl hd1
          · exact Or.inr (List.mem_cons_of_mem p hd2)
        · intro hlt q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · push Not at hok
            obtain ⟨d, hd, hndisj⟩ := hok
            exact Or.inr ⟨d, hrec.2.1 d hd, hndisj⟩
          · exact hrec.2.2.2.2.2 hlt q hq'

/-- Timed single-occurrence list erasure in `TimeM ℕ`. -/
def eraseM (x : V) : List V → TimeM ℕ (List V)
  | [] => pure []
  | y :: ys => do
    TimeM.tick (1 : ℕ)
    if x = y then pure ys
    else do
      let zs : List V ← eraseM x ys
      pure (y :: zs)

private lemma eraseM_ret (x : V) (ys : List V) : (eraseM x ys).ret = ys.erase x := by
  induction ys with
  | nil => simp [eraseM]
  | cons y ys ih =>
    unfold eraseM
    rw [TimeM.ret_bind]
    by_cases h : x = y
    · subst h; simp
    · have hne : (y == x) = false := beq_false_of_ne (Ne.symm h)
      simp only [h, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, ih, List.erase_cons, hne,
        Bool.false_eq_true]

private lemma eraseM_time_le (x : V) (ys : List V) : (eraseM x ys).time ≤ ys.length := by
  induction ys with
  | nil => simp [eraseM]
  | cons y ys ih =>
    unfold eraseM
    rw [TimeM.time_bind, TimeM.time_tick]
    by_cases h : x = y
    · simp [h]
    · simp only [h, ↓reduceIte, TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons]
      omega

/-- Pure specification of filtering pairs containing `x` and erasing `x` from their sets. -/
private def filterEraseSpec (x : V) (ps : List (α × List V)) : List (α × List V) :=
  ps.filterMap (fun p => if x ∈ p.2 then some (p.1, p.2.erase x) else none)

/-- Timed version of `filterEraseSpec` in `TimeM ℕ`. -/
def filterEraseM (x : V) : List (α × List V) → TimeM ℕ (List (α × List V))
  | [] => pure []
  | p :: ps =>
    TimeM.bind (memM x p.2) fun hit =>
      TimeM.bind (filterEraseM x ps) fun rest =>
        if hit then
          TimeM.bind (eraseM x p.2) fun e' => pure ((p.1, e') :: rest)
        else pure rest

private lemma filterEraseM_ret (x : V) (ps : List (α × List V)) :
    (filterEraseM x ps).ret = filterEraseSpec x ps := by
  induction ps with
  | nil => simp [filterEraseM, filterEraseSpec]
  | cons p ps ih =>
    unfold filterEraseM
    rw [ret_tbind, memM_ret, ret_tbind, ih]
    by_cases hx : x ∈ p.2
    · simp only [hx, decide_true, ↓reduceIte, ret_tbind, eraseM_ret, TimeM.ret_pure,
        filterEraseSpec, List.filterMap_cons]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure,
        filterEraseSpec, List.filterMap_cons]

private lemma filterEraseM_time_le {w : ℕ} (x : V) (ps : List (α × List V))
    (hps : ∀ p ∈ ps, p.2.length ≤ w) :
    (filterEraseM x ps).time ≤ ps.length * (2 * w) := by
  induction ps with
  | nil => simp [filterEraseM]
  | cons p ps ih =>
    unfold filterEraseM
    rw [time_tbind, time_tbind]
    have hp_len : p.2.length ≤ w := hps p (List.mem_cons_self ..)
    have hm : (memM x p.2).time ≤ w := (memM_time_le x p.2).trans hp_len
    have hr := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
    cases (memM x p.2).ret
    · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_pure, add_zero, List.length_cons]
      nlinarith
    · simp only [↓reduceIte, time_tbind, TimeM.time_pure, add_zero, List.length_cons]
      have he : (eraseM x p.2).time ≤ w := (eraseM_time_le x p.2).trans hp_len
      nlinarith

/-- Timed vertex selection maximizing the size of `filterEraseSpec x ps` over `x ∈ xs`. -/
def bestVertexM : List V → List (α × List V) → Option (V × List (α × List V)) →
    TimeM ℕ (Option (V × List (α × List V)))
  | [], _, best => pure best
  | x :: xs, ps, best => do
    let sub : List (α × List V) ← filterEraseM x ps
    let best' := match best with
      | none => some (x, sub)
      | some (_, bsub) => if bsub.length < sub.length then some (x, sub) else best
    bestVertexM xs ps best'

private lemma bestVertexM_time_le {w : ℕ} (xs : List V) (ps : List (α × List V))
    (best : Option (V × List (α × List V))) (hps : ∀ p ∈ ps, p.2.length ≤ w) :
    (bestVertexM xs ps best).time ≤ xs.length * (ps.length * (2 * w)) := by
  induction xs generalizing best with
  | nil => simp [bestVertexM]
  | cons x xs ih =>
    unfold bestVertexM
    rw [TimeM.time_bind]
    have hf := filterEraseM_time_le x ps hps
    have hr := ih (match best with
      | none => some (x, (filterEraseM x ps).ret)
      | some (_, bsub) =>
          if bsub.length < (filterEraseM x ps).ret.length then some (x, (filterEraseM x ps).ret)
          else best)
    simp only [List.length_cons]
    nlinarith

private lemma bestVertexM_spec (xs : List V) (ps : List (α × List V))
    (best : Option (V × List (α × List V))) :
    (∀ b, best = some b →
      ∃ b', (bestVertexM xs ps best).ret = some b' ∧
        b.2.length ≤ b'.2.length ∧
        (b' = b ∨ (b'.1 ∈ xs ∧ b'.2 = filterEraseSpec b'.1 ps)) ∧
        ∀ y ∈ xs, (filterEraseSpec y ps).length ≤ b'.2.length) ∧
    (best = none → xs ≠ [] →
      ∃ x sub, (bestVertexM xs ps none).ret = some (x, sub) ∧
        x ∈ xs ∧ sub = filterEraseSpec x ps ∧
        ∀ y ∈ xs, (filterEraseSpec y ps).length ≤ sub.length) := by
  induction xs generalizing best with
  | nil =>
    constructor
    · intro b hb; subst hb
      exact ⟨b, by simp [bestVertexM], le_rfl, Or.inl rfl, fun _ hy => by simp at hy⟩
    · intro _ hne; exact absurd rfl hne
  | cons x xs ih =>
    constructor
    · intro b hb; subst hb
      unfold bestVertexM
      rw [TimeM.ret_bind, filterEraseM_ret]
      by_cases hlt : b.2.length < (filterEraseSpec x ps).length
      · simp only [hlt, ↓reduceIte]
        obtain ⟨b', hret, hle, hor, hmax⟩ := (ih (some (x, filterEraseSpec x ps))).1 _ rfl
        dsimp only at hle
        refine ⟨b', hret, by omega, ?_, ?_⟩
        · rcases hor with rfl | ⟨hm, heq⟩
          · exact Or.inr ⟨List.mem_cons_self .., rfl⟩
          · exact Or.inr ⟨List.mem_cons_of_mem x hm, heq⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hle
          · exact hmax y hy'
      · simp only [hlt, ↓reduceIte]
        obtain ⟨b', hret, hle, hor, hmax⟩ := (ih (some b)).1 b rfl
        refine ⟨b', hret, hle, ?_, ?_⟩
        · rcases hor with rfl | ⟨hm, heq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨List.mem_cons_of_mem x hm, heq⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hmax y hy'
    · intro hnone _
      subst hnone
      unfold bestVertexM
      rw [TimeM.ret_bind, filterEraseM_ret]
      obtain ⟨⟨x', sub'⟩, hret, hle, hor, hmax⟩ :=
        (ih (some (x, filterEraseSpec x ps))).1 (x, filterEraseSpec x ps) rfl
      dsimp only at hle
      refine ⟨x', sub', hret, ?_, ?_, ?_⟩
      · rcases hor with h1 | ⟨hm, _⟩
        · injection h1 with h1' _; subst h1'; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem x hm
      · rcases hor with h1 | ⟨_, heq⟩
        · injection h1 with h1' h2'; subst h1'; exact h2'
        · exact heq
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hle
        · exact hmax y hy'

/-- Recursive polynomial-time Erdős–Rado sunflower finder on `(payload, remaining_set)` pairs. -/
def findSunflowerAuxM : ℕ → ℕ → List (α × List V) → TimeM ℕ (List V × List (α × List V))
  | 0, k, items =>
    if k ≤ items.length then pure ([], items.take k) else pure ([], [])
  | r + 1, k, items =>
    TimeM.bind (greedyDisjointM k items []) fun D =>
      if k ≤ D.length then
        pure ([], D)
      else
        TimeM.bind (flattenSecondM D) fun U =>
          TimeM.bind (bestVertexM U items none) fun best =>
            match best with
            | none => pure ([], [])
            | some (x, sub) =>
              TimeM.bind (findSunflowerAuxM r k sub) fun res =>
                TimeM.bind (TimeM.tick.{0, 0} (res.2.length : ℕ)) fun _ =>
                  pure (x :: res.1, res.2.map (fun p => (p.1, x :: p.2)))

/-- Constructive polynomial-time Erdős–Rado sunflower finder on `edges : List (List V)`. -/
def findSunflowerM (r k : ℕ) (edges : List (List V)) : TimeM ℕ (List V × List (List V)) :=
  TimeM.bind (findSunflowerAuxM r k (edges.map (fun e => (e, e)))) fun res =>
    pure (res.1, res.2.map Prod.fst)

private lemma filterEraseSpec_props {r : ℕ} (x : V) (ps : List (α × List V))
    (hnd : (ps.map (fun p => p.2.toFinset)).Nodup)
    (hlen : ∀ p ∈ ps, p.2.Nodup ∧ p.2.length ≤ r + 1) :
    (filterEraseSpec x ps).length ≤ ps.length ∧
    ((filterEraseSpec x ps).map (fun p => p.2.toFinset)).Nodup ∧
    (∀ q ∈ filterEraseSpec x ps, q.2.Nodup ∧ q.2.length ≤ r ∧ x ∉ q.2 ∧
      ∃ p ∈ ps, p.1 = q.1 ∧ insert x q.2.toFinset = p.2.toFinset) := by
  have hlen_le : (filterEraseSpec x ps).length ≤ ps.length := List.length_filterMap_le ..
  have hmem_props : ∀ q ∈ filterEraseSpec x ps, q.2.Nodup ∧ q.2.length ≤ r ∧ x ∉ q.2 ∧
      ∃ p ∈ ps, p.1 = q.1 ∧ insert x q.2.toFinset = p.2.toFinset := by
    intro q hq
    rw [filterEraseSpec, List.mem_filterMap] at hq
    obtain ⟨p, hp, hsome⟩ := hq
    by_cases hx : x ∈ p.2
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      obtain ⟨hp_nd, hp_len⟩ := hlen p hp
      have her_nd : (p.2.erase x).Nodup := hp_nd.erase x
      have her_len : (p.2.erase x).length ≤ r := by
        have := List.length_erase_of_mem hx; omega
      have hx_not : x ∉ p.2.erase x := List.Nodup.not_mem_erase hp_nd
      have hins : insert x (p.2.erase x).toFinset = p.2.toFinset := by
        ext y
        simp only [Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro (rfl | hy)
          · exact hx
          · exact List.mem_of_mem_erase hy
        · intro hy
          by_cases hyx : y = x
          · exact Or.inl hyx
          · exact Or.inr ((List.mem_erase_of_ne hyx).mpr hy)
      exact ⟨her_nd, her_len, hx_not, p, hp, rfl, hins⟩
    · simp [hx] at hsome
  have hnd' : ((filterEraseSpec x ps).map (fun p => p.2.toFinset)).Nodup := by
    clear hlen_le hmem_props
    induction ps with
    | nil => simp [filterEraseSpec]
    | cons p ps ih =>
      have hnd_tail : (ps.map (fun q => q.2.toFinset)).Nodup := (List.nodup_cons.mp hnd).2
      have hp_not : p.2.toFinset ∉ ps.map (fun q => q.2.toFinset) := (List.nodup_cons.mp hnd).1
      have hlen_tail : ∀ q ∈ ps, q.2.Nodup ∧ q.2.length ≤ r + 1 :=
        fun q hq => hlen q (List.mem_cons_of_mem p hq)
      simp only [filterEraseSpec, List.filterMap_cons]
      by_cases hx : x ∈ p.2
      · simp only [hx, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd_tail hlen_tail⟩
        intro hmem
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
        rw [List.mem_filterMap] at hq
        obtain ⟨p', hp', hsome⟩ := hq
        by_cases hx' : x ∈ p'.2
        · simp only [hx', ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          have heq_set : p'.2.toFinset = p.2.toFinset := by
            ext y
            have h1 : y ∈ (p'.2.erase x).toFinset ↔ y ∈ (p.2.erase x).toFinset := by
              rw [hqeq]
            simp only [List.mem_toFinset] at h1 ⊢
            by_cases hyx : y = x
            · subst hyx; exact ⟨fun _ => hx, fun _ => hx'⟩
            · simpa [List.mem_erase_of_ne hyx] using h1
          exact hp_not (List.mem_map.mpr ⟨p', hp', heq_set⟩)
        · simp [hx'] at hsome
      · simp only [hx, ↓reduceIte]
        exact ih hnd_tail hlen_tail
  exact ⟨hlen_le, hnd', hmem_props⟩

private lemma length_le_sum_filterErase (U : List V) (ps : List (α × List V))
    (hcover : ∀ p ∈ ps, ∃ x ∈ U, x ∈ p.2) :
    ps.length ≤ (U.map (fun x => (filterEraseSpec x ps).length)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hrest := ih (fun q hq => hcover q (List.mem_cons_of_mem p hq))
    obtain ⟨x₀, hx₀U, hx₀p⟩ := hcover p (List.mem_cons_self ..)
    have hstep : (U.map (fun x => (filterEraseSpec x ps).length)).sum + 1 ≤
        (U.map (fun x => (filterEraseSpec x (p :: ps)).length)).sum := by
      clear ih hrest hcover
      induction U with
      | nil => simp at hx₀U
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons]
        have hle_all : ∀ a, (filterEraseSpec a ps).length ≤
            (filterEraseSpec a (p :: ps)).length := by
          intro a
          simp only [filterEraseSpec, List.filterMap_cons]
          by_cases ha : a ∈ p.2 <;> simp [ha]
        have hsum_le : (us.map (fun a => (filterEraseSpec a ps).length)).sum ≤
            (us.map (fun a => (filterEraseSpec a (p :: ps)).length)).sum := by
          clear ihu hx₀U
          induction us with
          | nil => simp
          | cons v vs ihv =>
            simp only [List.map_cons, List.sum_cons]
            have := hle_all v
            omega
        rcases List.mem_cons.mp hx₀U with rfl | hx₀us
        · have hinc : (filterEraseSpec x₀ (p :: ps)).length =
              (filterEraseSpec x₀ ps).length + 1 := by
            simp only [filterEraseSpec, List.filterMap_cons, hx₀p, ↓reduceIte, List.length_cons]
          omega
        · have h1 := ihu hx₀us
          have h2 := hle_all u
          omega
    simp only [List.length_cons]
    omega

private lemma findSunflowerAuxM_time_le (r k : ℕ) :
    ∀ (items : List (α × List V)),
      (∀ p ∈ items, p.2.length ≤ r) →
      (findSunflowerAuxM r k items).time ≤ 4 * r * (r + 1) ^ 2 * (k + 1) * (items.length + 1) := by
  induction r with
  | zero =>
    intro items _
    unfold findSunflowerAuxM
    by_cases hk : k ≤ items.length <;> simp [hk]
  | succ r ih =>
    intro items hlen
    unfold findSunflowerAuxM
    rw [time_tbind]
    have hgd := greedyDisjointM_time_le (w := r + 1) k items [] hlen (by simp)
    set D := (greedyDisjointM k items []).ret
    by_cases hD : k ≤ D.length
    · simp only [hD, ↓reduceIte, TimeM.time_pure, add_zero]
      have h1 : items.length * (k * (r + 1) ^ 2 + 1) ≤
          4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by
        have hr12 : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have ha : k * (r + 1) ^ 2 + 1 ≤ (r + 2) ^ 2 * (k + 1) := by
          have : k * (r + 1) ^ 2 ≤ k * (r + 2) ^ 2 := Nat.mul_le_mul_left k hr12
          nlinarith
        have hb : items.length * (k * (r + 1) ^ 2 + 1) ≤
            items.length * ((r + 2) ^ 2 * (k + 1)) := Nat.mul_le_mul_left _ ha
        have hc : items.length * ((r + 2) ^ 2 * (k + 1)) ≤
            4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by
          have h4 : 1 ≤ 4 * (r + 1) := by omega
          calc items.length * ((r + 2) ^ 2 * (k + 1))
              = 1 * ((r + 2) ^ 2 * (k + 1)) * items.length := by ring
            _ ≤ 4 * (r + 1) * ((r + 2) ^ 2 * (k + 1)) * (items.length + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ h4) (Nat.le_succ _)
            _ = 4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by ring
        exact hb.trans hc
      exact hgd.trans h1
    · simp only [hD, ↓reduceIte, time_tbind]
      have hD_sub : ∀ d ∈ D, d.2.length ≤ r + 1 := by
        intro d hd
        have hmem : d ∈ [] ∨ d ∈ items := by
          have : ∀ (ps acc : List (α × List V)),
              (∀ q ∈ (greedyDisjointM k ps acc).ret, q ∈ acc ∨ q ∈ ps) := by
            intro ps acc
            induction ps generalizing acc with
            | nil => simp [greedyDisjointM]
            | cons p ps ihp =>
              unfold greedyDisjointM
              by_cases h : k ≤ acc.length
              · simp only [h, ↓reduceIte, TimeM.ret_pure]
                intro q hq; exact Or.inl hq
              · simp only [h, ↓reduceIte, ret_tbind]
                cases (disjointAllM p.2 acc).ret
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  intro q hq
                  rcases ihp acc q hq with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (List.mem_cons_of_mem p h2)
                · simp only [↓reduceIte]
                  intro q hq
                  rcases ihp (p :: acc) q hq with h1 | h2
                  · rcases List.mem_cons.mp h1 with rfl | h1'
                    · exact Or.inr (List.mem_cons_self ..)
                    · exact Or.inl h1'
                  · exact Or.inr (List.mem_cons_of_mem p h2)
          exact this items [] d hd
        rcases hmem with hnil | hit
        · simp at hnil
        · exact hlen d hit
      have hfl := flattenSecondM_time_le (w := r + 1) D hD_sub
      have hU_len : (flattenSecondM D).ret.length ≤ k * (r + 1) := by
        rw [flattenSecondM_ret]
        have hlen_flat : ∀ (ds : List (α × List V)),
            (∀ d ∈ ds, d.2.length ≤ r + 1) →
            (ds.map Prod.snd).flatten.length ≤ ds.length * (r + 1) := by
          intro ds hds
          induction ds with
          | nil => simp
          | cons d ds ihd =>
            simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
            have h1 := hds d (List.mem_cons_self ..)
            have h2 := ihd (fun q hq => hds q (List.mem_cons_of_mem d hq))
            nlinarith
        have h1 := hlen_flat D hD_sub
        have hDk : D.length ≤ k := by omega
        nlinarith
      have hbv := bestVertexM_time_le (w := r + 1) (flattenSecondM D).ret items none hlen
      have hbv' : (bestVertexM (flattenSecondM D).ret items none).time ≤
          k * (r + 1) * (items.length * (2 * (r + 1))) :=
        hbv.trans (Nat.mul_le_mul_right _ hU_len)
      have hfl' : (flattenSecondM D).time ≤ k * (r + 1) :=
        hfl.trans (Nat.mul_le_mul_right _ (by omega))
      cases hbest : (bestVertexM (flattenSecondM D).ret items none).ret with
      | none =>
        simp only [TimeM.time_pure, add_zero]
        have hstep : items.length * (k * (r + 1) ^ 2 + 1) + k * (r + 1) +
            k * (r + 1) * (items.length * (2 * (r + 1))) ≤
            4 * (r + 1) ^ 2 * (k + 1) * (items.length + 1) := by
          have hA : items.length * (k * (r + 1) ^ 2 + 1) +
              k * (r + 1) * (items.length * (2 * (r + 1))) =
              items.length * (3 * k * (r + 1) ^ 2 + 1) := by ring
          have hB : 3 * k * (r + 1) ^ 2 + 1 ≤ 4 * (r + 1) ^ 2 * (k + 1) := by nlinarith
          have hC : k * (r + 1) ≤ 4 * (r + 1) ^ 2 * (k + 1) := by nlinarith
          have hD' : items.length * (3 * k * (r + 1) ^ 2 + 1) ≤
              items.length * (4 * (r + 1) ^ 2 * (k + 1)) := Nat.mul_le_mul_left _ hB
          linarith
        have hmul : 4 * (r + 1) ^ 2 * (k + 1) * (items.length + 1) ≤
            4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by
          have h1 : (r + 1) ^ 2 ≤ (r + 1) * (r + 2) ^ 2 := by
            have hsq : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            exact hsq.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
          calc 4 * (r + 1) ^ 2 * (k + 1) * (items.length + 1)
              = (r + 1) ^ 2 * (4 * (k + 1) * (items.length + 1)) := by ring
            _ ≤ (r + 1) * (r + 2) ^ 2 * (4 * (k + 1) * (items.length + 1)) :=
                Nat.mul_le_mul_right _ h1
            _ = 4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by ring
        change _ ≤ 4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1)
        omega
      | some xb =>
        rcases xb with ⟨x, sub⟩
        simp only [time_tbind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hU_ne : (flattenSecondM D).ret ≠ [] := by
          intro hnil
          rw [hnil] at hbest
          simp [bestVertexM] at hbest
        obtain ⟨x', sub', hret', _, hsub_eq, _⟩ :=
          (bestVertexM_spec (flattenSecondM D).ret items none).2 rfl hU_ne
        rw [hret'] at hbest
        injection hbest with heq
        injection heq with hx_eq hsub_eq'
        rw [hx_eq, hsub_eq'] at hsub_eq
        subst hsub_eq
        have hsub_len_le : (filterEraseSpec x items).length ≤ items.length :=
          List.length_filterMap_le ..
        have hsub_elem_len : ∀ q ∈ filterEraseSpec x items, q.2.length ≤ r := by
          intro q hq
          rw [filterEraseSpec, List.mem_filterMap] at hq
          obtain ⟨p, hp, hsome⟩ := hq
          by_cases hx : x ∈ p.2
          · simp only [hx, ↓reduceIte, Option.some.injEq] at hsome
            subst hsome
            have hp_len := hlen p hp
            have := List.length_erase_of_mem hx
            dsimp only
            omega
          · simp [hx] at hsome
        have hrec := ih (filterEraseSpec x items) hsub_elem_len
        have hrec' : (findSunflowerAuxM r k (filterEraseSpec x items)).time ≤
            4 * r * (r + 1) ^ 2 * (k + 1) * (items.length + 1) :=
          hrec.trans (Nat.mul_le_mul_left _ (by omega))
        have hP_len : ∀ (r' : ℕ) (its : List (α × List V)),
            (findSunflowerAuxM r' k its).ret.2.length ≤ k := by
          intro r'
          induction r' with
          | zero =>
            intro its
            unfold findSunflowerAuxM
            by_cases h : k ≤ its.length <;> simp [h]
          | succ r'' ihr =>
            intro its
            unfold findSunflowerAuxM
            rw [ret_tbind]
            set D' := (greedyDisjointM k its []).ret
            have hD'_le : ∀ (ps acc : List (α × List V)), acc.length ≤ k →
                (greedyDisjointM k ps acc).ret.length ≤ k := by
              intro ps
              induction ps with
              | nil => intro acc ha; simpa [greedyDisjointM] using ha
              | cons p ps ihp =>
                intro acc ha
                unfold greedyDisjointM
                by_cases h : k ≤ acc.length
                · simpa [h] using ha
                · simp only [h, ↓reduceIte, ret_tbind]
                  cases (disjointAllM p.2 acc).ret
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    exact ihp acc ha
                  · simp only [↓reduceIte]
                    exact ihp (p :: acc) (by simp; omega)
            by_cases h : k ≤ D'.length
            · simp only [h, ↓reduceIte, TimeM.ret_pure]
              exact hD'_le its [] (Nat.zero_le k)
            · simp only [h, ↓reduceIte, ret_tbind]
              cases (bestVertexM (flattenSecondM D').ret its none).ret with
              | none => simp
              | some pair =>
                simp only [ret_tbind, TimeM.ret_pure, List.length_map]
                exact ihr pair.2
        have hP_le : (findSunflowerAuxM r k (filterEraseSpec x items)).ret.2.length ≤ k :=
          hP_len r (filterEraseSpec x items)
        have hstep : items.length * (k * (r + 1) ^ 2 + 1) + k * (r + 1) +
            k * (r + 1) * (items.length * (2 * (r + 1))) + k ≤
            4 * (r + 1) ^ 2 * (k + 1) * (items.length + 1) := by
          have hA : items.length * (k * (r + 1) ^ 2 + 1) +
              k * (r + 1) * (items.length * (2 * (r + 1))) =
              items.length * (3 * k * (r + 1) ^ 2 + 1) := by ring
          have hB : 3 * k * (r + 1) ^ 2 + 1 ≤ 4 * (r + 1) ^ 2 * (k + 1) := by nlinarith
          have hC : k * (r + 1) + k ≤ 4 * (r + 1) ^ 2 * (k + 1) := by nlinarith
          have hD' : items.length * (3 * k * (r + 1) ^ 2 + 1) ≤
              items.length * (4 * (r + 1) ^ 2 * (k + 1)) := Nat.mul_le_mul_left _ hB
          linarith
        have hcombine : 4 * (r + 1) ^ 2 * (k + 1) * (items.length + 1) +
            4 * r * (r + 1) ^ 2 * (k + 1) * (items.length + 1) ≤
            4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by
          have h2 : (r + 1) ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          calc 4 * (r + 1) ^ 2 * (k + 1) * (items.length + 1) +
                4 * r * (r + 1) ^ 2 * (k + 1) * (items.length + 1)
              = (r + 1) ^ 2 * (4 * (r + 1) * (k + 1) * (items.length + 1)) := by ring
            _ ≤ (r + 2) ^ 2 * (4 * (r + 1) * (k + 1) * (items.length + 1)) :=
                Nat.mul_le_mul_right _ h2
            _ = 4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1) := by ring
        change _ ≤ 4 * (r + 1) * (r + 2) ^ 2 * (k + 1) * (items.length + 1)
        omega

private lemma findSunflowerAuxM_spec (r k : ℕ) (hk : 1 ≤ k) :
    ∀ (items : List (α × List V)),
      (items.map (fun p => p.2.toFinset)).Nodup →
      (∀ p ∈ items, p.2.Nodup ∧ p.2.length ≤ r) →
      ((k = 1 ∧ 0 < items.length) ∨ (2 ≤ k ∧ Cslib.sunflowerBound k r < items.length)) →
      let res := (findSunflowerAuxM r k items).ret
      res.2.length = k ∧
      (res.2.map (fun p => p.2.toFinset)).Nodup ∧
      (∀ q ∈ res.2, ∃ p ∈ items, p.1 = q.1 ∧ p.2.toFinset = q.2.toFinset) ∧
      Cslib.IsSunflower (res.2.map (fun p => p.2.toFinset)).toFinset res.1.toFinset := by
  induction r with
  | zero =>
    intro items hnd hlen hlarge
    have hall_empty : ∀ p ∈ items, p.2.toFinset = ∅ := by
      intro p hp
      have h0 : p.2.length = 0 := Nat.le_zero.mp (hlen p hp).2
      rw [List.length_eq_zero_iff.mp h0]; simp
    have hlen_le1 : items.length ≤ 1 := by
      cases items with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tl =>
          exfalso
          have hnd1 := List.nodup_cons.mp hnd
          have ha : a.2.toFinset = ∅ := hall_empty a (List.mem_cons_self ..)
          have hb : b.2.toFinset = ∅ :=
            hall_empty b (List.mem_cons_of_mem a (List.mem_cons_self ..))
          exact hnd1.1 (List.mem_map.mpr ⟨b, List.mem_cons_self .., hb.trans ha.symm⟩)
    rcases hlarge with ⟨rfl, hpos⟩ | ⟨hk2, hbig⟩
    · have hlen1 : items.length = 1 := by omega
      unfold findSunflowerAuxM
      simp only [hlen1, le_refl, ↓reduceIte, TimeM.ret_pure]
      have htake : items.take 1 = items := by rw [← hlen1, List.take_length]
      rw [htake]
      refine ⟨hlen1, hnd, fun q hq => ⟨q, hq, rfl, rfl⟩, ?_⟩
      apply Cslib.isSunflower_empty_of_pairwise_disjoint
      intro s hs t ht hst
      rw [Finset.mem_coe, List.mem_toFinset] at hs ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      rw [hall_empty p hp, hall_empty q hq] at hst
      exact absurd rfl hst
    · exfalso
      simp only [Cslib.sunflowerBound, pow_zero, Nat.factorial_zero, mul_one] at hbig
      omega
  | succ r ih =>
    intro items hnd hlen hlarge
    unfold findSunflowerAuxM
    rw [ret_tbind]
    have hgd := greedyDisjointM_spec k items [] (Nat.zero_le k) (by simp) (by simp) hnd (by simp)
    set D := (greedyDisjointM k items []).ret
    obtain ⟨hD_le, -, hD_in, hD_pw, hD_nd, hD_max⟩ := hgd
    by_cases hDk : k ≤ D.length
    · simp only [hDk, ↓reduceIte, TimeM.ret_pure]
      refine ⟨by omega, hD_nd, ?_, ?_⟩
      · intro q hq
        rcases hD_in q hq with hnil | hit
        · simp at hnil
        · exact ⟨q, hit, rfl, rfl⟩
      · apply Cslib.isSunflower_empty_of_pairwise_disjoint
        intro s hs t ht hst
        rw [Finset.mem_coe, List.mem_toFinset] at hs ht
        have hpw_set := List.pairwise_iff_getElem.mp hD_pw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        have hij : i ≠ j := fun h => hst (by subst h; rfl)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact hpw_set i j hi hj hlt
        · exact (hpw_set j i hj hi hgt).symm
    · simp only [hDk, ↓reduceIte, ret_tbind]
      have hD_lt : D.length < k := by omega
      have hk2 : 2 ≤ k := by
        rcases hlarge with ⟨rfl, hpos⟩ | ⟨hk2', _⟩
        · exfalso
          cases items with
          | nil => simp at hpos
          | cons p ps =>
            have hD0 : D.length = 0 := by omega
            have hDnil : D = [] := List.length_eq_zero_iff.mp hD0
            have hmem := hD_max hD_lt p (List.mem_cons_self ..)
            rw [hDnil] at hmem
            simp at hmem
        · exact hk2'
      have hbig : Cslib.sunflowerBound k (r + 1) < items.length := by
        rcases hlarge with ⟨hk1, _⟩ | ⟨_, hbig'⟩
        · omega
        · exact hbig'
      rw [flattenSecondM_ret]
      set U := (D.map Prod.snd).flatten
      let I_ne := items.filter (fun p => !p.2.isEmpty)
      let D_ne := D.filter (fun d => !d.2.isEmpty)
      have hcover_ne : ∀ p ∈ I_ne, ∃ x ∈ U, x ∈ p.2 := by
        intro p hp
        obtain ⟨hp_in, hp_ne⟩ := List.mem_filter.mp hp
        have hp_nonempty : p.2.toFinset.Nonempty := by
          cases h : p.2 with
          | nil => simp [h] at hp_ne
          | cons a _ => exact ⟨a, by simp⟩
        rcases hD_max hD_lt p hp_in with hpD | ⟨d, hdD, hndisj⟩
        · obtain ⟨x, hx⟩ := hp_nonempty
          refine ⟨x, ?_, List.mem_toFinset.mp hx⟩
          rw [List.mem_flatten]
          exact ⟨p.2, List.mem_map.mpr ⟨p, hpD, rfl⟩, List.mem_toFinset.mp hx⟩
        · rw [Finset.not_disjoint_iff] at hndisj
          obtain ⟨x, hxp, hxd⟩ := hndisj
          refine ⟨x, ?_, List.mem_toFinset.mp hxp⟩
          rw [List.mem_flatten]
          exact ⟨d.2, List.mem_map.mpr ⟨d, hdD, rfl⟩, List.mem_toFinset.mp hxd⟩
      have hU_len : U.length ≤ D_ne.length * (r + 1) := by
        have hlen_flat : ∀ (ds : List (α × List V)),
            (∀ d ∈ ds, d.2.length ≤ r + 1) →
            (ds.map Prod.snd).flatten.length ≤
              (ds.filter (fun d => !d.2.isEmpty)).length * (r + 1) := by
          intro ds hds
          induction ds with
          | nil => simp
          | cons d ds ihd =>
            have h1 := hds d (List.mem_cons_self ..)
            have h2 := ihd (fun q hq => hds q (List.mem_cons_of_mem d hq))
            cases hd2 : d.2 with
            | nil =>
              simp only [List.map_cons, hd2, List.flatten_cons, List.nil_append,
                List.filter_cons, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact h2
            | cons a as =>
              simp only [List.map_cons, hd2, List.flatten_cons, List.length_append,
                List.filter_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.length_cons]
              rw [hd2, List.length_cons] at h1
              nlinarith
        exact hlen_flat D (fun d hd => by
          rcases hD_in d hd with hnil | hit
          · simp at hnil
          · exact (hlen d hit).2)
      have hIne_ge_and_Dne :
          (I_ne.length = items.length ∧ D_ne.length ≤ k - 1) ∨
          (items.length ≤ I_ne.length + 1 ∧ D_ne.length + 1 ≤ k - 1) := by
        by_cases hempty : ∃ p ∈ items, p.2.isEmpty
        · right
          obtain ⟨p₀, hp₀_in, hp₀_emp⟩ := hempty
          have hp₀_nil : p₀.2 = [] := List.isEmpty_iff.mp hp₀_emp
          have hp₀_in_D : p₀ ∈ D := by
            rcases hD_max hD_lt p₀ hp₀_in with h1 | ⟨d, _, hndisj⟩
            · exact h1
            · exfalso
              rw [hp₀_nil] at hndisj
              exact hndisj (by simp)
          have hDne_lt : D_ne.length + 1 ≤ D.length := by
            have hsplit : D_ne.length + (D.filter (fun d => !(!d.2.isEmpty))).length = D.length :=
              (List.length_eq_length_filter_add (fun d : α × List V => !d.2.isEmpty) (l := D)).symm
            have hpos_emp : 1 ≤ (D.filter (fun d => !(!d.2.isEmpty))).length := by
              have hmem : p₀ ∈ D.filter (fun d => !(!d.2.isEmpty)) :=
                List.mem_filter.mpr ⟨hp₀_in_D, by simp [hp₀_emp]⟩
              exact List.length_pos_of_mem hmem
            omega
          have hI_emp_le1 : (items.filter (fun p => !(!p.2.isEmpty))).length ≤ 1 := by
            have hsub_nd : ((items.filter (fun p => !(!p.2.isEmpty))).map
                (fun p => p.2.toFinset)).Nodup := by
              have hsub : (items.filter (fun p => !(!p.2.isEmpty))).Sublist items :=
                List.filter_sublist
              exact hnd.sublist (hsub.map _)
            cases hfilt : items.filter (fun p => !(!p.2.isEmpty)) with
            | nil => simp
            | cons a rest =>
              cases rest with
              | nil => simp
              | cons b tl =>
                exfalso
                rw [hfilt] at hsub_nd
                have ha_in : a ∈ items.filter (fun p => !(!p.2.isEmpty)) := by
                  rw [hfilt]; exact List.mem_cons_self ..
                have hb_in : b ∈ items.filter (fun p => !(!p.2.isEmpty)) := by
                  rw [hfilt]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
                have ha_nil : a.2 = [] :=
                  List.isEmpty_iff.mp (by simpa using (List.mem_filter.mp ha_in).2)
                have hb_nil : b.2 = [] :=
                  List.isEmpty_iff.mp (by simpa using (List.mem_filter.mp hb_in).2)
                have hnd1 := List.nodup_cons.mp hsub_nd
                exact hnd1.1 (List.mem_map.mpr ⟨b, List.mem_cons_self .., by simp [ha_nil, hb_nil]⟩)
          have hI_split : I_ne.length + (items.filter (fun p => !(!p.2.isEmpty))).length =
              items.length :=
            (List.length_eq_length_filter_add (fun p : α × List V => !p.2.isEmpty)
              (l := items)).symm
          omega
        · left
          push Not at hempty
          have hfilt : I_ne = items := by
            rw [List.filter_eq_self]
            intro p hp
            have := hempty p hp
            simpa using this
          have hDne_le : D_ne.length ≤ D.length := List.length_filter_le ..
          exact ⟨by rw [hfilt], by omega⟩
      have hIne_pos : 0 < I_ne.length := by
        have hpos_sb : 0 < Cslib.sunflowerBound k (r + 1) := Cslib.sunflowerBound_pos hk2 (r + 1)
        rcases hIne_ge_and_Dne with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hU_ne : U ≠ [] := by
        intro hnil
        cases hI : I_ne with
        | nil => simp [hI] at hIne_pos
        | cons p _ =>
          obtain ⟨x, hxU, _⟩ := hcover_ne p (by rw [hI]; exact List.mem_cons_self ..)
          rw [hnil] at hxU
          simp at hxU
      obtain ⟨x, sub, hbest, hxU, hsub_eq, hmax⟩ :=
        (bestVertexM_spec U items none).2 rfl hU_ne
      rw [hbest]
      simp only [ret_tbind, TimeM.ret_pure]
      have hsum_ine := length_le_sum_filterErase U I_ne hcover_ne
      have hle_filter : ∀ y ∈ U,
          (filterEraseSpec y I_ne).length ≤ (filterEraseSpec y items).length := by
        intro y _
        have hsub : I_ne.Sublist items := List.filter_sublist
        exact (hsub.filterMap _).length_le
      have hsum_le : (U.map (fun y => (filterEraseSpec y I_ne).length)).sum ≤
          U.length * sub.length := by
        refine sum_map_le_length_mul_max U _ sub.length fun y hy => ?_
        exact (hle_filter y hy).trans (hmax y hy)
      have hIne_le : I_ne.length ≤ U.length * sub.length := hsum_ine.trans hsum_le
      have hsb_step : Cslib.sunflowerBound k (r + 1) =
          (k - 1) * (r + 1) * Cslib.sunflowerBound k r := by
        simp only [Cslib.sunflowerBound, pow_succ, Nat.factorial_succ]
        ring
      have hsub_big : Cslib.sunflowerBound k r < sub.length := by
        by_contra hle_sub
        push Not at hle_sub
        have hpos_sb : 0 < Cslib.sunflowerBound k r := Cslib.sunflowerBound_pos hk2 r
        rcases hIne_ge_and_Dne with ⟨hIeq, hDne⟩ | ⟨hIge, hDne⟩
        · have h1 : U.length * sub.length ≤ (k - 1) * (r + 1) * Cslib.sunflowerBound k r := by
            have hU' : U.length ≤ (k - 1) * (r + 1) :=
              hU_len.trans (Nat.mul_le_mul_right _ hDne)
            exact Nat.mul_le_mul hU' hle_sub
          omega
        · have hU' : U.length ≤ (k - 2) * (r + 1) :=
            hU_len.trans (Nat.mul_le_mul_right _ (by omega))
          have h1 : U.length * sub.length ≤ (k - 2) * (r + 1) * Cslib.sunflowerBound k r :=
            Nat.mul_le_mul hU' hle_sub
          have hlt_k : (k - 2) * (r + 1) * Cslib.sunflowerBound k r <
              (k - 1) * (r + 1) * Cslib.sunflowerBound k r := by
            have hpos2 : 0 < (r + 1) * Cslib.sunflowerBound k r := by positivity
            have h1' : k - 2 < k - 1 := by omega
            have := Nat.mul_lt_mul_of_pos_right h1' hpos2
            simpa [mul_assoc] using this
          omega
      subst hsub_eq
      obtain ⟨_, hsub_nd, hsub_props⟩ := filterEraseSpec_props x items hnd hlen
      have hsub_len_ok : ∀ q ∈ filterEraseSpec x items, q.2.Nodup ∧ q.2.length ≤ r :=
        fun q hq => ⟨(hsub_props q hq).1, (hsub_props q hq).2.1⟩
      have hrec := ih (filterEraseSpec x items) hsub_nd hsub_len_ok (Or.inr ⟨hk2, hsub_big⟩)
      set K' := (findSunflowerAuxM r k (filterEraseSpec x items)).ret.1
      set P' := (findSunflowerAuxM r k (filterEraseSpec x items)).ret.2
      obtain ⟨hP'_len, hP'_nd, hP'_sub, hP'_sun⟩ := hrec
      have hmap_eq : (P'.map (fun p => (p.1, x :: p.2))).map (fun p => p.2.toFinset) =
          (P'.map (fun p => p.2.toFinset)).map (insert x) := by
        simp [List.map_map, Function.comp_def]
      have hx_not_P' : ∀ s ∈ P'.map (fun p => p.2.toFinset), x ∉ s := by
        intro s hs
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        obtain ⟨p', hp', _, hpeq⟩ := hP'_sub q hq
        rw [← hpeq, List.mem_toFinset]
        exact (hsub_props p' hp').2.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_map]
        exact hP'_len
      · rw [hmap_eq]
        refine hP'_nd.map_on ?_
        intro s hs t ht heq
        have hxs : x ∉ s := hx_not_P' s hs
        have hxt : x ∉ t := hx_not_P' t ht
        ext y
        have hmem : y ∈ insert x s ↔ y ∈ insert x t := by rw [heq]
        simp only [Finset.mem_insert] at hmem
        constructor
        · intro hy
          have hne : y ≠ x := fun h => hxs (h ▸ hy)
          exact (hmem.mp (Or.inr hy)).resolve_left hne
        · intro hy
          have hne : y ≠ x := fun h => hxt (h ▸ hy)
          exact (hmem.mpr (Or.inr hy)).resolve_left hne
      · intro q hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        obtain ⟨p', hp', hp'1, hp'2⟩ := hP'_sub q' hq'
        obtain ⟨p, hp, hp1, hpins⟩ := (hsub_props p' hp').2.2.2
        refine ⟨p, hp, hp1.trans hp'1, ?_⟩
        rw [← hpins, hp'2]
        simp
      · have hfin_eq : ((P'.map (fun p => (p.1, x :: p.2))).map (fun p => p.2.toFinset)).toFinset =
            ((P'.map (fun p => p.2.toFinset)).toFinset).image (insert x) := by
          rw [hmap_eq]
          ext s
          simp [Finset.mem_image]
        rw [hfin_eq, List.toFinset_cons]
        exact hP'_sun.image_insert x

/-- **Constructive Sunflower Lemma (`main.tex:874-876`)**: for `r ≥ 1` and `k ≥ 1`, given a list
`edges` of pairwise-distinct hyperedges of cardinality at most `r` with
`r * r! * (k - 1)^r < edges.length`, `findSunflowerM r k edges` computes a `k`-petal sunflower
`(K, P)` with `P ⊆ edges` in verified polynomial time
`≤ 4 * r * (r + 1)^2 * (k + 1) * (|E| + 1)`. -/
theorem sunflower_lemma_constructive {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (edges : List (List V))
    (hnd : (edges.map List.toFinset).Nodup)
    (hlen : ∀ e ∈ edges, e.Nodup ∧ e.length ≤ r)
    (hlarge : r * r.factorial * (k - 1) ^ r < edges.length) :
    let res := findSunflowerM r k edges
    res.ret.2.length = k ∧
    (res.ret.2.map List.toFinset).Nodup ∧
    (∀ p ∈ res.ret.2, p ∈ edges) ∧
    Cslib.IsSunflower (res.ret.2.map List.toFinset).toFinset res.ret.1.toFinset ∧
    res.time ≤ 4 * r * (r + 1) ^ 2 * (k + 1) * (edges.length + 1) := by
  let items := edges.map (fun e => (e, e))
  have hitems_nd : (items.map (fun p => p.2.toFinset)).Nodup := by
    simpa [items, List.map_map, Function.comp_def] using hnd
  have hitems_len : ∀ p ∈ items, p.2.Nodup ∧ p.2.length ≤ r := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hlen e he
  have hitems_large :
      (k = 1 ∧ 0 < items.length) ∨ (2 ≤ k ∧ Cslib.sunflowerBound k r < items.length) := by
    rw [List.length_map]
    by_cases hk1 : k = 1
    · exact Or.inl ⟨hk1, by omega⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have hle : Cslib.sunflowerBound k r ≤ r * r.factorial * (k - 1) ^ r := by
        rw [Cslib.sunflowerBound]
        nlinarith [Nat.mul_le_mul_right (r.factorial * (k - 1) ^ r) hr]
      exact lt_of_le_of_lt hle hlarge
  have hspec := findSunflowerAuxM_spec r k hk items hitems_nd hitems_len hitems_large
  have htime := findSunflowerAuxM_time_le r k items (fun p hp => (hitems_len p hp).2)
  set aux := (findSunflowerAuxM r k items).ret
  obtain ⟨hP_len, hP_nd, hP_sub, hP_sun⟩ := hspec
  have hfst_eq : ∀ q ∈ aux.2, q.1 ∈ edges ∧ q.1.toFinset = q.2.toFinset := by
    intro q hq
    obtain ⟨p, hp, hp1, hp2⟩ := hP_sub q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    subst hp1; exact ⟨he, hp2⟩
  have hmap_fst_eq : (aux.2.map Prod.fst).map List.toFinset =
      aux.2.map (fun p => p.2.toFinset) := by
    rw [List.map_map]; exact List.map_congr_left fun q hq => (hfst_eq q hq).2
  unfold findSunflowerM
  simp only [ret_tbind, TimeM.ret_pure, time_tbind, TimeM.time_pure, add_zero]
  refine ⟨by change (aux.2.map Prod.fst).length = k; rw [List.length_map, hP_len],
    by change ((aux.2.map Prod.fst).map List.toFinset).Nodup; rw [hmap_fst_eq]; exact hP_nd,
    fun e he => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he; exact (hfst_eq q hq).1,
    by
      change Cslib.IsSunflower (((aux.2.map Prod.fst).map List.toFinset).toFinset) aux.1.toFinset
      rw [hmap_fst_eq]; exact hP_sun,
    by simpa [items, List.length_map] using htime⟩

end ConstructiveSunflower

end Papers.arxiv_2605_21920
