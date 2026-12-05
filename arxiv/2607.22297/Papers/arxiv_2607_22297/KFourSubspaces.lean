module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_22297.BinarySixBlock

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.Algebra.CharP.Two

/-!
# $K_4$-Star Subspaces and Characterization of $\mathcal{W}$ (`lem:K4`)

This module builds on `BinarySixBlock` to formalize $K_4$-star subspaces and the characterization
direction of Lemma `lem:K4` from Section 7 ("An Extendable Additive Code with No Additive
Extension") of Alderson (`arXiv:2607.22297v1`), under standard Lean axioms:

1. Vertex star vectors `starVec e u` and the $K_4$-star subspace `starSubspace e` associated to
   an edge identification `e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6`, including coordinate
   incidence (`starVec_apply_edge`, `starVec_eq_one_iff_mem_incidenceSet`), Hamming weights
   (`hammingNorm_starVec`, `hammingNorm_starVec_add`), linear relation (`sum_starVec`),
   injectivity (`starVec_injective`), element enumeration (`mem_starSubspace_iff`), dimension
   (`finrank_starSubspace`), and membership in `W34` (`starSubspace_mem_W34`).
2. Edge count of $K_4$ (`card_edgeSet_completeGraph_four`) and the characterization theorem
   (`exists_edgeEquiv_eq_of_mem_W34`): every `W ∈ W34` equals `starSubspace e` for some `e`.

## Main declarations

* `starVec`, `starVec_def`, `starVec_apply`, `starVec_apply_edge`,
  `starVec_eq_one_iff_mem_incidenceSet`
* `starSubspace`, `starSubspace_def`, `starVec_mem_starSubspace`
* `sum_starVec`, `hammingNorm_starVec`, `hammingNorm_starVec_add`, `starVec_injective`,
  `starVec_add_ne_zero`
* `mem_starSubspace_iff`, `finrank_starSubspace`, `starSubspace_mem_W34`
* `card_edgeSet_completeGraph_four`, `exists_edgeEquiv_eq_of_mem_W34`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:counter}`, Lemma `\label{lem:K4}` (star-subspace construction and
  characterization): `starVec`, `starSubspace`, `mem_starSubspace_iff`, `starSubspace_mem_W34`,
  `exists_edgeEquiv_eq_of_mem_W34`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

/-! ### $K_4$-Star Subspaces and Characterization of `W34` -/

section KFour

/-- Given a bijection `e` identifying the $6$ edges of $K_4 = \top$ with `Fin 6`, `starVec e u`
is the characteristic vector in $\mathbb{F}_2^6$ of the $3$-edge star at vertex `u : Fin 4`. -/
def starVec (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4) :
    Fin 6 → ZMod 2 :=
  fun i ↦ if u ∈ (e.symm i : Sym2 (Fin 4)) then 1 else 0

/-- Definitional unfolding of `starVec`. -/
theorem starVec_def :
    starVec = fun (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4) (i : Fin 6) ↦
      if u ∈ (e.symm i : Sym2 (Fin 4)) then (1 : ZMod 2) else 0 := by rfl

/-- Coordinate value of `starVec`. -/
@[simp, grind =]
theorem starVec_apply (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4) (i : Fin 6) :
    starVec e u i = if u ∈ (e.symm i : Sym2 (Fin 4)) then 1 else 0 := by
  rw [starVec_def]

/-- Coordinate value of `starVec` at the coordinate corresponding to an edge of $K_4$. -/
theorem starVec_apply_edge (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4)
    (edge : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    starVec e u (e edge) = if u ∈ (edge : Sym2 (Fin 4)) then 1 else 0 := by
  simp [starVec_apply]

/-- A coordinate `i` has value `1` in `starVec e u` iff `e.symm i` belongs to the
incidence set of vertex `u` in $K_4$. -/
theorem starVec_eq_one_iff_mem_incidenceSet
    (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4) (i : Fin 6) :
    starVec e u i = 1 ↔
      (e.symm i : Sym2 (Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).incidenceSet u := by
  rw [starVec_apply, SimpleGraph.edge_mem_incidenceSet_iff]
  split_ifs with h <;> simp [h]

/-- The $K_4$-star subspace associated to an edge identification `e`, spanned by the four
vertex stars `starVec e u`. -/
def starSubspace (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (starVec e))

/-- Definitional unfolding of `starSubspace`. -/
theorem starSubspace_def :
    starSubspace = fun e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6 ↦
      Submodule.span (ZMod 2) (Set.range (starVec e)) := by rfl

/-- Every star vector `starVec e u` lies in `starSubspace e`. -/
@[simp]
theorem starVec_mem_starSubspace (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4) :
    starVec e u ∈ starSubspace e :=
  Submodule.subset_span ⟨u, rfl⟩

/-- The four star vectors of `K₄` sum to `0` in `Fin 6 → ZMod 2`. -/
theorem sum_starVec (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    ∑ u : Fin 4, starVec e u = 0 := by
  ext i
  rw [Finset.sum_apply]
  rcases edge_eq : (e.symm i) with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
  have hsum : ∑ u : Fin 4, (if u ∈ (s(a, b) : Sym2 (Fin 4)) then (1 : ZMod 2) else 0) = 0 := by
    have hset : (Finset.univ.filter fun u : Fin 4 ↦ u ∈ s(a, b)) = {a, b} := by
      ext u
      simp [Sym2.mem_iff]
    rw [← Finset.sum_filter, hset, Finset.sum_pair hs]
    decide
  simpa [starVec_apply, edge_eq] using hsum

/-- Each star vector `starVec e u` has Hamming weight `3`. -/
theorem hammingNorm_starVec (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) (u : Fin 4) :
    hammingNorm (starVec e u) = 3 := by
  rw [hammingNorm_eq_card_supp6]
  have hmem : ∀ i : Fin 6, i ∈ supp6 (starVec e u) ↔ u ∈ (e.symm i : Sym2 (Fin 4)) := by
    intro i
    rw [mem_supp6_iff_eq_one, starVec_apply]
    split_ifs with h <;> simp [h]
  let φ : {v : Fin 4 // v ≠ u} → {i : Fin 6 // i ∈ supp6 (starVec e u)} :=
    fun ⟨v, hv⟩ ↦ ⟨e ⟨s(u, v), by simp [hv.symm]⟩, by
      rw [hmem, Equiv.symm_apply_apply]; simp⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
      simp only [φ, Subtype.mk.injEq, Equiv.apply_eq_iff_eq] at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, hvu⟩
      · rfl
      · exact False.elim (hv₁ hvu)
    · intro ⟨i, hi⟩
      have hu : u ∈ (e.symm i : Sym2 (Fin 4)) := (hmem i).mp hi
      have hne : (e.symm i : Sym2 (Fin 4)) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := (e.symm i).2
      let v := Sym2.Mem.other hu
      have hv : v ≠ u := SimpleGraph.edge_other_ne (⊤ : SimpleGraph (Fin 4)) hne hu
      refine ⟨⟨v, hv⟩, ?_⟩
      ext
      simp only [φ]
      congr 1
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      ext1
      exact Sym2.other_spec hu
  have hcard1 : Fintype.card {i : Fin 6 // i ∈ supp6 (starVec e u)} = (supp6 (starVec e u)).card :=
    Fintype.card_coe _
  have hcard2 : Fintype.card {v : Fin 4 // v ≠ u} = 3 := by
    rw [Fintype.card_subtype_compl (fun v : Fin 4 ↦ v = u), Fintype.card_fin]
    have h1 : Fintype.card {v : Fin 4 // v = u} = 1 :=
      Fintype.card_unique
    omega
  rw [← hcard1, ← Fintype.card_of_bijective hbij, hcard2]

/-- For distinct vertices `u ≠ v`, `starVec e u + starVec e v` has Hamming weight `4`. -/
theorem hammingNorm_starVec_add (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6)
    {u v : Fin 4} (huv : u ≠ v) :
    hammingNorm (starVec e u + starVec e v) = 4 := by
  have hinter : supp6 (starVec e u) ∩ supp6 (starVec e v) =
      {e ⟨s(u, v), by simp [huv]⟩} := by
    ext i
    simp only [Finset.mem_inter, mem_supp6_iff_eq_one, starVec_apply, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hv⟩
      split_ifs at hu with hu'
      · split_ifs at hv with hv'
        · apply e.symm.injective
          ext1
          rw [Equiv.symm_apply_apply]
          exact (Sym2.mem_and_mem_iff huv).mp ⟨hu', hv'⟩
        · exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) hv)
      · exact False.elim ((by decide : (0 : ZMod 2) ≠ 1) hu)
    · rintro rfl
      simp [Equiv.symm_apply_apply]
  have hadd := hammingNorm_add_add_two_mul_inter (starVec e u) (starVec e v)
  rw [hinter, Finset.card_singleton, hammingNorm_starVec, hammingNorm_starVec] at hadd
  omega

/-- Distinct vertices yield distinct star vectors. -/
theorem starVec_injective (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    Function.Injective (starVec e) := by
  intro u v huv
  by_contra hne
  have hwt := hammingNorm_starVec_add e hne
  rw [huv, TauCeti.add_self_eq_zero_of_charTwo (ZMod 2), hammingNorm_zero] at hwt
  omega

/-- For distinct vertices `u ≠ v`, `starVec e u + starVec e v` is nonzero. -/
theorem starVec_add_ne_zero (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6)
    {u v : Fin 4} (huv : u ≠ v) :
    starVec e u + starVec e v ≠ 0 := by
  rw [← hammingNorm_pos_iff, hammingNorm_starVec_add e huv]
  omega

private lemma starVec_three_eq (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    starVec e 3 = starVec e 0 + starVec e 1 + starVec e 2 := by
  have hsum := sum_starVec e
  rw [Fin.sum_univ_four] at hsum
  rw [← TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)]
  calc starVec e 3 + (starVec e 0 + starVec e 1 + starVec e 2)
      = starVec e 0 + starVec e 1 + starVec e 2 + starVec e 3 := by abel
    _ = 0 := hsum

/-- Characterization of the $8$ vectors in `starSubspace e`:
`starSubspace e = {0} ∪ {starVec e u} ∪ {starVec e u + starVec e v | u ≠ v}`. -/
theorem mem_starSubspace_iff (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6)
    {w : Fin 6 → ZMod 2} :
    w ∈ starSubspace e ↔
      w = 0 ∨ (∃ u : Fin 4, w = starVec e u) ∨
        (∃ u v : Fin 4, u ≠ v ∧ w = starVec e u + starVec e v) := by
  constructor
  · intro hw
    have hspan3 : starSubspace e =
        Submodule.span (ZMod 2) {starVec e 0, starVec e 1, starVec e 2} := by
      apply le_antisymm
      · rw [starSubspace_def, Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        fin_cases u
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · change starVec e 3 ∈ Submodule.span (ZMod 2) {starVec e 0, starVec e 1, starVec e 2}
          rw [starVec_three_eq e]
          exact Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
            (Submodule.subset_span (by simp))
      · rw [starSubspace_def]
        apply Submodule.span_mono
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    rw [hspan3, Submodule.mem_span_insert] at hw
    rcases hw with ⟨a, z, hz, rfl⟩
    rw [Submodule.mem_span_insert] at hz
    rcases hz with ⟨b, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    have ha := zmod2_eq_zero_or_one a
    have hb := zmod2_eq_zero_or_one b
    have hc := zmod2_eq_zero_or_one c
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · left; simp
    · right; left; exact ⟨2, by simp⟩
    · right; left; exact ⟨1, by simp⟩
    · right; right; exact ⟨1, 2, by decide, by simp⟩
    · right; left; exact ⟨0, by simp⟩
    · right; right; exact ⟨0, 2, by decide, by simp⟩
    · right; right; exact ⟨0, 1, by decide, by simp⟩
    · right; left
      exact ⟨3, by rw [starVec_three_eq e]; simp [add_assoc]⟩
  · rintro (rfl | ⟨u, rfl⟩ | ⟨u, v, _, rfl⟩)
    · exact Submodule.zero_mem _
    · exact starVec_mem_starSubspace e u
    · exact Submodule.add_mem _ (starVec_mem_starSubspace e u) (starVec_mem_starSubspace e v)

/-- The $\mathbb{F}_2$-dimension of `starSubspace e` is `3`. -/
theorem finrank_starSubspace (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    Module.finrank (ZMod 2) (starSubspace e) = 3 := by
  have hspan3 : starSubspace e =
      Submodule.span (ZMod 2) (Set.range fun j : Fin 3 ↦ starVec e j.castSucc) := by
    apply le_antisymm
    · rw [starSubspace_def, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      fin_cases u
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · change starVec e 3 ∈ Submodule.span (ZMod 2)
          (Set.range fun j : Fin 3 ↦ starVec e j.castSucc)
        rw [starVec_three_eq e]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩))
          (Submodule.subset_span ⟨2, rfl⟩)
    · rw [starSubspace_def]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, rfl⟩
  have hli : LinearIndependent (ZMod 2) (fun j : Fin 3 ↦ starVec e j.castSucc) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj3 : j.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last j).ne
    have heval := congr_fun hc (e ⟨s(j.castSucc, 3), by simp [hj3]⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      starVec_apply_edge] at heval
    have hsum : ∑ i : Fin 3, c i * (if i.castSucc ∈ s(j.castSucc, (3 : Fin 4)) then 1 else 0) =
        c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hni : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
        have hni3 : i.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last i).ne
        simp [Sym2.mem_iff, hni, hni3]
      · simp
    rwa [hsum] at heval
  rw [hspan3, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every $K_4$-star subspace belongs to `W34`. -/
theorem starSubspace_mem_W34 (e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6) :
    starSubspace e ∈ W34 := by
  rw [mem_W34_iff]
  refine ⟨finrank_starSubspace e, fun v hv hv0 ↦ ?_⟩
  rcases (mem_starSubspace_iff e).mp hv with rfl | ⟨u, rfl⟩ | ⟨u, w, huw, rfl⟩
  · exact False.elim (hv0 rfl)
  · left; exact hammingNorm_starVec e u
  · right; exact hammingNorm_starVec_add e huw

/-- The complete graph $K_4$ has `6` edges. -/
theorem card_edgeSet_completeGraph_four :
    Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
  have h1 : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet =
      Fintype.card (Sym2.diagSetᶜ : Set (Sym2 (Fin 4))) :=
    Fintype.card_congr (Set.equivOfEq (SimpleGraph.edgeSet_top (V := Fin 4)))
  rw [h1, Sym2.card_diagSet_compl, Fintype.card_fin]
  decide

private lemma exists_weight_three_of_mem_W34
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hW : W ∈ W34) :
    ∃ v ∈ W, hammingNorm v = 3 := by
  classical
  rw [mem_W34_iff] at hW
  rcases hW with ⟨hdim, hwt⟩
  by_contra hnone
  push Not at hnone
  have hwt4 : ∀ v ∈ W, v ≠ 0 → hammingNorm v = 4 := fun v hv hv0 ↦
    (hwt v hv hv0).resolve_left (hnone v hv)
  let _ : Fintype W := Fintype.ofFinite W
  have hcardW : Fintype.card W = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hdim]; decide
  have hsum_lhs : ∑ w : W, hammingNorm (w : Fin 6 → ZMod 2) = 28 := by
    have hsplit : ∑ w : W, hammingNorm (w : Fin 6 → ZMod 2) =
        hammingNorm ((0 : W) : Fin 6 → ZMod 2) +
          ∑ w ∈ (Finset.univ.erase (0 : W)), hammingNorm (w : Fin 6 → ZMod 2) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : W))).symm
    rw [hsplit, ZeroMemClass.coe_zero, hammingNorm_zero, zero_add]
    have hconst : ∀ w ∈ (Finset.univ.erase (0 : W)),
        hammingNorm (w : Fin 6 → ZMod 2) = 4 := by
      intro w hw
      have hw0 : (w : Fin 6 → ZMod 2) ≠ 0 := by
        intro h
        exact (Finset.mem_erase.mp hw).1 (Subtype.ext h)
      exact hwt4 w w.2 hw0
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardW]
    decide
  have hsum_rhs : ∑ w : W, hammingNorm (w : Fin 6 → ZMod 2) =
      ∑ i : Fin 6, (Finset.univ.filter fun w : W ↦ (w : Fin 6 → ZMod 2) i ≠ 0).card := by
    have h1 : ∀ w : W, hammingNorm (w : Fin 6 → ZMod 2) =
        ∑ i : Fin 6, if (w : Fin 6 → ZMod 2) i ≠ 0 then 1 else 0 := by
      intro w
      rw [hammingNorm_eq_card_supp6, supp6_def, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp_rw [Finset.card_filter]
  have hle4 : ∀ i : Fin 6,
      (Finset.univ.filter fun w : W ↦ (w : Fin 6 → ZMod 2) i ≠ 0).card ≤ 4 := by
    intro i
    let proj : W →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj i).comp W.subtype
    have hdim_pk := LinearMap.finrank_range_add_finrank_ker proj
    rw [hdim] at hdim_pk
    have hle1 : Module.finrank (ZMod 2) (LinearMap.range proj) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range proj)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    have hcases : Module.finrank (ZMod 2) (LinearMap.range proj) = 0 ∨
        Module.finrank (ZMod 2) (LinearMap.range proj) = 1 := by omega
    rcases hcases with h0 | h1
    · have hbot : LinearMap.range proj = ⊥ := Submodule.finrank_eq_zero.mp h0
      have hemp : (Finset.univ.filter fun w : W ↦ (w : Fin 6 → ZMod 2) i ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _
        have : proj w ∈ LinearMap.range proj := ⟨w, rfl⟩
        rw [hbot] at this
        simpa [proj] using this
      rw [hemp, Finset.card_empty]
      omega
    · have hker2 : Module.finrank (ZMod 2) (LinearMap.ker proj) = 2 := by omega
      let _ : Fintype (LinearMap.ker proj) := Fintype.ofFinite _
      have hker_card : Fintype.card (LinearMap.ker proj) = 4 := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker proj), ZMod.card, hker2]
        decide
      have hker_eq : (Finset.univ.filter fun w : W ↦ (w : Fin 6 → ZMod 2) i = 0).card = 4 := by
        have : (Finset.univ.filter fun w : W ↦ (w : Fin 6 → ZMod 2) i = 0) =
            (Finset.univ : Finset (LinearMap.ker proj)).map
              ⟨Subtype.val, Subtype.coe_injective⟩ := by
          ext w
          simp [proj, LinearMap.mem_ker]
        rw [this, Finset.card_map, Finset.card_univ, hker_card]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W))
        (p := fun w : W ↦ (w : Fin 6 → ZMod 2) i = 0)
      rw [Finset.card_univ, hcardW, hker_eq] at hcomp
      simp_rw [← ne_eq] at hcomp
      omega
  have hle24 : ∑ w : W, hammingNorm (w : Fin 6 → ZMod 2) ≤ 24 := by
    rw [hsum_rhs]
    calc ∑ i : Fin 6, (Finset.univ.filter fun w : W ↦ (w : Fin 6 → ZMod 2) i ≠ 0).card
        ≤ ∑ _i : Fin 6, 4 := Finset.sum_le_sum fun i _ ↦ hle4 i
      _ = 24 := by simp
  omega

/-- **Lemma (`lem:K4`, characterization)**: Every `W ∈ W34` arises as `starSubspace e` for
some identification `e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6`. -/
theorem exists_edgeEquiv_eq_of_mem_W34
    {W : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hW : W ∈ W34) :
    ∃ e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6, W = starSubspace e := by
  classical
  have hW' := (mem_W34_iff.mp hW)
  rcases exists_weight_three_of_mem_W34 hW with ⟨w0, hw0_mem, hw0_wt⟩
  have hw0_sum : sumFunctional6 w0 = 1 := by
    rw [sumFunctional6_apply, ← zmod2_ne_zero_iff, ne_eq, sum_eq_zero_iff_even_hammingNorm,
      hw0_wt]
    decide
  have hdim_sub : Module.finrank (ZMod 2) W = 3 := hW'.1
  have h1_mem : (1 : ZMod 2) ∈ LinearMap.range (sumFunctional6.comp W.subtype) :=
    ⟨⟨w0, hw0_mem⟩, hw0_sum⟩
  have hker2 : Module.finrank (ZMod 2) (LinearMap.ker (sumFunctional6.comp W.subtype)) = 2 :=
    (evenSubspace_finrank W hdim_sub).elim
      (fun ⟨hbot, _⟩ ↦ by
        rw [hbot] at h1_mem
        exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) h1_mem))
      (fun h ↦ h.2)
  rcases card_add_finrank_two_coset h1_mem hker2 with
    ⟨wbase, We, hwbase_mem, _, hWe_le, hWe_finrank, _, hodd_iff⟩
  let _ : Fintype We := Fintype.ofFinite We
  have hWe_card : Fintype.card We = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := We), ZMod.card, hWe_finrank]; decide
  have hcoset_inj : Function.Injective (fun u : We ↦ wbase + (u : Fin 6 → ZMod 2)) :=
    fun _ _ h ↦ Subtype.ext (add_left_cancel h)
  let O : Finset (Fin 6 → ZMod 2) := Finset.univ.image fun u : We ↦ wbase + (u : Fin 6 → ZMod 2)
  have hO_card : O.card = 4 := by
    rw [Finset.card_image_of_injective _ hcoset_inj, Finset.card_univ, hWe_card]
  have hO_mem : ∀ v ∈ O, v ∈ W := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    exact W.add_mem hwbase_mem (hWe_le u.2)
  have hO_wt3 : ∀ v ∈ O, hammingNorm v = 3 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    have hv_odd : ¬ Even (hammingNorm (wbase + (u : Fin 6 → ZMod 2))) :=
      (hodd_iff (wbase + (u : Fin 6 → ZMod 2))
        (W.add_mem hwbase_mem (hWe_le u.2))).mpr ⟨u, u.2, rfl⟩
    have hv_ne0 : wbase + (u : Fin 6 → ZMod 2) ≠ 0 := by
      intro h0; rw [h0] at hv_odd; exact hv_odd (by simp)
    rcases hW'.2 _ (hO_mem _ hv) hv_ne0 with h3 | h4
    · exact h3
    · exact False.elim (hv_odd (by rw [h4]; decide))
  have hO_sum : ∑ v ∈ O, v = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hcoset_inj h), Finset.sum_add_distrib]
    have h1 : ∑ _u : We, wbase = 0 := by
      rw [Finset.sum_const, Finset.card_univ, hWe_card, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
      have h40 : ((4 : ℕ) : ZMod 2) = 0 := by decide
      rw [h40, zero_smul]
    rw [h1, sum_submodule_eq_zero_of_finrank_two hWe_finrank, add_zero]
  let eO : O ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hO_card)
  let w : Fin 4 → (Fin 6 → ZMod 2) := fun u ↦ (eO.symm u : Fin 6 → ZMod 2)
  have hw_mem : ∀ u : Fin 4, w u ∈ W := fun u ↦ hO_mem _ (eO.symm u).2
  have hw_wt3 : ∀ u : Fin 4, hammingNorm (w u) = 3 := fun u ↦ hO_wt3 _ (eO.symm u).2
  have hw_inj : Function.Injective w := fun _ _ h ↦ eO.symm.injective (Subtype.ext h)
  have hw_sum : ∑ u : Fin 4, w u = 0 := by
    have := Finset.sum_coe_sort O (fun v ↦ v)
    change ∑ u : Fin 4, (eO.symm u : Fin 6 → ZMod 2) = 0
    rw [Equiv.sum_comp eO.symm (fun v : O ↦ (v : Fin 6 → ZMod 2)), this]
    exact hO_sum
  have hinter_one : ∀ {u v : Fin 4}, u ≠ v → (supp6 (w u) ∩ supp6 (w v)).card = 1 := by
    intro u v huv
    have hne0 : w u + w v ≠ 0 := by
      intro h0
      rw [TauCeti.add_eq_zero_iff_eq_of_charTwo (ZMod 2)] at h0
      exact huv (hw_inj h0)
    have hev : Even (hammingNorm (w u + w v)) := by
      rw [← sum_eq_zero_iff_even_hammingNorm]
      simp_rw [Pi.add_apply, Finset.sum_add_distrib]
      have hu : ∑ i : Fin 6, w u i = 1 := by
        rw [← zmod2_ne_zero_iff, ne_eq, sum_eq_zero_iff_even_hammingNorm, hw_wt3 u]; decide
      have hv : ∑ i : Fin 6, w v i = 1 := by
        rw [← zmod2_ne_zero_iff, ne_eq, sum_eq_zero_iff_even_hammingNorm, hw_wt3 v]; decide
      rw [hu, hv]; decide
    have hwt4 : hammingNorm (w u + w v) = 4 := by
      rcases hW'.2 _ (W.add_mem (hw_mem u) (hw_mem v)) hne0 with h3 | h4
      · exact False.elim (by rw [h3] at hev; exact (by decide : ¬ Even 3) hev)
      · exact h4
    have hadd := hammingNorm_add_add_two_mul_inter (w u) (w v)
    rw [hwt4, hw_wt3 u, hw_wt3 v] at hadd
    omega
  let S : Fin 6 → Finset (Fin 4) := fun i ↦ Finset.univ.filter fun u : Fin 4 ↦ w u i ≠ 0
  have hS_even : ∀ i : Fin 6, Even (S i).card := by
    intro i
    have hsi : ∑ u : Fin 4, w u i = 0 := by
      simpa [Finset.sum_apply] using congr_fun hw_sum i
    have hcast : ∑ u : Fin 4, w u i = ((S i).card : ZMod 2) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rcases zmod2_eq_zero_or_one (w u i) with h | h <;> simp [h]
    rw [hcast, CharTwo.natCast_eq_ite] at hsi
    split_ifs at hsi with h
    · exact h
    · exact False.elim ((by decide : (1 : ZMod 2) ≠ 0) hsi)
  have hS_ne4 : ∀ i : Fin 6, (S i).card ≠ 4 := by
    intro i h4
    have hall : ∀ u : Fin 4, i ∈ supp6 (w u) := by
      intro u
      have huS : u ∈ S i := by
        rw [Finset.eq_univ_of_card (S i) (by simpa [Fintype.card_fin] using h4)]
        exact Finset.mem_univ u
      exact mem_supp6.mpr (Finset.mem_filter.mp huS).2
    have hdisj : ∀ u v : Fin 4, u ≠ v →
        Disjoint ((supp6 (w u)).erase i) ((supp6 (w v)).erase i) := by
      intro u v huv
      rw [Finset.disjoint_left]
      intro j hju hjv
      have hj_inter : j ∈ supp6 (w u) ∩ supp6 (w v) :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hju).2, (Finset.mem_erase.mp hjv).2⟩
      have hi_inter : supp6 (w u) ∩ supp6 (w v) = {i} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨Finset.mem_inter.mpr ⟨hall u, hall v⟩, fun k hk ↦ ?_⟩
        by_contra hki
        have h2 : 2 ≤ (supp6 (w u) ∩ supp6 (w v)).card := by
          have : ({i, k} : Finset (Fin 6)) ⊆ supp6 (w u) ∩ supp6 (w v) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hall u, hall v⟩
            · exact hk
          exact (Finset.card_pair (Ne.symm hki)).symm.trans_le (Finset.card_le_card this)
        have h1 := hinter_one huv
        omega
      rw [hi_inter, Finset.mem_singleton] at hj_inter
      exact (Finset.mem_erase.mp hju).1 hj_inter
    have hsub : Finset.biUnion Finset.univ (fun u : Fin 4 ↦ (supp6 (w u)).erase i) ⊆
        Finset.univ.erase i := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨u, _, hju⟩
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hju).1, Finset.mem_univ j⟩
    have hcard_bi : (Finset.biUnion Finset.univ (fun u : Fin 4 ↦ (supp6 (w u)).erase i)).card =
        8 := by
      rw [Finset.card_biUnion (fun u _ v _ huv ↦ hdisj u v huv)]
      have h2 : ∀ u : Fin 4, ((supp6 (w u)).erase i).card = 2 := by
        intro u
        rw [Finset.card_erase_of_mem (hall u), ← hammingNorm_eq_card_supp6, hw_wt3 u]
      rw [Finset.sum_congr rfl fun u _ ↦ h2 u, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      decide
    have hcard_le : 8 ≤ (Finset.univ.erase i : Finset (Fin 6)).card :=
      hcard_bi ▸ Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin] at hcard_le
    omega
  have hS_le2 : ∀ i : Fin 6, (S i).card ≤ 2 := by
    intro i
    have hle4 : (S i).card ≤ 4 := by
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin 4)) _
    have hne4 := hS_ne4 i
    rcases hS_even i with ⟨k, hk⟩
    omega
  have hS_sum : ∑ i : Fin 6, (S i).card = 12 := by
    have hswap : ∑ i : Fin 6, (S i).card = ∑ u : Fin 4, (supp6 (w u)).card := by
      simp_rw [S, supp6_def, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have h3 : ∀ u : Fin 4, (supp6 (w u)).card = 3 := fun u ↦ by
      rw [← hammingNorm_eq_card_supp6, hw_wt3 u]
    rw [Finset.sum_congr rfl fun u _ ↦ h3 u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    decide
  have hS_two : ∀ i : Fin 6, (S i).card = 2 := by
    intro i
    by_contra hne2
    have hlt2 : (S i).card < 2 := lt_of_le_of_ne (hS_le2 i) hne2
    have hsum_lt : ∑ j : Fin 6, (S j).card < ∑ _j : Fin 6, 2 :=
      Finset.sum_lt_sum (fun j _ ↦ hS_le2 j) ⟨i, Finset.mem_univ i, hlt2⟩
    rw [hS_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_lt
    have h62 : (6 • 2 : ℕ) = 12 := by decide
    rw [h62] at hsum_lt
    omega
  let f : Fin 6 → (⊤ : SimpleGraph (Fin 4)).edgeSet := fun i ↦
    let h := Finset.card_eq_two.mp (hS_two i)
    let u := Classical.choose h
    let v := Classical.choose (Classical.choose_spec h)
    have huv : u ≠ v := (Classical.choose_spec (Classical.choose_spec h)).1
    ⟨s(u, v), by simp [huv]⟩
  have hf_mem : ∀ (i : Fin 6) (x : Fin 4), x ∈ (f i : Sym2 (Fin 4)) ↔ w x i ≠ 0 := by
    intro i x
    let h := Finset.card_eq_two.mp (hS_two i)
    let u := Classical.choose h
    let v := Classical.choose (Classical.choose_spec h)
    have hspec := (Classical.choose_spec (Classical.choose_spec h)).2
    have hfx : x ∈ (f i : Sym2 (Fin 4)) ↔ x ∈ S i := by
      change x ∈ s(u, v) ↔ x ∈ S i
      rw [hspec, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hfx]
    simp [S]
  have hf_inj : Function.Injective f := by
    intro i j hij
    rcases Finset.card_eq_two.mp (hS_two i) with ⟨u, v, huv, hSi⟩
    have hui : u ∈ S i := by rw [hSi]; simp
    have hvi : v ∈ S i := by rw [hSi]; simp
    have hu_fi : u ∈ (f i : Sym2 (Fin 4)) := (hf_mem i u).mpr (Finset.mem_filter.mp hui).2
    have hv_fi : v ∈ (f i : Sym2 (Fin 4)) := (hf_mem i v).mpr (Finset.mem_filter.mp hvi).2
    have hu_fj : u ∈ (f j : Sym2 (Fin 4)) := hij ▸ hu_fi
    have hv_fj : v ∈ (f j : Sym2 (Fin 4)) := hij ▸ hv_fi
    have hi_inter : i ∈ supp6 (w u) ∩ supp6 (w v) :=
      Finset.mem_inter.mpr ⟨mem_supp6.mpr ((hf_mem i u).mp hu_fi),
        mem_supp6.mpr ((hf_mem i v).mp hv_fi)⟩
    have hj_inter : j ∈ supp6 (w u) ∩ supp6 (w v) :=
      Finset.mem_inter.mpr ⟨mem_supp6.mpr ((hf_mem j u).mp hu_fj),
        mem_supp6.mpr ((hf_mem j v).mp hv_fj)⟩
    have hcard1 := hinter_one huv
    rcases Finset.card_eq_one.mp hcard1 with ⟨k, hk⟩
    rw [hk, Finset.mem_singleton] at hi_inter hj_inter
    exact hi_inter.trans hj_inter.symm
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_fin, card_edgeSet_completeGraph_four]⟩
  let e : (⊤ : SimpleGraph (Fin 4)).edgeSet ≃ Fin 6 := (Equiv.ofBijective f hbij).symm
  refine ⟨e, ?_⟩
  have hstar_eq : ∀ u : Fin 4, starVec e u = w u := by
    intro u
    ext i
    have hesymm : e.symm i = f i := Equiv.ofBijective_apply f hbij i
    rw [starVec_apply, hesymm]
    by_cases hmem : u ∈ (f i : Sym2 (Fin 4))
    · have hwne : w u i ≠ 0 := (hf_mem i u).mp hmem
      simp [hmem, zmod2_ne_zero_iff.mp hwne]
    · have hw0 : w u i = 0 := by
        by_contra hne
        exact hmem ((hf_mem i u).mpr hne)
      simp [hmem, hw0]
  have hle : starSubspace e ≤ W := by
    rw [starSubspace_def, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [hstar_eq u]
    exact hw_mem u
  exact (Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_starSubspace e).trans hdim_sub.symm)).symm

end KFour

end Papers.arxiv_2607_22297
