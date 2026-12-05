module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.Matroid.Representable
public import Papers.arxiv_2607_06228.DualAndMainPositive

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Connection to Abstract Rigidity and Separating Example

This module formalizes Section 3 of Bill Jackson and Shin-ichi Tanigawa,
*Symmetric Powers of Matroids* (`arXiv:2607.06228`), connecting second symmetric powers of
matroids to abstract rigidity matroids and constructing the counterexample separating the Lovász
pair `(SPRankProp, FlatProp)` from `Multilinearity`:

1. **Abstract rigidity matroids**: `IsAbstractDRigidityMatroid` and `IsAbstractMRigidityMatroid`,
   their equivalence for uniform matroids (`isAbstractDRigidityMatroid_iff_mRigidity`), and
   `lem_power_rigidity` showing that `N✶ ／ diagSetSym V` is an abstract `M✶`-rigidity matroid
   whenever `N` is a second symmetric power of a loopless and coloopless matroid `M`.
2. **Diagonal-loopy extension and bicircular union**: `hatMatroid` and its rank/independence API,
   together with `lem_weak_construction` characterizing `(SPRankProp, FlatProp)` for
   `((hatMatroid V N).matroidUnion (bicircularMatroid V))✶` with respect to `M✶`.
3. **Counterexample**: the rank-4 affine matroid `exampleBaseMatroid` on 6
   points with one collinear triple, the circuit-defined matroid `exampleOffDiagMatroid` on
   `offDiagSet (Fin 6)` (`exampleCircuitAxiomClaim`), and `thm_example` witnessing a matroid pair
   satisfying `SPRankProp` and `FlatProp` while failing `Multilinearity`.

## Main declarations

- `IsAbstractDRigidityMatroid`, `IsAbstractMRigidityMatroid`,
  `isAbstractDRigidityMatroid_iff_mRigidity`, `lem_power_rigidity`.
- `hatMatroid`, `hatMatroid_ground`, `hatMatroid_indep_iff`, `hatMatroid_isBase_iff`,
  `hatMatroid_rk_eq`, `hatMatroid_rank_eq`, `hatMatroid_union_contract_diag`,
  `lem_weak_construction`.
- `indepMatroid_of_circuits`, `examplePoints`, `exampleBaseMatroid`, `exampleCircuits0`,
  `exampleCircuits`, `exampleCircuitAxiomClaim`, `exampleOffDiagMatroid`, `exampleBadBase`,
  `thm_example`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Section 3):

- Abstract $d$-rigidity and $M$-rigidity matroids: `IsAbstractDRigidityMatroid`,
  `IsAbstractMRigidityMatroid`, `isAbstractDRigidityMatroid_iff_mRigidity`.
- `\label{lem:power_rigidity}`: `lem_power_rigidity`.
- `\label{eq:weak_construction}` and `\label{lem:weak_construction}`:
  `hatMatroid`, `hatMatroid_union_contract_diag`, `lem_weak_construction`.
- `\label{thm:example}`, and the `Claim` on circuit axioms:
  `exampleCircuitAxiomClaim`, `exampleBadBase`, `thm_example`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid
open scoped Graph

namespace Papers.arxiv_2607_06228

section AbstractRigidity

variable {V : Type*}

private lemma symPrepend_symSingleton_eq_symPair (v u : V) :
    symPrepend (by omega : 1 ≤ 2) (symSingleton v) u = symPair v u := by
  apply Sym.ext
  rw [coe_symPrepend, coe_symSingleton, coe_symPair]
  exact Multiset.cons_swap u v 0

private lemma ncard_diagSetSym (V : Type*) :
    (diagSetSym V).ncard = Nat.card V := by
  rw [← Nat.card_coe_set_eq]; exact (Nat.card_congr (diagEquiv V)).symm

private lemma binomDiff_two_sub_eq {n r : ℕ} (hrn : r ≤ n) (hpos : 0 < n → 1 ≤ r) :
    n ≤ binomDiff n 2 r ∧ binomDiff n 2 r - n = (r - 1) * n - ((r - 1) + 1).choose 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hr0 : r = 0 := by omega
    subst hr0; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (hpos hn)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn
    have hch1 : (m + (d + 1) + 1).choose 2 = (m + (d + 1)).choose 2 + (m + (d + 1)) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hch_le : (m + 1).choose 2 ≤ (m + (d + 1)).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hbin : binomDiff (m + (d + 1)) 2 (d + 1) =
        (m + (d + 1)).choose 2 + (m + (d + 1)) - (m + 1).choose 2 := by
      rw [binomDiff_def, show m + (d + 1) + 2 - 1 = m + (d + 1) + 1 by omega,
        show m + (d + 1) - (d + 1) + 2 - 1 = m + 1 by omega, hch1]
    have hk : ∀ k : ℕ, 2 * (k + 1).choose 2 = (k + 1) * k := fun k ↦ by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (k + 1) k,
        Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd]
    have hc1 : 2 * (m + (d + 1)).choose 2 = (m + d + 1) * (m + d) := by
      rw [show m + (d + 1) = (m + d) + 1 by omega, hk (m + d)]
    have hc2 := hk m; have hc3 := hk d
    have hpoly : (m + d + 1) * (m + d) + (d + 1) * d =
        (m + 1) * m + 2 * (d * (m + (d + 1))) := by ring
    have hdn_le : (d + 1).choose 2 ≤ d * (m + (d + 1)) := by
      have hmul : (d + 1) * d ≤ 2 * (d * (m + (d + 1))) :=
        (Nat.mul_le_mul_right d (by omega : d + 1 ≤ m + (d + 1))).trans
          ((mul_comm _ d).le.trans (Nat.le_mul_of_pos_left _ (by omega)))
      omega
    refine ⟨by omega, ?_⟩
    rw [hbin, Nat.add_sub_cancel]; omega

/-- An **abstract $d$-rigidity matroid** on $\binom{V}{2}$: ground set `offDiagSet V`,
rank $d|V| - \binom{d+1}{2}$, and every star $v \cdot X$ of size $|V| - d$ (`v ∉ X`) is a
cocircuit. -/
def IsAbstractDRigidityMatroid (N : Matroid (Sym V 2)) (d : ℕ) : Prop :=
  1 ≤ d ∧ d + 1 ≤ Nat.card V ∧ N.E = offDiagSet V ∧
    N.rank = d * Nat.card V - (d + 1).choose 2 ∧
    ∀ v : V, ∀ X : Set V, X ⊆ ({v} : Set V)ᶜ → X.ncard = Nat.card V - d →
      N.IsCocircuit ((fun u ↦ symPair v u) '' X)

lemma isAbstractDRigidityMatroid_def (N : Matroid (Sym V 2)) (d : ℕ) :
    IsAbstractDRigidityMatroid N d ↔
      1 ≤ d ∧ d + 1 ≤ Nat.card V ∧ N.E = offDiagSet V ∧
        N.rank = d * Nat.card V - (d + 1).choose 2 ∧
        ∀ v : V, ∀ X : Set V, X ⊆ ({v} : Set V)ᶜ → X.ncard = Nat.card V - d →
          N.IsCocircuit ((fun u ↦ symPair v u) '' X) := Iff.rfl

/-- An **abstract $M$-rigidity matroid** on $\binom{V}{2}$ with respect to a matroid `M` on `V`,
with $d_M = \rank(M) - 1$ (conditions `(A1)` and `(A2)`). -/
def IsAbstractMRigidityMatroid (N : Matroid (Sym V 2)) (M : Matroid V) : Prop :=
  N.E = offDiagSet V ∧
    N.rank = (M.rank - 1) * Nat.card V - ((M.rank - 1) + 1).choose 2 ∧
    ∀ v : V, ∀ X : Set V, X ⊆ ({v} : Set V)ᶜ → M.IsCocircuit X →
      N.IsCocircuit ((fun u ↦ symPair v u) '' X)

lemma isAbstractMRigidityMatroid_def (N : Matroid (Sym V 2)) (M : Matroid V) :
    IsAbstractMRigidityMatroid N M ↔
      N.E = offDiagSet V ∧
        N.rank = (M.rank - 1) * Nat.card V - ((M.rank - 1) + 1).choose 2 ∧
        ∀ v : V, ∀ X : Set V, X ⊆ ({v} : Set V)ᶜ → M.IsCocircuit X →
          N.IsCocircuit ((fun u ↦ symPair v u) '' X) := Iff.rfl

/-- For `1 ≤ d` and `d + 1 ≤ |V|`, abstract $d$-rigidity agrees with abstract
$U_{n}^{d+1}$-rigidity. -/
theorem isAbstractDRigidityMatroid_iff_mRigidity [Finite V] {N : Matroid (Sym V 2)} {d : ℕ}
    (hd : 1 ≤ d) (hdn : d + 1 ≤ Nat.card V) :
    IsAbstractDRigidityMatroid N d ↔
      IsAbstractMRigidityMatroid N (unifOn Set.univ (d + 1)) := by
  let M := unifOn (Set.univ : Set V) (d + 1)
  have hMrank : M.rank = d + 1 := by
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq Set.finite_univ, inter_self, Set.ncard_univ,
      min_eq_right hdn]
  have hMdual : M✶ = unifOn Set.univ (Nat.card V - (d + 1)) := by
    simpa [M, Set.ncard_univ] using
      unifOn_dual_eq (E := (Set.univ : Set V)) Set.finite_univ (by rw [Set.ncard_univ]; exact hdn)
  have hMcocirc : ∀ X : Set V, M.IsCocircuit X ↔ X.ncard = Nat.card V - d := fun X ↦ by
    rw [isCocircuit_def, hMdual, unifOn_isCircuit_iff, and_iff_right (subset_univ X),
      ← (Set.toFinite X).cast_ncard_eq]
    constructor
    · intro h; have h' : X.ncard = Nat.card V - (d + 1) + 1 := by exact_mod_cast h
      omega
    · intro h; have h' : X.ncard = Nat.card V - (d + 1) + 1 := by omega
      exact_mod_cast h'
  rw [isAbstractDRigidityMatroid_def, isAbstractMRigidityMatroid_def, hMrank, Nat.add_sub_cancel]
  simp only [hd, hdn, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun v X ↦
    imp_congr_right fun _ ↦ ?_
  rw [hMcocirc X]

/-- If `N` is a second symmetric power of a loopless and coloopless matroid `M`, then
`N✶ ／ diagSetSym V` is an abstract `M✶`-rigidity matroid. -/
theorem lem_power_rigidity [Finite V] {M : Matroid V} {N : Matroid (Sym V 2)}
    (hME : M.E = Set.univ) (hL : M.loops = ∅) (hC : M.coloops = ∅) (hNE : N.E = Set.univ)
    (hSP : IsSymPower N M (by omega)) :
    IsAbstractMRigidityMatroid (N✶ ／ diagSetSym V) M✶ := by
  classical
  have hME' : M✶.E = Set.univ := dual_ground.trans hME
  have hNE' : N✶.E = Set.univ := dual_ground.trans hNE
  have _ : N✶.Finite := ⟨hNE' ▸ Set.finite_univ⟩
  have _ : M✶.Finite := ⟨hME' ▸ Set.finite_univ⟩
  have hdual := thm_dual_2 (N := N✶) (M := M✶) hME' hNE'
  have hSP' : IsSymPower N✶✶ M✶✶ (by omega) := by rwa [dual_dual, dual_dual]
  obtain ⟨_, hCoC⟩ := (hdual.out 1 3).mp hSP'
  obtain ⟨hRRP, hExt⟩ := (hdual.out 1 4).mp hSP'
  have hdiag_fin_ind : ∀ S : Finset (Sym V 2), (S : Set (Sym V 2)) ⊆ diagSetSym V →
      N✶.Indep (S : Set (Sym V 2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ ↦ by rw [Finset.coe_empty]; exact N✶.empty_indep
    | @insert e S heS ih =>
      intro hSsub
      obtain ⟨v, rfl⟩ :=
        (mem_diagSetSym).mp (hSsub (Finset.mem_coe.mpr (Finset.mem_insert_self e S)))
      have hSsub' : (S : Set (Sym V 2)) ⊆ diagSetSym V :=
        (Finset.coe_subset.mpr (Finset.subset_insert _ S)).trans hSsub
      have hlink_empty :
          symLinkOne (by omega : 1 ≤ 2) (symSingleton v) (S : Set (Sym V 2)) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
        have hpre : symPair v u ∈ (S : Set (Sym V 2)) :=
          (symPrepend_symSingleton_eq_symPair v u) ▸ hu
        obtain ⟨a, ha⟩ := (mem_diagSetSym).mp (hSsub' hpre)
        have hva : v = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inl rfl))).2
        have hua : u = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inr rfl))).2
        rw [hua.trans hva.symm, symPair_self] at hpre
        exact heS hpre
      have hv_not_cl : v ∈ M✶.E \
          M✶.closure (symLinkOne (by omega : 1 ≤ 2) (symSingleton v) (S : Set (Sym V 2))) :=
        ⟨hME' ▸ trivial, by rw [hlink_empty, closure_empty, dual_loops, hC]; exact notMem_empty v⟩
      have hins := hExt (S : Set (Sym V 2)) (symSingleton v) v (ih hSsub') hv_not_cl
      rwa [symPrepend_symSingleton_eq_symPair, symPair_self, ← Finset.coe_insert] at hins
  have hdiag_ind : N✶.Indep (diagSetSym V) := by
    have hfin := Set.toFinite (diagSetSym V)
    simpa [hfin.coe_toFinset] using hdiag_fin_ind hfin.toFinset (by rw [hfin.coe_toFinset])
  have hground : (N✶ ／ diagSetSym V).E = offDiagSet V := by
    rw [contract_ground, hNE', ← compl_eq_univ_sdiff, diagSetSym_eq_compl_offDiagSet, compl_compl]
  have hrank : (N✶ ／ diagSetSym V).rank =
      (M✶.rank - 1) * Nat.card V - ((M✶.rank - 1) + 1).choose 2 := by
    have hcon := N✶.contract_rk_add_rk_eq (diagSetSym V) (N✶ ／ diagSetSym V).E
    have hunion : (N✶ ／ diagSetSym V).E ∪ diagSetSym V = N✶.E := by
      rw [hground, diagSetSym_eq_compl_offDiagSet, union_compl_self, hNE']
    rw [rk_ground, hunion, rk_ground, hdiag_ind.rk_eq_ncard, ncard_diagSetSym] at hcon
    change N✶.rank = binomDiff (Nat.card V) 2 M✶.rank at hRRP
    have hMrk_le : M✶.rank ≤ Nat.card V := by
      rw [← rk_ground]
      exact (M✶.rk_le_ncard (hME' ▸ Set.finite_univ)).trans (by rw [hME', Set.ncard_univ])
    have hMpos : 0 < Nat.card V → 1 ≤ M✶.rank := fun hpos ↦ by
      obtain ⟨v⟩ := (Nat.card_pos_iff.mp hpos).1
      have hv_nl : M✶.IsNonloop v := by
        rw [isNonloop_iff_mem_compl_loops, hME', dual_loops, hC]; exact ⟨trivial, notMem_empty v⟩
      simpa [hv_nl.indep.rk_eq_ncard] using M✶.rk_le_rank {v}
    have hdiff := (binomDiff_two_sub_eq hMrk_le hMpos).2
    omega
  refine ⟨hground, hrank, fun v X hXv hX ↦ ?_⟩
  have hMcol : M✶.coloops = ∅ := by rw [dual_coloops, hL]
  let τ : Sym V (2 - 1) := symSingleton v
  have hτ : τ ∈ symOn (M✶.E \ M✶.coloops) (2 - 1) := by
    rw [mem_symOn]; intro u _; rw [hME', hMcol, sdiff_empty]; exact trivial
  have hcoc := hCoC.1 τ hτ X hX
  have himg : symPrepend (by omega : 1 ≤ 2) τ '' X = (fun u ↦ symPair v u) '' X := by
    ext e; simp only [mem_image]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
      change symPrepend (by omega : 1 ≤ 2) (symSingleton v) u = e ↔ symPair v u = e
      rw [symPrepend_symSingleton_eq_symPair]
  rw [himg, isCocircuit_def, dual_dual] at hcoc
  rw [isCocircuit_def, dual_contract, dual_dual, delete_isCircuit_iff]
  refine ⟨hcoc, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, huX, rfl⟩ huD
  obtain ⟨a, ha⟩ := (mem_diagSetSym).mp huD
  dsimp only at ha
  have hva : v = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inl rfl))).2
  have hua : u = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inr rfl))).2
  exact hXv huX (hua.trans hva.symm)

end AbstractRigidity

section HatMatroidAndWeakConstruction

variable {V : Type*}

private lemma isCyclic_iff_forall_not_isColoop {α : Type*} {M : Matroid α} {X : Set α} :
    M.IsCyclic X ↔ X ⊆ M.E ∧ ∀ e ∈ X, ¬ (M ↾ X).IsColoop e := by
  rw [isCyclic_iff_subset_cyclicCore]
  refine and_congr_right fun hXE ↦ forall₂_congr fun e heX ↦ ?_
  rw [mem_cyclicCore_iff, isColoop_iff_forall_notMem_isCircuit (by simpa using heX)]
  push Not; simp_rw [restrict_isCircuit_iff hXE, and_assoc]

/-- The matroid `hatMatroid V N` on `Sym V 2` obtained from `N` (on `offDiagSet V`) by appending
every diagonal word in `diagSetSym V` as a loop. -/
noncomputable def hatMatroid (V : Type*) (N : Matroid (Sym V 2)) : Matroid (Sym V 2) :=
  (N ↾ offDiagSet V).disjointSum (loopyOn (diagSetSym V))
    (by rw [restrict_ground_eq, diagSetSym_eq_compl_offDiagSet]; exact disjoint_compl_right)

@[simp]
lemma hatMatroid_ground (V : Type*) (N : Matroid (Sym V 2)) :
    (hatMatroid V N).E = Set.univ := by
  rw [hatMatroid, disjointSum_ground_eq, restrict_ground_eq, loopyOn_ground,
    diagSetSym_eq_compl_offDiagSet, union_compl_self]

instance instFiniteHatMatroid [Finite V] (N : Matroid (Sym V 2)) :
    (hatMatroid V N).Finite :=
  ⟨by rw [hatMatroid_ground]; exact Set.finite_univ⟩

lemma hatMatroid_indep_iff' (V : Type*) (N : Matroid (Sym V 2)) {I : Set (Sym V 2)} :
    (hatMatroid V N).Indep I ↔ N.Indep I ∧ I ⊆ offDiagSet V := by
  rw [hatMatroid, disjointSum_indep_iff, restrict_ground_eq, loopyOn_ground, loopyOn_indep_iff,
    restrict_indep_iff, diagSetSym_eq_compl_offDiagSet, disjoint_iff_inter_eq_empty.symm,
    Set.disjoint_compl_right_iff_subset, union_compl_self]
  constructor
  · rintro ⟨⟨hNI, _⟩, hIoff, _⟩
    rw [inter_eq_self_of_subset_left hIoff] at hNI; exact ⟨hNI, hIoff⟩
  · rintro ⟨hNI, hIoff⟩
    rw [inter_eq_self_of_subset_left hIoff]; exact ⟨⟨hNI, hIoff⟩, hIoff, subset_univ _⟩

lemma hatMatroid_indep_iff (V : Type*) {N : Matroid (Sym V 2)} (hNE : N.E = offDiagSet V)
    {I : Set (Sym V 2)} :
    (hatMatroid V N).Indep I ↔ N.Indep I := by
  rw [hatMatroid_indep_iff']; exact and_iff_left_of_imp fun hI ↦ hNE ▸ hI.subset_ground

lemma hatMatroid_isBase_iff (V : Type*) {N : Matroid (Sym V 2)} (hNE : N.E = offDiagSet V)
    {B : Set (Sym V 2)} :
    (hatMatroid V N).IsBase B ↔ N.IsBase B := by
  rw [hatMatroid, disjointSum_isBase_iff, restrict_ground_eq, loopyOn_ground,
    loopyOn_isBase_iff, diagSetSym_eq_compl_offDiagSet, union_compl_self]
  constructor
  · rintro ⟨hB, hBemp, _⟩
    have hBsub : B ⊆ offDiagSet V :=
      Set.disjoint_compl_right_iff_subset.mp (Set.disjoint_iff_inter_eq_empty.mpr hBemp)
    rwa [inter_eq_self_of_subset_left hBsub, ← hNE, restrict_ground_eq_self] at hB
  · intro hB
    have hBsub : B ⊆ offDiagSet V := hNE ▸ hB.subset_ground
    rw [inter_eq_self_of_subset_left hBsub, ← hNE, restrict_ground_eq_self]
    refine ⟨hB, ?_, subset_univ _⟩
    rw [← Set.disjoint_iff_inter_eq_empty, Set.disjoint_compl_right_iff_subset]
    exact hB.subset_ground

lemma hatMatroid_rk_eq (V : Type*) {N : Matroid (Sym V 2)} (hNE : N.E = offDiagSet V)
    (X : Set (Sym V 2)) :
    (hatMatroid V N).rk X = N.rk X := by
  have hloopy : (loopyOn (diagSetSym V)).eRk X = 0 :=
    le_antisymm (((loopyOn (diagSetSym V)).eRk_le_eRank X).trans (eRank_loopyOn _).le) bot_le
  rw [rk_def, rk_def, hatMatroid, disjointSum_eRk, hloopy, add_zero,
    ← hNE, restrict_ground_eq_self]

lemma hatMatroid_rank_eq (V : Type*) {N : Matroid (Sym V 2)} (hNE : N.E = offDiagSet V) :
    (hatMatroid V N).rank = N.rank := by
  rw [← rk_ground, hatMatroid_rk_eq V hNE, hatMatroid_ground, ← rk_inter_ground, univ_inter,
    rk_ground]

lemma hatMatroid_union_ground [Finite V] (N : Matroid (Sym V 2)) :
    ((hatMatroid V N).matroidUnion (bicircularMatroid V)).E = Set.univ := by
  rw [matroidUnion_ground, hatMatroid_ground, bicircularMatroid_ground, union_univ]

private lemma ncard_symOn_inter_diagSetSym (X : Set V) :
    (symOn X 2 ∩ diagSetSym V).ncard = X.ncard := by
  have heq : symOn X 2 ∩ diagSetSym V = Sym.replicate 2 '' X := by
    ext e; simp only [mem_inter_iff, mem_symOn, mem_diagSetSym, mem_image]
    constructor
    · rintro ⟨heX, a, rfl⟩; exact ⟨a, heX a (Sym.mem_replicate.mpr ⟨by omega, rfl⟩), rfl⟩
    · rintro ⟨a, haX, rfl⟩; exact ⟨fun u hu ↦ (Sym.mem_replicate.mp hu).2 ▸ haX, a, rfl⟩
  rw [heq, Set.ncard_image_of_injective _ (Sym.replicate_right_injective (by omega))]

private lemma bicircularMatroid_indep_ncard_le_of_subset_symOn [Finite V] {X : Set V}
    {J : Set (Sym V 2)} (hJX : J ⊆ symOn X 2) (hJind : (bicircularMatroid V).Indep J) :
    J.ncard ≤ X.ncard := by
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  · have hsp := ((bicircularMatroid_indep_iff V).mp hJind).self_ncard_add_le hJne
    have hspan : (loopedCompleteGraph V).edgeVertexSpan J ⊆ X := by
      rw [loopedCompleteGraph_edgeVertexSpan]; rintro x ⟨e, heJ, hxe⟩; exact hJX heJ x hxe
    have hle := Set.ncard_le_ncard hspan (Set.toFinite X)
    omega

private lemma bicircularMatroid_isBase_restrict_symOn_diag [Finite V] (X : Set V) :
    ((bicircularMatroid V) ↾ symOn X 2).IsBase (symOn X 2 ∩ diagSetSym V) := by
  let DX := symOn X 2 ∩ diagSetSym V
  have hDX_ind : (bicircularMatroid V).Indep DX := by
    rw [bicircularMatroid_indep_iff, Graph.isKLSparseSet_iff]
    refine ⟨subset_univ DX, Set.toFinite DX, fun F' hF' _ ↦ ?_⟩
    rw [Nat.add_zero, Nat.one_mul]
    have hsub : F' ⊆ Sym.replicate 2 '' (loopedCompleteGraph V).edgeVertexSpan F' := by
      intro e heF'
      obtain ⟨a, rfl⟩ := (mem_diagSetSym).mp ((hF'.trans inter_subset_right) heF')
      refine ⟨a, ?_, rfl⟩
      rw [loopedCompleteGraph_edgeVertexSpan]
      exact ⟨Sym.replicate 2 a, heF', Sym.mem_replicate.mpr ⟨by omega, rfl⟩⟩
    have hle := Set.ncard_le_ncard hsub
      ((Set.toFinite ((loopedCompleteGraph V).edgeVertexSpan F')).image (Sym.replicate 2))
    rwa [Set.ncard_image_of_injective _ (Sym.replicate_right_injective (by omega))] at hle
  refine isBase_iff_maximal_indep.mpr ⟨restrict_indep_iff.mpr ⟨hDX_ind, inter_subset_left⟩, ?_⟩
  intro J hJr hDJ
  obtain ⟨hJind, hJX⟩ := restrict_indep_iff.mp hJr
  have hJle := (bicircularMatroid_indep_ncard_le_of_subset_symOn hJX hJind).trans
    (ncard_symOn_inter_diagSetSym X).symm.le
  exact (Set.eq_of_subset_of_ncard_le hDJ hJle (Set.toFinite J)).symm.subset

lemma hatMatroid_union_indep_union_diag_iff [Finite V] {N : Matroid (Sym V 2)}
    (hNE : N.E = offDiagSet V) {I : Set (Sym V 2)} (hI : I ⊆ offDiagSet V) :
    ((hatMatroid V N).matroidUnion (bicircularMatroid V)).Indep (I ∪ diagSetSym V) ↔
      N.Indep I := by
  rw [matroidUnion_indep_iff_disjoint]
  constructor
  · rintro ⟨I₁, I₂, hI₁, hI₂, _, heq⟩
    have hI₁_disj : Disjoint I₁ (diagSetSym V) := diagSetSym_eq_compl_offDiagSet V ▸
      Set.disjoint_compl_right_iff_subset.mpr ((hatMatroid_indep_iff' V N).mp hI₁).2
    have hD_sub_I₂ : diagSetSym V ⊆ I₂ := fun e heD ↦
      (heq ▸ Or.inr heD : e ∈ I₁ ∪ I₂).resolve_left fun he₁ ↦
        hI₁_disj.notMem_of_mem_left he₁ heD
    have hD_eq_I₂ : diagSetSym V = I₂ :=
      (bicircularMatroid_isBase_diagSetSym V).eq_of_subset_indep hI₂ hD_sub_I₂
    subst hD_eq_I₂
    have hI_disj : Disjoint I (diagSetSym V) :=
      diagSetSym_eq_compl_offDiagSet V ▸ Set.disjoint_compl_right_iff_subset.mpr hI
    have hI_eq_I₁ : I = I₁ := by
      ext e
      exact ⟨fun heI ↦ (heq ▸ Or.inl heI : e ∈ I₁ ∪ diagSetSym V).resolve_right
          fun heD ↦ hI_disj.notMem_of_mem_left heI heD,
        fun he₁ ↦ (heq.symm ▸ Or.inl he₁ : e ∈ I ∪ diagSetSym V).resolve_right
          fun heD ↦ hI₁_disj.notMem_of_mem_left he₁ heD⟩
    exact hI_eq_I₁ ▸ (hatMatroid_indep_iff V hNE).mp hI₁
  · intro hNI
    refine ⟨I, diagSetSym V, (hatMatroid_indep_iff V hNE).mpr hNI,
      (bicircularMatroid_isBase_diagSetSym V).indep, ?_, rfl⟩
    rw [diagSetSym_eq_compl_offDiagSet, Set.disjoint_compl_right_iff_subset]; exact hI

private lemma hatMatroid_union_indep_diag [Finite V] {N : Matroid (Sym V 2)}
    (hNE : N.E = offDiagSet V) :
    ((hatMatroid V N).matroidUnion (bicircularMatroid V)).Indep (diagSetSym V) := by
  rw [← empty_union (diagSetSym V)]
  exact (hatMatroid_union_indep_union_diag_iff hNE (empty_subset _)).mpr N.empty_indep

/-- Contraction of the diagonal set from `(hatMatroid V N).matroidUnion (bicircularMatroid V)`
recovers `N` (`\eqref{eq:weak_construction}`). -/
theorem hatMatroid_union_contract_diag [Finite V] {N : Matroid (Sym V 2)}
    (hNE : N.E = offDiagSet V) :
    ((hatMatroid V N).matroidUnion (bicircularMatroid V)) ／ diagSetSym V = N := by
  let N' := (hatMatroid V N).matroidUnion (bicircularMatroid V)
  have hD_ind : N'.Indep (diagSetSym V) := hatMatroid_union_indep_diag hNE
  have hground : (N' ／ diagSetSym V).E = N.E := by
    rw [contract_ground, hatMatroid_union_ground, ← compl_eq_univ_sdiff,
      diagSetSym_eq_compl_offDiagSet, compl_compl, hNE]
  refine ext_indep hground fun I hIE ↦ ?_
  have hIoff : I ⊆ offDiagSet V := by
    rwa [contract_ground, hatMatroid_union_ground, ← compl_eq_univ_sdiff,
      diagSetSym_eq_compl_offDiagSet, compl_compl] at hIE
  have hdisj : Disjoint I (diagSetSym V) :=
    diagSetSym_eq_compl_offDiagSet V ▸ Set.disjoint_compl_right_iff_subset.mpr hIoff
  rw [hD_ind.contract_indep_iff, and_iff_right hdisj,
    hatMatroid_union_indep_union_diag_iff hNE hIoff]

lemma hatMatroid_union_rank_eq [Finite V] {N : Matroid (Sym V 2)} (hNE : N.E = offDiagSet V) :
    ((hatMatroid V N).matroidUnion (bicircularMatroid V)).rank = N.rank + Nat.card V := by
  let N' := (hatMatroid V N).matroidUnion (bicircularMatroid V)
  have hD_ind : N'.Indep (diagSetSym V) := hatMatroid_union_indep_diag hNE
  have hcon := N'.contract_rk_add_rk_eq (diagSetSym V) (N' ／ diagSetSym V).E
  have hunion : (N' ／ diagSetSym V).E ∪ diagSetSym V = N'.E := by
    rw [contract_ground, hatMatroid_union_ground, ← compl_eq_univ_sdiff,
      diagSetSym_eq_compl_offDiagSet, compl_compl, union_compl_self]
  rw [rk_ground, hunion, rk_ground, hatMatroid_union_contract_diag hNE, hD_ind.rk_eq_ncard,
    ncard_diagSetSym] at hcon
  exact hcon.symm

private lemma hatMatroid_union_restrict_contract_diag [Finite V] {N : Matroid (Sym V 2)}
    (hNE : N.E = offDiagSet V) (X : Set V) :
    (((hatMatroid V N).matroidUnion (bicircularMatroid V)) ↾ symOn X 2) ／
        (symOn X 2 ∩ diagSetSym V) =
      N ↾ (symOn X 2 ∩ offDiagSet V) := by
  let N' := (hatMatroid V N).matroidUnion (bicircularMatroid V)
  let DX := symOn X 2 ∩ diagSetSym V
  let OX := symOn X 2 ∩ offDiagSet V
  have hDX_ind : (N' ↾ symOn X 2).Indep DX :=
    restrict_indep_iff.mpr ⟨(hatMatroid_union_indep_diag hNE).subset inter_subset_right,
      inter_subset_left⟩
  have hground : ((N' ↾ symOn X 2) ／ DX).E = (N ↾ OX).E := by
    rw [contract_ground, restrict_ground_eq, restrict_ground_eq]
    ext e
    simp only [DX, OX, mem_sdiff, mem_inter_iff, diagSetSym_eq_compl_offDiagSet, mem_compl_iff]
    tauto
  refine ext_indep hground fun I hIE ↦ ?_
  have hIOX : I ⊆ OX := by rwa [hground, restrict_ground_eq] at hIE
  have hdisj_DI : Disjoint I DX := Set.disjoint_left.mpr fun e heI heDX ↦
    (diagSetSym_eq_compl_offDiagSet V ▸ heDX.2) (hIOX heI).2
  rw [hDX_ind.contract_indep_iff, and_iff_right hdisj_DI, restrict_indep_iff,
    restrict_indep_iff, and_iff_left (union_subset (hIOX.trans inter_subset_left)
      inter_subset_left), and_iff_left hIOX, matroidUnion_indep_iff_disjoint]
  constructor
  · rintro ⟨I₁, I₂, hI₁, hI₂, _, heq⟩
    have hI₁_disj : Disjoint I₁ (diagSetSym V) := diagSetSym_eq_compl_offDiagSet V ▸
      Set.disjoint_compl_right_iff_subset.mpr ((hatMatroid_indep_iff' V N).mp hI₁).2
    have hDX_sub_I₂ : DX ⊆ I₂ := fun e heDX ↦
      (heq ▸ Or.inr heDX : e ∈ I₁ ∪ I₂).resolve_left fun he₁ ↦
        hI₁_disj.notMem_of_mem_left he₁ heDX.2
    have hI₂_sub : I₂ ⊆ symOn X 2 := (heq.symm ▸ subset_union_right : I₂ ⊆ I ∪ DX).trans
      (union_subset (hIOX.trans inter_subset_left) inter_subset_left)
    have hDX_eq_I₂ : DX = I₂ := (bicircularMatroid_isBase_restrict_symOn_diag X).eq_of_subset_indep
      (restrict_indep_iff.mpr ⟨hI₂, hI₂_sub⟩) hDX_sub_I₂
    subst hDX_eq_I₂
    have hI_eq_I₁ : I = I₁ := by
      ext e
      exact ⟨fun heI ↦ (heq ▸ Or.inl heI : e ∈ I₁ ∪ DX).resolve_right
          fun heDX ↦ hdisj_DI.notMem_of_mem_left heI heDX,
        fun he₁ ↦ (heq.symm ▸ Or.inl he₁ : e ∈ I ∪ DX).resolve_right
          fun heDX ↦ hI₁_disj.notMem_of_mem_left he₁ heDX.2⟩
    exact hI_eq_I₁ ▸ (hatMatroid_indep_iff V hNE).mp hI₁
  · intro hNI
    exact ⟨I, DX, (hatMatroid_indep_iff V hNE).mpr hNI,
      (restrict_indep_iff.mp (bicircularMatroid_isBase_restrict_symOn_diag X).indep).1,
      hdisj_DI, rfl⟩

private lemma bicircularMatroid_indep_insert_sdiff_diag [Finite V] {X : Set V} {x y : V}
    (hxX : x ∈ X) (hyX : y ∈ X) (hxy : x ≠ y) :
    ((bicircularMatroid V) ↾ symOn X 2).IsBase
      (insert (symPair x y) ((symOn X 2 ∩ diagSetSym V) \ {symPair x x})) := by
  let DX := symOn X 2 ∩ diagSetSym V
  let f : Sym V 2 := symPair x y
  let e : Sym V 2 := symPair x x
  let B₂ : Set (Sym V 2) := insert f (DX \ {e})
  have hfX : f ∈ symOn X 2 := fun w hw ↦ (mem_symPair.mp hw).elim (· ▸ hxX) (· ▸ hyX)
  have heDX : e ∈ DX := ⟨fun w hw ↦ by
      change w ∈ symPair x x at hw; rw [symPair_self] at hw
      exact (Sym.mem_replicate.mp hw).2 ▸ hxX, x, (symPair_self x).symm⟩
  have hf_not_DX : f ∉ DX := fun h ↦ by
    obtain ⟨a, ha⟩ := h.2
    change symPair x y = Sym.replicate 2 a at ha
    have hxa : x = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inl rfl))).2
    have hya : y = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inr rfl))).2
    exact hxy (hxa.trans hya.symm)
  have hB₂_sub : B₂ ⊆ symOn X 2 := insert_subset hfX (sdiff_subset.trans inter_subset_left)
  have hB₂_ind : (bicircularMatroid V).Indep B₂ := by
    rw [bicircularMatroid_indep_iff, Graph.isKLSparseSet_iff]
    refine ⟨subset_univ B₂, Set.toFinite B₂, fun F' hF' hF'ne ↦ ?_⟩
    rw [Nat.add_zero, Nat.one_mul]
    by_cases hfF' : f ∈ F'
    · let F'' := F' \ {f}
      have hF''sub : F'' ⊆ DX \ {e} := fun z ⟨hzF', hzf⟩ ↦
        (mem_insert_iff.mp (hF' hzF')).resolve_left hzf
      have hsub_rep : F'' ⊆ Sym.replicate 2 ''
          ((loopedCompleteGraph V).edgeVertexSpan F' \ {x}) := by
        intro g hg
        obtain ⟨a, ha⟩ := (hF''sub hg).1.2
        have hax : a ≠ x := by rintro rfl; exact (hF''sub hg).2 (ha.trans (symPair_self a).symm)
        refine ⟨a, ⟨?_, hax⟩, ha.symm⟩
        rw [loopedCompleteGraph_edgeVertexSpan]
        exact ⟨g, hg.1, ha ▸ Sym.mem_replicate.mpr ⟨by omega, rfl⟩⟩
      have h1 := Set.ncard_le_ncard hsub_rep
        ((Set.toFinite ((loopedCompleteGraph V).edgeVertexSpan F' \ {x})).image (Sym.replicate 2))
      rw [Set.ncard_image_of_injective _ (Sym.replicate_right_injective (by omega))] at h1
      have hx_in : x ∈ (loopedCompleteGraph V).edgeVertexSpan F' := by
        rw [loopedCompleteGraph_edgeVertexSpan]; exact ⟨f, hfF', mem_symPair.mpr (Or.inl rfl)⟩
      have hF''card : F''.ncard + 1 = F'.ncard :=
        Set.ncard_sdiff_singleton_add_one hfF' (Set.toFinite F')
      have hVcard : ((loopedCompleteGraph V).edgeVertexSpan F' \ {x}).ncard + 1 =
          ((loopedCompleteGraph V).edgeVertexSpan F').ncard :=
        Set.ncard_sdiff_singleton_add_one hx_in (Set.toFinite _)
      omega
    · have hF'sub : F' ⊆ DX := fun z hz ↦
        ((mem_insert_iff.mp (hF' hz)).resolve_left fun hzf ↦ hfF' (hzf ▸ hz)).1
      have hInd' := ((restrict_indep_iff.mp
        (bicircularMatroid_isBase_restrict_symOn_diag X).indep).1).subset hF'sub
      have hle := ((bicircularMatroid_indep_iff V).mp hInd').self_ncard_add_le hF'ne
      rwa [Nat.add_zero, Nat.one_mul] at hle
  have hDX_card := ncard_symOn_inter_diagSetSym X
  change DX.ncard = X.ncard at hDX_card
  have hB₂_card : B₂.ncard = X.ncard := by
    have hf_not : f ∉ DX \ {e} := fun h ↦ hf_not_DX h.1
    have hdiff := Set.ncard_sdiff_singleton_add_one heDX (Set.toFinite DX)
    rw [Set.ncard_insert_of_notMem hf_not (Set.toFinite _)]; omega
  refine isBase_iff_maximal_indep.mpr ⟨restrict_indep_iff.mpr ⟨hB₂_ind, hB₂_sub⟩, ?_⟩
  intro J hJr hBJ
  obtain ⟨hJind, hJX⟩ := restrict_indep_iff.mp hJr
  have hJle := (bicircularMatroid_indep_ncard_le_of_subset_symOn hJX hJind).trans hB₂_card.symm.le
  exact (Set.eq_of_subset_of_ncard_le hBJ hJle (Set.toFinite J)).symm.subset

/-- Characterization of when the dual of `(hatMatroid V N).matroidUnion (bicircularMatroid V)`
satisfies `SPRankProp` and `FlatProp` with respect to `M✶`. -/
theorem lem_weak_construction [Finite V] {M : Matroid V} {N : Matroid (Sym V 2)}
    (hME : M.E = Set.univ) (hL : M.loops = ∅)
    (hNE : N.E = offDiagSet V) :
    let N' := (hatMatroid V N).matroidUnion (bicircularMatroid V)
    (N.rank = (M.rank - 1) * Nat.card V - ((M.rank - 1) + 1).choose 2 ∧
        ∀ X : Set V, M.IsCyclic X → N.IsCyclic (symOn X 2 ∩ offDiagSet V)) ↔
      SPRankProp N'✶ M✶ ∧ FlatProp N'✶ M✶ (by omega) := by
  dsimp only
  let N' := (hatMatroid V N).matroidUnion (bicircularMatroid V)
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ.subset (subset_univ _)⟩
  have hN'E : N'.E = Set.univ := hatMatroid_union_ground N
  rw [← rrp_iff_dual_spRankProp hME hN'E,
    ← cycP_iff_dual_flatProp hME hN'E (by omega : 1 ≤ 2)]
  have hRRP_iff : RRP N' M ↔
      N.rank = (M.rank - 1) * Nat.card V - ((M.rank - 1) + 1).choose 2 := by
    rw [rrp_def, hatMatroid_union_rank_eq hNE]
    have hMrk_le : M.rank ≤ Nat.card V := by
      rw [← rk_ground]
      exact (M.rk_le_ncard (hME ▸ Set.finite_univ)).trans (by rw [hME, Set.ncard_univ])
    have hMpos : 0 < Nat.card V → 1 ≤ M.rank := fun hpos ↦ by
      obtain ⟨v⟩ := (Nat.card_pos_iff.mp hpos).1
      have hv_nl : M.IsNonloop v := by
        rw [isNonloop_iff_mem_compl_loops, hME, hL]; exact ⟨trivial, notMem_empty v⟩
      simpa [hv_nl.indep.rk_eq_ncard] using M.rk_le_rank {v}
    obtain ⟨hle_n, hsub_eq⟩ := binomDiff_two_sub_eq hMrk_le hMpos
    omega
  have hCyc_iff : CycP N' M ↔
      ∀ X : Set V, M.IsCyclic X → N.IsCyclic (symOn X 2 ∩ offDiagSet V) := by
    change (∀ X : Set V, M.IsCyclic X → N'.IsCyclic (symOn X 2)) ↔ _
    refine forall₂_congr fun X hMX ↦ ?_
    let DX := symOn X 2 ∩ diagSetSym V
    let OX := symOn X 2 ∩ offDiagSet V
    have hcon := hatMatroid_union_restrict_contract_diag hNE X
    have hcol_off : ∀ e ∈ OX, (N ↾ OX).IsColoop e ↔ (N' ↾ symOn X 2).IsColoop e := fun e he ↦ by
      have heDX : e ∉ DX := fun h ↦ (diagSetSym_eq_compl_offDiagSet V ▸ h.2) he.2
      rw [← hcon, contract_isColoop_iff, and_iff_left heDX]
    constructor
    · intro hN'X
      rw [isCyclic_iff_forall_not_isColoop] at hN'X ⊢
      refine ⟨hNE ▸ inter_subset_right, fun e heOX ↦ ?_⟩
      rw [hcol_off e heOX]; exact hN'X.2 e heOX.1
    · intro hNOX
      rw [isCyclic_iff_forall_not_isColoop] at hNOX ⊢
      refine ⟨hN'E ▸ subset_univ _, fun e heX2 ↦ ?_⟩
      by_cases heO : e ∈ offDiagSet V
      · rw [← hcol_off e ⟨heX2, heO⟩]; exact hNOX.2 e ⟨heX2, heO⟩
      · have heD : e ∈ diagSetSym V := by rwa [diagSetSym_eq_compl_offDiagSet]
        obtain ⟨x, rfl⟩ := (mem_diagSetSym).mp heD
        have hxX : x ∈ X := heX2 x (Sym.mem_replicate.mpr ⟨by omega, rfl⟩)
        obtain ⟨C, hCM, hCX, hxC⟩ := mem_cyclicCore_iff.mp (hMX.cyclicCore_eq ▸ hxX)
        have hC_ne : C ≠ {x} := by
          rintro rfl
          have hxl : x ∈ M.loops := isLoop_iff.mp (singleton_isCircuit.mp hCM)
          rw [hL] at hxl; exact hxl
        have hCne_sdiff : (C \ {x}).Nonempty := by_contra fun hempty ↦ by
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          exact hC_ne (Subset.antisymm hempty (singleton_subset_iff.mpr hxC))
        obtain ⟨y, hyC, hyx⟩ := hCne_sdiff
        have hyX : y ∈ X := hCX hyC
        have hxy : x ≠ y := fun h ↦ hyx h.symm
        let f : Sym V 2 := symPair x y
        have hfOX : f ∈ OX := ⟨fun w hw ↦
          (mem_symPair.mp hw).elim (· ▸ hxX) (· ▸ hyX), isOffDiag_symPair_iff.mpr hxy⟩
        have hf_not_col : ¬ (N ↾ OX).IsColoop f := hNOX.2 f hfOX
        have hf_span : (N ↾ OX).Spanning (OX \ {f}) := by
          have hE_eq : (N ↾ OX).E = OX := restrict_ground_eq
          rwa [isColoop_iff_sdiff_not_spanning, not_not, hE_eq] at hf_not_col
        obtain ⟨B₁, hB₁, hB₁sub⟩ := hf_span.exists_isBase_subset
        let B₂ := insert f (DX \ {Sym.replicate 2 x})
        have hB₂_base : ((bicircularMatroid V) ↾ symOn X 2).IsBase B₂ := by
          simpa [B₂, DX, f, symPair_self] using
            bicircularMatroid_indep_insert_sdiff_diag hxX hyX hxy
        have hdisj_B : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun g hg₁ hg₂ ↦ by
          rcases mem_insert_iff.mp hg₂ with rfl | hgDX
          · exact (hB₁sub hg₁).2 rfl
          · exact (diagSetSym_eq_compl_offDiagSet V ▸ hgDX.1.2) (hB₁sub hg₁).1.2
        have hB_ind : N'.Indep (B₁ ∪ B₂) := (matroidUnion_indep_iff_disjoint _ _).mpr
          ⟨B₁, B₂, (hatMatroid_indep_iff V hNE).mpr (restrict_indep_iff.mp hB₁.indep).1,
            (restrict_indep_iff.mp hB₂_base.indep).1, hdisj_B, rfl⟩
        have hB_r_ind : (N' ↾ symOn X 2).Indep (B₁ ∪ B₂) := restrict_indep_iff.mpr
          ⟨hB_ind, union_subset (hB₁sub.trans (sdiff_subset.trans inter_subset_left))
            hB₂_base.subset_ground⟩
        have he_not_B : Sym.replicate 2 x ∉ B₁ ∪ B₂ := by
          rintro (h1 | h2)
          · exact ((diagSetSym_eq_compl_offDiagSet V).subset ⟨x, rfl⟩) (hB₁sub h1).1.2
          · rcases mem_insert_iff.mp h2 with hf_eq | hdiff
            · change Sym.replicate 2 x = symPair x y at hf_eq
              exact hxy (Sym.mem_replicate.mp (hf_eq.symm ▸ mem_symPair.mpr (Or.inr rfl))).2.symm
            · exact hdiff.2 rfl
        have hDX_ind : (N' ↾ symOn X 2).Indep DX := restrict_indep_iff.mpr
          ⟨(hatMatroid_union_indep_diag hNE).subset inter_subset_right, inter_subset_left⟩
        have hDX_card := ncard_symOn_inter_diagSetSym X
        have hrank_eq : (N' ↾ symOn X 2).rank = (N ↾ OX).rank + X.ncard := by
          have _ : (N' ↾ symOn X 2).Finite := ⟨Set.toFinite _⟩
          have hcr := (N' ↾ symOn X 2).contract_rk_add_rk_eq DX ((N' ↾ symOn X 2) ／ DX).E
          have hunion : ((N' ↾ symOn X 2) ／ DX).E ∪ DX = (N' ↾ symOn X 2).E := by
            rw [contract_ground, restrict_ground_eq]
            ext g; simp only [DX, mem_union, mem_sdiff, mem_inter_iff]; tauto
          rw [rk_ground, hunion, rk_ground, hcon, hDX_ind.rk_eq_ncard, hDX_card] at hcr
          exact hcr.symm
        have hB_card : (B₁ ∪ B₂).ncard = (N' ↾ symOn X 2).rank := by
          have hB₂_card : B₂.ncard = X.ncard := by
            rw [hB₂_base.ncard_eq_rank,
              ← (bicircularMatroid_isBase_restrict_symOn_diag X).ncard_eq_rank, hDX_card]
          rw [Set.ncard_union_eq hdisj_B (Set.toFinite B₁) (Set.toFinite B₂),
            hB₁.ncard_eq_rank, hB₂_card, hrank_eq]
        have hB_base : (N' ↾ symOn X 2).IsBase (B₁ ∪ B₂) := by
          have _ : (N' ↾ symOn X 2).Finite := ⟨Set.toFinite _⟩
          refine hB_r_ind.isBase_of_maximal fun J hJr hBJ ↦ ?_
          have hJle : J.ncard ≤ (B₁ ∪ B₂).ncard := by
            rw [hB_card, ← hJr.rk_eq_ncard]; exact (N' ↾ symOn X 2).rk_le_rank J
          exact Set.eq_of_subset_of_ncard_le hBJ hJle (Set.toFinite _)
        exact fun hcol ↦ he_not_B (hcol.mem_of_isBase hB_base)
  exact and_congr hRRP_iff.symm hCyc_iff.symm

end HatMatroidAndWeakConstruction

section Counterexample

/-- Constructs a finite matroid on `E` whose independent sets are the subsets of `E` avoiding
every member of `𝒞`, given that `𝒞` consists of nonempty sets satisfying circuit elimination. -/
noncomputable def indepMatroid_of_circuits {α : Type*} {E : Set α} (hE : E.Finite)
    (𝒞 : Set (Set α)) (hnemp : ∀ C ∈ 𝒞, C.Nonempty)
    (helim : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) :
    IndepMatroid α :=
  IndepMatroid.ofFinite hE (fun I ↦ I ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ I)
    ⟨empty_subset E, fun C hC hCemp ↦ by obtain ⟨x, hx⟩ := hnemp C hC; exact hCemp hx⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, fun C hC hCI ↦ hJ.2 C hC (hCI.trans hIJ)⟩)
    (by
      intro I J ⟨hIE, hI⟩ ⟨hJE, hJ⟩ hIJ
      classical
      let P : ℕ → Prop := fun m ↦ ∃ K ⊆ I ∪ J, (K ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ K) ∧
        I.ncard < K.ncard ∧ (I \ K).ncard = m
      have hP_ex : ∃ m, P m := ⟨(I \ J).ncard, J, subset_union_right, ⟨hJE, hJ⟩, hIJ, rfl⟩
      let m₀ := Nat.find hP_ex
      obtain ⟨K, hKIJ, ⟨hKE, hK⟩, hIK_lt, _⟩ := Nat.find_spec hP_ex
      by_cases hIK : I ⊆ K
      · have hKne : (K \ I).Nonempty := by_contra fun hempty ↦ by
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          have hle := Set.ncard_le_ncard hempty (hE.subset hIE); omega
        obtain ⟨e, heK, heI⟩ := hKne
        exact ⟨e, (hKIJ heK).resolve_left heI, heI, insert_subset (hKE heK) hIE,
          fun C hC hCins ↦ hK C hC (hCins.trans (insert_subset heK hIK))⟩
      · obtain ⟨x, hxI, hxK⟩ := Set.not_subset.mp hIK
        have hxE : x ∈ E := hIE hxI
        have hnot_ins : ¬ (insert x K ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ insert x K) := fun hins ↦ by
          have hm_lt : (I \ insert x K).ncard < m₀ := by
            have heq : I \ insert x K = (I \ K) \ {x} := by
              ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]; tauto
            have hstep := Set.ncard_sdiff_singleton_add_one (⟨hxI, hxK⟩ : x ∈ I \ K)
              (hE.subset (sdiff_subset.trans hIE))
            rw [heq]; omega
          have hins_lt : I.ncard < (insert x K).ncard := by
            rw [Set.ncard_insert_of_notMem hxK (hE.subset hKE)]; omega
          exact Nat.find_min hP_ex hm_lt
            ⟨insert x K, insert_subset (Or.inl hxI) hKIJ, hins, hins_lt, rfl⟩
        push Not at hnot_ins
        obtain ⟨C₁, hC₁, hC₁sub⟩ := hnot_ins (insert_subset hxE hKE)
        have hxC₁ : x ∈ C₁ := by_contra fun hx_not ↦ hK C₁ hC₁ fun z hz ↦
          (mem_insert_iff.mp (hC₁sub hz)).resolve_left fun hzx ↦ hx_not (hzx ▸ hz)
        obtain ⟨y, hyC₁, hyI⟩ := Set.not_subset.mp (hI C₁ hC₁)
        have hyx : y ≠ x := fun h ↦ hyI (h ▸ hxI)
        have hyK : y ∈ K := (mem_insert_iff.mp (hC₁sub hyC₁)).resolve_left hyx
        let K' := insert x (K \ {y})
        have hx_not_Ky : x ∉ K \ {y} := fun h ↦ hxK h.1
        have hK'card : K'.ncard = K.ncard := by
          rw [Set.ncard_insert_of_notMem hx_not_Ky ((hE.subset hKE).sdiff)]
          exact Set.ncard_sdiff_singleton_add_one hyK (hE.subset hKE)
        have hnot_K' : ¬ (K' ⊆ E ∧ ∀ C ∈ 𝒞, ¬ C ⊆ K') := fun hK' ↦ by
          have hm_lt : (I \ K').ncard < m₀ := by
            have heq : I \ K' = (I \ K) \ {x} := by
              ext z; simp only [K', mem_sdiff, mem_insert_iff, mem_singleton_iff]
              exact ⟨fun ⟨hzI, hn⟩ ↦ ⟨⟨hzI, fun hzK ↦ hn (Or.inr ⟨hzK, fun hzy ↦
                hyI (hzy ▸ hzI)⟩)⟩, fun hzx ↦ hn (Or.inl hzx)⟩,
                fun ⟨⟨hzI, hzK⟩, hzx⟩ ↦ ⟨hzI, fun h ↦ h.elim hzx fun h2 ↦ hzK h2.1⟩⟩
            have hstep := Set.ncard_sdiff_singleton_add_one (⟨hxI, hxK⟩ : x ∈ I \ K)
              (hE.subset (sdiff_subset.trans hIE))
            rw [heq]; omega
          exact Nat.find_min hP_ex hm_lt ⟨K', insert_subset (Or.inl hxI)
            (sdiff_subset.trans hKIJ), hK', hK'card ▸ hIK_lt, rfl⟩
        push Not at hnot_K'
        obtain ⟨C₂, hC₂, hC₂sub⟩ := hnot_K' (insert_subset hxE (sdiff_subset.trans hKE))
        have hxC₂ : x ∈ C₂ := by_contra fun hx_not ↦ hK C₂ hC₂ fun z hz ↦
          ((mem_insert_iff.mp (hC₂sub hz)).resolve_left fun hzx ↦ hx_not (hzx ▸ hz)).1
        have hyC₂ : y ∉ C₂ := fun hy ↦ (mem_insert_iff.mp (hC₂sub hy)).elim hyx (·.2 rfl)
        obtain ⟨C₃, hC₃, hC₃sub⟩ := helim C₁ hC₁ C₂ hC₂ (fun h ↦ hyC₂ (h ▸ hyC₁)) x
          ⟨hxC₁, hxC₂⟩
        have hC₃K : C₃ ⊆ K := fun z hz ↦ (hC₃sub hz).1.elim
          (fun hz₁ ↦ (mem_insert_iff.mp (hC₁sub hz₁)).resolve_left (hC₃sub hz).2)
          (fun hz₂ ↦ ((mem_insert_iff.mp (hC₂sub hz₂)).resolve_left (hC₃sub hz).2).1)
        exact (hK C₃ hC₃ hC₃K).elim)
    (fun _ hI ↦ hI.1)

lemma indepMatroid_of_circuits_isCircuit_iff {α : Type*} {E : Set α} (hE : E.Finite)
    (𝒞 : Set (Set α)) (hsub : ∀ C ∈ 𝒞, C ⊆ E) (hnemp : ∀ C ∈ 𝒞, C.Nonempty)
    (hanti : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ⊆ C₂ → C₁ = C₂)
    (helim : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
      ∃ C₃ ∈ 𝒞, C₃ ⊆ (C₁ ∪ C₂) \ {e}) (C : Set α) :
    (indepMatroid_of_circuits hE 𝒞 hnemp helim).matroid.IsCircuit C ↔ C ∈ 𝒞 := by
  let M := (indepMatroid_of_circuits hE 𝒞 hnemp helim).matroid
  have hEeq : M.E = E := by simp [M, indepMatroid_of_circuits]
  have hIeq : ∀ I, M.Indep I ↔ I ⊆ E ∧ ∀ C₀ ∈ 𝒞, ¬ C₀ ⊆ I := fun I ↦ by
    simp [M, indepMatroid_of_circuits]
  have hfwd : ∀ C₀ ∈ 𝒞, M.IsCircuit C₀ := fun C₀ hC₀ ↦ by
    rw [isCircuit_iff_forall_ssubset, dep_iff, hEeq, hIeq]
    refine ⟨⟨fun h ↦ h.2 C₀ hC₀ Subset.rfl, hsub C₀ hC₀⟩, fun I hIC ↦ ?_⟩
    rw [hIeq]
    refine ⟨hIC.subset.trans (hsub C₀ hC₀), fun C₁ hC₁ hC₁I ↦ ?_⟩
    obtain rfl := hanti C₁ hC₁ C₀ hC₀ (hC₁I.trans hIC.subset)
    exact hIC.not_subset hC₁I
  constructor
  · intro hC
    obtain ⟨hnotI, hCE⟩ := dep_iff.mp hC.dep
    rw [hEeq] at hCE; rw [hIeq] at hnotI
    push Not at hnotI
    obtain ⟨C₀, hC₀, hC₀C⟩ := hnotI hCE
    rwa [← (hfwd C₀ hC₀).eq_of_subset_isCircuit hC hC₀C]
  · exact hfwd C

/-- Six points in `ℚ^3` with `0, 1, 2` collinear and all other 4-element subsets affinely
independent. -/
def examplePoints : Fin 6 → (Fin 3 → ℚ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![2, 0, 0]
  | 3 => ![0, 1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![1, 1, 2]

/-- The affine matroid on `Fin 6` induced by `examplePoints`. -/
noncomputable def exampleBaseMatroid : Matroid (Fin 6) :=
  Matroid.vectorMatroid ℚ
    (fun i : Fin 6 ↦ (Fin.cons (α := fun _ ↦ ℚ) (1 : ℚ) (examplePoints i) : Fin 4 → ℚ)) Set.univ

private lemma exampleBaseMatroid_ground : exampleBaseMatroid.E = Set.univ := by
  change (Matroid.vectorMatroid ℚ _ Set.univ).E = Set.univ
  exact vectorMatroid_ground _ _ _

private lemma exampleBaseMatroid_indep_iff {I : Set (Fin 6)} :
    exampleBaseMatroid.Indep I ↔ I.ncard ≤ 4 ∧ ¬ ({0, 1, 2} : Set (Fin 6)) ⊆ I := by
  classical
  change (Matroid.vectorMatroid ℚ _ Set.univ).Indep I ↔ _
  rw [vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
  constructor
  · intro hI
    refine ⟨?_, fun hsub ↦ ?_⟩
    · have _ : Fintype I := Fintype.ofFinite I
      have hle := LinearIndependent.fintype_card_le_finrank hI
      rw [Module.finrank_fin_fun ℚ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
      exact hle
    · change LinearIndepOn ℚ
        (fun i : Fin 6 ↦ Fin.cons (α := fun _ ↦ ℚ) (1 : ℚ) (examplePoints i)) I at hI
      let g : Fin 6 → ℚ := fun i ↦ if i = 0 then 1 else if i = 1 then -2 else 1
      have hsum : ∑ i ∈ ({0, 1, 2} : Finset (Fin 6)),
          g i • Fin.cons (α := fun _ ↦ ℚ) (1 : ℚ) (examplePoints i) = 0 := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        (fin_cases j <;> simp [g, examplePoints]); norm_num
      have hg0 := (linearIndepOn_iff'.mp hI) ({0, 1, 2} : Finset (Fin 6)) g
        (by simpa using hsub) hsum 0 (by simp)
      norm_num [g] at hg0
  · rintro ⟨hle, hnot⟩
    change LinearIndepOn ℚ
      (fun i : Fin 6 ↦ Fin.cons (α := fun _ ↦ ℚ) (1 : ℚ) (examplePoints i)) I
    rw [linearIndepOn_iff']
    intro t g htI hsum i hit
    let c : Fin 6 → ℚ := fun j ↦ if j ∈ t then g j else 0
    have hcsum : ∑ j : Fin 6, c j • Fin.cons (α := fun _ ↦ ℚ) (1 : ℚ) (examplePoints j) = 0 := by
      rw [← hsum, ← Finset.sum_subset (Finset.subset_univ t) (fun j _ hj ↦ by simp [c, hj])]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [c, hj]
    have hc_not : ∀ j : Fin 6, j ∉ I → c j = 0 := fun j hj ↦ by
      by_cases hjt : j ∈ t
      · exact False.elim (hj (htI (Finset.mem_coe.mpr hjt)))
      · simp [c, hjt]
    have he0 := congrFun hcsum 0; have he1 := congrFun hcsum 1
    have he2 := congrFun hcsum 2; have he3 := congrFun hcsum 3
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_six] at he0 he1 he2 he3
    change c 0 * 1 + c 1 * 1 + c 2 * 1 + c 3 * 1 + c 4 * 1 + c 5 * 1 = 0 at he0
    change c 0 * 0 + c 1 * 1 + c 2 * 2 + c 3 * 0 + c 4 * 0 + c 5 * 1 = 0 at he1
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 1 + c 4 * 0 + c 5 * 1 = 0 at he2
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 1 + c 5 * 2 = 0 at he3
    have h012_not : c 0 = 0 ∨ c 1 = 0 ∨ c 2 = 0 := by
      by_contra h; push Not at h
      exact hnot fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact by_contra fun hxI ↦ h.1 (hc_not 0 hxI)
        · exact by_contra fun hxI ↦ h.2.1 (hc_not 1 hxI)
        · exact by_contra fun hxI ↦ h.2.2 (hc_not 2 hxI)
    have hc05 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 := by
      by_cases h345 : (3 : Fin 6) ∈ I ∧ (4 : Fin 6) ∈ I ∧ (5 : Fin 6) ∈ I
      · rcases h345 with ⟨h3I, h4I, h5I⟩
        have hcard_lt : ∀ a b : Fin 6, a < b → b < 3 → c a = 0 ∨ c b = 0 := by
          intro a b hab hb3
          by_contra h; push Not at h
          have haI : a ∈ I := by_contra fun ha ↦ h.1 (hc_not a ha)
          have hbI : b ∈ I := by_contra fun hb ↦ h.2 (hc_not b hb)
          have hSI : (({a, b, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) ⊆ I := by
            intro x hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
          have h5 : ({a, b, 3, 4, 5} : Finset (Fin 6)).card = 5 := by
            fin_cases a <;> fin_cases b <;> revert hab hb3 <;> decide
          have hle5 := (Set.ncard_coe_finset ({a, b, 3, 4, 5} : Finset (Fin 6))).symm ▸
            Set.ncard_le_ncard hSI (Set.toFinite I)
          omega
        have h01 := hcard_lt 0 1 (by decide) (by decide)
        have h02 := hcard_lt 0 2 (by decide) (by decide)
        have h12 := hcard_lt 1 2 (by decide) (by decide)
        rcases h01 with h | h <;> rcases h02 with h' | h' <;>
          rcases h12 with h'' | h'' <;> refine ⟨by linarith, by linarith, by linarith,
            by linarith, by linarith, by linarith⟩
      · have h5 : c 5 = 0 := by
          by_cases h5I : (5 : Fin 6) ∈ I
          · by_cases h3I : (3 : Fin 6) ∈ I
            · have hc4 := hc_not 4 fun h4I ↦ h345 ⟨h3I, h4I, h5I⟩; linarith
            · have hc3 := hc_not 3 h3I; linarith
          · exact hc_not 5 h5I
        rcases h012_not with h | h | h <;> refine ⟨by linarith, by linarith, by linarith,
          by linarith, by linarith, by linarith⟩
    have hc_all : ∀ j : Fin 6, c j = 0 := fun j ↦ by
      rcases hc05 with ⟨h0, h1, h2, h3, h4, h5⟩
      fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    simpa [c, hit] using hc_all i

private lemma exampleBaseMatroid_rank : exampleBaseMatroid.rank = 4 := by
  have _ : exampleBaseMatroid.Finite := ⟨exampleBaseMatroid_ground ▸ Set.finite_univ⟩
  have hB : exampleBaseMatroid.Indep (({0, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
    refine exampleBaseMatroid_indep_iff.mpr ⟨by rw [Set.ncard_coe_finset]; decide, fun h ↦ ?_⟩
    have h1 : (1 : Fin 6) ∈ ({0, 3, 4, 5} : Finset (Fin 6)) := Finset.mem_coe.mp (h (by simp))
    revert h1; decide
  have hle : exampleBaseMatroid.rank ≤ 4 := by
    obtain ⟨B, hB_base⟩ := exampleBaseMatroid.exists_isBase
    rw [← hB_base.ncard_eq_rank]; exact (exampleBaseMatroid_indep_iff.mp hB_base.indep).1
  have hge : 4 ≤ exampleBaseMatroid.rank := by
    have hr := exampleBaseMatroid.rk_le_rank (({0, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6))
    rw [hB.rk_eq_ncard, Set.ncard_coe_finset] at hr
    have hcard : ({0, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
    omega
  omega

private lemma exampleBaseMatroid_loops : exampleBaseMatroid.loops = ∅ := by
  ext i; simp only [← isLoop_iff, mem_empty_iff_false, iff_false]; intro hl
  have hsing : exampleBaseMatroid.Indep {i} :=
    exampleBaseMatroid_indep_iff.mpr ⟨by simp, fun hsub ↦ by
      have h0 : (0 : Fin 6) = i := hsub (by simp)
      have h1 : (1 : Fin 6) = i := hsub (by simp)
      exact absurd (h0.trans h1.symm) (by decide)⟩
  exact hl.dep.not_indep hsing

private lemma exampleBaseMatroid_coloops : exampleBaseMatroid.coloops = ∅ := by
  ext i; simp only [← isColoop_iff_mem_coloops, mem_empty_iff_false, iff_false]; intro hc
  have _ : exampleBaseMatroid.Finite := ⟨exampleBaseMatroid_ground ▸ Set.finite_univ⟩
  have hex : ∃ B : Finset (Fin 6), B.card = 4 ∧
      ¬ ({0, 1, 2} : Finset (Fin 6)) ⊆ B ∧ i ∉ B := by
    fin_cases i <;> first
      | exact ⟨{1, 3, 4, 5}, by decide, by decide, by decide⟩
      | exact ⟨{0, 3, 4, 5}, by decide, by decide, by decide⟩
      | exact ⟨{0, 1, 4, 5}, by decide, by decide, by decide⟩
      | exact ⟨{0, 1, 3, 5}, by decide, by decide, by decide⟩
      | exact ⟨{0, 1, 3, 4}, by decide, by decide, by decide⟩
  obtain ⟨B, hB4, hBnot, hiB⟩ := hex
  have hB_ind : exampleBaseMatroid.Indep (B : Set (Fin 6)) := exampleBaseMatroid_indep_iff.mpr
    ⟨by rw [Set.ncard_coe_finset, hB4], fun h ↦ hBnot (Finset.coe_subset.mp (by simpa using h))⟩
  have hB_base : exampleBaseMatroid.IsBase (B : Set (Fin 6)) := by
    refine hB_ind.isBase_of_maximal fun J hJ hBJ ↦ ?_
    have hle : J.ncard ≤ (B : Set (Fin 6)).ncard := by
      rw [Set.ncard_coe_finset, hB4]; exact (exampleBaseMatroid_indep_iff.mp hJ).1
    exact Set.eq_of_subset_of_ncard_le hBJ hle (Set.toFinite J)
  exact hiB (hc.mem_of_isBase hB_base)

private lemma exampleBaseMatroid_isCircuit_iff {C : Set (Fin 6)} :
    exampleBaseMatroid.IsCircuit C ↔
      C = {0, 1, 2} ∨ (C.ncard = 5 ∧ ¬ ({0, 1, 2} : Set (Fin 6)) ⊆ C) := by
  have h3 : ({0, 1, 2} : Set (Fin 6)).ncard = 3 := by
    rw [show ({0, 1, 2} : Set (Fin 6)) = (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) by simp,
      Set.ncard_coe_finset]; decide
  have h012 : exampleBaseMatroid.IsCircuit ({0, 1, 2} : Set (Fin 6)) := by
    rw [isCircuit_iff_forall_ssubset, dep_iff, exampleBaseMatroid_ground,
      exampleBaseMatroid_indep_iff]
    refine ⟨⟨fun ⟨_, hnot⟩ ↦ hnot Subset.rfl, subset_univ _⟩, fun I hIC ↦ ?_⟩
    rw [exampleBaseMatroid_indep_iff]
    have hIlt := Set.ncard_lt_ncard hIC (Set.toFinite _)
    exact ⟨by omega, fun hsub ↦ hIC.not_subset hsub⟩
  constructor
  · intro hC
    by_cases hsub : ({0, 1, 2} : Set (Fin 6)) ⊆ C
    · exact Or.inl (h012.eq_of_subset_isCircuit hC hsub).symm
    · right; refine ⟨?_, hsub⟩
      have hdep := hC.dep
      rw [dep_iff, exampleBaseMatroid_ground, exampleBaseMatroid_indep_iff] at hdep
      have h5 : 5 ≤ C.ncard := by_contra fun hlt ↦ hdep.1 ⟨by omega, hsub⟩
      have hnot6 : C.ncard ≠ 6 := fun h6 ↦ hsub
        ((Set.eq_of_subset_of_ncard_le (subset_univ C) (by simp [h6]) Set.finite_univ) ▸
          subset_univ _)
      have hle6 : C.ncard ≤ 6 := by simpa using Set.ncard_le_ncard (subset_univ C) Set.finite_univ
      omega
  · rintro (rfl | ⟨hC5, hnot⟩)
    · exact h012
    · rw [isCircuit_iff_forall_ssubset, dep_iff, exampleBaseMatroid_ground,
        exampleBaseMatroid_indep_iff]
      refine ⟨⟨fun ⟨hle, _⟩ ↦ by omega, subset_univ _⟩, fun I hIC ↦ ?_⟩
      rw [exampleBaseMatroid_indep_iff]
      have hIlt := Set.ncard_lt_ncard hIC (Set.toFinite C)
      exact ⟨by omega, fun hsub ↦ hnot (hsub.trans hIC.subset)⟩

private lemma exampleBaseMatroid_isCyclic_iff {Z : Set (Fin 6)} :
    exampleBaseMatroid.IsCyclic Z ↔
      Z = ∅ ∨ Z = {0, 1, 2} ∨
        (Z.ncard = 5 ∧ ¬ ({0, 1, 2} : Set (Fin 6)) ⊆ Z) ∨ Z = Set.univ := by
  constructor
  · intro hZ
    rcases Z.eq_empty_or_nonempty with rfl | hZne
    · exact Or.inl rfl
    · by_cases hex : ∃ C, exampleBaseMatroid.IsCircuit C ∧ C ⊆ Z ∧ C.ncard = 5
      · obtain ⟨C, hC, hCZ, hC5⟩ := hex
        have hnot : ¬ ({0, 1, 2} : Set (Fin 6)) ⊆ C := by
          rcases exampleBaseMatroid_isCircuit_iff.mp hC with rfl | ⟨_, h⟩
          · have h3 : (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)).ncard = 3 := by
              rw [Set.ncard_coe_finset]; decide
            simp only [Finset.coe_insert, Finset.coe_singleton] at h3; omega
          · exact h
        have hle6 : Z.ncard ≤ 6 := by simpa using Set.ncard_le_ncard (subset_univ Z) Set.finite_univ
        have h5le : 5 ≤ Z.ncard := hC5 ▸ Set.ncard_le_ncard hCZ (Set.toFinite Z)
        rcases eq_or_lt_of_le h5le with h5 | h6
        · have hCZ_eq : C = Z := Set.eq_of_subset_of_ncard_le hCZ (by omega) (Set.toFinite Z)
          exact Or.inr <| Or.inr <| Or.inl ⟨h5.symm, hCZ_eq ▸ hnot⟩
        · have hZ6 : Z.ncard = 6 := by omega
          exact Or.inr <| Or.inr <| Or.inr
            (Set.eq_of_subset_of_ncard_le (subset_univ Z) (by simp [hZ6]) Set.finite_univ)
      · push Not at hex
        have hZsub : Z ⊆ {0, 1, 2} := fun z hzZ ↦ by
          obtain ⟨C, hC, _, hzC⟩ := mem_cyclicCore_iff.mp (hZ.cyclicCore_eq ▸ hzZ)
          rcases exampleBaseMatroid_isCircuit_iff.mp hC with rfl | ⟨hC5, _⟩
          · exact hzC
          · exact (hex C hC ‹_› hC5).elim
        obtain ⟨z, hzZ⟩ := hZne
        obtain ⟨C, hC, hCZ, _⟩ := mem_cyclicCore_iff.mp (hZ.cyclicCore_eq ▸ hzZ)
        have hC_eq : C = {0, 1, 2} :=
          (exampleBaseMatroid_isCircuit_iff.mp hC).resolve_right fun h ↦ hex C hC hCZ h.1
        exact Or.inr <| Or.inl (Subset.antisymm hZsub (hC_eq ▸ hCZ))
  · rintro (rfl | rfl | ⟨h5, hnot⟩ | rfl)
    · exact exampleBaseMatroid.isCyclic_empty
    · exact (exampleBaseMatroid_isCircuit_iff.mpr (Or.inl rfl)).isCyclic
    · exact (exampleBaseMatroid_isCircuit_iff.mpr (Or.inr ⟨h5, hnot⟩)).isCyclic
    · rw [← exampleBaseMatroid_ground, isCyclic_def, cyclicCore_ground,
        exampleBaseMatroid_ground, exampleBaseMatroid_coloops, sdiff_empty]
      exact ⟨Subset.rfl, rfl⟩

/-- Helper embedding ordered pairs into `offDiagSym (Fin 6)`. -/
def mkOffDiag (i j : Fin 6) : offDiagSym (Fin 6) :=
  if h : i = j then ⟨symPair 0 1, isOffDiag_symPair_iff.mpr (by decide)⟩
  else ⟨symPair i j, isOffDiag_symPair_iff.mpr h⟩

/-- Ordered pairs `(i, j)` with `i < j` inside `Z : Finset (Fin 6)`. -/
def pairsOn (Z : Finset (Fin 6)) : Finset (Fin 6 × Fin 6) :=
  (Z ×ˢ Z).filter (fun p ↦ p.1 < p.2)

/-- Ordered-pair lists representing the seven small circuits `𝒞₁ ∪ 𝒞₂ ∪ 𝒞₃`. -/
def pairs0 : Fin 7 → Finset (Fin 6 × Fin 6)
  | 0 => pairsOn {0, 1, 2}
  | 1 => pairsOn (Finset.univ.erase 0)
  | 2 => pairsOn (Finset.univ.erase 1)
  | 3 => pairsOn (Finset.univ.erase 2)
  | 4 => symmDiff (pairsOn {0, 1, 2}) (pairsOn (Finset.univ.erase 0))
  | 5 => symmDiff (pairsOn {0, 1, 2}) (pairsOn (Finset.univ.erase 1))
  | 6 => symmDiff (pairsOn {0, 1, 2}) (pairsOn (Finset.univ.erase 2))

/-- Converts an ordered pair in `Fin 6 × Fin 6` to an unordered 2-word in `Sym (Fin 6) 2`. -/
def symOfProd (p : Fin 6 × Fin 6) : Sym (Fin 6) 2 := symPair p.1 p.2

/-- Image of a `Finset (Fin 6 × Fin 6)` inside `Set (Sym (Fin 6) 2)`. -/
def setOfPairs (S : Finset (Fin 6 × Fin 6)) : Set (Sym (Fin 6) 2) :=
  symOfProd '' (S : Set (Fin 6 × Fin 6))

/-- The seven small circuits (`𝒞₁ ∪ 𝒞₂ ∪ 𝒞₃`) of the off-diagonal rigidity-style matroid on
`offDiagSym (Fin 6)`. -/
def exampleCircuits0 (k : Fin 7) : Finset (offDiagSym (Fin 6)) :=
  (pairs0 k).image (fun p ↦ mkOffDiag p.1 p.2)

private lemma symOfProd_injOn :
    Set.InjOn symOfProd { p : Fin 6 × Fin 6 | p.1 < p.2 } := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  change a < b at hab; change c < d at hcd; change symPair a b = symPair c d at heq
  have ha : a = c ∨ a = d := mem_symPair.mp (heq ▸ mem_symPair.mpr (Or.inl rfl))
  have hb : b = c ∨ b = d := mem_symPair.mp (heq ▸ mem_symPair.mpr (Or.inr rfl))
  have hc : c = a ∨ c = b := mem_symPair.mp (heq.symm ▸ mem_symPair.mpr (Or.inl rfl))
  rcases ha with rfl | rfl <;> rcases hb with hbc | hbd <;> rcases hc with hca | hcb <;>
    first | omega | exact Prod.ext rfl hbd

private lemma pairs0_subset_lt : ∀ k : Fin 7, ∀ p ∈ pairs0 k, p.1 < p.2 := by decide

private lemma setOfPairs_pairsOn (Z : Finset (Fin 6)) :
    setOfPairs (pairsOn Z) = symOn (Z : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) := by
  ext e
  simp only [setOfPairs, symOfProd, pairsOn, mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_product, mem_inter_iff, mem_offDiagSet]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨haZ, hbZ⟩, hab⟩, rfl⟩
    refine ⟨fun w hw ↦ ?_, isOffDiag_symPair_iff.mpr hab.ne⟩
    rcases mem_symPair.mp hw with rfl | rfl <;> simpa
  · rintro ⟨heZ, he_off⟩
    obtain ⟨u, v, huv, rfl⟩ := isOffDiag_iff_exists_ne.mp he_off
    have huZ : u ∈ Z := by simpa using heZ u (mem_symPair.mpr (Or.inl rfl))
    have hvZ : v ∈ Z := by simpa using heZ v (mem_symPair.mpr (Or.inr rfl))
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · exact ⟨(u, v), ⟨⟨huZ, hvZ⟩, hlt⟩, rfl⟩
    · exact ⟨(v, u), ⟨⟨hvZ, huZ⟩, hlt⟩, symPair_comm v u⟩

private lemma setOfPairs_symmDiff {A B : Finset (Fin 6 × Fin 6)}
    (hA : ∀ p ∈ A, p.1 < p.2) (hB : ∀ p ∈ B, p.1 < p.2) :
    setOfPairs (symmDiff A B) = symmDiff (setOfPairs A) (setOfPairs B) := by
  ext e; simp only [setOfPairs, Set.mem_symmDiff, mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_symmDiff] at hp
    rcases hp with ⟨hpA, hpB⟩ | ⟨hpB, hpA⟩
    · exact Or.inl ⟨⟨p, hpA, rfl⟩, fun ⟨q, hqB, hqp⟩ ↦
        hpB ((symOfProd_injOn (hB q hqB) (hA p hpA) hqp) ▸ hqB)⟩
    · exact Or.inr ⟨⟨p, hpB, rfl⟩, fun ⟨q, hqA, hqp⟩ ↦
        hpA ((symOfProd_injOn (hA q hqA) (hB p hpB) hqp) ▸ hqA)⟩
  · rintro (⟨⟨p, hpA, rfl⟩, hnotB⟩ | ⟨⟨p, hpB, rfl⟩, hnotA⟩)
    · exact ⟨p, Finset.mem_symmDiff.mpr (Or.inl ⟨hpA, fun hpB ↦ hnotB ⟨p, hpB, rfl⟩⟩), rfl⟩
    · exact ⟨p, Finset.mem_symmDiff.mpr (Or.inr ⟨hpB, fun hpA ↦ hnotA ⟨p, hpA, rfl⟩⟩), rfl⟩

private lemma setOfPairs_ncard {S : Finset (Fin 6 × Fin 6)} (hS : ∀ p ∈ S, p.1 < p.2) :
    (setOfPairs S).ncard = S.card := by
  rw [setOfPairs, Set.InjOn.ncard_image (symOfProd_injOn.mono fun p hp ↦
    hS p (Finset.mem_coe.mp hp)), Set.ncard_coe_finset]

private lemma setOfPairs_subset_offDiag {S : Finset (Fin 6 × Fin 6)} (hS : ∀ p ∈ S, p.1 < p.2) :
    setOfPairs S ⊆ offDiagSet (Fin 6) := by
  rintro _ ⟨p, hp, rfl⟩; exact isOffDiag_symPair_iff.mpr (hS p hp).ne

private lemma setOfPairs_union (A B : Finset (Fin 6 × Fin 6)) :
    setOfPairs (A ∪ B) = setOfPairs A ∪ setOfPairs B := by
  simp only [setOfPairs, Finset.coe_union, Set.image_union]

/-- Circuit family `𝒞₁ = {symOn {0, 1, 2} 2 ∩ offDiagSet (Fin 6)}`. -/
def exampleCircuits1 : Set (Set (Sym (Fin 6) 2)) :=
  { symOn ({0, 1, 2} : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) }

/-- Circuit family `𝒞₂` of off-diagonal `K₅`-subsets avoiding `{0, 1, 2}`. -/
def exampleCircuits2 : Set (Set (Sym (Fin 6) 2)) :=
  { C | ∃ Z : Set (Fin 6), Z.ncard = 5 ∧ ¬ ({0, 1, 2} : Set (Fin 6)) ⊆ Z ∧
      C = symOn Z 2 ∩ offDiagSet (Fin 6) }

/-- Circuit family `𝒞₃` of symmetric differences `symmDiff C₁ C₂` for `C₁ ∈ 𝒞₁`, `C₂ ∈ 𝒞₂`. -/
def exampleCircuits3 : Set (Set (Sym (Fin 6) 2)) :=
  { C | ∃ C₁ ∈ exampleCircuits1, ∃ C₂ ∈ exampleCircuits2, C = symmDiff C₁ C₂ }

/-- Circuit family `𝒞₄` of 13-element off-diagonal sets avoiding `𝒞₁ ∪ 𝒞₂ ∪ 𝒞₃`. -/
def exampleCircuits4 : Set (Set (Sym (Fin 6) 2)) :=
  { C | C ⊆ offDiagSet (Fin 6) ∧ C.ncard = 13 ∧
      ∀ C₀ ∈ exampleCircuits1 ∪ exampleCircuits2 ∪ exampleCircuits3, ¬ C₀ ⊆ C }

/-- The full circuit family `𝒞 = 𝒞₁ ∪ 𝒞₂ ∪ 𝒞₃ ∪ 𝒞₄` on `offDiagSet (Fin 6)`. -/
def exampleCircuits : Set (Set (Sym (Fin 6) 2)) :=
  exampleCircuits1 ∪ exampleCircuits2 ∪ exampleCircuits3 ∪ exampleCircuits4

private lemma ncard_five_not_012_eq_erase {Z : Set (Fin 6)} (h5 : Z.ncard = 5)
    (hnot : ¬ ({0, 1, 2} : Set (Fin 6)) ⊆ Z) :
    Z = ((Finset.univ.erase 0 : Finset (Fin 6)) : Set (Fin 6)) ∨
      Z = ((Finset.univ.erase 1 : Finset (Fin 6)) : Set (Fin 6)) ∨
      Z = ((Finset.univ.erase 2 : Finset (Fin 6)) : Set (Fin 6)) := by
  have hex : ∃ a ∈ ({0, 1, 2} : Finset (Fin 6)), a ∉ Z := by
    by_contra hall; push Not at hall; exact hnot fun x hx ↦ hall x (by simpa using hx)
  obtain ⟨a, ha012, haZ⟩ := hex
  have hsub : Z ⊆ ((Finset.univ.erase a : Finset (Fin 6)) : Set (Fin 6)) := fun x hxZ ↦ by
    rw [Finset.coe_erase, mem_sdiff, Finset.coe_univ, mem_singleton_iff]
    exact ⟨mem_univ x, fun hxa ↦ haZ (hxa ▸ hxZ)⟩
  have hcard : ((Finset.univ.erase a : Finset (Fin 6)) : Set (Fin 6)).ncard = 5 := by
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  have heq : Z = ((Finset.univ.erase a : Finset (Fin 6)) : Set (Fin 6)) :=
    Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  rcases Finset.mem_insert.mp ha012 with rfl | ha12
  · exact Or.inl heq
  · rcases Finset.mem_insert.mp ha12 with rfl | ha2
    · exact Or.inr (Or.inl heq)
    · rw [Finset.mem_singleton.mp ha2] at heq; exact Or.inr (Or.inr heq)

private lemma mem_exampleCircuits0_iff (C : Set (Sym (Fin 6) 2)) :
    C ∈ exampleCircuits1 ∪ exampleCircuits2 ∪ exampleCircuits3 ↔
      ∃ k : Fin 7, setOfPairs (pairs0 k) = C := by
  have h0 : setOfPairs (pairs0 0) = symOn ({0, 1, 2} : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) := by
    change setOfPairs (pairsOn {0, 1, 2}) = _; rw [setOfPairs_pairsOn]; simp
  have h1 : setOfPairs (pairs0 1) =
      symOn ((Finset.univ.erase 0 : Finset (Fin 6)) : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) :=
    setOfPairs_pairsOn _
  have h2 : setOfPairs (pairs0 2) =
      symOn ((Finset.univ.erase 1 : Finset (Fin 6)) : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) :=
    setOfPairs_pairsOn _
  have h3 : setOfPairs (pairs0 3) =
      symOn ((Finset.univ.erase 2 : Finset (Fin 6)) : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) :=
    setOfPairs_pairsOn _
  have h4 : setOfPairs (pairs0 4) = symmDiff (setOfPairs (pairs0 0)) (setOfPairs (pairs0 1)) :=
    setOfPairs_symmDiff (pairs0_subset_lt 0) (pairs0_subset_lt 1)
  have h5 : setOfPairs (pairs0 5) = symmDiff (setOfPairs (pairs0 0)) (setOfPairs (pairs0 2)) :=
    setOfPairs_symmDiff (pairs0_subset_lt 0) (pairs0_subset_lt 2)
  have h6 : setOfPairs (pairs0 6) = symmDiff (setOfPairs (pairs0 0)) (setOfPairs (pairs0 3)) :=
    setOfPairs_symmDiff (pairs0_subset_lt 0) (pairs0_subset_lt 3)
  have mk2 : ∀ a : Fin 6, a ∈ ({0, 1, 2} : Finset (Fin 6)) →
      symOn ((Finset.univ.erase a : Finset (Fin 6)) : Set (Fin 6)) 2 ∩ offDiagSet (Fin 6) ∈
        exampleCircuits2 := fun a ha ↦ by
    refine ⟨_, ?_, fun h ↦ Finset.notMem_erase a Finset.univ ?_, rfl⟩
    · rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    · exact Finset.mem_coe.mp (h (by fin_cases a <;> simp_all))
  have hmem2 : ∀ D : Set (Sym (Fin 6) 2), D ∈ exampleCircuits2 ↔
      D = setOfPairs (pairs0 1) ∨ D = setOfPairs (pairs0 2) ∨ D = setOfPairs (pairs0 3) := by
    intro D; constructor
    · rintro ⟨Z, hZ5, hZnot, rfl⟩
      rcases ncard_five_not_012_eq_erase hZ5 hZnot with rfl | rfl | rfl
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inr (Or.inr h3.symm)
    · rintro (rfl | rfl | rfl)
      · exact h1 ▸ mk2 0 (by decide)
      · exact h2 ▸ mk2 1 (by decide)
      · exact h3 ▸ mk2 2 (by decide)
  constructor
  · rintro ((hC1 | hC2) | hC3)
    · exact ⟨0, by rw [mem_singleton_iff.mp hC1, h0]⟩
    · rcases (hmem2 C).mp hC2 with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · obtain ⟨C₁, hC₁, C₂, hC₂, rfl⟩ := hC3
      rw [mem_singleton_iff.mp hC₁]
      rcases (hmem2 C₂).mp hC₂ with rfl | rfl | rfl
      · exact ⟨4, by rw [h4, h0]⟩
      · exact ⟨5, by rw [h5, h0]⟩
      · exact ⟨6, by rw [h6, h0]⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl <| Or.inl h0
    · exact Or.inl <| Or.inr ((hmem2 _).mpr (Or.inl rfl))
    · exact Or.inl <| Or.inr ((hmem2 _).mpr (Or.inr (Or.inl rfl)))
    · exact Or.inl <| Or.inr ((hmem2 _).mpr (Or.inr (Or.inr rfl)))
    · exact Or.inr ⟨_, rfl, _, (hmem2 _).mpr (Or.inl rfl),
        by change setOfPairs (pairs0 4) = _; rw [h4, h0]⟩
    · exact Or.inr ⟨_, rfl, _, (hmem2 _).mpr (Or.inr (Or.inl rfl)),
        by change setOfPairs (pairs0 5) = _; rw [h5, h0]⟩
    · exact Or.inr ⟨_, rfl, _, (hmem2 _).mpr (Or.inr (Or.inr rfl)),
        by change setOfPairs (pairs0 6) = _; rw [h6, h0]⟩

private lemma pairs0_nonempty : ∀ k : Fin 7, (pairs0 k).Nonempty := by decide

private lemma pairs0_card_le_11 : ∀ k : Fin 7, (pairs0 k).card ≤ 11 := by decide

private lemma pairs0_antichain : ∀ i j : Fin 7, pairs0 i ⊆ pairs0 j → i = j := by decide

private lemma pairs0_elim :
    ∀ i j : Fin 7, i ≠ j → ∀ p ∈ pairs0 i ∩ pairs0 j,
      (∃ k : Fin 7, pairs0 k ⊆ (pairs0 i ∪ pairs0 j) \ {p}) ∨
        13 ≤ ((pairs0 i ∪ pairs0 j) \ {p}).card := by
  decide

private lemma exists_mem_exampleCircuits_of_thirteen_le {U : Set (Sym (Fin 6) 2)}
    (hUsub : U ⊆ offDiagSet (Fin 6)) (hU13 : 13 ≤ U.ncard) :
    ∃ C ∈ exampleCircuits, C ⊆ U := by
  have hUenc : (13 : ℕ∞) ≤ U.encard := by
    rw [← (Set.toFinite U).cast_ncard_eq]; exact Nat.cast_le.mpr hU13
  obtain ⟨U₀, hU₀U, hU₀card⟩ := Set.exists_subset_encard_eq hUenc
  have hU₀fin : U₀.Finite := Set.finite_of_encard_eq_coe hU₀card
  have hU₀ncard : U₀.ncard = 13 := by
    exact_mod_cast hU₀fin.cast_ncard_eq.trans hU₀card
  by_cases hex : ∃ C₀ ∈ exampleCircuits1 ∪ exampleCircuits2 ∪ exampleCircuits3, C₀ ⊆ U₀
  · obtain ⟨C₀, hC₀, hC₀U₀⟩ := hex; exact ⟨C₀, Or.inl hC₀, hC₀U₀.trans hU₀U⟩
  · push Not at hex; exact ⟨U₀, Or.inr ⟨hU₀U.trans hUsub, hU₀ncard, hex⟩, hU₀U⟩

/-- `exampleCircuits` satisfies the matroid circuit axioms (`Claim` in `sec:rigidity`). -/
theorem exampleCircuitAxiomClaim :
    (∀ C ∈ exampleCircuits, C ⊆ offDiagSet (Fin 6)) ∧
      (∀ C ∈ exampleCircuits, C.Nonempty) ∧
      (∀ C₁ ∈ exampleCircuits, ∀ C₂ ∈ exampleCircuits, C₁ ⊆ C₂ → C₁ = C₂) ∧
      (∀ C₁ ∈ exampleCircuits, ∀ C₂ ∈ exampleCircuits, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
        ∃ C₃ ∈ exampleCircuits, C₃ ⊆ (C₁ ∪ C₂) \ {e}) := by
  have hsub : ∀ C ∈ exampleCircuits, C ⊆ offDiagSet (Fin 6) := by
    rintro C (h0 | h4)
    · obtain ⟨k, rfl⟩ := (mem_exampleCircuits0_iff C).mp h0
      exact setOfPairs_subset_offDiag (pairs0_subset_lt k)
    · exact h4.1
  have hnemp : ∀ C ∈ exampleCircuits, C.Nonempty := by
    rintro C (h0 | h4)
    · obtain ⟨k, rfl⟩ := (mem_exampleCircuits0_iff C).mp h0
      obtain ⟨p, hp⟩ := pairs0_nonempty k
      exact ⟨symOfProd p, p, hp, rfl⟩
    · have hC13 : C.ncard = 13 := h4.2.1; exact (Set.ncard_pos (Set.toFinite C)).mp (by omega)
  have hanti : ∀ C₁ ∈ exampleCircuits, ∀ C₂ ∈ exampleCircuits, C₁ ⊆ C₂ → C₁ = C₂ := by
    rintro C₁ (h1 | h1) C₂ (h2 | h2) h12
    · obtain ⟨i, rfl⟩ := (mem_exampleCircuits0_iff C₁).mp h1
      obtain ⟨j, rfl⟩ := (mem_exampleCircuits0_iff C₂).mp h2
      have hpsub : pairs0 i ⊆ pairs0 j := fun p hp ↦ by
        obtain ⟨q, hq, hqp⟩ := h12 ⟨p, hp, rfl⟩
        rwa [← symOfProd_injOn (pairs0_subset_lt j q hq) (pairs0_subset_lt i p hp) hqp]
      rw [pairs0_antichain i j hpsub]
    · exact (h2.2.2 C₁ h1 h12).elim
    · obtain ⟨j, rfl⟩ := (mem_exampleCircuits0_iff C₂).mp h2
      have hcard2 : (setOfPairs (pairs0 j)).ncard ≤ 11 :=
        (setOfPairs_ncard (pairs0_subset_lt j)).symm ▸ pairs0_card_le_11 j
      have hle := Set.ncard_le_ncard h12 (Set.toFinite _)
      have hcard1 : C₁.ncard = 13 := h1.2.1; omega
    · exact Set.eq_of_subset_of_ncard_le h12 (by rw [h1.2.1, h2.2.1]) (Set.toFinite _)
  have helim_big : ∀ A B : Set (Sym (Fin 6) 2), A ⊆ offDiagSet (Fin 6) → B ∈ exampleCircuits4 →
      (∃ x ∈ A, x ∉ B) → ∀ e ∈ A ∩ B, ∃ C₃ ∈ exampleCircuits, C₃ ⊆ (A ∪ B) \ {e} := by
    intro A B hAsub hB ⟨x, hxA, hxB⟩ e ⟨_, heB⟩
    have h13_sub : insert x (B \ {e}) ⊆ (A ∪ B) \ {e} := insert_subset
      ⟨Or.inl hxA, fun h ↦ hxB (h ▸ heB)⟩ (Set.sdiff_subset_sdiff_left subset_union_right)
    have hdiff := Set.ncard_sdiff_singleton_add_one heB (Set.toFinite B)
    have hx_not : x ∉ B \ {e} := fun h ↦ hxB h.1
    have hcard13 : (insert x (B \ {e})).ncard = 13 := by
      rw [Set.ncard_insert_of_notMem hx_not (Set.toFinite _)]
      have hBcard : B.ncard = 13 := hB.2.1; omega
    exact exists_mem_exampleCircuits_of_thirteen_le
      (sdiff_subset.trans (union_subset hAsub hB.1))
      (hcard13 ▸ Set.ncard_le_ncard h13_sub (Set.toFinite _))
  refine ⟨hsub, hnemp, hanti, ?_⟩
  rintro C₁ (h1 | h1) C₂ (h2 | h2) hne e he
  · obtain ⟨i, rfl⟩ := (mem_exampleCircuits0_iff C₁).mp h1
    obtain ⟨j, rfl⟩ := (mem_exampleCircuits0_iff C₂).mp h2
    have hij : i ≠ j := fun h ↦ hne (by rw [h])
    obtain ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩ := he
    obtain rfl := symOfProd_injOn (pairs0_subset_lt i p hp) (pairs0_subset_lt j q hq) hqp.symm
    have hp_mem : p ∈ pairs0 i ∩ pairs0 j := Finset.mem_inter.mpr ⟨hp, hq⟩
    have hlt_u : ∀ r ∈ (pairs0 i ∪ pairs0 j) \ {p}, r.1 < r.2 := fun r hr ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hr).1).elim
        (pairs0_subset_lt i r) (pairs0_subset_lt j r)
    have himg : setOfPairs ((pairs0 i ∪ pairs0 j) \ {p}) ⊆
        (setOfPairs (pairs0 i) ∪ setOfPairs (pairs0 j)) \ {symOfProd p} := by
      rintro _ ⟨r, hr, rfl⟩
      rw [Finset.mem_coe] at hr
      refine ⟨(Finset.mem_union.mp (Finset.mem_sdiff.mp hr).1).elim
          (fun h ↦ Or.inl ⟨r, h, rfl⟩) (fun h ↦ Or.inr ⟨r, h, rfl⟩), fun heq ↦ ?_⟩
      exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_singleton.mpr
        (symOfProd_injOn (hlt_u r hr) (pairs0_subset_lt i p hp) heq))
    rcases pairs0_elim i j hij p hp_mem with ⟨k, hk⟩ | h13
    · refine ⟨setOfPairs (pairs0 k), Or.inl ((mem_exampleCircuits0_iff _).mpr ⟨k, rfl⟩), ?_⟩
      exact (image_mono (Finset.coe_subset.mpr hk)).trans himg
    · have hU13 : 13 ≤ ((setOfPairs (pairs0 i) ∪ setOfPairs (pairs0 j)) \ {symOfProd p}).ncard :=
        ((setOfPairs_ncard hlt_u).symm ▸ h13).trans (Set.ncard_le_ncard himg (Set.toFinite _))
      exact exists_mem_exampleCircuits_of_thirteen_le
        (sdiff_subset.trans (union_subset (hsub _ (Or.inl h1)) (hsub _ (Or.inl h2)))) hU13
  · exact helim_big C₁ C₂ (hsub C₁ (Or.inl h1)) h2 (Set.not_subset.mp (h2.2.2 C₁ h1)) e he
  · rw [union_comm C₁ C₂]
    exact helim_big C₂ C₁ (hsub C₂ (Or.inl h2)) h1 (Set.not_subset.mp (h1.2.2 C₂ h2)) e ⟨he.2, he.1⟩
  · exact helim_big C₁ C₂ h1.1 h2 (Set.not_subset.mp fun h12 ↦
      hne (Set.eq_of_subset_of_ncard_le h12 (by rw [h1.2.1, h2.2.1]) (Set.toFinite _))) e he

/-- The matroid `N` on `offDiagSet (Fin 6)` defined by `exampleCircuits`. -/
noncomputable def exampleOffDiagMatroid : Matroid (Sym (Fin 6) 2) :=
  (indepMatroid_of_circuits (Set.toFinite (offDiagSet (Fin 6))) exampleCircuits
    exampleCircuitAxiomClaim.2.1 exampleCircuitAxiomClaim.2.2.2).matroid

private lemma exampleOffDiagMatroid_ground :
    exampleOffDiagMatroid.E = offDiagSet (Fin 6) := by
  simp [exampleOffDiagMatroid, indepMatroid_of_circuits]

private lemma exampleOffDiagMatroid_indep_iff {I : Set (Sym (Fin 6) 2)} :
    exampleOffDiagMatroid.Indep I ↔ I ⊆ offDiagSet (Fin 6) ∧ ∀ C ∈ exampleCircuits, ¬ C ⊆ I := by
  simp [exampleOffDiagMatroid, indepMatroid_of_circuits]

private lemma exampleOffDiagMatroid_isCircuit_iff {C : Set (Sym (Fin 6) 2)} :
    exampleOffDiagMatroid.IsCircuit C ↔ C ∈ exampleCircuits :=
  indepMatroid_of_circuits_isCircuit_iff (Set.toFinite (offDiagSet (Fin 6))) exampleCircuits
    exampleCircuitAxiomClaim.1 exampleCircuitAxiomClaim.2.1
    exampleCircuitAxiomClaim.2.2.1 exampleCircuitAxiomClaim.2.2.2 C

/-- The 12-edge pair list for `exampleBadBase` (`K₆ \ {12, 35, 45}`). -/
def badPairs : Finset (Fin 6 × Fin 6) :=
  pairsOn Finset.univ \ {(1, 2), (3, 5), (4, 5)}

/-- The 12-edge base `B = {01, 02, 03, 04, 05, 13, 14, 15, 23, 24, 25, 34}` of
`exampleOffDiagMatroid`. -/
def exampleBadBase : Set (Sym (Fin 6) 2) :=
  setOfPairs badPairs

private lemma badPairs_subset_lt : ∀ p ∈ badPairs, p.1 < p.2 := fun _ hp ↦
  (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2

private lemma exampleBadBase_card : exampleBadBase.ncard = 12 := by
  rw [exampleBadBase, setOfPairs_ncard badPairs_subset_lt]; decide

private lemma exampleBadBase_isBase : exampleOffDiagMatroid.IsBase exampleBadBase := by
  have _ : exampleOffDiagMatroid.Finite := ⟨exampleOffDiagMatroid_ground ▸ Set.toFinite _⟩
  have hBsub : exampleBadBase ⊆ offDiagSet (Fin 6) := setOfPairs_subset_offDiag badPairs_subset_lt
  have hno_small : ∀ k : Fin 7, ¬ pairs0 k ⊆ badPairs := by decide
  have hBind : exampleOffDiagMatroid.Indep exampleBadBase := by
    refine exampleOffDiagMatroid_indep_iff.mpr ⟨hBsub, ?_⟩
    rintro C (h0 | h4) hCB
    · obtain ⟨k, rfl⟩ := (mem_exampleCircuits0_iff C).mp h0
      apply hno_small k; intro p hp
      obtain ⟨q, hq, hqp⟩ := hCB ⟨p, hp, rfl⟩
      rwa [← symOfProd_injOn (badPairs_subset_lt q hq) (pairs0_subset_lt k p hp) hqp]
    · have hle := Set.ncard_le_ncard hCB (Set.toFinite exampleBadBase)
      have hC13 : C.ncard = 13 := h4.2.1; rw [exampleBadBase_card] at hle; omega
  refine hBind.isBase_of_maximal fun J hJ hBJ ↦ ?_
  have hJle12 : J.ncard ≤ 12 := by_contra fun hlt ↦ by
    obtain ⟨C, hC, hCJ⟩ := exists_mem_exampleCircuits_of_thirteen_le
      (exampleOffDiagMatroid_indep_iff.mp hJ).1 (by omega)
    exact (exampleOffDiagMatroid_indep_iff.mp hJ).2 C hC hCJ
  exact Set.eq_of_subset_of_ncard_le hBJ (exampleBadBase_card ▸ hJle12) (Set.toFinite J)

private lemma exampleOffDiagMatroid_rank : exampleOffDiagMatroid.rank = 12 := by
  rw [← exampleBadBase_isBase.ncard_eq_rank, exampleBadBase_card]

private lemma exampleOffDiagMatroid_cyclic_of_M_cyclic :
    ∀ Z : Set (Fin 6), exampleBaseMatroid.IsCyclic Z →
      exampleOffDiagMatroid.IsCyclic (symOn Z 2 ∩ offDiagSet (Fin 6)) := by
  intro Z hZ
  rcases exampleBaseMatroid_isCyclic_iff.mp hZ with rfl | rfl | ⟨h5, hnot⟩ | rfl
  · rw [symOn_empty (by omega), empty_inter]; exact exampleOffDiagMatroid.isCyclic_empty
  · exact (exampleOffDiagMatroid_isCircuit_iff.mpr (Or.inl <| Or.inl <| Or.inl rfl)).isCyclic
  · exact (exampleOffDiagMatroid_isCircuit_iff.mpr
      (Or.inl <| Or.inl <| Or.inr ⟨Z, h5, hnot, rfl⟩)).isCyclic
  · rw [symOn_univ, univ_inter]
    have hc : ∀ k : Fin 7, exampleOffDiagMatroid.IsCircuit (setOfPairs (pairs0 k)) := fun k ↦
      exampleOffDiagMatroid_isCircuit_iff.mpr (Or.inl ((mem_exampleCircuits0_iff _).mpr ⟨k, rfl⟩))
    have h123 : pairs0 1 ∪ pairs0 2 ∪ pairs0 3 = pairsOn Finset.univ := by decide
    have hunion : setOfPairs (pairs0 1) ∪ setOfPairs (pairs0 2) ∪ setOfPairs (pairs0 3) =
        offDiagSet (Fin 6) := by
      rw [← setOfPairs_union, ← setOfPairs_union, h123, setOfPairs_pairsOn, Finset.coe_univ,
        symOn_univ, univ_inter]
    rw [← hunion]
    exact ((hc 1).isCyclic.union (hc 2).isCyclic).union (hc 3).isCyclic

/-- Existence of a pair `(M', N')` satisfying `SPRankProp` and `FlatProp` that fails
`Multilinearity`. -/
theorem thm_example :
    ∃ (V : Type) (_ : Finite V) (M' : Matroid V) (N' : Matroid (Sym V 2)),
      M'.E = Set.univ ∧ N'.E = Set.univ ∧ SPRankProp N' M' ∧
        FlatProp N' M' (by omega) ∧ ¬ Multilinearity N' M' (by omega) := by
  let M := exampleBaseMatroid
  let N := exampleOffDiagMatroid
  let N' := (hatMatroid (Fin 6) N).matroidUnion (bicircularMatroid (Fin 6))
  have hME : M.E = Set.univ := exampleBaseMatroid_ground
  have hL : M.loops = ∅ := exampleBaseMatroid_loops
  have hNE : N.E = offDiagSet (Fin 6) := exampleOffDiagMatroid_ground
  have hN'E : N'.E = Set.univ := hatMatroid_union_ground N
  have hi : N.rank = (M.rank - 1) * Nat.card (Fin 6) - ((M.rank - 1) + 1).choose 2 := by
    rw [exampleOffDiagMatroid_rank, exampleBaseMatroid_rank, Nat.card_fin]; decide
  obtain ⟨hSP, hFlat⟩ := (lem_weak_construction hME hL hNE).mp
    ⟨hi, exampleOffDiagMatroid_cyclic_of_M_cyclic⟩
  refine ⟨Fin 6, inferInstance, M✶, N'✶, dual_ground.trans hME, dual_ground.trans hN'E,
    hSP, hFlat, fun hMult ↦ ?_⟩
  have hDM : DualMultilinearity N' M (by omega) :=
    (dualMultilinearity_iff_dual hN'E (by omega)).mpr hMult
  have hExt : ExtP N' M (by omega) := (hDM.coCP hN'E).extP hME hN'E
  let B' := exampleBadBase ∪ diagSetSym (Fin 6)
  have hB'ind : N'.Indep B' :=
    (hatMatroid_union_indep_union_diag_iff hNE (hNE ▸ exampleBadBase_isBase.subset_ground)).mpr
      exampleBadBase_isBase.indep
  have hB'disj : Disjoint exampleBadBase (diagSetSym (Fin 6)) :=
    diagSetSym_eq_compl_offDiagSet (Fin 6) ▸
      Set.disjoint_compl_right_iff_subset.mpr (hNE ▸ exampleBadBase_isBase.subset_ground)
  have hB'card : B'.ncard = N'.rank := by
    rw [Set.ncard_union_eq hB'disj (Set.toFinite _) (Set.toFinite _),
      exampleBadBase_card, ncard_diagSetSym, Nat.card_fin, hatMatroid_union_rank_eq hNE,
      exampleOffDiagMatroid_rank, Nat.card_fin]
  have hB'base : N'.IsBase B' := by
    refine hB'ind.isBase_of_maximal fun J hJ hBJ ↦ ?_
    have hle : J.ncard ≤ B'.ncard := by rw [hB'card, ← hJ.rk_eq_ncard]; exact N'.rk_le_rank J
    exact Set.eq_of_subset_of_ncard_le hBJ hle (Set.toFinite J)
  have hlink_sub : symLinkOne (by omega : 1 ≤ 2) (symSingleton (5 : Fin 6)) B' ⊆
      ({0, 1, 2, 5} : Set (Fin 6)) := by
    intro u hu
    rcases (symPrepend_symSingleton_eq_symPair 5 u ▸ hu : symPair (5 : Fin 6) u ∈ B') with
      ⟨p, hp, hpeq⟩ | hD
    · by_cases hu5 : u = 5
      · simp [hu5]
      · have hp_eq : p = (u, 5) := symOfProd_injOn (badPairs_subset_lt p hp)
          (lt_of_le_of_ne (Fin.le_last u) hu5) (hpeq.trans (symPair_comm 5 u))
        rw [hp_eq] at hp
        have hu012 : u ∈ ({0, 1, 2} : Finset (Fin 6)) :=
          (by decide : ∀ v : Fin 6, (v, 5) ∈ badPairs → v ∈ ({0, 1, 2} : Finset (Fin 6))) u hp
        fin_cases u <;> simp_all
    · obtain ⟨a, ha⟩ := (mem_diagSetSym).mp hD
      have h5a : (5 : Fin 6) = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inl rfl))).2
      have hua : u = a := (Sym.mem_replicate.mp (ha ▸ mem_symPair.mpr (Or.inr rfl))).2
      simp [hua.trans h5a.symm]
  have h0153_ind : M.Indep (({0, 1, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
    refine exampleBaseMatroid_indep_iff.mpr ⟨by rw [Set.ncard_coe_finset]; decide, fun h ↦ ?_⟩
    have h2 : (2 : Fin 6) ∈ ({0, 1, 3, 5} : Finset (Fin 6)) := Finset.mem_coe.mp (h (by simp))
    revert h2; decide
  have h012_cl : (2 : Fin 6) ∈ M.closure ({0, 1} : Set (Fin 6)) :=
    (by ext x; fin_cases x <;> simp : ({0, 1, 2} : Set (Fin 6)) \ {2} = ({0, 1} : Set (Fin 6))) ▸
      (exampleBaseMatroid_isCircuit_iff.mpr (Or.inl rfl)).mem_closure_sdiff_singleton_of_mem
        (by simp)
  have hcl_eq : M.closure ({0, 1, 2, 5} : Set (Fin 6)) = M.closure ({0, 1, 5} : Set (Fin 6)) := by
    refine Subset.antisymm (M.closure_subset_closure_of_subset_closure ?_)
      (M.closure_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp))
    rintro x (rfl | rfl | rfl | rfl)
    · exact M.subset_closure _ (hME ▸ subset_univ _) (by simp)
    · exact M.subset_closure _ (hME ▸ subset_univ _) (by simp)
    · exact M.closure_mono (by intro y hy; rcases hy with rfl | rfl <;> simp) h012_cl
    · exact M.subset_closure _ (hME ▸ subset_univ _) (by simp)
  have h3_not_cl015 : (3 : Fin 6) ∉ M.closure ({0, 1, 5} : Set (Fin 6)) :=
    (by ext x; fin_cases x <;> simp : (({0, 1, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) \ {3} =
      ({0, 1, 5} : Set (Fin 6))) ▸ h0153_ind.notMem_closure_sdiff_of_mem (by simp)
  have h3_not_cl : (3 : Fin 6) ∈ M.E \ M.closure
      (symLinkOne (by omega : 1 ≤ 2) (symSingleton (5 : Fin 6)) B') :=
    ⟨hME ▸ trivial, fun hmem ↦ h3_not_cl015 (hcl_eq ▸ M.closure_mono hlink_sub hmem)⟩
  have hins := hExt B' (symSingleton 5) 3 hB'ind h3_not_cl
  rw [symPrepend_symSingleton_eq_symPair] at hins
  have h53_not_B' : symPair (5 : Fin 6) 3 ∉ B' := by
    rintro (⟨p, hp, hpeq⟩ | hD)
    · have hp35 : p = (3, 5) := symOfProd_injOn (badPairs_subset_lt p hp) (by decide)
        (hpeq.trans (symPair_comm 5 3))
      exact (by decide : (3, 5) ∉ badPairs) (hp35 ▸ hp)
    · exact (diagSetSym_eq_compl_offDiagSet (Fin 6) ▸ hD) (isOffDiag_symPair_iff.mpr (by decide))
  exact h53_not_B' (hB'base.eq_of_subset_indep hins (subset_insert _ _) ▸ mem_insert _ _)

end Counterexample

end Papers.arxiv_2607_06228
