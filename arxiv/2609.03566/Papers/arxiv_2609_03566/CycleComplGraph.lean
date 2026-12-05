module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imran Anwar, Mughees Ghayas, Azhar Javed,
   "Cohen--Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant Chains of Edge Ideals",
   arXiv:2609.03566, https://arxiv.org/abs/2609.03566. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_03566/README.md.
-/

public import Papers.arxiv_2609_03566.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Complement of the Cyclic Graph under $\mathrm{Inc}(\mathbb{N})$ (`arXiv:2609.03566`, Section 3.4)

This module formalizes Section 3.4 of *Cohen–Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant
Chains of Edge Ideals* (`arXiv:2609.03566`), studying the edge ideal $I(C_n^c)$ of the complement
`(SimpleGraph.cycleGraph n)ᶜ` of the cycle graph on `Fin n` for $n \ge 4$ under the
$\mathrm{Inc}(\mathbb{N})$-action.

## Main declarations

* `Papers.arxiv_2609_03566.incGraphAction_cycleGraph_compl_eq`
* `Papers.arxiv_2609_03566.incIdealAction_cycleGraph_compl_eq`
* `Papers.arxiv_2609_03566.isIncInvariantChain_cycleGraph_compl`
* `Papers.arxiv_2609_03566.height_edgeIdeal_cycleGraph_compl`
* `Papers.arxiv_2609_03566.isHeightUnmixed_edgeIdeal_cycleGraph_compl`
* `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_cycleGraph_compl`

## Source correspondence

* Source: `Paper_II.tex` (`arXiv:2609.03566`), Section 3.4
  (lines 1438–1558).
* Lemma `\label{lem:Cnc-generators}` (lines 1460–1465):
  `incGraphAction_cycleGraph_compl_eq`, `incIdealAction_cycleGraph_compl_eq`,
  `isIncInvariantChain_cycleGraph_compl`.
* Proposition `\label{prop:Cnc-height}` (lines 1510–1513):
  `height_edgeIdeal_cycleGraph_compl`, `isHeightUnmixed_edgeIdeal_cycleGraph_compl`.
* Theorem `\label{thm:Cnc-CM}` (lines 1540–1543):
  `isCohenMacaulay_incIdealAction_cycleGraph_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03566

/-! ### 1. Adjacency and $\mathrm{Inc}(\mathbb{N})$-Invariance of $C_n^c$ -/

section Generators

private lemma cycleGraph_adj_iff_of_lt {n : ℕ} {u v : Fin n} (huv : u < v) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      v.val - u.val = 1 ∨ (u.val = 0 ∧ v.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have hlt : u.val < v.val := Fin.lt_def.mp huv
  have hvu_val : (v - u).val = v.val - u.val := by
    rw [Fin.sub_def]
    dsimp only
    have h1 : n - u.val + v.val = (v.val - u.val) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have huv_val : (u - v).val = n - v.val + u.val := by
    rw [Fin.sub_def]
    dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  rw [huv_val, hvu_val]
  omega

private lemma cycleGraph_compl_adj_iff_of_lt {n : ℕ} {u v : Fin n} (huv : u < v) :
    ((SimpleGraph.cycleGraph n)ᶜ).Adj u v ↔
      2 ≤ v.val - u.val ∧ v.val - u.val ≤ n - 2 := by
  rw [SimpleGraph.compl_adj, cycleGraph_adj_iff_of_lt huv]
  have hlt : u.val < v.val := Fin.lt_def.mp huv
  constructor
  · rintro ⟨_, hnot⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨huv.ne, fun h ↦ ?_⟩
    omega

private lemma incGraphAction_cycleGraph_compl_adj_of_lt {n : ℕ} (hn : 4 ≤ n) (r : ℕ)
    {u v : Fin (n + r)} (huv : u < v) :
    (incGraphAction n (n + r) (SimpleGraph.cycleGraph n)ᶜ).Adj u v ↔
      ((SimpleGraph.cycleGraph (n + r))ᶜ).Adj u v := by
  rw [incGraphAction_adj_iff_exists_edge huv, cycleGraph_compl_adj_iff_of_lt huv]
  have huv' : u.val < v.val := Fin.lt_def.mp huv
  constructor
  · rintro ⟨a, b, hab, hadj, h1, h2, h3⟩
    obtain ⟨hba1, hba2⟩ := (cycleGraph_compl_adj_iff_of_lt hab).mp hadj
    have hab' : a.val < b.val := Fin.lt_def.mp hab
    omega
  · rintro ⟨hd1, hd2⟩
    set d := v.val - u.val
    by_cases hd : d ≤ n - 2
    · by_cases hv : v.val < n
      · let a : Fin n := ⟨u.val, by omega⟩
        let b : Fin n := ⟨v.val, hv⟩
        have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
        refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
        rw [cycleGraph_compl_adj_iff_of_lt hab]
        dsimp [a, b]
        exact ⟨hd1, hd⟩
      · let a : Fin n := ⟨n - 1 - d, by omega⟩
        let b : Fin n := ⟨n - 1, by omega⟩
        have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
        refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
        rw [cycleGraph_compl_adj_iff_of_lt hab]
        dsimp [a, b]
        omega
    · by_cases hv : v.val < n + r - 1
      · let a : Fin n := ⟨0, by omega⟩
        let b : Fin n := ⟨n - 2, by omega⟩
        have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
        refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
        rw [cycleGraph_compl_adj_iff_of_lt hab]
        dsimp [a, b]
        omega
      · let a : Fin n := ⟨1, by omega⟩
        let b : Fin n := ⟨n - 1, by omega⟩
        have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
        refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
        rw [cycleGraph_compl_adj_iff_of_lt hab]
        dsimp [a, b]
        omega

/-- For $n \ge 4$ and $r \ge 0$, the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-action sends the complement
of the cycle graph on `Fin n` to the complement of the cycle graph on `Fin (n + r)`. -/
theorem incGraphAction_cycleGraph_compl_eq {n : ℕ} (hn : 4 ≤ n) (r : ℕ) :
    incGraphAction n (n + r) (SimpleGraph.cycleGraph n)ᶜ =
      (SimpleGraph.cycleGraph (n + r))ᶜ := by
  ext u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact incGraphAction_cycleGraph_compl_adj_of_lt hn r huv
  · simp
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := (SimpleGraph.cycleGraph (n + r))ᶜ)]
    exact incGraphAction_cycleGraph_compl_adj_of_lt hn r hvu

/-- For $n \ge 4$ and $r \ge 0$, the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-action on the edge ideal of
`(SimpleGraph.cycleGraph n)ᶜ` yields the edge ideal of `(SimpleGraph.cycleGraph (n + r))ᶜ`. -/
theorem incIdealAction_cycleGraph_compl_eq (k : Type*) [CommSemiring k]
    {n : ℕ} (hn : 4 ≤ n) (r : ℕ) :
    incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n)ᶜ.edgeIdeal k) =
      (SimpleGraph.cycleGraph (n + r))ᶜ.edgeIdeal k := by
  rw [incIdealAction_edgeIdeal, incGraphAction_cycleGraph_compl_eq hn r]

/-- The family of edge ideals of `(SimpleGraph.cycleGraph n)ᶜ` for $n \ge 4$ forms an
$\mathrm{Inc}(\mathbb{N})$-invariant chain. -/
theorem isIncInvariantChain_cycleGraph_compl (k : Type*) [CommSemiring k] :
    IsIncInvariantChain k 4 (fun n ↦ (SimpleGraph.cycleGraph n)ᶜ.edgeIdeal k) := by
  rw [isIncInvariantChain_iff]
  intro n m hn hnm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact (incIdealAction_cycleGraph_compl_eq k hn r).symm

end Generators

/-! ### 2. Height, Unmixedness, and Cohen–Macaulayness of $I(C_n^c)$ -/

section HeightAndCohenMacaulay

private lemma card_le_two_of_isIndepSet_cycleGraph_compl {n : ℕ} (hn : 4 ≤ n) {S : Finset (Fin n)}
    (hS : (SimpleGraph.cycleGraph n)ᶜ.IsIndepSet (S : Set (Fin n))) : S.card ≤ 2 := by
  by_contra hgt
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let i : Fin n := S.min' hSne
  let m : Fin n := S.max' hSne
  have hi : i ∈ S := Finset.min'_mem S hSne
  have hm : m ∈ S := Finset.max'_mem S hSne
  have him_ne : i ≠ m := by
    intro heq
    have hcard1 : S.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
      have hx_ge : i ≤ x := Finset.min'_le S x hx
      have hx_le : x ≤ i := heq ▸ Finset.le_max' S x hx
      have hy_ge : i ≤ y := Finset.min'_le S y hy
      have hy_le : y ≤ i := heq ▸ Finset.le_max' S y hy
      exact (le_antisymm hx_le hx_ge).trans (le_antisymm hy_le hy_ge).symm
    omega
  have hrest_pos : 0 < ((S.erase i).erase m).card := by
    have hm_in : m ∈ S.erase i := Finset.mem_erase.mpr ⟨him_ne.symm, hm⟩
    rw [Finset.card_erase_of_mem hm_in, Finset.card_erase_of_mem hi]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hrest_pos
  have hj_ne_m : j ≠ m := (Finset.mem_erase.mp hj).1
  have hj_in_erase : j ∈ S.erase i := (Finset.mem_erase.mp hj).2
  have hj_ne_i : j ≠ i := (Finset.mem_erase.mp hj_in_erase).1
  have hjS : j ∈ S := (Finset.mem_erase.mp hj_in_erase).2
  have hij : i < j := lt_of_le_of_ne (Finset.min'_le S j hjS) hj_ne_i.symm
  have hjm : j < m := lt_of_le_of_ne (Finset.le_max' S j hjS) hj_ne_m
  have him : i < m := hij.trans hjm
  have h_im : ¬ (2 ≤ m.val - i.val ∧ m.val - i.val ≤ n - 2) := by
    rw [← cycleGraph_compl_adj_iff_of_lt him]
    exact hS hi hm him_ne
  have h_ij : ¬ (2 ≤ j.val - i.val ∧ j.val - i.val ≤ n - 2) := by
    rw [← cycleGraph_compl_adj_iff_of_lt hij]
    exact hS hi hjS hj_ne_i.symm
  have h_jm : ¬ (2 ≤ m.val - j.val ∧ m.val - j.val ≤ n - 2) := by
    rw [← cycleGraph_compl_adj_iff_of_lt hjm]
    exact hS hjS hm hj_ne_m
  have hij' : i.val < j.val := Fin.lt_def.mp hij
  have hjm' : j.val < m.val := Fin.lt_def.mp hjm
  omega

private lemma exists_nonadj_cycleGraph_compl {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∃ w : Fin n, w ≠ v ∧ ¬ ((SimpleGraph.cycleGraph n)ᶜ).Adj v w := by
  by_cases hv : v.val + 1 < n
  · let w : Fin n := ⟨v.val + 1, hv⟩
    have hvw : v < w := Fin.lt_def.mpr (by dsimp [w]; omega)
    refine ⟨w, hvw.ne', ?_⟩
    rw [cycleGraph_compl_adj_iff_of_lt hvw]
    dsimp [w]
    omega
  · let w : Fin n := ⟨v.val - 1, by omega⟩
    have hwv : w < v := Fin.lt_def.mpr (by dsimp [w]; omega)
    refine ⟨w, hwv.ne, fun hadj ↦ ?_⟩
    have h := (cycleGraph_compl_adj_iff_of_lt hwv).mp hadj.symm
    dsimp [w] at h
    omega

private lemma indepNum_cycleGraph_compl {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n)ᶜ.indepNum = 2 := by
  refine indepNum_eq_two_of_le_two (fun _ hS ↦ card_le_two_of_isIndepSet_cycleGraph_compl hn hS) ?_
  obtain ⟨w, hwne, hnadj⟩ := exists_nonadj_cycleGraph_compl hn ⟨0, by omega⟩
  exact ⟨⟨0, by omega⟩, w, hwne.symm, hnadj⟩

/-- Over any field `k` and for $n \ge 4$, the edge ideal of `(SimpleGraph.cycleGraph n)ᶜ` has
height `n - 2`. -/
theorem height_edgeIdeal_cycleGraph_compl (k : Type*) [Field k] {n : ℕ} (hn : 4 ≤ n) :
    ((SimpleGraph.cycleGraph n)ᶜ.edgeIdeal k).height = ((n - 2 : ℕ) : ℕ∞) := by
  have hsum := (SimpleGraph.cycleGraph n)ᶜ.height_edgeIdeal_add_indepNum k
  rw [indepNum_cycleGraph_compl hn, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  have hcast : ((n - 2 : ℕ) : ℕ∞) + ((2 : ℕ) : ℕ∞) = (n : ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ n)
  exact WithTop.add_right_cancel WithTop.coe_ne_top (hsum.trans hcast.symm)

/-- Over any field `k` and for $n \ge 4$, the edge ideal of `(SimpleGraph.cycleGraph n)ᶜ` is
height-unmixed of height `n - 2` (all associated and minimal primes have height `n - 2`). -/
theorem isHeightUnmixed_edgeIdeal_cycleGraph_compl (k : Type*) [Field k] {n : ℕ} (hn : 4 ≤ n) :
    ((SimpleGraph.cycleGraph n)ᶜ.edgeIdeal k).IsHeightUnmixed (n - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmax := forall_maximal_isIndepSet_card_eq_two
    (fun _ hS ↦ card_le_two_of_isIndepSet_cycleGraph_compl hn hS)
    (exists_nonadj_cycleGraph_compl hn)
  have h := (SimpleGraph.cycleGraph n)ᶜ.isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet
    (k := k) 2 hmax
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

/-- Over any field `k`, for every $n \ge 4$ and $r \ge 0$, the quotient of
`MvPolynomial (Fin (n + r)) k` by the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-image of the edge ideal
of `(SimpleGraph.cycleGraph n)ᶜ` is Cohen–Macaulay. -/
theorem isCohenMacaulay_incIdealAction_cycleGraph_compl (k : Type*) [Field k]
    {n : ℕ} (hn : 4 ≤ n) (r : ℕ) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((SimpleGraph.cycleGraph n)ᶜ.edgeIdeal k)) := by
  rw [incIdealAction_cycleGraph_compl_eq k hn r]
  refine SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex k ?_ ?_
  · exact isPure_one_indepComplex_of_card_le_two
      (fun _ hS ↦ card_le_two_of_isIndepSet_cycleGraph_compl (by omega) hS)
      (exists_nonadj_cycleGraph_compl (by omega))
  · rw [SimpleGraph.oneSkeleton_indepComplex, compl_compl]
    exact SimpleGraph.preconnected_cycleGraph

end HeightAndCohenMacaulay

end Papers.arxiv_2609_03566
