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
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Complement of the Line Graph under $\mathrm{Inc}(\mathbb{N})$ (`arXiv:2609.03566`, Section 3.2)

This module formalizes Section 3.2 of *Cohen–Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant
Chains of Edge Ideals* (`arXiv:2609.03566`), studying the edge ideal $I(L_n^c)$ of the complement
`(SimpleGraph.pathGraph n)ᶜ` of the path (line) graph on `Fin n` for $n \ge 3$ under the
$\mathrm{Inc}(\mathbb{N})$-action.

## Main declarations

* `Papers.arxiv_2609_03566.incGraphAction_pathGraph_compl_eq`
* `Papers.arxiv_2609_03566.incIdealAction_pathGraph_compl_eq`
* `Papers.arxiv_2609_03566.incIdealAction_pathGraph_compl_eq_span`
* `Papers.arxiv_2609_03566.isIncInvariantChain_pathGraph_compl`
* `Papers.arxiv_2609_03566.height_edgeIdeal_pathGraph_compl`
* `Papers.arxiv_2609_03566.isHeightUnmixed_edgeIdeal_pathGraph_compl`
* `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_pathGraph_compl`

## Source correspondence

* Source: `Paper_II.tex` (`arXiv:2609.03566`), Section 3.2
  (lines 1057–1247).
* Lemma `\label{lema:Lnc-generators}` (lines 1083–1092):
  `incGraphAction_pathGraph_compl_eq`, `incIdealAction_pathGraph_compl_eq`,
  `incIdealAction_pathGraph_compl_eq_span`, `isIncInvariantChain_pathGraph_compl`.
* Proposition `\label{L_n^cheight}` (lines 1148–1151):
  `height_edgeIdeal_pathGraph_compl`, `isHeightUnmixed_edgeIdeal_pathGraph_compl`.
* Theorem `\label{thm:Lnc-CM}` (lines 1205–1208):
  `isCohenMacaulay_incIdealAction_pathGraph_compl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03566

/-! ### 1. Adjacency and $\mathrm{Inc}(\mathbb{N})$-Invariance of $L_n^c$ -/

section Generators

private lemma pathGraph_compl_adj_iff_of_lt {n : ℕ} {u v : Fin n} (huv : u < v) :
    ((SimpleGraph.pathGraph n)ᶜ).Adj u v ↔ 2 ≤ v.val - u.val := by
  rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
  have hlt : u.val < v.val := Fin.lt_def.mp huv
  constructor
  · rintro ⟨_, hnot⟩
    omega
  · intro hdiff
    refine ⟨huv.ne, fun h ↦ ?_⟩
    omega

private lemma incGraphAction_pathGraph_compl_adj_of_lt {n : ℕ} (hn : 3 ≤ n) (r : ℕ)
    {u v : Fin (n + r)} (huv : u < v) :
    (incGraphAction n (n + r) (SimpleGraph.pathGraph n)ᶜ).Adj u v ↔
      ((SimpleGraph.pathGraph (n + r))ᶜ).Adj u v := by
  rw [incGraphAction_adj_iff_exists_edge huv, pathGraph_compl_adj_iff_of_lt huv]
  have huv' : u.val < v.val := Fin.lt_def.mp huv
  constructor
  · rintro ⟨a, b, hab, hadj, _, h2, _⟩
    have hba : 2 ≤ b.val - a.val := (pathGraph_compl_adj_iff_of_lt hab).mp hadj
    have hab' : a.val < b.val := Fin.lt_def.mp hab
    omega
  · intro hdiff
    set d := v.val - u.val
    by_cases hd : d ≤ n - 1
    · by_cases hv : v.val < n
      · let a : Fin n := ⟨u.val, by omega⟩
        let b : Fin n := ⟨v.val, hv⟩
        have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
        refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
        rw [pathGraph_compl_adj_iff_of_lt hab]
        dsimp [a, b]
        exact hdiff
      · let a : Fin n := ⟨n - 1 - d, by omega⟩
        let b : Fin n := ⟨n - 1, by omega⟩
        have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
        refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
        rw [pathGraph_compl_adj_iff_of_lt hab]
        dsimp [a, b]
        omega
    · let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨n - 1, by omega⟩
      have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
      refine ⟨a, b, hab, ?_, by dsimp [a]; omega, by dsimp [a, b]; omega, by dsimp [b]; omega⟩
      rw [pathGraph_compl_adj_iff_of_lt hab]
      dsimp [a, b]
      omega

/-- For $n \ge 3$ and $r \ge 0$, the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-action sends the complement
of the path graph on `Fin n` to the complement of the path graph on `Fin (n + r)`. -/
theorem incGraphAction_pathGraph_compl_eq {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    incGraphAction n (n + r) (SimpleGraph.pathGraph n)ᶜ =
      (SimpleGraph.pathGraph (n + r))ᶜ := by
  ext u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact incGraphAction_pathGraph_compl_adj_of_lt hn r huv
  · simp
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := (SimpleGraph.pathGraph (n + r))ᶜ)]
    exact incGraphAction_pathGraph_compl_adj_of_lt hn r hvu

/-- For $n \ge 3$ and $r \ge 0$, the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-action on the edge ideal of
`(SimpleGraph.pathGraph n)ᶜ` yields the edge ideal of `(SimpleGraph.pathGraph (n + r))ᶜ`. -/
theorem incIdealAction_pathGraph_compl_eq (k : Type*) [CommSemiring k]
    {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    incIdealAction k n (n + r) ((SimpleGraph.pathGraph n)ᶜ.edgeIdeal k) =
      (SimpleGraph.pathGraph (n + r))ᶜ.edgeIdeal k := by
  rw [incIdealAction_edgeIdeal, incGraphAction_pathGraph_compl_eq hn r]

/-- Explicit monomial generator presentation of the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-image of the
edge ideal of `(SimpleGraph.pathGraph n)ᶜ`: it is generated by `X a * X b` over all pairs `a < b`
in `Fin (n + r)` with `b.val - a.val ≥ 2`. -/
theorem incIdealAction_pathGraph_compl_eq_span (k : Type*) [CommSemiring k]
    {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    incIdealAction k n (n + r) ((SimpleGraph.pathGraph n)ᶜ.edgeIdeal k) =
      Ideal.span {p : MvPolynomial (Fin (n + r)) k |
        ∃ a b : Fin (n + r), a < b ∧ 2 ≤ b.val - a.val ∧
          p = MvPolynomial.X a * MvPolynomial.X b} := by
  rw [incIdealAction_pathGraph_compl_eq k hn r, SimpleGraph.edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    rcases lt_or_gt_of_ne hadj.ne with huv | hvu
    · exact ⟨u, v, huv, (pathGraph_compl_adj_iff_of_lt huv).mp hadj, rfl⟩
    · exact ⟨v, u, hvu, (pathGraph_compl_adj_iff_of_lt hvu).mp hadj.symm, mul_comm _ _⟩
  · rintro ⟨a, b, hab, hdiff, rfl⟩
    exact ⟨a, b, (pathGraph_compl_adj_iff_of_lt hab).mpr hdiff, rfl⟩

/-- The family of edge ideals of `(SimpleGraph.pathGraph n)ᶜ` for $n \ge 3$ forms an
$\mathrm{Inc}(\mathbb{N})$-invariant chain. -/
theorem isIncInvariantChain_pathGraph_compl (k : Type*) [CommSemiring k] :
    IsIncInvariantChain k 3 (fun n ↦ (SimpleGraph.pathGraph n)ᶜ.edgeIdeal k) := by
  rw [isIncInvariantChain_iff]
  intro n m hn hnm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact (incIdealAction_pathGraph_compl_eq k hn r).symm

end Generators

/-! ### 2. Height, Unmixedness, and Cohen–Macaulayness of $I(L_n^c)$ -/

section HeightAndCohenMacaulay

private lemma card_le_two_of_isIndepSet_pathGraph_compl {n : ℕ} {S : Finset (Fin n)}
    (hS : (SimpleGraph.pathGraph n)ᶜ.IsIndepSet (S : Set (Fin n))) : S.card ≤ 2 := by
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
  have hadj : ((SimpleGraph.pathGraph n)ᶜ).Adj i m := by
    rw [pathGraph_compl_adj_iff_of_lt him]
    have hij' : i.val < j.val := Fin.lt_def.mp hij
    have hjm' : j.val < m.val := Fin.lt_def.mp hjm
    omega
  exact hS hi hm him_ne hadj

private lemma exists_nonadj_pathGraph_compl {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    ∃ w : Fin n, w ≠ v ∧ ¬ ((SimpleGraph.pathGraph n)ᶜ).Adj v w := by
  by_cases hv : v.val + 1 < n
  · refine ⟨⟨v.val + 1, hv⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
    rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
    intro h
    exact h.2 (Or.inl rfl)
  · refine ⟨⟨v.val - 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
    rw [SimpleGraph.compl_adj, SimpleGraph.pathGraph_adj]
    intro h
    exact h.2 (Or.inr (by dsimp; omega))

private lemma indepNum_pathGraph_compl {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n)ᶜ.indepNum = 2 := by
  refine indepNum_eq_two_of_le_two (fun _ hS ↦ card_le_two_of_isIndepSet_pathGraph_compl hS) ?_
  obtain ⟨w, hwne, hnadj⟩ := exists_nonadj_pathGraph_compl hn ⟨0, by omega⟩
  exact ⟨⟨0, by omega⟩, w, hwne.symm, hnadj⟩

/-- Over any field `k` and for $n \ge 3$, the edge ideal of `(SimpleGraph.pathGraph n)ᶜ` has height
`n - 2`. -/
theorem height_edgeIdeal_pathGraph_compl (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.pathGraph n)ᶜ.edgeIdeal k).height = ((n - 2 : ℕ) : ℕ∞) := by
  have hsum := (SimpleGraph.pathGraph n)ᶜ.height_edgeIdeal_add_indepNum k
  rw [indepNum_pathGraph_compl (by omega), Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
  have hcast : ((n - 2 : ℕ) : ℕ∞) + ((2 : ℕ) : ℕ∞) = (n : ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ n)
  exact WithTop.add_right_cancel WithTop.coe_ne_top (hsum.trans hcast.symm)

/-- Over any field `k` and for $n \ge 3$, the edge ideal of `(SimpleGraph.pathGraph n)ᶜ` is
height-unmixed of height `n - 2` (all associated and minimal primes have height `n - 2`). -/
theorem isHeightUnmixed_edgeIdeal_pathGraph_compl (k : Type*) [Field k] {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.pathGraph n)ᶜ.edgeIdeal k).IsHeightUnmixed (n - 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmax := forall_maximal_isIndepSet_card_eq_two
    (fun _ hS ↦ card_le_two_of_isIndepSet_pathGraph_compl (n := n) hS)
    (exists_nonadj_pathGraph_compl (n := n) (by omega))
  have h := (SimpleGraph.pathGraph n)ᶜ.isHeightUnmixed_edgeIdeal_of_forall_maximal_isIndepSet
    (k := k) 2 hmax
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

/-- Over any field `k`, for every $n \ge 3$ and $r \ge 0$, the quotient of
`MvPolynomial (Fin (n + r)) k` by the $\mathrm{Inc}(\mathbb{N})_{n,n+r}$-image of the edge ideal
of `(SimpleGraph.pathGraph n)ᶜ` is Cohen–Macaulay. -/
theorem isCohenMacaulay_incIdealAction_pathGraph_compl (k : Type*) [Field k]
    {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((SimpleGraph.pathGraph n)ᶜ.edgeIdeal k)) := by
  rw [incIdealAction_pathGraph_compl_eq k hn r]
  refine SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex k ?_ ?_
  · exact isPure_one_indepComplex_of_card_le_two
      (fun _ hS ↦ card_le_two_of_isIndepSet_pathGraph_compl hS)
      (exists_nonadj_pathGraph_compl (by omega))
  · rw [SimpleGraph.oneSkeleton_indepComplex, compl_compl]
    exact SimpleGraph.preconnected_pathGraph (n + r)

end HeightAndCohenMacaulay

end Papers.arxiv_2609_03566
