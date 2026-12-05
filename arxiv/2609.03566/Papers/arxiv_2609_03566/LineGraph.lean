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
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Line Graphs under $\mathrm{Inc}(\mathbb{N})$ (`arXiv:2609.03566`, Section 3.1)

This module formalizes Section 3.1 of *Cohen–Macaulayness of $\mathrm{Inc}(\mathbb{N})$-Invariant
Chains of Edge Ideals* (`arXiv:2609.03566`), characterizing the action of
$\mathrm{Inc}(\mathbb{N})_{n, n + r}$ on the edge ideal of the line (path) graph $L_n$, its
complement graph, its height and Krull dimension for $r \ge n - 4$, and the exact
Cohen–Macaulayness threshold $r = n - 4$ for all $n \ge 5$ and $r \ge 1$.

## Main declarations

* `Papers.arxiv_2609_03566.incGraphAction_pathGraph_adj_iff`
* `Papers.arxiv_2609_03566.incGraphAction_pathGraph_adj_iff_dist`
* `Papers.arxiv_2609_03566.incIdealAction_pathGraph_eq_span`
* `Papers.arxiv_2609_03566.incGraphAction_pathGraph_six_two_edge_count`
* `Papers.arxiv_2609_03566.mul_X_not_mem_incIdealAction_pathGraph`
* `Papers.arxiv_2609_03566.compl_incGraphAction_pathGraph_adj_iff_dist`
* `Papers.arxiv_2609_03566.compl_incGraphAction_pathGraph_adj_iff`
* `Papers.arxiv_2609_03566.indepNum_incGraphAction_pathGraph`
* `Papers.arxiv_2609_03566.height_incIdealAction_pathGraph`
* `Papers.arxiv_2609_03566.ringKrullDim_quotient_incIdealAction_pathGraph`
* `Papers.arxiv_2609_03566.denseFacet`, `Papers.arxiv_2609_03566.sparseFacet`
* `Papers.arxiv_2609_03566.isCohenMacaulay_incIdealAction_pathGraph_iff`
* `Papers.arxiv_2609_03566.denseFacet_sparseFacet_eight_one_card`

## Source correspondence

* Source: `Paper_II.tex` (`arXiv:2609.03566`, Section 3.1).
* Lemma `\label{I_n+r}`: `incGraphAction_pathGraph_adj_iff`, `incIdealAction_pathGraph_eq_span`.
* Example ($n = 6, r = 2$): `incGraphAction_pathGraph_six_two_edge_count`.
* Lemma `\label{lem:noedge}`: `mul_X_not_mem_incIdealAction_pathGraph`.
* Corollary `\label{cor:complement}`: `compl_incGraphAction_pathGraph_adj_iff_dist`,
  `compl_incGraphAction_pathGraph_adj_iff`.
* Proposition `\label{heightn-2}`: `indepNum_incGraphAction_pathGraph`,
  `height_incIdealAction_pathGraph`, `ringKrullDim_quotient_incIdealAction_pathGraph`.
* Theorem `\label{L_n is CM}`: `isCohenMacaulay_incIdealAction_pathGraph_iff` (with Case 3 facets
  `denseFacet` and `sparseFacet`).
* Remark ($n = 8, r = 1$): `denseFacet_sparseFacet_eight_one_card`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03566

/-! ### 1. Adjacency and Generating Set of $I_{n + r}$ -/

section GeneratorsAndComplement

/-- For `2 ≤ n` and `u < v` in `Fin (n + r)`, `{u, v}` is an edge of
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)` if and only if `v.val ≤ u.val + r + 1`. -/
theorem incGraphAction_pathGraph_adj_iff {n r : ℕ} (hn : 2 ≤ n) {u v : Fin (n + r)}
    (huv : u < v) :
    (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj u v ↔ v.val ≤ u.val + r + 1 := by
  rw [incGraphAction_adj_iff_exists_edge huv]
  have huv' : u.val < v.val := Fin.lt_def.mp huv
  constructor
  · rintro ⟨a, b, hab, hadj, ha, _, htail⟩
    rw [SimpleGraph.pathGraph_adj] at hadj
    have hab' : a.val < b.val := Fin.lt_def.mp hab
    have hba : b.val = a.val + 1 := by omega
    omega
  · intro hvle
    let a : Fin n := ⟨min u.val (n - 2), by omega⟩
    let b : Fin n := ⟨min u.val (n - 2) + 1, by omega⟩
    refine ⟨a, b, Fin.lt_def.mpr (by dsimp [a, b]; omega), ?_, ?_, ?_, ?_⟩
    · rw [SimpleGraph.pathGraph_adj]
      left
      rfl
    · dsimp [a]
      omega
    · dsimp [a, b]
      omega
    · dsimp [b]
      have hv_lt : v.val < n + r := v.isLt
      omega

/-- Symmetric distance characterization of adjacency in
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)` for `2 ≤ n`. -/
theorem incGraphAction_pathGraph_adj_iff_dist {n r : ℕ} (hn : 2 ≤ n) {u v : Fin (n + r)} :
    (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj u v ↔
      u ≠ v ∧ Nat.dist u.val v.val ≤ r + 1 := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [incGraphAction_pathGraph_adj_iff hn huv]
    have hlt : u.val < v.val := Fin.lt_def.mp huv
    rw [Nat.dist_eq_sub_of_le hlt.le]
    exact ⟨fun h ↦ ⟨huv.ne, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
  · simp
  · rw [SimpleGraph.adj_comm, incGraphAction_pathGraph_adj_iff hn hvu]
    have hlt : v.val < u.val := Fin.lt_def.mp hvu
    rw [Nat.dist_eq_sub_of_le_right hlt.le]
    exact ⟨fun h ↦ ⟨hvu.ne', by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩

/-- The ideal `incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)` is generated
by the two families of quadratic monomials in `Fin (n + r)` (`i < n - 2` with
`i < j ≤ i + r + 1`, and `n - 2 ≤ i < n + r - 1` with `i < j`). -/
theorem incIdealAction_pathGraph_eq_span (k : Type*) [CommSemiring k] {n r : ℕ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) :
    incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k) =
      Ideal.span {p : MvPolynomial (Fin (n + r)) k |
        ∃ i j : Fin (n + r),
          ((i.val < n - 2 ∧ i.val < j.val ∧ j.val ≤ i.val + r + 1) ∨
           (n - 2 ≤ i.val ∧ i.val < n + r - 1 ∧ i.val < j.val)) ∧
          p = MvPolynomial.X i * MvPolynomial.X j} := by
  rw [incIdealAction_edgeIdeal, SimpleGraph.edgeIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Nat.add_sub_assoc hr]
  have hn2 : 2 ≤ n := by omega
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    rcases lt_or_gt_of_ne hadj.ne with huv | hvu
    · have hle := (incGraphAction_pathGraph_adj_iff hn2 huv).mp hadj
      have huv' : u.val < v.val := Fin.lt_def.mp huv
      have hvlt : v.val < n + r := v.isLt
      refine ⟨u, v, ?_, rfl⟩
      by_cases hu : u.val < n - 2
      · exact Or.inl ⟨hu, huv', hle⟩
      · exact Or.inr ⟨by omega, by omega, huv'⟩
    · have hle := (incGraphAction_pathGraph_adj_iff hn2 hvu).mp hadj.symm
      have hvu' : v.val < u.val := Fin.lt_def.mp hvu
      have hult : u.val < n + r := u.isLt
      refine ⟨v, u, ?_, mul_comm _ _⟩
      by_cases hv : v.val < n - 2
      · exact Or.inl ⟨hv, hvu', hle⟩
      · exact Or.inr ⟨by omega, by omega, hvu'⟩
  · rintro ⟨i, j, hcond, rfl⟩
    have hij : i < j := Fin.lt_def.mpr (by rcases hcond with ⟨_, h, _⟩ | ⟨_, _, h⟩ <;> exact h)
    have hle : j.val ≤ i.val + r + 1 := by
      have hjlt : j.val < n + r := j.isLt
      rcases hcond with ⟨_, _, h⟩ | ⟨h1, _, _⟩ <;> omega
    exact ⟨i, j, (incGraphAction_pathGraph_adj_iff hn2 hij).mpr hle, rfl⟩

/-- Concrete verification for `n = 6, r = 2`: `incGraphAction 6 8 (SimpleGraph.pathGraph 6)` has
exactly `18` edges `{i, j}` with `i < j`. -/
theorem incGraphAction_pathGraph_six_two_edge_count :
    {p : Fin 8 × Fin 8 |
      p.1 < p.2 ∧ (incGraphAction 6 8 (SimpleGraph.pathGraph 6)).Adj p.1 p.2}.ncard = 18 := by
  let S : Finset (Fin 8 × Fin 8) :=
    Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2 ∧ p.2.val ≤ p.1.val + 3
  have hEq :
      {p : Fin 8 × Fin 8 |
        p.1 < p.2 ∧ (incGraphAction 6 8 (SimpleGraph.pathGraph 6)).Adj p.1 p.2} = (S : Set _) := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨huv, hadj⟩
      exact ⟨huv, (incGraphAction_pathGraph_adj_iff (n := 6) (r := 2) (by omega) huv).mp hadj⟩
    · rintro ⟨huv, hle⟩
      exact ⟨huv, (incGraphAction_pathGraph_adj_iff (n := 6) (r := 2) (by omega) huv).mpr hle⟩
  rw [hEq, Set.ncard_coe_finset]
  decide

/-- Symmetric distance characterization of edges in the complement graph
`(incGraphAction n (n + r) (SimpleGraph.pathGraph n))ᶜ` for `2 ≤ n`. -/
theorem compl_incGraphAction_pathGraph_adj_iff_dist {n r : ℕ} (hn : 2 ≤ n) {i j : Fin (n + r)} :
    ((incGraphAction n (n + r) (SimpleGraph.pathGraph n))ᶜ).Adj i j ↔
      r + 2 ≤ Nat.dist i.val j.val := by
  rw [SimpleGraph.compl_adj, incGraphAction_pathGraph_adj_iff_dist hn]
  constructor
  · rintro ⟨hne, hnadj⟩
    by_contra hlt
    exact hnadj ⟨hne, by omega⟩
  · intro hdist
    have hne : i ≠ j := by
      intro heq
      subst heq
      simp at hdist
    exact ⟨hne, fun ⟨_, hle⟩ ↦ by omega⟩

/-- Ordered characterization of edges in the complement graph
`(incGraphAction n (n + r) (SimpleGraph.pathGraph n))ᶜ` for `3 ≤ n` and `1 ≤ r`. -/
theorem compl_incGraphAction_pathGraph_adj_iff {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r)
    {i j : Fin (n + r)} (hij : i < j) :
    ((incGraphAction n (n + r) (SimpleGraph.pathGraph n))ᶜ).Adj i j ↔
      i.val < n - 2 ∧ i.val + r + 1 < j.val := by
  rw [compl_incGraphAction_pathGraph_adj_iff_dist (by omega)]
  have hij' : i.val < j.val := Fin.lt_def.mp hij
  have hjle : j.val ≤ n + (r - 1) := by
    rw [← Nat.add_sub_assoc hr]
    exact Nat.le_sub_one_of_lt j.isLt
  rw [Nat.dist_eq_sub_of_le hij'.le]
  omega

/-- If `i.val < n - 2` and `i.val + r + 1 < j.val`, then the quadratic monomial `X i * X j` does
not belong to `incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)`. -/
theorem mul_X_not_mem_incIdealAction_pathGraph (k : Type*) [CommSemiring k] [Nontrivial k]
    {n r : ℕ} (hn : 3 ≤ n) (hr : 1 ≤ r) {i j : Fin (n + r)}
    (hi : i.val < n - 2) (hij : i.val + r + 1 < j.val) :
    MvPolynomial.X i * MvPolynomial.X j ∉
      incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k) := by
  rw [incIdealAction_edgeIdeal, SimpleGraph.mul_X_mem_edgeIdeal_iff]
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  exact ((compl_incGraphAction_pathGraph_adj_iff hn hr hlt).mpr ⟨hi, hij⟩).2

end GeneratorsAndComplement

/-! ### 2. Independence Number, Height, and Krull Dimension for $r \ge n - 4$ -/

section HeightAndDimension

private lemma exists_lt_lt_of_two_lt_card {α : Type*} [LinearOrder α] {S : Finset α}
    (h : 2 < S.card) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
  rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
  rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, hx, y, hy, z, hz, h1, h3⟩
  · exact ⟨x, hx, z, hz, y, hy, h2, h3⟩
  · exact (lt_asymm h2 (h1.trans h3)).elim
  · exact ⟨z, hz, x, hx, y, hy, h2, h1⟩
  · exact ⟨y, hy, x, hx, z, hz, h1, h2⟩
  · exact (lt_asymm h3 (h1.trans h2)).elim
  · exact ⟨y, hy, z, hz, x, hx, h3, h2⟩
  · exact ⟨z, hz, y, hy, x, hx, h3, h1⟩

private lemma card_le_two_of_isIndepSet_incGraphAction_pathGraph {n r : ℕ}
    (hn : 5 ≤ n) (hr : n - 4 ≤ r) (S : Finset (Fin (n + r)))
    (hS : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).IsIndepSet (S : Set _)) :
    S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := exists_lt_lt_of_two_lt_card (by omega : 2 < S.card)
  have h1 : r + 2 ≤ Nat.dist a.val b.val := by
    rw [← compl_incGraphAction_pathGraph_adj_iff_dist (by omega)]
    exact ⟨hab.ne, hS ha hb hab.ne⟩
  have h2 : r + 2 ≤ Nat.dist b.val c.val := by
    rw [← compl_incGraphAction_pathGraph_adj_iff_dist (by omega)]
    exact ⟨hbc.ne, hS hb hc hbc.ne⟩
  have hab' : a.val < b.val := Fin.lt_def.mp hab
  have hbc' : b.val < c.val := Fin.lt_def.mp hbc
  have hclt : c.val < n + r := c.isLt
  rw [Nat.dist_eq_sub_of_le hab'.le] at h1
  rw [Nat.dist_eq_sub_of_le hbc'.le] at h2
  omega

/-- For `5 ≤ n` and `n - 4 ≤ r`, the independence number of
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)` is `2`. -/
theorem indepNum_incGraphAction_pathGraph {n r : ℕ} (hn : 5 ≤ n) (hr : n - 4 ≤ r) :
    (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).indepNum = 2 := by
  refine indepNum_eq_two_of_le_two
    (card_le_two_of_isIndepSet_incGraphAction_pathGraph hn hr) ?_
  let u : Fin (n + r) := ⟨0, by omega⟩
  let v : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have huv : u < v := Fin.lt_def.mpr (by dsimp [u, v]; omega)
  refine ⟨u, v, huv.ne, ?_⟩
  rw [incGraphAction_pathGraph_adj_iff (by omega) huv]
  dsimp [u, v]
  omega

/-- For a field `k`, `5 ≤ n`, and `n - 4 ≤ r`, the ideal
`incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)` has height `n + r - 2`. -/
theorem height_incIdealAction_pathGraph (k : Type*) [Field k] {n r : ℕ}
    (hn : 5 ≤ n) (hr : n - 4 ≤ r) :
    (incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)).height =
      ((n + r - 2 : ℕ) : ℕ∞) := by
  rw [incIdealAction_edgeIdeal]
  have hsum := SimpleGraph.height_edgeIdeal_add_indepNum (k := k)
    (incGraphAction n (n + r) (SimpleGraph.pathGraph n))
  rw [indepNum_incGraphAction_pathGraph hn hr, Nat.card_fin] at hsum
  cases h : ((incGraphAction n (n + r) (SimpleGraph.pathGraph n)).edgeIdeal k).height with
  | top =>
    rw [h, top_add] at hsum
    exact (WithTop.top_ne_coe hsum).elim
  | coe m =>
    rw [h] at hsum
    norm_cast at hsum ⊢
    omega

/-- Equivalently, for a field `k`, `5 ≤ n`, and `n - 4 ≤ r`, the quotient ring
`MvPolynomial (Fin (n + r)) k ⧸ incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)`
has Krull dimension `2`. -/
theorem ringKrullDim_quotient_incIdealAction_pathGraph (k : Type*) [Field k] {n r : ℕ}
    (hn : 5 ≤ n) (hr : n - 4 ≤ r) :
    ringKrullDim (MvPolynomial (Fin (n + r)) k ⧸
      incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)) = 2 := by
  rw [incIdealAction_edgeIdeal]
  change ringKrullDim ((incGraphAction n (n + r) (SimpleGraph.pathGraph n)).EdgeRing k) = 2
  rw [SimpleGraph.ringKrullDim_edgeRing, indepNum_incGraphAction_pathGraph hn hr]
  norm_cast

end HeightAndDimension

/-! ### 3. Dense and Sparse Facets for $1 \le r < n - 4$ -/

section Facets

/-- The densely packed facet $F_1$ of the independence complex of
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)`, consisting of all vertices
`k * (r + 2)` in `Fin (n + r)` (`0`-indexed). -/
def denseFacet (n r : ℕ) : Finset (Fin (n + r)) :=
  Finset.univ.filter fun v : Fin (n + r) ↦ (r + 2) ∣ v.val

/-- Definitional formula for `denseFacet`. -/
lemma denseFacet_def (n r : ℕ) :
    denseFacet n r = Finset.univ.filter fun v : Fin (n + r) ↦ (r + 2) ∣ v.val := (rfl)

/-- Membership characterization for `denseFacet`. -/
@[simp, grind =]
lemma mem_denseFacet_iff {n r : ℕ} {v : Fin (n + r)} :
    v ∈ denseFacet n r ↔ (r + 2) ∣ v.val := by
  simp [denseFacet_def]

/-- Cardinality formula for `denseFacet`: for `0 < n + r`,
`(denseFacet n r).card = (n + r - 1) / (r + 2) + 1`. -/
theorem denseFacet_card {n r : ℕ} (hpos : 0 < n + r) :
    (denseFacet n r).card = (n + r - 1) / (r + 2) + 1 := by
  symm
  rw [← Finset.card_range ((n + r - 1) / (r + 2) + 1)]
  refine Finset.card_bij
    (fun k hk ↦ ⟨k * (r + 2), by
      have hk' : k ≤ (n + r - 1) / (r + 2) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 := Nat.mul_le_mul_right (r + 2) hk'
      have h2 := Nat.div_mul_le_self (n + r - 1) (r + 2)
      omega⟩)
    (fun k _ ↦ by
      rw [mem_denseFacet_iff]
      exact Nat.dvd_mul_left (r + 2) k)
    (fun k₁ _ k₂ _ heq ↦ by
      have hval : k₁ * (r + 2) = k₂ * (r + 2) := congrArg Fin.val heq
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r + 2) hval)
    (fun v hv ↦ by
      rw [mem_denseFacet_iff] at hv
      obtain ⟨k, hk⟩ := hv
      have hklt : k < (n + r - 1) / (r + 2) + 1 := by
        have hvle : (r + 2) * k ≤ n + r - 1 := by omega
        have hle : k ≤ (n + r - 1) / (r + 2) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < r + 2)).mpr (by rw [mul_comm]; exact hvle)
        omega
      refine ⟨k, Finset.mem_range.mpr hklt, Fin.ext ?_⟩
      dsimp only
      rw [mul_comm, ← hk])

/-- For `2 ≤ n`, `denseFacet n r` is a maximal independent set of
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)`. -/
theorem maximal_isIndepSet_denseFacet {n r : ℕ} (hn : 2 ≤ n) :
    Maximal (fun S : Finset (Fin (n + r)) ↦
      (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).IsIndepSet (S : Set _))
      (denseFacet n r) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv hne hadj
    rw [Finset.mem_coe, mem_denseFacet_iff] at hu hv
    have hdist := ((incGraphAction_pathGraph_adj_iff_dist hn).mp hadj).2
    have hne' : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rw [Nat.dist_eq_sub_of_le hlt.le] at hdist
      have hdvd : (r + 2) ∣ v.val - u.val := Nat.dvd_sub hv hu
      have hle : r + 2 ≤ v.val - u.val := Nat.le_of_dvd (by omega) hdvd
      omega
    · rw [Nat.dist_eq_sub_of_le_right hgt.le] at hdist
      have hdvd : (r + 2) ∣ u.val - v.val := Nat.dvd_sub hu hv
      have hle : r + 2 ≤ u.val - v.val := Nat.le_of_dvd (by omega) hdvd
      omega
  · intro S hSind hsub x hx
    by_contra hxnot
    let y : Fin (n + r) := ⟨(x.val / (r + 2)) * (r + 2), by
      have hle := Nat.div_mul_le_self x.val (r + 2)
      omega⟩
    have hyF : y ∈ denseFacet n r := by
      rw [mem_denseFacet_iff]
      exact Nat.dvd_mul_left (r + 2) (x.val / (r + 2))
    have hyS : y ∈ S := hsub hyF
    have hyx : y ≠ x := fun h ↦ hxnot (h ▸ hyF)
    have hmod : x.val % (r + 2) < r + 2 := Nat.mod_lt x.val (by omega)
    have hdivmod : (r + 2) * (x.val / (r + 2)) + x.val % (r + 2) = x.val :=
      Nat.div_add_mod x.val (r + 2)
    have hy_le : y.val ≤ x.val := Nat.div_mul_le_self x.val (r + 2)
    have hadj : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj y x := by
      rw [incGraphAction_pathGraph_adj_iff_dist hn, Nat.dist_eq_sub_of_le hy_le]
      refine ⟨hyx, ?_⟩
      have hmul : (x.val / (r + 2)) * (r + 2) = (r + 2) * (x.val / (r + 2)) := mul_comm _ _
      dsimp [y]
      omega
    exact hSind hyS hx hyx hadj

/-- The sparsely packed facet $F_2$ of the independence complex of
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)`: starting at `r + 1` (`0`-indexed) with step
`2 * r + 3`, appending `n + r - 1` whenever the trailing gap `(n - 2) % (2 * r + 3)` is at least
`r + 2`. -/
def sparseFacet (n r : ℕ) : Finset (Fin (n + r)) :=
  Finset.univ.filter fun v : Fin (n + r) ↦
    (r + 1 ≤ v.val ∧ (2 * r + 3) ∣ (v.val - (r + 1))) ∨
      (v.val = n + r - 1 ∧ r + 2 ≤ (n - 2) % (2 * r + 3))

/-- Definitional formula for `sparseFacet`. -/
lemma sparseFacet_def (n r : ℕ) :
    sparseFacet n r = Finset.univ.filter fun v : Fin (n + r) ↦
      (r + 1 ≤ v.val ∧ (2 * r + 3) ∣ (v.val - (r + 1))) ∨
        (v.val = n + r - 1 ∧ r + 2 ≤ (n - 2) % (2 * r + 3)) := (rfl)

/-- Membership characterization for `sparseFacet`. -/
@[simp, grind =]
lemma mem_sparseFacet_iff {n r : ℕ} {v : Fin (n + r)} :
    v ∈ sparseFacet n r ↔
      (r + 1 ≤ v.val ∧ (2 * r + 3) ∣ (v.val - (r + 1))) ∨
        (v.val = n + r - 1 ∧ r + 2 ≤ (n - 2) % (2 * r + 3)) := by
  simp [sparseFacet_def]

/-- Cardinality formula for `sparseFacet` when `2 ≤ n`. -/
theorem sparseFacet_card {n r : ℕ} (hn : 2 ≤ n) :
    (sparseFacet n r).card =
      (n - 2) / (2 * r + 3) + 1 + if r + 2 ≤ (n - 2) % (2 * r + 3) then 1 else 0 := by
  let S₁ : Finset (Fin (n + r)) :=
    Finset.univ.filter fun v : Fin (n + r) ↦
      r + 1 ≤ v.val ∧ (2 * r + 3) ∣ (v.val - (r + 1))
  have hS₁_card : S₁.card = (n - 2) / (2 * r + 3) + 1 := by
    symm
    rw [← Finset.card_range ((n - 2) / (2 * r + 3) + 1)]
    refine Finset.card_bij
      (fun k hk ↦ ⟨(r + 1) + k * (2 * r + 3), by
        have hk' : k ≤ (n - 2) / (2 * r + 3) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 := Nat.mul_le_mul_right (2 * r + 3) hk'
        have h2 := Nat.div_mul_le_self (n - 2) (2 * r + 3)
        omega⟩)
      (fun k _ ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel_left]
        exact Nat.dvd_mul_left (2 * r + 3) k)
      (fun k₁ _ k₂ _ heq ↦ by
        have hval : (r + 1) + k₁ * (2 * r + 3) = (r + 1) + k₂ * (2 * r + 3) :=
          congrArg Fin.val heq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * r + 3) (by omega))
      (fun v hv ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        obtain ⟨hge, k, hk⟩ := hv
        have hklt : k < (n - 2) / (2 * r + 3) + 1 := by
          have hvlt : v.val < n + r := v.isLt
          have hvle : (2 * r + 3) * k ≤ n - 2 := by omega
          have hle : k ≤ (n - 2) / (2 * r + 3) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r + 3)).mpr (by rw [mul_comm]; exact hvle)
          omega
        refine ⟨k, Finset.mem_range.mpr hklt, Fin.ext ?_⟩
        dsimp only
        rw [mul_comm, ← hk]
        omega)
  by_cases hrem : r + 2 ≤ (n - 2) % (2 * r + 3)
  · let w : Fin (n + r) := ⟨n + r - 1, by omega⟩
    have hw_not_mem : w ∉ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨_, hdvd⟩
      have hsub : w.val - (r + 1) = n - 2 := by dsimp [w]; omega
      rw [hsub] at hdvd
      have hmod0 : (n - 2) % (2 * r + 3) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega
    have hEq : sparseFacet n r = insert w S₁ := by
      ext v
      simp only [mem_sparseFacet_iff, Finset.mem_insert, S₁, Finset.mem_filter, Finset.mem_univ,
        true_and, hrem, and_true]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h)
        · exact Or.inr rfl
        · exact Or.inl h
    rw [hEq, Finset.card_insert_of_notMem hw_not_mem, hS₁_card,
      ite_eq_left_iff.mpr (fun h ↦ (h hrem).elim)]
  · have hEq : sparseFacet n r = S₁ := by
      ext v
      simp only [mem_sparseFacet_iff, S₁, Finset.mem_filter, Finset.mem_univ, true_and, hrem,
        and_false, or_false]
    rw [hEq, hS₁_card, ite_eq_right_iff.mpr (fun h ↦ (hrem h).elim), add_zero]

/-- For `2 ≤ n`, `sparseFacet n r` is a maximal independent set of
`incGraphAction n (n + r) (SimpleGraph.pathGraph n)`. -/
theorem maximal_isIndepSet_sparseFacet {n r : ℕ} (hn : 2 ≤ n) :
    Maximal (fun S : Finset (Fin (n + r)) ↦
      (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).IsIndepSet (S : Set _))
      (sparseFacet n r) := by
  have hstep_ind : ∀ {u v : Fin (n + r)}, u < v → u ∈ sparseFacet n r → v ∈ sparseFacet n r →
      ¬ (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj u v := by
    intro u v huv hu hv hadj
    rw [incGraphAction_pathGraph_adj_iff hn huv] at hadj
    rw [mem_sparseFacet_iff] at hu hv
    have huv' : u.val < v.val := Fin.lt_def.mp huv
    have hvlt : v.val < n + r := v.isLt
    rcases hu with ⟨hu1, ku, hku⟩ | ⟨huw, _⟩
    · rcases hv with ⟨hv1, kv, hkv⟩ | ⟨hvw, hrem⟩
      · have hu_eq : u.val = r + 1 + (2 * r + 3) * ku := by omega
        have hv_eq : v.val = r + 1 + (2 * r + 3) * kv := by omega
        have hku_lt : ku < kv := by nlinarith
        have hdiff : v.val - u.val = (2 * r + 3) * (kv - ku) := by
          have : (2 * r + 3) * kv = (2 * r + 3) * ku + (2 * r + 3) * (kv - ku) := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hku_lt.le]
          omega
        have hge : 2 * r + 3 ≤ v.val - u.val := by
          have h1 : 1 ≤ kv - ku := by omega
          nlinarith
        omega
      · have hku_le : ku ≤ (n - 2) / (2 * r + 3) := by
          have hle : (2 * r + 3) * ku ≤ n - 2 := by omega
          exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r + 3)).mpr (by rw [mul_comm]; exact hle)
        have hdivmod : (2 * r + 3) * ((n - 2) / (2 * r + 3)) + (n - 2) % (2 * r + 3) = n - 2 :=
          Nat.div_add_mod (n - 2) (2 * r + 3)
        have hmul : (2 * r + 3) * ku ≤ (2 * r + 3) * ((n - 2) / (2 * r + 3)) :=
          Nat.mul_le_mul_left (2 * r + 3) hku_le
        omega
    · omega
  refine ⟨?_, ?_⟩
  · intro u hu v hv hne
    rw [Finset.mem_coe] at hu hv
    rcases lt_or_gt_of_ne hne with huv | hvu
    · exact hstep_ind huv hu hv
    · exact fun hadj ↦ hstep_ind hvu hv hu hadj.symm
  · intro S hSind hsub x hx
    by_contra hxnot
    by_cases hxlt : x.val < r + 1
    · let y : Fin (n + r) := ⟨r + 1, by omega⟩
      have hyF : y ∈ sparseFacet n r := by
        rw [mem_sparseFacet_iff]
        exact Or.inl ⟨le_rfl, by simp [y]⟩
      have hyS : y ∈ S := hsub hyF
      have hxy : x < y := Fin.lt_def.mpr hxlt
      have hadj : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj x y :=
        (incGraphAction_pathGraph_adj_iff hn hxy).mpr (by dsimp [y]; omega)
      exact hSind hx hyS hxy.ne hadj
    · let dx := x.val - (r + 1)
      let k := dx / (2 * r + 3)
      let rem := dx % (2 * r + 3)
      have hdivmod : (2 * r + 3) * k + rem = dx := Nat.div_add_mod dx (2 * r + 3)
      have hx_eq : x.val = r + 1 + (2 * r + 3) * k + rem := by omega
      have hrem_lt : rem < 2 * r + 3 := Nat.mod_lt dx (by omega)
      have hrem_ne : rem ≠ 0 := by
        intro h0
        apply hxnot
        rw [mem_sparseFacet_iff]
        left
        refine ⟨by omega, ⟨k, ?_⟩⟩
        change dx = (2 * r + 3) * k
        omega
      by_cases hrem_le : rem ≤ r + 1
      · let y : Fin (n + r) := ⟨(r + 1) + (2 * r + 3) * k, by omega⟩
        have hyF : y ∈ sparseFacet n r := by
          rw [mem_sparseFacet_iff]
          left
          refine ⟨by dsimp [y]; omega, ⟨k, ?_⟩⟩
          dsimp [y]
          omega
        have hyS : y ∈ S := hsub hyF
        have hyx : y < x := Fin.lt_def.mpr (by dsimp [y]; omega)
        have hadj : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj y x :=
          (incGraphAction_pathGraph_adj_iff hn hyx).mpr (by dsimp [y]; omega)
        exact hSind hyS hx hyx.ne hadj
      · by_cases hnext : (r + 1) + (2 * r + 3) * (k + 1) < n + r
        · let y : Fin (n + r) := ⟨(r + 1) + (2 * r + 3) * (k + 1), hnext⟩
          have hyF : y ∈ sparseFacet n r := by
            rw [mem_sparseFacet_iff]
            left
            refine ⟨by dsimp [y]; omega, ⟨k + 1, ?_⟩⟩
            dsimp [y]
            omega
          have hyS : y ∈ S := hsub hyF
          have hxy : x < y := Fin.lt_def.mpr (by dsimp [y]; nlinarith)
          have hadj : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj x y :=
            (incGraphAction_pathGraph_adj_iff hn hxy).mpr (by dsimp [y]; nlinarith)
          exact hSind hx hyS hxy.ne hadj
        · let w : Fin (n + r) := ⟨n + r - 1, by omega⟩
          have hxlt_nr : x.val < n + r := x.isLt
          have hdx_le : dx ≤ n - 2 := by omega
          have hnr_le : n + r ≤ r + 1 + (2 * r + 3) * (k + 1) := by omega
          have hq_eq : (n - 2) / (2 * r + 3) = k := by
            have h1 : (2 * r + 3) * k ≤ n - 2 := by omega
            have h2 : n - 2 < (2 * r + 3) * (k + 1) := by omega
            have hge : k ≤ (n - 2) / (2 * r + 3) :=
              (Nat.le_div_iff_mul_le (by omega : 0 < 2 * r + 3)).mpr (by rw [mul_comm]; exact h1)
            have hlt' : (n - 2) / (2 * r + 3) < k + 1 :=
              (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * r + 3)).mpr (by rw [mul_comm]; exact h2)
            omega
          have hrem_n : r + 2 ≤ (n - 2) % (2 * r + 3) := by
            have hdm := Nat.div_add_mod (n - 2) (2 * r + 3)
            rw [hq_eq] at hdm
            omega
          have hwF : w ∈ sparseFacet n r := by
            rw [mem_sparseFacet_iff]
            exact Or.inr ⟨rfl, hrem_n⟩
          have hwS : w ∈ S := hsub hwF
          have hxw_ne : x ≠ w := fun h ↦ hxnot (h ▸ hwF)
          have hxw : x < w := Fin.lt_def.mpr (by
            have hne : x.val ≠ w.val := fun h ↦ hxw_ne (Fin.ext h)
            dsimp [w] at hne ⊢
            omega)
          have hadj : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj x w :=
            (incGraphAction_pathGraph_adj_iff hn hxw).mpr (by
              have hw_eq : w.val + 1 = n + r := by dsimp [w]; omega
              nlinarith)
          exact hSind hx hwS hxw.ne hadj

/-- For `5 ≤ n` and `1 ≤ r < n - 4`, `sparseFacet n r` has strictly smaller cardinality than
`denseFacet n r`. -/
theorem sparseFacet_card_lt_denseFacet_card {n r : ℕ} (hn : 5 ≤ n) (hr : 1 ≤ r) (hlt : r < n - 4) :
    (sparseFacet n r).card < (denseFacet n r).card := by
  rw [sparseFacet_card (by omega), denseFacet_card (by omega)]
  have hdivmod := Nat.div_add_mod (n - 2) (2 * r + 3)
  set q := (n - 2) / (2 * r + 3)
  set R := (n - 2) % (2 * r + 3)
  have hM : n + r - 1 = r + 1 + (2 * r + 3) * q + R := by omega
  have hgoal :
      q + 1 + (if r + 2 ≤ R then 1 else 0) ≤ (n + r - 1) / (r + 2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r + 2), hM]
    split_ifs with hR
    · rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · simp only [hq0, mul_zero, zero_add] at hdivmod ⊢
        omega
      · nlinarith
    · rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · simp only [hq0, mul_zero, zero_add] at hdivmod
        omega
      · nlinarith
  omega

/-- Concrete verification for `n = 8, r = 1`: `denseFacet 8 1` has size `3` and `sparseFacet 8 1`
has size `2`. -/
theorem denseFacet_sparseFacet_eight_one_card :
    (denseFacet 8 1).card = 3 ∧ (sparseFacet 8 1).card = 2 := by
  constructor
  · rw [denseFacet_card (by omega)]
  · rw [sparseFacet_card (by omega)]
    decide

end Facets

/-! ### 4. Cohen–Macaulayness Characterization for Line Graphs -/

section CohenMacaulay

private lemma isPure_one_indepComplex_pathGraph_eq {n r : ℕ} (hn : 5 ≤ n) (hr : r = n - 4) :
    (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).indepComplex.IsPure 1 := by
  refine isPure_one_indepComplex_of_card_le_two
    (card_le_two_of_isIndepSet_incGraphAction_pathGraph hn (by omega)) ?_
  intro v
  by_cases hv : v.val < n - 2
  · let w : Fin (n + r) := ⟨n + r - 1, by omega⟩
    have hvw : v < w := Fin.lt_def.mpr (by dsimp [w]; omega)
    refine ⟨w, hvw.ne', ?_⟩
    rw [incGraphAction_pathGraph_adj_iff (by omega) hvw]
    dsimp [w]
    omega
  · let z : Fin (n + r) := ⟨0, by omega⟩
    have hzv : z < v := Fin.lt_def.mpr (by dsimp [z]; omega)
    refine ⟨z, hzv.ne, ?_⟩
    rw [SimpleGraph.adj_comm, incGraphAction_pathGraph_adj_iff (by omega) hzv]
    dsimp [z]
    omega

private lemma preconnected_compl_incGraphAction_pathGraph_eq {n r : ℕ}
    (hn : 5 ≤ n) (hr : r = n - 4) :
    ((incGraphAction n (n + r) (SimpleGraph.pathGraph n))ᶜ).Preconnected := by
  let G := incGraphAction n (n + r) (SimpleGraph.pathGraph n)
  let z : Fin (n + r) := ⟨0, by omega⟩
  let w : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have hzw : Gᶜ.Adj z w := by
    rw [compl_incGraphAction_pathGraph_adj_iff_dist (by omega),
      Nat.dist_eq_sub_of_le (Nat.zero_le _)]
    dsimp [z, w]
    omega
  have hreach_z : ∀ v : Fin (n + r), Gᶜ.Reachable z v := by
    intro v
    by_cases hv : v.val < n - 2
    · have hvw : Gᶜ.Adj w v := by
        rw [compl_incGraphAction_pathGraph_adj_iff_dist (by omega),
          Nat.dist_eq_sub_of_le_right (by dsimp [w]; omega)]
        dsimp [w]
        omega
      exact hzw.reachable.trans hvw.reachable
    · have hzv : Gᶜ.Adj z v := by
        rw [compl_incGraphAction_pathGraph_adj_iff_dist (by omega),
          Nat.dist_eq_sub_of_le (Nat.zero_le _)]
        dsimp [z]
        omega
      exact hzv.reachable
  intro u v
  exact (hreach_z u).symm.trans (hreach_z v)

private lemma maximal_isIndepSet_singleton_sub_two {n r : ℕ} (hn : 5 ≤ n) (hr : n - 4 < r) :
    Maximal (fun S : Finset (Fin (n + r)) ↦
      (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).IsIndepSet (S : Set _))
      ({⟨n - 2, by omega⟩} : Finset (Fin (n + r))) := by
  let v₀ : Fin (n + r) := ⟨n - 2, by omega⟩
  refine ⟨by simp [SimpleGraph.IsIndepSet], fun S hSind hsub u hu ↦ ?_⟩
  rw [Finset.mem_singleton]
  by_contra hne
  have hv₀S : v₀ ∈ S := hsub (Finset.mem_singleton_self v₀)
  have hadj : (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj u v₀ := by
    rw [incGraphAction_pathGraph_adj_iff_dist (by omega)]
    refine ⟨hne, ?_⟩
    have hult : u.val < n + r := u.isLt
    rcases le_or_gt u.val v₀.val with hle | hgt
    · rw [Nat.dist_eq_sub_of_le hle]
      dsimp [v₀]
      omega
    · rw [Nat.dist_eq_sub_of_le_right hgt.le]
      dsimp [v₀]
      omega
  exact hSind hu hv₀S hne hadj

private lemma maximal_isIndepSet_pair_ends {n r : ℕ} (hn : 5 ≤ n) (hr : n - 4 ≤ r) :
    Maximal (fun S : Finset (Fin (n + r)) ↦
      (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).IsIndepSet (S : Set _))
      ({⟨0, by omega⟩, ⟨n + r - 1, by omega⟩} : Finset (Fin (n + r))) := by
  let z : Fin (n + r) := ⟨0, by omega⟩
  let w : Fin (n + r) := ⟨n + r - 1, by omega⟩
  have hzw : z < w := Fin.lt_def.mpr (by dsimp [z, w]; omega)
  have hnadj : ¬ (incGraphAction n (n + r) (SimpleGraph.pathGraph n)).Adj z w := by
    rw [incGraphAction_pathGraph_adj_iff (by omega) hzw]
    dsimp [z, w]
    omega
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact (hne rfl).elim
  · intro S hSind hsub
    have hcard_le : S.card ≤ ({z, w} : Finset (Fin (n + r))).card := by
      rw [Finset.card_pair hzw.ne]
      exact card_le_two_of_isIndepSet_incGraphAction_pathGraph hn hr S hSind
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm.subset

/-- Over a field `k`, for `5 ≤ n` and `1 ≤ r`, the quotient ring
`MvPolynomial (Fin (n + r)) k ⧸ incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)`
is Cohen–Macaulay if and only if `r = n - 4`. -/
theorem isCohenMacaulay_incIdealAction_pathGraph_iff (k : Type*) [Field k] {n r : ℕ}
    (hn : 5 ≤ n) (hr : 1 ≤ r) :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin (n + r)) k ⧸
        incIdealAction k n (n + r) ((SimpleGraph.pathGraph n).edgeIdeal k)) ↔
      r = n - 4 := by
  rw [incIdealAction_edgeIdeal]
  change TauCeti.Ring.IsCohenMacaulay
    ((incGraphAction n (n + r) (SimpleGraph.pathGraph n)).EdgeRing k) ↔ r = n - 4
  constructor
  · intro hCM
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcard := SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing hCM
        (maximal_isIndepSet_sparseFacet (by omega)) (maximal_isIndepSet_denseFacet (by omega))
      exact (sparseFacet_card_lt_denseFacet_card hn hr hlt).ne hcard
    · have hcard := SimpleGraph.card_eq_of_isCohenMacaulay_edgeRing hCM
        (maximal_isIndepSet_singleton_sub_two hn hgt)
        (maximal_isIndepSet_pair_ends hn hgt.le)
      have hne_ends : (⟨0, by omega⟩ : Fin (n + r)) ≠ ⟨n + r - 1, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      rw [Finset.card_singleton, Finset.card_pair hne_ends] at hcard
      omega
  · intro heq
    let G := incGraphAction n (n + r) (SimpleGraph.pathGraph n)
    have hpure : G.indepComplex.IsPure 1 := isPure_one_indepComplex_pathGraph_eq hn heq
    have hconn : G.indepComplex.oneSkeleton.Preconnected := by
      rw [SimpleGraph.oneSkeleton_indepComplex]
      exact preconnected_compl_incGraphAction_pathGraph_eq hn heq
    exact SimpleGraph.isCohenMacaulay_edgeRing_of_indepComplex k hpure hconn

end CohenMacaulay

end Papers.arxiv_2609_03566
